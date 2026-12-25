"""
SLOP Hole Filler - LLM-based hole completion with tiered model routing

Routes holes to appropriately-sized models based on complexity,
with automatic escalation on verification failure.
"""

import logging
import re
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path
from threading import Semaphore
from typing import Optional, List, Dict, Any, Callable
from slop.parser import SExpr, SList, Symbol, String, Number, find_holes, is_form, pretty_print, ParseError
from slop.providers import Tier, ModelConfig, Provider, MockProvider, create_default_configs
from slop.types import BUILTIN_FUNCTIONS
from slop import paths

logger = logging.getLogger(__name__)


def _native_parse(source: str) -> list:
    """Parse SLOP source string using native parser. Raises ParseError on failure."""
    from slop.cli import parse_native_json_string
    result, success = parse_native_json_string(source)
    if not success:
        raise ParseError(str(result))
    return result


def _native_parse_file(path: str) -> list:
    """Parse SLOP file using native parser. Raises ParseError on failure."""
    from slop.cli import parse_native_json
    result, success = parse_native_json(path)
    if not success:
        raise ParseError(str(result))
    return result


# Cache for spec/LANGUAGE.md + spec/REFERENCE.md content
_SKILL_SPEC: Optional[str] = None

# Cache for stdlib signatures
_STDLIB_SIGNATURES: Optional[str] = None

# Cache for example patterns
_EXAMPLE_PATTERNS: Optional[str] = None

# Special forms a hole may use, unioned with BUILTIN_FUNCTIONS (types.py).
#
# Every name here compiles all the way through -- checker, transpiler and cc
# -- when written as the spec describes; each was confirmed by building a
# probe module with the 0.4.0 toolchain. The compiler's own list is
# is-reserved-builtin-name in lib/compiler/checker/collect.slop, the names
# transpile-list-expr in lib/compiler/transpiler/expr.slop dispatches on.
#
# Deliberately absent, because the toolchain rejects them:
#   map    -- there is no map literal; build one with map-new and map-put
#   put    -- no functional update; use set! on a mut copy or a Ptr
#   try    -- no try/catch; match on the Result, or use (? expr)
#   array  -- no array literal
#   let*   -- dispatched, but its bindings are not in scope in its body;
#             plain let already binds sequentially
#   bit-and, bit-or, bit-xor -- the compiler accepts them, but they are
#             not in the spec; use & | ^. bit-not is the only NOT (#308)
#   is-ok, is-error -- unknown to the checker; match on the Result
# quote is accepted by the compiler, but a fill's (quote sym) is rewritten to
# 'sym by _transform_lisp_forms and any other (quote ...) is refused.
VALID_EXPRESSION_FORMS = {
    # Control flow
    'if', 'cond', 'match', 'when', 'while', 'for', 'for-each',
    'break', 'continue', 'return', 'else',
    # Binding
    'let',
    # Lambda: (fn ((param Type)...) body). A named (fn name ...) is a
    # definition, which _validate refuses separately.
    'fn',
    # Data construction: list and set literals carry their element type,
    # (list Int 1 2) and (set Int 1 2); unions are built with union-new or
    # (Type (tag v...)), records with record-new or (Type v...)
    'list', 'set', 'record-new', 'union-new',
    'ok', 'error', 'some', 'none',
    # Data access
    '.', '@', 'set!', 'deref', 'addr',
    # Arithmetic and bitwise
    '+', '-', '*', '/', '%', '&', '|', '^', '<<', '>>', 'bit-not',
    # Comparison
    '==', '!=', '<', '<=', '>', '>=', '=',
    # Boolean
    'and', 'or', 'not',
    # Type/memory
    'cast', 'sizeof', 'with-arena',
    # Error propagation
    '?',
    # Sequencing
    'do',
    # FFI
    'c-inline',
    # Built-in type constructors. _extract_function_calls skips the type
    # operands of the forms it knows (cast, sizeof, list-new, typed let
    # bindings...), but a type can still reach it from a form it does not
    # model, so the names stay allowed.
    'Ptr', 'OwnPtr', 'OptPtr', 'Option', 'Result', 'List', 'Array', 'Map', 'Set',
    'Fn', 'Int', 'U8', 'U16', 'U32', 'U64', 'I8', 'I16', 'I32', 'I64',
    'String', 'Bool', 'Float', 'F32', 'F64', 'Char', 'Void', 'Unit', 'Arena',
    'ffi-struct',  # Nested FFI struct type
} | BUILTIN_FUNCTIONS


def _transform_lisp_forms(expr: SExpr) -> SExpr:
    """Transform common Lisp forms to SLOP equivalents.

    LLMs trained on Lisp often generate forms that don't exist in SLOP.
    This transforms them to valid SLOP.
    """
    if isinstance(expr, Symbol):
        # Transform Scheme boolean literals to SLOP equivalents
        name = expr.name
        if name == '#t':
            return Symbol('true')
        if name == '#f':
            return Symbol('false')
        return expr

    if not isinstance(expr, SList) or len(expr) == 0:
        return expr

    head = expr[0]
    if isinstance(head, Symbol):
        form = head.name

        # (quote symbol) -> 'symbol
        # This is critical - LLMs often use (quote foo) but SLOP uses 'foo
        if form == 'quote' and len(expr) == 2:
            inner = expr[1]
            if isinstance(inner, Symbol):
                logger.debug(f"Transforming (quote {inner.name}) -> '{inner.name}")
                return Symbol(f"'{inner.name}")
            # For non-symbols, log warning but still try to transform
            logger.warning(f"quote with non-symbol: {inner}")

        # (setq var val) -> (set! var val)
        # (setf var val) -> (set! var val)
        if form in ('setq', 'setf') and len(expr) == 3:
            new_items = [Symbol('set!')] + [_transform_lisp_forms(item) for item in expr.items[1:]]
            return SList(new_items)

        # (eq a b) / (eql a b) / (equal a b) -> (== a b)
        if form in ('eq', 'eql', 'equal', 'equalp') and len(expr) == 3:
            new_items = [Symbol('==')] + [_transform_lisp_forms(item) for item in expr.items[1:]]
            return SList(new_items)

        # (mod a b) -> (% a b)
        if form == 'mod' and len(expr) == 3:
            new_items = [Symbol('%')] + [_transform_lisp_forms(item) for item in expr.items[1:]]
            return SList(new_items)

        # (unless cond body) -> (when (not cond) body)
        if form == 'unless' and len(expr) >= 3:
            cond = _transform_lisp_forms(expr[1])
            body = [_transform_lisp_forms(item) for item in expr.items[2:]]
            negated = SList([Symbol('not'), cond])
            if len(body) == 1:
                return SList([Symbol('when'), negated, body[0]])
            else:
                return SList([Symbol('when'), negated, SList([Symbol('do')] + body)])

        # (case expr ...) -> (match expr ...)  (structure is similar enough)
        if form == 'case':
            new_items = [Symbol('match')] + [_transform_lisp_forms(item) for item in expr.items[1:]]
            return SList(new_items)

        # (nth n list) -> (@ list n)
        if form == 'nth' and len(expr) == 3:
            n = _transform_lisp_forms(expr[1])
            lst = _transform_lisp_forms(expr[2])
            return SList([Symbol('@'), lst, n])

        # (elt seq n) / (aref arr n) -> (@ seq n)
        if form in ('elt', 'aref') and len(expr) == 3:
            seq = _transform_lisp_forms(expr[1])
            n = _transform_lisp_forms(expr[2])
            return SList([Symbol('@'), seq, n])

        # (display x) -> (print x)
        if form == 'display' and len(expr) == 2:
            return SList([Symbol('print'), _transform_lisp_forms(expr[1])])

        # (newline) -> (println "")
        if form == 'newline' and len(expr) == 1:
            return SList([Symbol('println'), String("")])

        # (1+ x) -> (+ x 1)
        if form == '1+' and len(expr) == 2:
            return SList([Symbol('+'), _transform_lisp_forms(expr[1]), Number(1)])

        # (1- x) -> (- x 1)
        if form == '1-' and len(expr) == 2:
            return SList([Symbol('-'), _transform_lisp_forms(expr[1]), Number(1)])

        # (lambda args body) -> (fn args body)
        if form == 'lambda':
            new_items = [Symbol('fn')] + [_transform_lisp_forms(item) for item in expr.items[1:]]
            return SList(new_items)

        # (progn ...) / (begin ...) -> (do ...)
        if form in ('progn', 'begin'):
            new_items = [Symbol('do')] + [_transform_lisp_forms(item) for item in expr.items[1:]]
            return SList(new_items)

    # Recursively transform children
    new_items = []
    for item in expr.items:
        new_items.append(_transform_lisp_forms(item))

    return SList(new_items)


# Forms whose operands after the head start with type expressions, mapped to
# the indices (into the full form) holding a type. Types are not calls, so
# they are skipped rather than scanned.
_TYPE_OPERANDS = {
    'cast': {1},             # (cast Type expr)
    'sizeof': {1},           # (sizeof Type)
    'list': {1},             # (list Type e... :arena a)
    'set': {1},              # (set Type e... :arena a)
    'list-new': {2},         # (list-new arena Type)
    'set-new': {2},          # (set-new arena Type)
    'map-new': {2, 3},       # (map-new arena K V)
}


def _extract_function_calls(expr: SExpr, union_tags: Optional[Dict[str, set]] = None) -> set:
    """Extract all function/form names called in an expression.

    Args:
        expr: The expression to scan.
        union_tags: Union type name -> its variant tags. With it, the tag in a
            type-name constructor (Shape (circle 3)) is read as a tag, not as a
            call; without it that tag is reported like any other call.

    Skips positions where an identifier or list is not a call:
    - (let ((x val) (mut y Type val)) body) - binding names, mut, and types
    - (for (i start end) body), (for-each (x coll) body),
      (for-each ((k v) map) body) - loop binders
    - (match expr (pattern body)...) - patterns
    - (fn ((p Type)...) body) - lambda parameters
    - (record-new Type (field val)...) - Type and field names
    - (union-new Type tag v...) - Type and tag
    - (Type (tag v...)) - the tag, for a union Type in union_tags
    - (cast Type e), (sizeof Type), (list Type e...), (list-new a Type), ... - types
    - :arena a and other keyword options are symbols, never calls
    """
    calls = set()
    if not isinstance(expr, SList) or len(expr) == 0:
        return calls

    def scan(items):
        for item in items:
            calls.update(_extract_function_calls(item, union_tags))

    head = expr[0]
    if not isinstance(head, Symbol):
        # Head is not a symbol, recurse on all items
        scan(expr.items)
        return calls

    head_name = head.name

    # Always add the head as a call (we'll filter builtins later)
    calls.add(head_name)

    if head_name in ('let', 'let*') and len(expr) >= 2:
        # Each binding is (name val), (mut name val), (name Type val) or
        # (mut name Type val): only the value, always last, is code.
        bindings = expr[1]
        if isinstance(bindings, SList):
            for binding in bindings.items:
                if isinstance(binding, SList) and len(binding) >= 2:
                    calls.update(_extract_function_calls(binding[-1], union_tags))
        scan(expr.items[2:])

    elif head_name == 'for' and len(expr) >= 2:
        # (for (i start end) body) - skip i
        loop_spec = expr[1]
        if isinstance(loop_spec, SList):
            scan(loop_spec.items[1:])
        scan(expr.items[2:])

    elif head_name == 'for-each' and len(expr) >= 2:
        # (for-each (x coll) body) / (for-each ((k v) map) body) - skip binders
        loop_spec = expr[1]
        if isinstance(loop_spec, SList):
            scan(loop_spec.items[1:])
        scan(expr.items[2:])

    elif head_name == 'match' and len(expr) >= 2:
        # (match expr (pattern body...) ...) - skip patterns
        calls.update(_extract_function_calls(expr[1], union_tags))
        for clause in expr.items[2:]:
            if isinstance(clause, SList) and len(clause) >= 2:
                scan(clause.items[1:])

    elif head_name == 'fn' and len(expr) >= 2 and isinstance(expr[1], SList):
        # Lambda: (fn ((p Type)...) body) - skip the parameter list
        scan(expr.items[2:])

    elif head_name == 'record-new' and len(expr) >= 2:
        # (record-new Type (field val) ...) - skip Type and field names
        for item in expr.items[2:]:
            if isinstance(item, SList) and len(item) >= 2:
                scan(item.items[1:])

    elif head_name == 'union-new':
        # (union-new Type tag v...) - skip Type and tag
        scan(expr.items[3:])

    elif head_name in _TYPE_OPERANDS:
        type_positions = _TYPE_OPERANDS[head_name]
        scan(item for i, item in enumerate(expr.items)
             if i > 0 and i not in type_positions)

    elif head_name == 'cond':
        # (cond (test body) ... (else body)) - recurse on all tests and bodies
        for clause in expr.items[1:]:
            if isinstance(clause, SList):
                scan(item for item in clause.items
                     if not (isinstance(item, Symbol) and item.name == 'else'))

    elif (union_tags and head_name in union_tags and len(expr) == 2
          and isinstance(expr[1], SList) and len(expr[1]) >= 1
          and isinstance(expr[1][0], Symbol)
          and expr[1][0].name in union_tags[head_name]):
        # (Shape (circle 3)) - circle is Shape's tag, not a call
        scan(expr[1].items[1:])

    else:
        # Default: recurse on all items after head
        scan(expr.items[1:])

    return calls


def _extract_let_bound_names(expr: SExpr) -> set:
    """Names an expression binds with let, (mut name ...) included.

    A local bound to a lambda is called like a function, (f 2); it is not an
    undefined function.
    """
    names = set()
    if not isinstance(expr, SList):
        return names
    if is_form(expr, 'let') or is_form(expr, 'let*'):
        if len(expr) >= 2 and isinstance(expr[1], SList):
            for binding in expr[1].items:
                if isinstance(binding, SList) and len(binding) >= 2:
                    first = binding[0]
                    if isinstance(first, Symbol) and first.name == 'mut' and len(binding) >= 3:
                        first = binding[1]
                    if isinstance(first, Symbol):
                        names.add(first.name)
    for item in expr.items:
        names |= _extract_let_bound_names(item)
    return names


def load_skill_spec() -> str:
    """Load and cache the SLOP language spec from spec/LANGUAGE.md and spec/REFERENCE.md.

    Uses paths.get_spec_dir() to find spec files, respecting SLOP_HOME if set.
    """
    global _SKILL_SPEC
    if _SKILL_SPEC is not None:
        return _SKILL_SPEC

    spec_dir = paths.get_spec_dir()
    if not spec_dir:
        _SKILL_SPEC = ""
        return _SKILL_SPEC

    content = ""

    # Load spec/LANGUAGE.md - complete language specification
    lang_path = spec_dir / "LANGUAGE.md"
    if lang_path.exists():
        content = lang_path.read_text(encoding='utf-8')

    # Load spec/REFERENCE.md - quick reference for LLM code generation
    # Contains common mistakes, loop patterns, and idioms
    ref_path = spec_dir / "REFERENCE.md"
    if ref_path.exists():
        content += "\n\n" + ref_path.read_text(encoding='utf-8')

    _SKILL_SPEC = content.strip()
    return _SKILL_SPEC


def load_stdlib_signatures() -> str:
    """Load and cache function signatures from standard library modules.

    Extracts exported function names, @spec, and @intent for LLM context.
    Uses paths.get_stdlib_dir() to find stdlib, respecting SLOP_HOME if set.

    Returns:
        Formatted string containing stdlib module signatures.
    """
    global _STDLIB_SIGNATURES
    if _STDLIB_SIGNATURES is not None:
        return _STDLIB_SIGNATURES

    stdlib_modules = paths.list_stdlib_modules()
    if not stdlib_modules:
        _STDLIB_SIGNATURES = ""
        return _STDLIB_SIGNATURES

    sections = ["## Standard Library Functions\n"]
    sections.append("The following functions are available from the standard library:\n")

    for module_path in stdlib_modules:
        try:
            content = module_path.read_text(encoding='utf-8')
            ast = _native_parse(content)

            # Find module form to get exports
            module_name = None
            exports = set()
            for form in ast:
                if is_form(form, 'module') and len(form) >= 2:
                    module_name = form[1].name if isinstance(form[1], Symbol) else str(form[1])
                    # Find export list
                    for item in form[2:]:
                        if is_form(item, 'export'):
                            for export_item in item[1:]:
                                if isinstance(export_item, Symbol):
                                    exports.add(export_item.name)
                    break

            if not module_name or not exports:
                continue

            # Extract function signatures for exported functions
            fn_sigs = []
            for form in ast:
                # Handle top-level fn
                if is_form(form, 'fn') and len(form) >= 3:
                    fn_name = form[1].name if isinstance(form[1], Symbol) else str(form[1])
                    if fn_name in exports:
                        sig = _extract_fn_signature(form)
                        if sig:
                            fn_sigs.append(sig)

                # Handle module-scoped fn
                if is_form(form, 'module'):
                    for item in form[2:]:
                        if is_form(item, 'fn') and len(item) >= 3:
                            fn_name = item[1].name if isinstance(item[1], Symbol) else str(item[1])
                            if fn_name in exports:
                                sig = _extract_fn_signature(item)
                                if sig:
                                    fn_sigs.append(sig)

            if fn_sigs:
                sections.append(f"\n### {module_name}\n")
                sections.append("```lisp\n")
                sections.append("\n".join(fn_sigs))
                sections.append("\n```\n")

        except Exception as e:
            logger.debug(f"Failed to parse stdlib module {module_path}: {e}")
            continue

    _STDLIB_SIGNATURES = "".join(sections) if len(sections) > 2 else ""
    return _STDLIB_SIGNATURES


def _extract_fn_signature(fn_form: SList) -> Optional[str]:
    """Extract a concise function signature from a fn form.

    Args:
        fn_form: A parsed (fn name params ...) form

    Returns:
        Formatted signature string with name, params, @intent, and @spec
    """
    if len(fn_form) < 3:
        return None

    fn_name = fn_form[1].name if isinstance(fn_form[1], Symbol) else str(fn_form[1])
    params = pretty_print(fn_form[2]) if len(fn_form) > 2 else "()"

    intent = None
    spec = None

    for item in fn_form[3:]:
        if is_form(item, '@intent') and len(item) >= 2:
            if isinstance(item[1], String):
                intent = item[1].value
        elif is_form(item, '@spec') and len(item) >= 2:
            spec = pretty_print(item[1])

    lines = [f"(fn {fn_name} {params}"]
    if intent:
        lines.append(f'  (@intent "{intent}")')
    if spec:
        lines.append(f"  (@spec {spec})")
    lines.append("  ...)")

    return "\n".join(lines)


def load_example_patterns(max_examples: int = 3) -> str:
    """Load small, idiomatic examples for LLM context.

    Loads a curated set of small examples (fizzbuzz, fibonacci, math) to
    provide pattern examples for the LLM.

    Args:
        max_examples: Maximum number of examples to include

    Returns:
        Formatted string containing example code.
    """
    global _EXAMPLE_PATTERNS
    if _EXAMPLE_PATTERNS is not None:
        return _EXAMPLE_PATTERNS

    examples_dir = paths.get_examples_dir()
    if not examples_dir:
        _EXAMPLE_PATTERNS = ""
        return _EXAMPLE_PATTERNS

    # Prioritize small, idiomatic examples
    preferred = ['fizzbuzz.slop', 'fibonacci.slop', 'math.slop', 'hello.slop']
    example_files = []

    for name in preferred:
        path = examples_dir / name
        if path.exists():
            example_files.append(path)
            if len(example_files) >= max_examples:
                break

    # Fill remaining slots with other small examples
    if len(example_files) < max_examples:
        for path in paths.list_examples():
            if path not in example_files:
                # Skip large examples
                if path.stat().st_size < 5000:
                    example_files.append(path)
                    if len(example_files) >= max_examples:
                        break

    if not example_files:
        _EXAMPLE_PATTERNS = ""
        return _EXAMPLE_PATTERNS

    sections = ["## Example SLOP Patterns\n"]
    sections.append("Here are idiomatic SLOP code examples:\n")

    for example_path in example_files:
        try:
            content = example_path.read_text(encoding='utf-8')
            sections.append(f"\n### {example_path.stem}\n")
            sections.append("```lisp\n")
            sections.append(content.strip())
            sections.append("\n```\n")
        except Exception as e:
            logger.debug(f"Failed to read example {example_path}: {e}")
            continue

    _EXAMPLE_PATTERNS = "".join(sections) if len(sections) > 2 else ""
    return _EXAMPLE_PATTERNS


@dataclass
class Hole:
    type_expr: SExpr
    prompt: str
    complexity: Optional[str] = None
    constraints: Optional[List[SExpr]] = None
    examples: Optional[List[SExpr]] = None
    context: Optional[List[str]] = None     # Whitelist of available identifiers
    required: Optional[List[str]] = None    # Identifiers that MUST appear in output
    existing_code: Optional[SExpr] = None   # Existing code to refactor (if present, this is a refactoring hole)


@dataclass
class FillResult:
    success: bool
    expression: Optional[SExpr] = None
    error: Optional[str] = None
    model_used: Optional[str] = None
    attempts: int = 0
    quality_score: float = 0.0
    quality_metrics: Optional[Dict[str, float]] = None


@dataclass
class CheckResult:
    """Result of hole implementation type check."""
    valid: bool
    errors: List[str]
    inferred_type: Optional[str] = None
    expected_type: Optional[str] = None


def extract_hole(hole_expr: SList) -> Hole:
    """Extract hole information from AST.

    Supports two modes:
    - Generation: (hole Type "prompt" :keyword val ...)
    - Refactoring: (hole Type "prompt" <existing-code> :keyword val ...)

    If there's code between the prompt and keyword arguments, it's treated as
    existing code to refactor.
    """
    items = hole_expr.items[1:]

    type_expr = items[0] if items else None
    prompt = items[1].value if len(items) > 1 and isinstance(items[1], String) else ""

    complexity = None
    constraints = None
    examples = None
    context = None
    required = None
    existing_code = None

    # Check if items[2] is existing code (not a keyword symbol)
    # Syntax: (hole Type "prompt" <existing-code> :keyword val ...)
    i = 2
    if i < len(items):
        item = items[i]
        # If it's not a keyword symbol, it's existing code to refactor
        if not (isinstance(item, Symbol) and item.name.startswith(':')):
            existing_code = item
            i = 3  # Start keyword parsing after existing code

    while i < len(items):
        if isinstance(items[i], Symbol) and items[i].name.startswith(':'):
            key = items[i].name[1:]
            if i + 1 < len(items):
                val = items[i + 1]
                if key == 'complexity':
                    complexity = val.name if isinstance(val, Symbol) else str(val)
                elif key == 'constraints':
                    constraints = val.items if isinstance(val, SList) else [val]
                elif key == 'examples':
                    examples = val.items if isinstance(val, SList) else [val]
                elif key == 'context':
                    if isinstance(val, SList):
                        context = [str(x) for x in val.items]
                    else:
                        context = [str(val)]
                elif key == 'required':
                    if isinstance(val, SList):
                        required = [str(x) for x in val.items]
                    else:
                        required = [str(val)]
                i += 2
            else:
                i += 1
        else:
            i += 1

    return Hole(type_expr, prompt, complexity, constraints, examples, context, required, existing_code)


def classify_tier(hole: Hole) -> Tier:
    """Classify hole complexity"""

    # Explicit override
    if hole.complexity:
        tier_map = {
            'tier-1': Tier.TIER_1,
            'tier-2': Tier.TIER_2,
            'tier-3': Tier.TIER_3,
            'tier-4': Tier.TIER_4,
        }
        if hole.complexity in tier_map:
            return tier_map[hole.complexity]

    # Has examples → simpler
    base_tier = Tier.TIER_1 if hole.examples else Tier.TIER_2

    # Type complexity
    type_tier = _type_complexity(hole.type_expr)

    # Constraints complexity
    constraint_tier = Tier.TIER_1
    if hole.constraints and len(hole.constraints) > 2:
        constraint_tier = Tier.TIER_2

    return max([base_tier, type_tier, constraint_tier], key=lambda t: t.value)


def _type_complexity(type_expr: SExpr) -> Tier:
    """Determine complexity from type"""
    if isinstance(type_expr, Symbol):
        if type_expr.name in ['Bool', 'Int', 'String', 'Float', 'U8', 'I32']:
            return Tier.TIER_1
        return Tier.TIER_2

    if isinstance(type_expr, SList) and len(type_expr) > 0:
        head = type_expr[0]
        if isinstance(head, Symbol):
            if head.name == 'Fn':
                return Tier.TIER_3
            if head.name in ('Result', 'Option'):
                return Tier.TIER_2
            if head.name == 'List':
                return Tier.TIER_2

    return Tier.TIER_2


def _extract_error_type_name(type_expr: SExpr) -> Optional[str]:
    """Extract the error type name from a Result type expression.

    (Result Pet ApiError) -> 'ApiError'
    (Result (List Pet) ApiError) -> 'ApiError'
    """
    if not isinstance(type_expr, SList) or len(type_expr) < 3:
        return None
    head = type_expr[0]
    if not isinstance(head, Symbol) or head.name != 'Result':
        return None
    # Error type is the third element
    err_type = type_expr[2]
    if isinstance(err_type, Symbol):
        return err_type.name
    return None


def _get_syntax_hints_for_type(type_str: str) -> str:
    """Generate syntax hints based on expected return type"""
    hints = []
    if 'Result' in type_str:
        hints.append("For Result types: return (ok value) for success, (error 'variant) for failure")
        hints.append("IMPORTANT: Error variants must be QUOTED: (error 'not-found) NOT (error not-found)")
        hints.append("Match with: (match result ((ok val) use-val) ((error e) handle-e))")
    if 'Option' in type_str:
        hints.append("For Option types: return (some value) or (none)")
        hints.append("Match with: (match opt ((some val) use-val) ((none) handle-none))")
    if 'Bool' in type_str:
        hints.append("Return true or false (bare symbols, not quoted)")
    if 'String' in type_str:
        hints.append("String operations need arena: (string-concat arena s1 s2), (int-to-string arena n)")
    return '\n'.join(hints) if hints else ""


# Common function mistakes and their correct alternatives
FUNCTION_ALTERNATIVES = {
    # SLOP-specific
    'json-parse': 'No JSON library. Parse manually or use record-new with known fields',
    'string-find': 'No string-find. Use (index-of haystack needle) from strlib or for-each',
    'list-length': 'Use (list-len list) - it is a builtin',
    'print-int': 'Use (println (int-to-string arena n))',
    'arr.length': 'Use the declared array size directly (e.g., 100)',
    'malloc': 'Use (arena-alloc arena size)',
    'free': 'Arenas auto-free. Use (arena-free arena) only for explicit cleanup',
    # Common Lisp forms not in SLOP (ones we can't auto-transform)
    'car': 'No car in SLOP. Use (list-get list 0) for first element',
    'cdr': 'No cdr in SLOP. Use slice or iterate from index 1',
    'first': 'No first in SLOP. Use (list-get list 0)',
    'rest': 'No rest in SLOP. Use slice or iterate from index 1',
    'cons': 'No cons in SLOP. Use (list ...) to create lists',
    'append': 'No append in SLOP. Build new list with for-each',
    'length': 'Use string-len for strings, list-len for lists, map-len / set-len for maps and sets (all builtins)',
    'null?': 'No null? in SLOP. Use (== x nil) for pointers or (is-none x) for Option',
    'nil?': 'No nil? in SLOP. Use (== x nil)',
    'empty?': 'No empty? in SLOP. Check length or use == nil',
    'atom?': 'No atom? in SLOP. Type checking is static',
    'pair?': 'No pair? in SLOP. Type checking is static',
    'list?': 'No list? in SLOP. Type checking is static',
    'apply': 'No apply in SLOP. Call function directly with arguments',
    'funcall': 'No funcall in SLOP. Call function directly',
    'mapcar': 'No mapcar in SLOP. Use for-each loop',
    'filter': 'No filter in SLOP. Use for-each with when',
    'reduce': 'No reduce in SLOP. Use for-each with accumulator',
    'format': 'No format in SLOP. Use string-concat and int-to-string',
    'princ': 'No princ in SLOP. Use print',
    'prin1': 'No prin1 in SLOP. Use print',
    'terpri': 'No terpri in SLOP. Use (println "")',
    'read': 'No read in SLOP. Use FFI for stdio',
    'read-line': 'No read-line in SLOP. Use FFI for stdio',
}


@dataclass
class _TypeDefs:
    """What the hole's type context defines, read from its (type ...) forms."""
    names: set               # every defined type name
    records: Dict[str, List[str]]                  # record -> field names
    unions: Dict[str, List[tuple]]                 # union -> [(tag, [payload type str])]
    enums: Dict[str, List[str]]                    # enum -> variant names

    @property
    def union_tags(self) -> Dict[str, set]:
        return {name: {tag for tag, _ in variants} for name, variants in self.unions.items()}

    @property
    def tag_owner(self) -> Dict[str, str]:
        """Union tag -> the union that declares it."""
        return {tag: name for name, variants in self.unions.items() for tag, _ in variants}

    @property
    def enum_variants(self) -> set:
        return {v for variants in self.enums.values() for v in variants}

    @property
    def constructors(self) -> set:
        """Type names callable as constructors: (Pt 1 2), (Shape (circle 3))."""
        return set(self.records) | set(self.unions)


def _all_type_def_strings(context: Dict[str, Any]) -> List[str]:
    return context.get('type_defs', []) + [t['type_def'] for t in context.get('imported_types', [])]


def _parse_type_defs(type_def_strs: List[str]) -> List[SExpr]:
    """Parse type definition strings, all in one native parser run when possible."""
    if not type_def_strs:
        return []
    try:
        return _native_parse('\n'.join(type_def_strs))
    except ParseError as e:
        logger.debug(f"Native parse of type context failed, parsing each definition: {e}")
    from slop.parser import parse as py_parse
    forms = []
    for type_def_str in type_def_strs:
        try:
            forms.extend(py_parse(type_def_str))
        except ParseError as e:
            logger.warning(f"Skipping unparseable type definition {type_def_str[:60]!r}: {e}")
    return forms


def _extract_type_defs(context: Dict[str, Any]) -> _TypeDefs:
    """Collect the record, union and enum definitions in a hole's context.

    Reads (type Name (record ...)), (type Name (union (tag P...) ...)),
    (type Name (enum a b ...)) and any other (type Name ...) as just a name.
    """
    info = _TypeDefs(names=set(), records={}, unions={}, enums={})
    for form in _parse_type_defs(_all_type_def_strings(context)):
        if not (is_form(form, 'type') and len(form) > 2 and isinstance(form[1], Symbol)):
            continue
        name = form[1].name
        body = form[2]
        info.names.add(name)
        if is_form(body, 'record'):
            info.records[name] = [f[0].name for f in body.items[1:]
                                  if isinstance(f, SList) and len(f) >= 1 and isinstance(f[0], Symbol)]
        elif is_form(body, 'union'):
            variants = []
            for v in body.items[1:]:
                if isinstance(v, SList) and len(v) >= 1 and isinstance(v[0], Symbol):
                    variants.append((v[0].name, [str(p) for p in v.items[1:]]))
                elif isinstance(v, Symbol):
                    variants.append((v.name, []))
            info.unions[name] = variants
        elif is_form(body, 'enum'):
            info.enums[name] = [v.name for v in body.items[1:] if isinstance(v, Symbol)]
    return info


def _parse_params(params_str: str) -> List[tuple]:
    """Read a parameter list into (name, type) pairs.

    Handles both plain params '((arena Arena) (request (Ptr Request)))' and
    mode params '((in arena Arena) (mut count Int))': a three-element param is
    (mode name Type), as the compiler reads it.
    """
    if not params_str:
        return []
    try:
        parsed = _native_parse(params_str)
    except ParseError as e:
        logger.debug(f"Could not parse params {params_str!r}: {e}")
        return []
    if not parsed or not isinstance(parsed[0], SList):
        return []
    params = []
    for param in parsed[0].items:
        if not isinstance(param, SList):
            continue
        if len(param) >= 3 and isinstance(param[1], Symbol):
            params.append((param[1].name, param[2]))
        elif len(param) == 2 and isinstance(param[0], Symbol):
            params.append((param[0].name, param[1]))
    return params


def _extract_param_names(params_str: str) -> List[str]:
    """Extract variable names from params string.

    Handles both simple format: '((arena Arena) (request (Ptr Request)))'
    and mode format: '((in arena Arena) (mut count Int))'
    """
    return [name for name, _ in _parse_params(params_str)]


_TOKEN_RE = re.compile(r"[^\s()\[\]{}'\"]+")


def _tokens(text: str) -> set:
    """The atoms in a type or signature string, so User does not match UserId."""
    return set(_TOKEN_RE.findall(text))


def _extract_referenced_types(hole: 'Hole', context: Dict[str, Any]) -> set:
    """Find all type names referenced by hole's context functions and return type.

    This enables context-aware prompt filtering - only include enum values and
    record fields for types that are actually used by the hole.
    """
    # Collect all known type names from type definitions
    type_names = set()
    for type_def_str in _all_type_def_strings(context):
        match = re.match(r'\s*\(type\s+([^\s()]+)', type_def_str)
        if match:
            type_names.add(match.group(1))

    referenced = set()

    # 1. Include types from the hole's return type
    if hole.type_expr:
        referenced |= type_names & _tokens(str(hole.type_expr))

    # Use context list (whitelist of available items) for type extraction
    context_items = hole.context or []
    context_set = set(context_items)

    # 2. Include types from context function signatures
    all_specs = (context.get('fn_specs', []) +
                 context.get('ffi_specs', []) +
                 context.get('imported_specs', []))

    for fn_name in context_items:
        spec = next((s for s in all_specs if s['name'] == fn_name), None)
        if not spec:
            continue
        signature = spec.get('params', '') + ' ' + spec.get('return_type', '')
        referenced |= type_names & _tokens(signature)

    # 3. Include types from function parameters (context often lists param names)
    if context_set:
        for param_name, param_type in _parse_params(context.get('params', '')):
            if param_name in context_set:
                referenced |= type_names & _tokens(str(param_type))

    return referenced


def build_prompt(
    hole: Hole,
    context: Dict[str, Any],
    failed_attempts: List[tuple] = None,
    include_stdlib: bool = True,
    include_examples: bool = False,
) -> str:
    """Build prompt for hole filling, optionally including feedback from failures.

    Args:
        hole: The hole to fill
        context: Context dict with type_defs, fn_specs, etc.
        failed_attempts: List of previous failed attempts for feedback
        include_stdlib: Include standard library function signatures (default: True)
        include_examples: Include example patterns for reference (default: False)
    """
    spec = load_skill_spec()

    sections = [
        "You are filling a typed hole in SLOP code.",
    ]

    if spec:
        sections.extend([
            "",
            spec,
        ])

    # Include stdlib signatures for better LLM awareness of available functions
    if include_stdlib:
        stdlib_sigs = load_stdlib_signatures()
        if stdlib_sigs:
            sections.extend([
                "",
                stdlib_sigs,
            ])

    # Optionally include example patterns
    if include_examples:
        examples = load_example_patterns()
        if examples:
            sections.extend([
                "",
                examples,
            ])

    # Strong constraints to prevent invented functions
    sections.extend([
        "",
        "## CRITICAL CONSTRAINTS",
        "1. ONLY use functions listed in the Built-in Functions above",
        "2. DO NOT invent functions - these DO NOT exist in SLOP:",
        "   - json-parse, json-get-*, parse-json (no JSON library)",
        # string-slice and string-split were recommended here, but neither
        # survives transpilation: string-slice is registered in the checker
        # with no lowering behind it, and string-split is in neither. A hole
        # that took the advice burned its retries on a call the validator now
        # rejects (#83). substring is real, but it lives in strlib.
        "   - string-find, string-index, string-slice, string-split",
        "     (substring exists but needs (import strlib (substring)))",
        "   - parse-int, atoi, str-to-int (use FFI if needed)",
        "   - read, write (use recv, send for sockets)",
        "   - ref (no references - use deref for pointer dereferencing)",
        "   - list-invoices, find-invoice, create-invoice (define these yourself)",
        "3. Use (do expr1 expr2 ...) for sequencing multiple expressions",
        "4. ENUM MATCHING: Use QUOTED symbols for enum values in match patterns:",
        "   - (match x ('Foo ...) ('Bar ...)) - quoted symbols for value match",
        "   - Bare identifiers are BINDINGS, not value matches",
        "5. Escape quotes in strings: \"hello \\\"world\\\"\"",
        "6. Arrays are FIXED SIZE - no .length property. Use the declared size (e.g., 100 for Array T 100)",
        "7. ENUM VARIANTS: The quote is PART OF THE SYMBOL NAME, not a separate form!",
        "   - 'not-found is a SINGLE TOKEN (the symbol literally starts with a quote character)",
        "   - CORRECT: (error 'not-found)  - the 'not-found is one atomic symbol",
        "   - CORRECT: (match x ('Fizz ...) ('Buzz ...))  - quoted for value match",
        "   - WRONG: (error not-found) - bare symbol is undefined variable",
        "8. For Result types with specific error enums (like ApiError), use the enum variant:",
        "   - If return type is (Result T ApiError), use (error 'bad-request) or (error 'not-found)",
        "   - The error variant MUST come from the declared error enum in the @spec",
        "   - Remember: 'bad-request is ONE token, not (quote bad-request)",
        "9. MUTABLE OPTION/RESULT: Always use explicit types for mutable Option/Result bindings:",
        "   - CORRECT: (mut result (Option String) (none))  - explicit type annotation",
        "   - WRONG: (mut result (none))  - ambiguous, checker can't infer Option's inner type",
        "   - Same for Result: (mut state (Result Int String) (ok 0))",
        "10. POINTER ALLOCATION: To allocate and cast to a pointer type:",
        "   - CORRECT: (cast (Ptr User) (arena-alloc arena (sizeof User)))",
        "   - WRONG: (Ptr User (arena-alloc ...))  -- Ptr is NOT a function!",
        "   - The pattern is: (cast (Ptr Type) allocation-expression)",
        "   - Always use 'cast' to convert (Ptr Void) from arena-alloc to specific pointer type",
        "11. COLLECTION LITERALS name their element type: (list Int 1 2 3), (set String \"a\" \"b\")",
        "   - There is NO map literal: build a map with (map-new arena K V) and (map-put m k v)",
        "   - There is NO put (functional update), try/catch, or array literal",
        "   - Propagate an error with (? expr), or match on the Result",
    ])

    # Add type-specific syntax hints
    type_str = str(hole.type_expr)
    type_hints = _get_syntax_hints_for_type(type_str)
    if type_hints:
        sections.extend([
            "",
            "## Type-Specific Syntax",
            type_hints,
        ])

    # If return type is Result with a named error type, extract available variants
    error_type_name = _extract_error_type_name(hole.type_expr)
    if error_type_name and context.get('error_variants'):
        variants = context.get('error_variants', {}).get(error_type_name, [])
        if variants:
            sections.extend([
                "",
                f"## Available Error Variants for {error_type_name}",
                f"When returning an error, use ONE of these quoted variants:",
                f"  {', '.join(repr(v) for v in variants)}",
                f"Example: (error '{variants[0]})",
            ])

    # Examples of correct fills
    sections.extend([
        "",
        "## Examples of Correct Fills",
        "Hole: (hole Int \"Add two numbers\" :context (a b))",
        "Fill: (+ a b)",
        "",
        "Hole: (hole FizzBuzzResult \"Return result based on divisibility\")",
        "Fill: (cond ((== (% n 15) 0) 'FizzBuzz) ((== (% n 3) 0) 'Fizz) ((== (% n 5) 0) 'Buzz) (else 'Number))",
        "",
        "Hole: (hole (Result Pet ApiError) \"Get pet or return not-found error\")",
        "Fill: (match (lookup id) ((some pet) (ok pet)) ((none) (error 'not-found)))",
        "",
        "Hole: (hole (Result Unit ApiError) \"Delete or return error\")",
        "Fill: (if success (ok unit) (error 'not-found))",
        "(The Unit value is the symbol unit. () is an empty list, not a value.)",
    ])

    sections.extend([
        "",
        "## Context",
        f"Function: {context.get('fn_name', 'unknown')}",
        f"Intent: {context.get('intent', '')}",
        f"Parameters: {context.get('params', '')}",
        f"Return type: {context.get('return_type', '')}",
    ])

    # Explicitly list available variables to prevent using wrong names
    if context.get('params'):
        param_names = _extract_param_names(context.get('params', ''))
        if param_names:
            sections.append("")
            sections.append("## Available Variables")
            sections.append(f"Existing variables: {', '.join(param_names)}")
            sections.append(f"Full parameter types: {context.get('params', '')}")
            sections.append("")
            sections.append("To CREATE new variables, use:")
            sections.append("  (let ((name value)) body)  - binds 'name' to result of 'value'")
            sections.append("  (match expr ((ok x) ...) ((error e) ...))  - binds x or e from Result")
            sections.append("  (with-arena SIZE body)  - binds 'arena' inside body")
            sections.append("")
            sections.append("Do NOT use undefined variables. Either use existing ones or create new ones with let/match.")

    if context.get('type_defs'):
        sections.append("")
        sections.append("## Type Definitions")
        for td in context.get('type_defs', []):
            sections.append(td)

    if context.get('fn_specs'):
        sections.append("")
        sections.append("## Functions Defined in This File")
        sections.append("You may call these functions:")
        for spec in context['fn_specs']:
            ret = f" -> {spec['return_type']}" if spec.get('return_type') else ""
            sections.append(f"  ({spec['name']} {spec['params']}{ret})")

    if context.get('ffi_specs'):
        sections.append("")
        sections.append("## FFI Functions (from C headers)")
        sections.append("These C functions are available via FFI. Use them with EXACT argument types:")
        for spec in context['ffi_specs']:
            ret = f" -> {spec['return_type']}" if spec.get('return_type') else ""
            sections.append(f"  ({spec['name']} {spec['params']}{ret})")

    if context.get('requires_fns'):
        sections.append("")
        sections.append("## Required Functions (from @requires)")
        sections.append("These function signatures are declared as dependencies. Use them as specified:")
        for sig in context['requires_fns']:
            sections.append(f"  {sig}")

    # Show imported functions (from other modules) WITH SIGNATURES
    if context.get('imported_specs'):
        sections.append("")
        sections.append("## Imported Functions (from other modules)")
        sections.append("These functions are imported and available. Use EXACT parameter types:")
        for spec in context['imported_specs']:
            ret = f" -> {spec['return_type']}" if spec.get('return_type') else ""
            sections.append(f"  ({spec['name']} {spec['params']}{ret})")
    elif context.get('defined_functions'):
        # Fallback to just names if specs not available
        fn_names = {s['name'] for s in context.get('fn_specs', [])}
        ffi_names = {s['name'] for s in context.get('ffi_specs', [])}
        imported = [f for f in context['defined_functions']
                    if f not in fn_names and f not in ffi_names and f not in VALID_EXPRESSION_FORMS and f not in BUILTIN_FUNCTIONS]
        if imported:
            sections.append("")
            sections.append("## Imported Functions (from other modules)")
            sections.append("These functions are imported and available to use:")
            sections.append(f"  {', '.join(sorted(imported))}")

    # Enum values, union variants and record fields from type_defs and imported_types
    type_info = _extract_type_defs(context)
    enum_info = [(name, ', '.join(f"'{v}" for v in variants))
                 for name, variants in type_info.enums.items() if variants]
    union_info = []
    for name, variants in type_info.unions.items():
        shown = [f"({tag} {' '.join(payload)})" if payload else tag for tag, payload in variants]
        if shown:
            union_info.append((name, ', '.join(shown)))
    record_info = [(name, ', '.join(fields))
                   for name, fields in type_info.records.items() if fields]

    # Filter to only the types referenced by this hole
    if hole.context:
        referenced_types = _extract_referenced_types(hole, context)

        def only_referenced(infos):
            kept = [i for i in infos if i[0] in referenced_types]
            # Safety: if filtering removed everything but there were items, fall back to all
            return kept or infos

        enum_info = only_referenced(enum_info)
        union_info = only_referenced(union_info)
        record_info = only_referenced(record_info)

    if enum_info:
        sections.append("")
        sections.append("## Enum Values")
        sections.append("An enum value is a QUOTED symbol: 'active, 'created (NOT integers, NOT calls)")
        for name, shown in enum_info:
            sections.append(f"  {name}: {shown}")

    if union_info:
        shown_unions = {name for name, _ in union_info}
        example = next(((name, tag, payload)
                        for name, variants in type_info.unions.items() if name in shown_unions
                        for tag, payload in variants if payload), None)
        sections.append("")
        sections.append("## Union Variants")
        sections.append("A union value is built through its type, never by calling the tag alone:")
        sections.append("  (Type (tag v ...))        - e.g. (Shape (circle 3)), (Shape (rect 3 4))")
        sections.append("  (union-new Type tag v ...) - the same value, spelled out")
        sections.append("  (Type tag) or (Type (tag)) - a variant with no payload")
        sections.append("  WRONG: (circle 3) - a bare tag call is rejected by the checker")
        if example:
            name, tag, payload = example
            args = ' '.join(f"<{p}>" for p in payload)
            sections.append(f"  For this file: ({name} ({tag} {args}))")
        sections.append("Match a union on its tags: (match s ((circle r) ...) ((rect w h) ...))")
        for name, shown in union_info:
            sections.append(f"  {name}: {shown}")

    if record_info:
        sections.append("")
        sections.append("## Record Fields (use (. record field-name) to access)")
        for name, shown in record_info:
            sections.append(f"  {name}: {shown}")

    # Range type guidance - SLOP-specific, LLMs may not understand
    sections.append("")
    sections.append("## Range Types (IMPORTANT)")
    sections.append("Range types like (Int 1 ..) are DIFFERENT from plain Int.")
    sections.append("When a function expects (Int 1 ..) but you have Int, you MUST cast:")
    sections.append("  (cast (Int 1 ..) value)")
    sections.append("Example: If path-param-int returns (Option Int) and you extract id,")
    sections.append("  but delete-by-id expects (Int 1 ..), use: (delete-by-id state (cast (Int 1 ..) id))")

    sections.extend([
        "",
        "## Hole to Fill",
        f"Type: {hole.type_expr}",
        f"Description: {hole.prompt}",
    ])

    # Refactoring mode: existing code is provided to be improved/simplified
    if hole.existing_code:
        existing_code_str = pretty_print(hole.existing_code)
        sections.extend([
            "",
            "## REFACTORING MODE",
            "This hole contains EXISTING CODE that needs to be refactored.",
            "Your task: Improve the code according to the description above.",
            "",
            "### Existing Code to Refactor:",
            "```slop",
            existing_code_str,
            "```",
            "",
            "### Requirements:",
            "1. The refactored code MUST have the same return type",
            "2. The refactored code MUST preserve the same behavior/semantics",
            "3. Apply the improvement described in the hole's description",
            "4. You may restructure, simplify, or optimize the code",
            "",
            "Output the REFACTORED code only (not the original).",
        ])

    if hole.constraints:
        sections.append("")
        sections.append("## Constraints")
        for c in hole.constraints:
            sections.append(f"- {c}")

    if hole.examples:
        sections.append("")
        sections.append("## Examples")
        for ex in hole.examples:
            sections.append(f"- {ex}")

    if hole.context:
        sections.append("")
        sections.append("## Context-Specific Functions")
        sections.append(f"Use these for this task: {', '.join(hole.context)}")
        sections.append("")
        sections.append("Note: All built-in language forms (let, if, match, for-each, etc.) and")
        sections.append("built-in functions (list-new, list-push, list-len, record-new, cast, etc.)")
        sections.append("are always available in addition to the context items above.")

    if hole.required:
        sections.append("")
        sections.append("## Required")
        sections.append(f"The expression MUST use: {', '.join(hole.required)}")

    # Include feedback from failed attempts
    if failed_attempts:
        sections.append("")
        sections.append("## Previous Failed Attempts")
        sections.append("Your previous attempts were rejected. Fix ALL of these issues:")
        # Include last 3 failures to avoid prompt bloat
        for i, (attempt, error) in enumerate(failed_attempts[-3:], 1):
            sections.append("")
            sections.append(f"Attempt {i}: {attempt[:80]}...")
            # Split multiple errors (joined with "; ") for readability
            error_parts = error.split("; ")
            for err in error_parts:
                if "Undefined variable:" in err:
                    var_match = re.search(r"Undefined variable: (\S+)", err)
                    var_name = var_match.group(1) if var_match else "it"
                    sections.append(f"  - CRITICAL: {err}")
                    sections.append(f"    To fix: use (let (({var_name} ...)) body) or bind in match")
                else:
                    sections.append(f"  - {err}")

    sections.append("")
    sections.append("Respond with ONLY the SLOP S-expression. No explanation.")

    return '\n'.join(sections)


def _is_known_function_error(error_msg: str, defined_fns: set) -> bool:
    """Check if error is 'Unknown function: X' where X is in defined_fns."""
    if 'Unknown function' not in error_msg and 'forget to import' not in error_msg:
        return False
    for fn_name in defined_fns:
        if f"'{fn_name}'" in error_msg:
            return True
    return False


def _context_to_temp_file(type_defs: list) -> Optional[str]:
    """Write type definitions to a temp file for the native checker.

    Args:
        type_defs: List of type definition strings like '(type User (record (name String)))'

    Returns:
        Path to temp file, or None if empty.
    """
    import tempfile
    if not type_defs:
        return None
    content = '\n'.join(type_defs) + '\n'
    fd, path = tempfile.mkstemp(suffix='.slop', prefix='slop_ctx_')
    try:
        import os
        os.write(fd, content.encode('utf-8'))
        os.close(fd)
        return path
    except Exception:
        import os
        os.close(fd)
        os.unlink(path)
        return None


def _params_for_checker(params: str) -> str:
    """Rewrite a parameter list as the (name Type) pairs `check --params` reads.

    The expression checker binds the first two elements of each param, so a
    mode param (mut n Int) bound a variable named mut of type n, and the hole
    then failed with "Unknown type: n".
    """
    pairs = _parse_params(params)
    if not pairs:
        return params
    return '(' + ' '.join(f'({name} {type_expr})' for name, type_expr in pairs) + ')'


def _try_native_checker(
    expr_str: str,
    expected_type: str,
    context_file: Optional[str] = None,
    params: str = '',
) -> Optional[tuple]:
    """Try to use the native checker for expression validation.

    Args:
        expr_str: SLOP expression string
        expected_type: Expected type string (e.g., "Int")
        context_file: Path to .slop file for context (types, functions, etc.)
        params: Parameter string like "((x Int) (y String))"

    Returns:
        Tuple of (error_messages, inferred_type_str, expected_type_str) if native
        checker succeeds, None if unavailable or fails.
    """
    import json
    import subprocess

    # Prefer merged slop-compiler binary, fall back to standalone slop-checker
    compiler_path = paths.find_native_binary('compiler')
    checker_path = compiler_path or paths.find_native_binary('checker')
    if not checker_path:
        logger.error("Native checker binary not found. Build native tools with 'make build-native'")
        return None

    try:
        # Build command
        cmd = [str(checker_path)]
        if compiler_path:
            cmd.append('check')
        cmd.extend(['--expr', expr_str, '--type', expected_type])
        if context_file:
            cmd.extend(['--context', context_file])
        if params:
            cmd.extend(['--params', _params_for_checker(params)])

        # Run native checker
        result = subprocess.run(
            cmd,
            capture_output=True,
            encoding='utf-8',
            timeout=10
        )

        # Parse JSON output
        output = result.stdout.strip()
        if not output:
            return None

        data = json.loads(output)

        errors = []
        if not data.get('valid', True):
            # Check for diagnostics
            for diag in data.get('diagnostics', []):
                if diag.get('level') == 'error':
                    errors.append(diag.get('message', 'Unknown error'))

            # If no diagnostics but not valid, add type mismatch error
            if not errors:
                inferred = data.get('inferred_type', 'Unknown')
                expected = data.get('expected_type', expected_type)
                if inferred != expected:
                    errors.append(f"Type mismatch: expected {expected}, got {inferred}")

        return (
            errors,
            data.get('inferred_type'),
            data.get('expected_type', expected_type)
        )

    except Exception as e:
        logger.debug(f"Native checker failed, falling back to Python: {e}")
        return None


def _extract_fn_params(context_file: str, fn_name: str) -> Optional[str]:
    """Extract params string for a specific function from context file.

    Args:
        context_file: Path to .slop file
        fn_name: Name of function to extract params for

    Returns:
        Params string like "((x Int) (y String))" or None if not found.
    """
    try:
        ast = _native_parse_file(context_file)
        for form in ast:
            if is_form(form, 'fn') and len(form) > 2:
                name = form[1].name if isinstance(form[1], Symbol) else str(form[1])
                if name == fn_name:
                    return str(form[2])
            elif is_form(form, 'module'):
                for item in form.items:
                    if is_form(item, 'fn') and len(item) > 2:
                        name = item[1].name if isinstance(item[1], Symbol) else str(item[1])
                        if name == fn_name:
                            return str(item[2])
        return None
    except Exception:
        return None


def check_hole_impl(
    expr_str: str,
    expected_type: str,
    context_file: Optional[str] = None,
    fn_name: Optional[str] = None,
    params: Optional[str] = None,
) -> CheckResult:
    """Type check an expression against an expected type with context.

    Args:
        expr_str: SLOP expression string to validate
        expected_type: Expected type as SLOP type expression string
        context_file: Path to .slop file for context (types, functions, etc.)
        fn_name: If provided, extract params from this function in context_file
        params: Parameter string like "((x Int) (y String))" - overrides fn_name extraction

    Returns:
        CheckResult with valid flag, errors list, and type information
    """
    import os

    # Validate context file exists if provided
    if context_file and not os.path.isfile(context_file):
        return CheckResult(valid=False, errors=[f"Error reading context file: File not found: {context_file}"])

    # Validate parsing early - these errors should be returned before any checker
    try:
        expr_ast = _native_parse(expr_str)
        if not expr_ast:
            return CheckResult(valid=False, errors=["Empty expression"])
        expr = expr_ast[0]
    except ParseError as e:
        return CheckResult(valid=False, errors=[f"Parse error in expression: {e}"])

    try:
        type_ast = _native_parse(expected_type)
        if not type_ast:
            return CheckResult(valid=False, errors=["Empty type expression"])
        expected_type_expr = type_ast[0]
    except ParseError as e:
        return CheckResult(valid=False, errors=[f"Parse error in type: {e}"])

    # Extract params from fn_name if needed
    effective_params = params or ''
    if not params and fn_name and context_file:
        extracted = _extract_fn_params(context_file, fn_name)
        if extracted:
            effective_params = extracted

    # Use native checker
    native_result = _try_native_checker(
        expr_str,
        expected_type,
        context_file=context_file,
        params=effective_params
    )
    if native_result is not None:
        errors, inferred_str, expected_str = native_result
        return CheckResult(
            valid=len(errors) == 0,
            errors=errors,
            inferred_type=inferred_str,
            expected_type=expected_str,
        )

    # Native checker unavailable
    return CheckResult(
        valid=False,
        errors=["Native checker unavailable. Build native tools with 'make build-native'"],
    )


class HoleFiller:
    """Fill holes with tiered model routing"""

    # Default concurrency limits per tier
    DEFAULT_TIER_LIMITS = {
        Tier.TIER_1: 8,   # Local models - can handle more
        Tier.TIER_2: 4,   # Haiku - moderate
        Tier.TIER_3: 3,   # Sonnet - careful
        Tier.TIER_4: 2,   # Opus - very careful
    }

    def __init__(self, configs: Dict[Tier, ModelConfig], provider,
                 tier_limits: Optional[Dict[Tier, int]] = None,
                 max_retries: int = 2):
        self.configs = configs
        self.provider = provider
        self.max_retries = max_retries

        # Create per-tier semaphores for rate limiting
        limits = tier_limits or self.DEFAULT_TIER_LIMITS
        self._tier_semaphores: Dict[Tier, Semaphore] = {
            tier: Semaphore(limits.get(tier, 2))
            for tier in Tier
        }

    def fill(self, hole: Hole, context: Dict[str, Any],
             use_semaphores: bool = False) -> FillResult:
        """Fill a single hole.

        Args:
            hole: The hole to fill
            context: Context dict with type_defs, fn_specs, ffi_specs, etc.
            use_semaphores: If True, use per-tier semaphores for rate limiting
        """
        return self._fill_internal(hole, context, use_semaphores)

    def _fill_internal(self, hole: Hole, context: Dict[str, Any],
                       use_semaphores: bool) -> FillResult:
        """Internal fill implementation with optional semaphore support."""
        tier = classify_tier(hole)
        failed_attempts = []  # List of (response_snippet, error) tuples

        logger.debug(f"Filling hole: {hole.prompt}")
        logger.debug(f"Classified as {tier.name}")

        attempts = 0
        current_tier = tier
        held_semaphore: Optional[Tier] = None

        try:
            while current_tier.value <= Tier.TIER_4.value:
                config = self.configs.get(current_tier)
                if not config:
                    logger.debug(f"No config for {current_tier.name}, skipping")
                    next_val = current_tier.value + 1
                    if next_val > Tier.TIER_4.value:
                        break
                    current_tier = Tier(next_val)
                    continue

                # Acquire semaphore for current tier (release old one if escalating)
                if use_semaphores:
                    if held_semaphore and held_semaphore != current_tier:
                        self._tier_semaphores[held_semaphore].release()
                        held_semaphore = None
                    if held_semaphore is None:
                        self._tier_semaphores[current_tier].acquire()
                        held_semaphore = current_tier

                for retry in range(self.max_retries):
                    attempts += 1
                    # Rebuild prompt with feedback from failed attempts
                    prompt = build_prompt(hole, context, failed_attempts)
                    logger.info(f"Attempt {attempts}: {current_tier.name} using {config.model}")
                    logger.debug(f"Prompt:\n{prompt}")

                    try:
                        response = self.provider.complete(prompt, config)
                        logger.debug(f"Response:\n{response}")

                        expr, parse_error = self._parse_response(response)
                        if expr is None:
                            error = parse_error or "Failed to parse response"
                            logger.warning(error)
                            failed_attempts.append((response[:100], error))
                            continue

                        success, error = self._validate(expr, hole, context)
                        if success:
                            logger.info(f"Success after {attempts} attempt(s)")
                            quality_metrics = self._calculate_quality(expr, hole, context, attempts)
                            return FillResult(
                                success=True,
                                expression=expr,
                                model_used=config.model,
                                attempts=attempts,
                                quality_score=quality_metrics['overall'],
                                quality_metrics=quality_metrics
                            )
                        else:
                            logger.warning(f"Validation failed: {error}")
                            failed_attempts.append((str(expr)[:100], error))
                    except Exception as e:
                        logger.warning(f"Exception during attempt {attempts}: {e}")
                        failed_attempts.append(("(exception)", str(e)))
                        continue

                # Escalate to next tier
                next_val = current_tier.value + 1
                if next_val > Tier.TIER_4.value:
                    break
                logger.info(f"Escalating from {current_tier.name} to {Tier(next_val).name}")
                current_tier = Tier(next_val)

            logger.error(f"Failed after {attempts} attempt(s)")
            return FillResult(
                success=False,
                error=f"Failed after {attempts} attempts",
                attempts=attempts
            )
        finally:
            # Always release semaphore on exit
            if use_semaphores and held_semaphore:
                self._tier_semaphores[held_semaphore].release()

    def fill_parallel(
        self,
        holes: List[tuple],  # List of (Hole, context) tuples
        max_workers: Optional[int] = None,
        progress_callback: Optional[Callable[[int, int, FillResult], None]] = None
    ) -> List[FillResult]:
        """Fill multiple holes in parallel with per-tier rate limiting.

        Args:
            holes: List of (Hole, context) tuples to fill
            max_workers: Max concurrent threads (default: sum of tier limits)
            progress_callback: Optional callback(completed, total, result) for progress updates

        Returns:
            List of FillResults in same order as input holes
        """
        if not holes:
            return []

        # Default max_workers to total tier capacity
        if max_workers is None:
            max_workers = sum(self.DEFAULT_TIER_LIMITS.values())

        results: List[Optional[FillResult]] = [None] * len(holes)
        completed = 0

        def fill_one(idx: int, hole: Hole, context: Dict[str, Any]) -> tuple:
            result = self._fill_internal(hole, context, use_semaphores=True)
            return idx, result

        with ThreadPoolExecutor(max_workers=max_workers) as executor:
            futures = {
                executor.submit(fill_one, i, hole, ctx): i
                for i, (hole, ctx) in enumerate(holes)
            }

            for future in as_completed(futures):
                idx, result = future.result()
                results[idx] = result
                completed += 1

                if progress_callback:
                    progress_callback(completed, len(holes), result)

        return results

    def _parse_response(self, response: str) -> tuple[Optional[SExpr], Optional[str]]:
        """Parse LLM response. Returns (expr, None) on success, (None, error) on failure."""
        response = response.strip()
        if response.startswith('```'):
            lines = response.split('\n')
            response = '\n'.join(lines[1:-1])
            logger.debug(f"Stripped code fence, parsing: {response[:100]}...")

        try:
            exprs = _native_parse(response)
            if exprs:
                expr = exprs[0]
                # Transform common Lisp forms to SLOP equivalents
                # e.g., (quote x) -> 'x, (setq x v) -> (set! x v), etc.
                expr = _transform_lisp_forms(expr)
                logger.debug(f"Parsed expression: {expr}")
                return (expr, None)
            logger.debug("Parse returned empty list")
            return (None, "Parse returned empty result")
        except ParseError as e:
            # Include specific error like "Unclosed list at line 3"
            logger.debug(f"Parse error: {e}")
            logger.debug(f"Failed to parse: {response[:200]}")
            return (None, f"Parse error: {e}")
        except Exception as e:
            logger.debug(f"Parse error: {e}")
            logger.debug(f"Failed to parse: {response[:200]}")
            return (None, f"Parse error: {e}")

    def _find_invalid_form(self, expr: SExpr) -> Optional[str]:
        """Recursively find any invalid form names in the expression.
        Returns the invalid form name if found, None otherwise."""
        if not isinstance(expr, SList) or len(expr) == 0:
            return None

        head = expr[0]
        if isinstance(head, Symbol):
            form_name = head.name
            # Known bad forms that LLMs invent
            INVALID_FORMS = {'block', 'begin', 'progn', 'seq', 'sequence', 'do-block'}
            if form_name in INVALID_FORMS:
                return form_name
            # Reject (quote ...) - should have been transformed to 'symbol
            if form_name == 'quote':
                return 'quote (use quoted symbol like \'ok instead of (quote ok))'

        # Recursively check all children
        for item in expr.items:
            if isinstance(item, SList):
                invalid = self._find_invalid_form(item)
                if invalid:
                    return invalid

        return None

    def _check_syntax(self, expr: SExpr) -> Optional[str]:
        """Validate expression syntax that parser doesn't catch.
        Returns error message if invalid, None otherwise."""
        if isinstance(expr, SList) and len(expr) >= 1:
            # Check field access: (. obj field) requires exactly 2 args and field must be Symbol
            if is_form(expr, '.'):
                if len(expr) != 3:
                    return f"Field access requires exactly 2 arguments (obj field), got {len(expr) - 1}"
                if not isinstance(expr[2], Symbol):
                    return f"Field access requires symbol, got {type(expr[2]).__name__}: (. obj {expr[2]})"
            # Recurse into children
            for item in expr.items:
                if isinstance(item, SList):
                    err = self._check_syntax(item)
                    if err:
                        return err
        return None

    def _validate(self, expr: SExpr, hole: Hole, context: dict = None) -> tuple[bool, Optional[str]]:
        """Validate expression, return (success, error_messages).

        Collects ALL errors rather than stopping at the first one,
        so the LLM gets complete feedback and can fix multiple issues at once.
        """
        context = context or {}
        errors = []

        # Check 1: Reject if the "fill" is itself a hole form
        if is_form(expr, 'hole'):
            errors.append("Do not return a hole form - fill it with actual code")

        # Check 2: Reject definition forms - holes must be filled with expressions
        invalid_forms = ['fn', 'type', 'module', 'impl', 'ffi', 'ffi-struct',
                         '@intent', '@spec', '@pre', '@post', '@example', '@pure', '@alloc']
        for form_name in invalid_forms:
            if not is_form(expr, form_name):
                continue
            # (fn ((x Int)) ...) is a lambda, a value; only (fn name ...) defines
            if form_name == 'fn' and len(expr) >= 2 and isinstance(expr[1], SList):
                continue
            errors.append(f"Do not return a '{form_name}' form - fill the hole with an expression, not a definition")
            break  # Only report first matching definition form

        # Check 3: Recursive check for invented forms (quote, block, etc.)
        invalid_form = self._find_invalid_form(expr)
        if invalid_form:
            errors.append(f"Invalid form '{invalid_form}' - not a valid SLOP expression. Use 'do' for sequencing.")

        # Check 3.5: Structural syntax validation (field access, etc.)
        syntax_error = self._check_syntax(expr)
        if syntax_error:
            errors.append(syntax_error)

        # Check 4: Undefined function calls. A record or union type name is
        # callable as a constructor, (Pt 1 2) and (Shape (circle 3)); a union
        # tag only inside its type's constructor, never called bare.
        defined_fns = set(context.get('defined_functions', []))
        type_info = _extract_type_defs(context)
        constructors = type_info.constructors
        # A (Fn ...) parameter or a let-bound lambda is called by name
        local_callables = set(_extract_param_names(context.get('params', ''))) | _extract_let_bound_names(expr)
        allowed = VALID_EXPRESSION_FORMS | BUILTIN_FUNCTIONS | defined_fns | constructors | local_callables
        calls = _extract_function_calls(expr, type_info.union_tags)
        undefined = calls - allowed
        if undefined:
            errors.append(f"Undefined function(s): {', '.join(sorted(undefined))}. Only use built-ins or functions defined in this file.")
            tag_owner = type_info.tag_owner
            for tag in sorted(undefined & set(tag_owner)):
                owner = tag_owner[tag]
                errors.append(f"'{tag}' is a variant of union {owner}: build it with "
                              f"({owner} ({tag} ...)) or (union-new {owner} {tag} ...)")
            for variant in sorted(undefined & type_info.enum_variants):
                errors.append(f"'{variant}' is an enum value, not a function: write '{variant}")

        # Check 5a: context whitelist (limits what functions/identifiers can be used)
        if hole.context:
            context_set = set(hole.context)
            # Include FFI functions - they're globally available
            ffi_names = {s['name'] for s in context.get('ffi_specs', [])}
            # Include function parameters - they're valid context items
            param_names = set(_extract_param_names(context.get('params', '')))
            # Validate context items are actually defined
            valid_items = (VALID_EXPRESSION_FORMS | BUILTIN_FUNCTIONS | defined_fns | ffi_names | param_names
                           | type_info.names | type_info.enum_variants | set(type_info.tag_owner))
            invalid_context = context_set - valid_items
            if invalid_context:
                errors.append(f"Invalid context items (not defined): {', '.join(sorted(invalid_context))}")
            # Allow built-in forms, built-in functions, type constructors, FFI functions, context items, and required items
            required_set = set(hole.required) if hole.required else set()
            context_allowed = (VALID_EXPRESSION_FORMS | BUILTIN_FUNCTIONS | constructors | ffi_names
                               | local_callables | context_set | required_set)
            disallowed = calls - context_allowed
            if disallowed:
                errors.append(f"Only allowed to use: {', '.join(hole.context)}")
                errors.append(f"Disallowed calls found: {', '.join(sorted(disallowed))}")

        # Check 5b: required items (must appear in output)
        if hole.required:
            expr_str = str(expr)
            missing_uses = []
            for req in hole.required:
                req_normalized = req.replace('-', '_').replace('.', '')
                expr_normalized = expr_str.replace('-', '_').replace('.', '')
                if req_normalized not in expr_normalized:
                    missing_uses.append(req)
            if missing_uses:
                errors.append(f"Expression must use: {', '.join(missing_uses)}")

        # Check 6: Type checking - get ALL type errors
        type_errors = self._check_type_all(expr, hole, context)
        errors.extend(type_errors)

        # Return all errors joined, or success
        if errors:
            # Deduplicate and cap at 5 errors to avoid prompt bloat
            unique_errors = list(dict.fromkeys(errors))[:5]
            for err in unique_errors:
                logger.warning(err)
            return False, "; ".join(unique_errors)

        return True, None

    def _check_type_all(self, expr: SExpr, hole: Hole, context: dict) -> List[str]:
        """Type check filled expression against hole's expected type.

        Returns list of ALL error messages (empty if valid).

        Policy (strict with exceptions):
        - FAIL on clear type mismatches (wrong type, missing cast)
        - ALLOW unknown types (?) from c-inline expressions
        - ALLOW unresolved type variables

        Tries native checker first if available. If native reports errors,
        verifies with Python checker (native may have false positives due to
        type name formatting differences like Option_Int vs (Option Int)).
        """
        if not hole.type_expr:
            return []  # No type constraint to check

        # Use native checker
        expr_str = pretty_print(expr)
        expected_type_str = pretty_print(hole.type_expr)
        context_file = context.get('context_file') if isinstance(context, dict) else None
        params_str = context.get('params', '') if isinstance(context, dict) else ''

        # If no context_file but we have type_defs, create a temp file
        temp_context = None
        if not context_file and isinstance(context, dict):
            type_defs = context.get('type_defs', [])
            if type_defs:
                temp_context = _context_to_temp_file(type_defs)
                context_file = temp_context

        native_result = _try_native_checker(
            expr_str,
            expected_type_str,
            context_file=context_file,
            params=params_str
        )

        # Clean up temp file
        if temp_context:
            import os
            try:
                os.unlink(temp_context)
            except OSError:
                pass
        if native_result is not None:
            errors, _, _ = native_result
            # Filter out "unknown function" errors for functions we know exist
            # (imported functions that native checker can't resolve in expr mode)
            if errors and isinstance(context, dict):
                defined_fns = set(context.get('defined_functions', []))
                if defined_fns:
                    pre_filter_count = len(errors)
                    filtered_errors = [e for e in errors if not _is_known_function_error(e, defined_fns)]
                    filtered_count = pre_filter_count - len(filtered_errors)
                    if filtered_count > 0:
                        logger.debug(f"Filtered {filtered_count} known-function error(s) from native checker")
                        # If ALL errors were known-function errors, also filter cascading
                        # type errors (e.g., "Branch types differ: Unknown vs X") that
                        # result from the unknown function returning Unknown type
                        if not filtered_errors:
                            logger.debug("All native checker errors were known-function errors — expression passes")
                        else:
                            # Check if remaining errors are just cascading from filtered ones
                            # (type mismatches mentioning "Unknown" are likely cascading)
                            cascading = [e for e in filtered_errors
                                         if 'Unknown' in e and ('type' in e.lower() or 'differ' in e.lower())]
                            if cascading and len(cascading) == len(filtered_errors):
                                logger.debug(f"Filtered {len(cascading)} cascading type error(s) from Unknown propagation")
                                filtered_errors = []
                    errors = filtered_errors
                    if errors:
                        logger.debug(f"Remaining native checker errors after filtering: {errors}")
            return errors

        # Native checker unavailable - allow expression (can't verify)
        logger.warning("Native checker unavailable, skipping type validation")
        return []

    def _types_compatible(self, inferred: 'Type', expected: 'Type') -> bool:
        """Check if inferred type is compatible with expected type.

        Uses subtype checking where available, falls back to equality.
        """
        from slop.types import TypeVar, UNKNOWN, PtrType, PrimitiveType, ResultType, RecordType

        # Unknown always compatible (can't verify)
        if inferred == UNKNOWN or expected == UNKNOWN:
            return True

        # Type variables are compatible (unresolved)
        if isinstance(inferred, TypeVar) or isinstance(expected, TypeVar):
            return True

        # Handle Result types with type variables or anonymous types
        if isinstance(inferred, ResultType) and isinstance(expected, ResultType):
            # If inferred has type variables, allow it (can't fully verify)
            if isinstance(inferred.ok_type, TypeVar) or isinstance(inferred.err_type, TypeVar):
                return True
            # If expected has anonymous record as ok_type, be lenient
            if (isinstance(expected.ok_type, RecordType) and
                expected.ok_type.name == '<anonymous>'):
                # Just verify error types are compatible
                return self._types_compatible(inferred.err_type, expected.err_type)

        # Check subtype relationship
        if hasattr(inferred, 'is_subtype_of'):
            return inferred.is_subtype_of(expected)

        # Fall back to equality
        if hasattr(inferred, 'equals'):
            return inferred.equals(expected)

        return str(inferred) == str(expected)

    def _is_allowable_unknown(self, typ: 'Type') -> bool:
        """Check if type is an allowable unknown (c-inline, type var)."""
        from slop.types import TypeVar, UNKNOWN

        if typ == UNKNOWN:
            return True
        if isinstance(typ, TypeVar):
            return True
        return False

    def _calculate_quality(self, expr: SExpr, hole: Hole, context: dict, attempts: int) -> Dict[str, float]:
        """Calculate quality metrics for a successful fill"""
        metrics = {
            'parse_success': 1.0,  # Always 1.0 if we get here
            'validation_pass': 1.0,  # Always 1.0 if we get here
        }

        # Check required items coverage
        if hole.required:
            expr_str = str(expr)
            found = 0
            for req in hole.required:
                req_normalized = req.replace('-', '_').replace('.', '')
                expr_normalized = expr_str.replace('-', '_').replace('.', '')
                if req_normalized in expr_normalized:
                    found += 1
            metrics['required_coverage'] = found / len(hole.required)
        else:
            metrics['required_coverage'] = 1.0

        # Check for undefined calls (should be 0 if validation passed)
        defined_fns = set(context.get('defined_functions', []))
        type_info = _extract_type_defs(context)
        allowed = VALID_EXPRESSION_FORMS | BUILTIN_FUNCTIONS | defined_fns | type_info.constructors
        calls = _extract_function_calls(expr, type_info.union_tags)
        undefined = calls - allowed
        metrics['no_undefined_calls'] = 1.0 if not undefined else 0.0

        # Penalize multiple attempts (first attempt = 1.0, decreases by 0.15 per attempt)
        metrics['first_attempt_bonus'] = max(0.0, 1.0 - (attempts - 1) * 0.15)

        # Calculate overall score (weighted average)
        weights = {
            'parse_success': 0.2,
            'validation_pass': 0.3,
            'required_coverage': 0.2,
            'no_undefined_calls': 0.2,
            'first_attempt_bonus': 0.1,
        }
        score = sum(metrics[k] * weights[k] for k in weights)
        metrics['overall'] = round(score, 2)

        return metrics

    def fill_batch(
        self,
        holes: List[tuple],  # List of (Hole, context_dict) tuples
        tier: Tier
    ) -> List[FillResult]:
        """Fill multiple holes in a single interactive session.

        This is more efficient for interactive providers since it
        batches all holes into one prompt, minimizing context switches.
        """
        if not holes:
            return []

        config = self.configs.get(tier)
        if not config:
            return [FillResult(success=False, error="No config for tier") for _ in holes]

        # Build combined prompt
        combined = self._build_batch_prompt(holes)

        try:
            response = self.provider.complete(combined, config)
            return self._parse_batch_response(response, holes)
        except Exception as e:
            return [FillResult(success=False, error=str(e)) for _ in holes]

    def _build_batch_prompt(self, holes: List[tuple]) -> str:
        """Build a combined prompt for multiple holes"""
        spec = load_skill_spec()

        sections = [
            "You are filling multiple typed holes in SLOP code.",
        ]

        if spec:
            sections.extend([
                "",
                spec,
            ])

        sections.extend([
            "",
            "For each hole, provide ONLY the expression with no explanation.",
            "Use the [HOLE N] format for each response.",
            "",
        ])

        # Include type definitions once (they're shared across holes)
        if holes:
            first_context = holes[0][1]
            if first_context.get('type_defs'):
                sections.append("## Type Definitions")
                for td in first_context.get('type_defs', []):
                    sections.append(td)
                sections.append("")

            if first_context.get('fn_specs'):
                sections.append("## Functions Defined in This File")
                for spec in first_context['fn_specs']:
                    ret = f" -> {spec['return_type']}" if spec.get('return_type') else ""
                    sections.append(f"  ({spec['name']} {spec['params']}{ret})")
                sections.append("")

            if first_context.get('ffi_specs'):
                sections.append("## FFI Functions (from C headers)")
                sections.append("Use these with EXACT argument types:")
                for spec in first_context['ffi_specs']:
                    ret = f" -> {spec['return_type']}" if spec.get('return_type') else ""
                    sections.append(f"  ({spec['name']} {spec['params']}{ret})")
                sections.append("")

            # Show imported functions (from other modules) WITH SIGNATURES
            if first_context.get('imported_specs'):
                sections.append("## Imported Functions (from other modules)")
                sections.append("These functions are imported and available. Use EXACT parameter types:")
                for spec in first_context['imported_specs']:
                    ret = f" -> {spec['return_type']}" if spec.get('return_type') else ""
                    sections.append(f"  ({spec['name']} {spec['params']}{ret})")
                sections.append("")
            elif first_context.get('defined_functions'):
                # Fallback to just names if specs not available
                fn_names = {s['name'] for s in first_context.get('fn_specs', [])}
                ffi_names = {s['name'] for s in first_context.get('ffi_specs', [])}
                imported = [f for f in first_context['defined_functions']
                            if f not in fn_names and f not in ffi_names and f not in VALID_EXPRESSION_FORMS and f not in BUILTIN_FUNCTIONS]
                if imported:
                    sections.append("## Imported Functions (from other modules)")
                    sections.append("These functions are imported and available to use:")
                    sections.append(f"  {', '.join(sorted(imported))}")
                    sections.append("")

        for i, (hole, context) in enumerate(holes, 1):
            sections.append(f"## Hole {i}: {context.get('fn_name', 'unknown')}")
            sections.append(f"Type: {hole.type_expr}")
            sections.append(f"Intent: {hole.prompt}")
            if context.get('params'):
                param_names = _extract_param_names(context.get('params', ''))
                if param_names:
                    sections.append(f"Available variables: {', '.join(param_names)} (use these EXACT names)")
                sections.append(f"Parameters: {context.get('params')}")
            if hole.context:
                sections.append(f"Context (allowed): {', '.join(hole.context)}")
            if hole.required:
                sections.append(f"Required: {', '.join(hole.required)}")
            sections.append("")

        sections.append("## Response Format")
        sections.append("```")
        for i in range(1, len(holes) + 1):
            sections.append(f"[HOLE {i}]")
            sections.append("<s-expression>")
        sections.append("```")

        return '\n'.join(sections)

    def _parse_batch_response(
        self,
        response: str,
        holes: List[tuple]
    ) -> List[FillResult]:
        """Parse batch response into individual FillResults"""
        results = []

        # Strip code block markers if present
        response = response.strip()
        if response.startswith('```'):
            lines = response.split('\n')
            response = '\n'.join(lines[1:-1] if lines[-1].strip() == '```' else lines[1:])

        # Split by [HOLE N] markers
        parts = re.split(r'\[HOLE\s+\d+\]', response)
        # First part is usually empty or preamble
        parts = [p.strip() for p in parts[1:] if p.strip()]

        for i, (hole, context) in enumerate(holes):
            if i < len(parts):
                expr_str = parts[i].strip()
                expr = self._parse_response(expr_str)
                if expr:
                    valid, error = self._validate(expr, hole, context)
                    if valid:
                        results.append(FillResult(
                            success=True,
                            expression=expr,
                            model_used=self.configs.get(Tier.TIER_3, ModelConfig('', '')).model,
                            attempts=1
                        ))
                    else:
                        results.append(FillResult(
                            success=False,
                            error=error or f"Validation failed: {expr_str[:50]}...",
                            attempts=1
                        ))
                else:
                    results.append(FillResult(
                        success=False,
                        error=f"Failed to parse: {expr_str[:50]}...",
                        attempts=1
                    ))
            else:
                results.append(FillResult(
                    success=False,
                    error="No response for this hole",
                    attempts=1
                ))

        return results


def replace_hole_in_expr(expr: SExpr, hole: SList, replacement: SExpr) -> SExpr:
    """Replace a specific hole in an expression with its filled value"""
    if expr is hole:
        return replacement

    if isinstance(expr, SList):
        new_items = []
        for item in expr.items:
            new_items.append(replace_hole_in_expr(item, hole, replacement))
        return SList(new_items)

    return expr


def replace_holes_in_ast(ast: List[SExpr], replacements: Dict[int, SExpr]) -> List[SExpr]:
    """Replace holes in AST using id-based replacement map"""
    result = []
    for form in ast:
        new_form = _replace_holes_recursive(form, replacements)
        result.append(new_form)
    return result


def _replace_holes_recursive(expr: SExpr, replacements: Dict[int, SExpr]) -> SExpr:
    """Recursively replace holes identified by their id()"""
    if id(expr) in replacements:
        logger.debug(f"Replacing hole id={id(expr)} with {replacements[id(expr)]}")
        return replacements[id(expr)]

    if isinstance(expr, SList):
        new_items = []
        for item in expr.items:
            new_items.append(_replace_holes_recursive(item, replacements))
        return SList(new_items)

    return expr


if __name__ == '__main__':
    # Test
    test = '''
    (fn withdraw ((account (Ptr Account)) (amount (Int 1 ..)))
      (@intent "Withdraw funds")
      (hole (Result (Ptr Account) Error)
        "Check balance and deduct"
        :complexity tier-2
        :context (account amount)))
    '''

    from slop.parser import find_holes
    ast = _native_parse(test)

    holes = find_holes(ast[0])
    print(f"Found {len(holes)} holes")

    for h in holes:
        info = extract_hole(h)
        tier = classify_tier(info)
        print(f"  {info.prompt}: {tier.name}")
