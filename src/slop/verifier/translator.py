"""
Z3 Translator - Converts SLOP AST expressions to Z3 constraints.

This module provides the Z3Translator class that transforms SLOP expressions
into Z3 SMT solver constraints for verification purposes.
"""
from __future__ import annotations

import hashlib
import struct
from contextlib import contextmanager, nullcontext as _no_context
from typing import Dict, List, Optional, Set, Tuple, Any, TYPE_CHECKING

from slop.parser import SList, Symbol, String, Number, is_form
from slop.types import (
    Type, PrimitiveType, RangeType, RangeBounds, RecordType, EnumType,
    OptionType, ResultType, PtrType, FnType, UNKNOWN, ListType, ArrayType,
    UnionType,
)

from .z3_setup import Z3_AVAILABLE, z3
from .types import MinimalTypeEnv, ImportedDefinitions
from .constraints import TranslationConstraints

if TYPE_CHECKING:
    from slop.parser import SExpr
    from .registry import FunctionRegistry


def _str_hash(s: str) -> int:
    """Deterministic string hash for Z3 integer encoding.

    Uses MD5 truncated to 31 bits. Unlike Python's hash(), this is
    stable across processes regardless of PYTHONHASHSEED.
    """
    return struct.unpack('<I', hashlib.md5(s.encode()).digest()[:4])[0] % (2**31)


# A binding that makes a name translate to nothing. `_translate_symbol` refuses
# a function declaration where a value belongs, so binding one is how a match
# arm says "this name exists, and nothing can be proved about it".
_UNTRANSLATABLE = z3.Function('#untranslatable', z3.IntSort(), z3.IntSort()) if Z3_AVAILABLE else None

def _byte_length(text: str) -> int:
    """The length of a string literal as SLOP counts it: UTF-8 bytes."""
    return len(text.encode('utf-8'))


# A path condition the recorder cannot state: a loop body, a closure, a quoted
# form. A call under one is not recorded at all.
_NO_PATH = object()


class CallSite:
    """A call to a user function, as the main body translation met it.

    `term` is the value the body's translation used for the call and `args` the
    argument terms it was applied to; `path` is the condition under which the
    call runs, built from the branches around it as they were translated.
    `past_exit` says a statement before it in program order may have returned,
    so it is only reached on the paths that took no early exit.
    """
    __slots__ = ('expr', 'fn_name', 'term', 'args', 'path', 'past_exit')

    def __init__(self, expr, fn_name, term, args, path, past_exit):
        self.expr = expr
        self.fn_name = fn_name
        self.term = term
        self.args = args
        self.path = path
        self.past_exit = past_exit


class Z3Translator:
    """Translates SLOP AST expressions to Z3 constraints"""

    def __init__(self, type_env: MinimalTypeEnv, filename: str = "<unknown>",
                 function_registry: Optional[FunctionRegistry] = None,
                 imported_defs: Optional[ImportedDefinitions] = None,
                 use_array_encoding: bool = False,
                 use_seq_encoding: bool = False):
        if not Z3_AVAILABLE:
            raise RuntimeError("Z3 is not available")
        self.type_env = type_env
        self.filename = filename
        self.function_registry = function_registry
        self.imported_defs = imported_defs or ImportedDefinitions()
        self.variables: Dict[str, z3.ExprRef] = {}
        self._constraint_scope = 'declaration'
        self._constraint_guard = None
        self.constraints = TranslationConstraints(self._constraint_context)
        self.enum_values: Dict[str, int] = {}  # 'Fizz' -> 0, etc.
        # Array encoding for lists: maps list variable name to (array, length) pair
        self.use_array_encoding = use_array_encoding
        self.list_arrays: Dict[str, Tuple[z3.ArrayRef, z3.ArithRef]] = {}
        self._array_counter = 0  # Counter for unique array names
        self._alloc_counter = 0  # Counter for unique arena-alloc variable names
        # Sequence encoding for lists: maps list variable name to Seq variable
        # Seq encoding enables proper reasoning about list contents via Z3's native Sequence theory
        self.use_seq_encoding = use_seq_encoding
        self.list_seqs: Dict[str, z3.SeqRef] = {}
        # Trigger patterns on collection quantifiers. They steer instantiation
        # towards the element terms a contract mentions, which suits a claim
        # about a list; they also stop Z3 from reaching an element of a
        # `Concat`, which the loop invariant check (loop_invariants.py) builds
        # at every push, so it turns them off.
        self.use_quantifier_patterns = True
        # list-contains over a sequence built from pushes and branches, part by
        # part rather than as an existential over an index. Only the loop-
        # invariant walk sets it: its lists are exactly such terms (#248).
        self.structural_contains = False
        self._seq_counter = 0  # Counter for unique seq names
        # Post-loop versions of the names a loop assigns, keyed by (loop, name),
        # so re-translating the same loop reuses them.
        self._loop_versions: Dict[Tuple[int, str], z3.ExprRef] = {}
        # One constant per shadowing `let` binding, keyed by the binding node so
        # a phase re-translating the same tree gets the same one back (#118).
        self._let_versions: Dict[Tuple[int, str], z3.ExprRef] = {}
        # What each shadowing binding's name held where its scope ended - after
        # any `set!` inside it. The initial constant above is what the binding
        # was *given*; this is what code further down the scope reads.
        self._let_final: Dict[Tuple[int, str], z3.ExprRef] = {}
        # Bindings something assigned inside their own scope. The name then has
        # more than one value there, and a pass with no program points cannot
        # say which one a given call saw.
        self._let_assigned: Set[Tuple[int, str]] = set()
        # Bindings that shadow one already in scope. Only these have a constant
        # of their own, and only these need their scope replayed.
        self._let_shadowing: Set[Tuple[int, str]] = set()
        self._loop_version_counter = 0
        self._pre_loop_variables: Dict[str, z3.ExprRef] = {}
        self.versioned_loops: Set[int] = set()
        # What every name held where each versioned loop ends, keyed by the
        # loop. A proved @loop-invariant is a claim about that point: a name a
        # later loop or assignment writes again has moved on by the end of the
        # body, so the final version is the wrong one to state it about.
        self.loop_exit_scopes: Dict[int, Dict[str, z3.ExprRef]] = {}
        # Loops that run whenever the function body does. Empty until
        # note_body() says otherwise, so a loop nobody has placed is treated as
        # conditional and gets no facts attached to it.
        self._unconditional_loops: Set[int] = set()
        self._unconditional_assignments: Set[int] = set()
        self._in_loop_body = False
        self._in_quoted_form = False
        # The call sites and let bindings of the main body translation, with
        # the path each is on (see recording_call_sites). None when nothing is
        # recording.
        self._call_sites: Optional[List[CallSite]] = None
        self._binding_facts: Optional[List[z3.BoolRef]] = None
        self._on_binding = None
        self._path_conditions: List[Any] = []
        self._past_exit = False
        # Inside a closure body, which runs whenever it is called - any number
        # of times, nowhere this can place.
        self._closure_depth = 0
        # How many contract quantifiers enclose what is being translated. A
        # call under one has a bound variable among its arguments.
        self._quantifier_depth = 0
        self._versions_frozen = False
        self._prefer_initial_versions = False
        self._prefer_final_versions = False
        # Constructor nodes the exact push model (exact_push.py) has given a
        # constant of its own, keyed by node identity. Translating such a node
        # returns that constant, so the element stored in the result sequence
        # is the very term the constructor's field axioms describe - where a
        # plain translation would mint a fresh, unconstrained record_new_N.
        self._pinned_terms: Dict[int, z3.ExprRef] = {}
        # `return` forms the forward walk checks instead (see
        # ContractVerifier._exit_plan), keyed by node identity. The main model
        # reasons only about runs that take none of them, so one is not
        # translated: its value's side conditions - `(/ 1 n)` makes n non-zero -
        # would otherwise be facts about runs that never got there.
        self.walked_returns: Set[int] = set()
        # The handle each list literal stands for, keyed by node identity, so
        # every phase translating the same `(list T ...)` reads the same list.
        self._list_literals: Dict[int, z3.ExprRef] = {}
        # Indices into `constraints` of the ones that are *obligations* rather
        # than facts: a divisor being non-zero is something the code has to
        # establish, not something a contract may assume. They sit in the same
        # list as the semantic facts - a string's length, a constructor's tag -
        # so anything wanting to tell the two apart reads this (#133).
        self.definedness_constraints = self.constraints.obligations
        self._final_version_names: set = set()
        self._declared_types: Dict[str, Any] = {}
        self._record_new_counter = 0  # Counter for unique record-new values
        self._cast_counter = 0  # Counter for unique bounded cast results
        self.enum_type_variants: set = set()  # Variants from EnumType only (not UnionType)
        self._build_enum_map()

    def _build_enum_map(self):
        """Build mapping from enum/union variant names to integer values"""
        # Add built-in Option/Result union constructors
        # Option has: none=0, some=1
        # Result has: ok=0, error=1
        builtin_constructors = [
            ('none', 0),
            ('some', 1),
            ('ok', 0),
            ('error', 1),
        ]
        for name, idx in builtin_constructors:
            self.enum_values[name] = idx
            self.enum_values[f"'{name}"] = idx

        # Build from local type registry
        for typ in self.type_env.type_registry.values():
            if isinstance(typ, EnumType):
                for i, variant in enumerate(typ.variants):
                    self.enum_values[variant] = i
                    self.enum_values[f"'{variant}"] = i
                    self.enum_type_variants.add(variant)
            elif isinstance(typ, UnionType):
                # Union variants also need indices for match expressions
                for i, variant in enumerate(typ.variants.keys()):
                    self.enum_values[variant] = i
                    self.enum_values[f"'{variant}"] = i

        # Also build from imported types
        for typ in self.imported_defs.types.values():
            if isinstance(typ, EnumType):
                for i, variant in enumerate(typ.variants):
                    if variant not in self.enum_values:
                        self.enum_values[variant] = i
                        self.enum_values[f"'{variant}"] = i
                    self.enum_type_variants.add(variant)
            elif isinstance(typ, UnionType):
                for i, variant in enumerate(typ.variants.keys()):
                    if variant not in self.enum_values:
                        self.enum_values[variant] = i
                        self.enum_values[f"'{variant}"] = i

    # ========================================================================
    # Quantifier Pattern Extraction
    # ========================================================================

    def _extract_patterns(self, expr: z3.ExprRef, bound_vars: List[z3.ExprRef]) -> List[z3.ExprRef]:
        """Extract trigger patterns from a Z3 expression for quantifier instantiation.

        Patterns are function applications that have a bound variable as a DIRECT argument.
        This is more conservative than checking if the bound var appears anywhere in the args.

        Good patterns help Z3 know when to instantiate the quantified formula.

        For example, in (forall (t $result) (term-eq (triple-predicate t) X)):
        - Pattern: triple-predicate(t) - tells Z3 to instantiate when it sees triple-predicate

        Args:
            expr: The Z3 expression (quantifier body)
            bound_vars: List of bound variables to look for

        Returns:
            List of pattern expressions (function applications with bound var as direct arg)
        """
        patterns = []
        bound_var_set = set(v.get_id() for v in bound_vars)

        def has_direct_bound_var_arg(e: z3.ExprRef) -> bool:
            """Check if any argument IS (not just contains) a bound variable."""
            if z3.is_app(e):
                for i in range(e.num_args()):
                    if e.arg(i).get_id() in bound_var_set:
                        return True
            return False

        def collect_patterns(e: z3.ExprRef):
            """Recursively collect function applications with bound var as direct arg."""
            if not z3.is_app(e):
                return

            decl = e.decl()
            kind = decl.kind()

            # Only consider uninterpreted functions as patterns
            if kind == z3.Z3_OP_UNINTERPRETED and e.num_args() > 0:
                # Check if any argument IS a bound variable (direct, not nested)
                if has_direct_bound_var_arg(e):
                    patterns.append(e)
                    # Don't return - keep looking for more patterns

            # Recurse into subexpressions
            for i in range(e.num_args()):
                collect_patterns(e.arg(i))

        collect_patterns(expr)

        # Remove duplicates while preserving order
        seen = set()
        unique_patterns = []
        for p in patterns:
            pid = p.get_id()
            if pid not in seen:
                seen.add(pid)
                unique_patterns.append(p)

        return unique_patterns

    # ========================================================================
    # Array Encoding for Lists
    # ========================================================================

    def _create_list_array(self, name: str) -> Tuple[z3.ArrayRef, z3.ArithRef]:
        """Create a Z3 array and length variable for a list.

        Lists are modeled as a pair: (Array(Int -> Int), Int length).
        The array stores elements as integers (pointers/ids), and the
        length tracks how many elements are valid.

        Returns:
            Tuple of (array variable, length variable)
        """
        # Return existing array if already created
        if name in self.list_arrays:
            return self.list_arrays[name]

        self._array_counter += 1
        arr_name = f"_arr_{name}_{self._array_counter}"
        len_name = f"_len_{name}_{self._array_counter}"

        # Create array from Int to Int (indices to element pointers)
        arr = z3.Array(arr_name, z3.IntSort(), z3.IntSort())
        length = z3.Int(len_name)

        # Length is always non-negative
        self.constraints.append(length >= 0)

        self.list_arrays[name] = (arr, length)
        return arr, length

    def _get_list_array(self, name: str) -> Optional[Tuple[z3.ArrayRef, z3.ArithRef]]:
        """Get the array and length for a list variable."""
        return self.list_arrays.get(name)

    # ========================================================================
    # Sequence Encoding for Lists (Z3 Seq Theory)
    # ========================================================================

    def _create_list_seq(self, name: str, elem_sort: Optional[z3.SortRef] = None) -> z3.SeqRef:
        """Create a Z3 Seq variable for a list.

        Sequences provide native support for list operations:
        - z3.Length(seq) - length of sequence
        - z3.At(seq, i) - element at index i (returns Unit sequence)
        - z3.Concat(seq1, seq2) - concatenation
        - z3.Unit(elem) - singleton sequence
        - z3.Empty(sort) - empty sequence

        Args:
            name: Variable name for the sequence
            elem_sort: Element sort (defaults to IntSort for pointer/id representation)

        Returns:
            Z3 Seq variable
        """
        if name in self.list_seqs:
            return self.list_seqs[name]

        self._seq_counter += 1
        seq_name = f"_seq_{name}_{self._seq_counter}"

        # Default to Int elements (representing pointers/ids)
        if elem_sort is None:
            elem_sort = z3.IntSort()

        seq_sort = z3.SeqSort(elem_sort)
        seq = z3.Const(seq_name, seq_sort)

        self.list_seqs[name] = seq
        return seq

    @staticmethod
    def field_collection_key(obj_name: str, field_name: str) -> str:
        """Registry key for the collection held in `obj.field`.

        list_seqs and list_arrays are keyed by variable name, and a field
        collection has no variable to name it. The key has to be one no SLOP
        identifier can be, or a parameter spelled the same way would share the
        registration and inherit its facts - a space does it.
        """
        return f"_field {obj_name}.{field_name}"

    def _get_list_seq(self, name: str) -> Optional[z3.SeqRef]:
        """Get the Seq variable for a list."""
        return self.list_seqs.get(name)

    # ------------------------------------------------------------------
    # Length vocabulary
    #
    # One list can end up with three different Z3 terms for its length:
    # field_len(x) from the uninterpreted-accessor encoding, Length(seq) under
    # Seq encoding, and the length component under array encoding. Which one
    # (list-len x) translates to depends on the encoding flags and on the order
    # things were registered, so an axiom asserted about one of them is
    # invisible to a goal written in terms of another. That split is what makes
    # a @property (which turns Seq encoding on) break an unrelated @post about
    # list-len in the same function - issue #69.
    # ------------------------------------------------------------------

    def field_len_term(self, name: str) -> Optional[z3.ArithRef]:
        """field_len(x) for the variable `name`, if that variable exists.

        `variables` holds user bindings and the verifier's own accessors in one
        namespace, so "field_len" may have been claimed by a parameter of that
        name. Calling a Z3 constant raises, which would take down the whole
        file, so an occupied slot means no term rather than a crash.
        """
        var = self.variables.get(name)
        if var is None or not z3.is_expr(var) or var.sort() != z3.IntSort():
            return None
        func = self.variables.get("field_len")
        if func is None:
            func = z3.Function("field_len", z3.IntSort(), z3.IntSort())
            self.variables["field_len"] = func
        elif not isinstance(func, z3.FuncDeclRef) or func.arity() != 1:
            return None
        return func(var)

    def list_length_terms(self, name: str) -> List[z3.ArithRef]:
        """Every Z3 term that currently represents the length of list `name`."""
        terms: List[z3.ArithRef] = []
        field_len = self.field_len_term(name)
        if field_len is not None:
            terms.append(field_len)
        seq = self.list_seqs.get(name)
        if seq is not None:
            terms.append(z3.Length(seq))
        arr_entry = self.list_arrays.get(name)
        if arr_entry is not None:
            terms.append(arr_entry[1])
        return terms

    def link_list_length_terms(self, name: str) -> List[z3.BoolRef]:
        """Equalities tying together every length representation of `name`.

        Asserting these lets a length fact stated in one vocabulary discharge a
        goal written in another.
        """
        terms = self.list_length_terms(name)
        return [terms[0] == other for other in terms[1:]]

    def _translate_list_len_seq(self, lst_expr: SExpr) -> Optional[z3.ArithRef]:
        """Translate (list-len lst) using Seq encoding.

        Returns z3.Length(seq) for the sequence.
        """
        if isinstance(lst_expr, Symbol):
            lst_name = lst_expr.name
            if lst_name in self.list_seqs:
                return z3.Length(self.list_seqs[lst_name])
        return None

    def _translate_list_ref_seq(self, expr: SList) -> Optional[z3.ExprRef]:
        """Translate (list-ref lst i) using Seq encoding.

        Returns the element at index i. Note that z3.At returns a unit sequence,
        so we extract the actual element for integer sequences.
        """
        if len(expr) < 3:
            return None

        lst_expr = expr[1]
        idx_expr = expr[2]

        # Check for Seq encoding first
        if isinstance(lst_expr, Symbol):
            lst_name = lst_expr.name
            if lst_name in self.list_seqs:
                seq = self.list_seqs[lst_name]
                idx = self.translate_expr(idx_expr)
                if idx is None:
                    return None
                # z3.At returns a unit sequence; extract the element
                # For IntSort elements, use SubSeq then IndexOf trick
                # Actually, z3.At on SeqSort<Int> returns Seq<Int>, need z3.Nth
                # z3.Nth(seq, i) extracts the i-th element directly
                return seq[idx]  # seq[i] is syntactic sugar for z3.Nth(seq, i)

        return None

    def _translate_list_contains(self, expr: SList) -> Optional[z3.BoolRef]:
        """Translate (list-contains lst elem) to existential membership check.

        This is a verifier-only predicate (not available at runtime).
        Translates to: Exists idx: 0 <= idx < Length(seq) && seq[idx] == elem

        Usable in @post, @property, @loop-invariant, @assume annotations.
        """
        lst_expr = expr[1]
        elem_expr = expr[2]

        # Get the sequence for the list
        seq = None
        if isinstance(lst_expr, Symbol):
            lst_name = lst_expr.name
            if lst_name in self.list_seqs:
                seq = self.list_seqs[lst_name]
            elif lst_name == '$result' and '$result' in self.list_seqs:
                seq = self.list_seqs['$result']
        if seq is None:
            seq = self._get_or_create_collection_seq(lst_expr)
        if seq is None:
            # Fall back to uninterpreted function
            return self._translate_function_call(expr)

        # Translate the element
        elem_z3 = self.translate_expr(elem_expr)
        if elem_z3 is None:
            return None

        if self.structural_contains:
            return self._contains_by_structure(seq, elem_z3)

        # Build: Exists idx: 0 <= idx < Length(seq) && seq[idx] == elem
        idx = z3.Int(f'_lc_idx_{self._seq_counter}')
        self._seq_counter += 1

        return z3.Exists([idx],
            z3.And(
                idx >= 0,
                idx < z3.Length(seq),
                seq[idx] == elem_z3
            )
        )

    def _contains_by_structure(self, seq: z3.SeqRef, elem: z3.ExprRef) -> z3.BoolRef:
        """`elem` is in `seq`, following how `seq` was built.

        A disjunct per pushed element, an If per branch, false for the empty
        list, and the existential over an index only for a part nothing more
        is known about. The same truth value as `exists i: seq[i] == elem`,
        without an existential over a concatenation: in the walk's step
        checks that one made every membership claim about a push-built list
        time out (#248).
        """
        if z3.is_app_of(seq, z3.Z3_OP_SEQ_CONCAT):
            return z3.Or(*[self._contains_by_structure(part, elem) for part in seq.children()])
        if z3.is_app_of(seq, z3.Z3_OP_SEQ_UNIT):
            return seq.arg(0) == elem
        if z3.is_app_of(seq, z3.Z3_OP_ITE):
            return z3.If(seq.arg(0), self._contains_by_structure(seq.arg(1), elem),
                         self._contains_by_structure(seq.arg(2), elem))
        if z3.is_app_of(seq, z3.Z3_OP_SEQ_EMPTY):
            return z3.BoolVal(False)
        idx = z3.Int(f'_lc_idx_{self._seq_counter}')
        self._seq_counter += 1
        return z3.Exists([idx], z3.And(idx >= 0, idx < z3.Length(seq), seq[idx] == elem))

    def _seq_push(self, seq: z3.SeqRef, elem: z3.ExprRef) -> z3.SeqRef:
        """Model list-push as sequence concatenation.

        (list-push lst elem) becomes Concat(lst, Unit(elem))
        """
        return z3.Concat(seq, z3.Unit(elem))

    def _seq_empty(self, elem_sort: Optional[z3.SortRef] = None) -> z3.SeqRef:
        """Create an empty sequence.

        Models (list-new arena Type).
        """
        if elem_sort is None:
            elem_sort = z3.IntSort()
        return z3.Empty(z3.SeqSort(elem_sort))

    def _get_or_create_collection_seq(self, coll_expr: SExpr) -> Optional[z3.SeqRef]:
        """Get or create a Seq for a collection expression.

        Handles:
        - Simple symbols: $result, items, etc.
        - Field access: (. delta triples), (. obj field)

        For field access, creates a Seq with a name like "_field_delta_triples".
        """
        if isinstance(coll_expr, Symbol):
            coll_name = coll_expr.name
            if coll_name == '$result':
                return self.list_seqs.get('$result')
            elif coll_name in self.list_seqs:
                return self.list_seqs[coll_name]
            else:
                # Create a new Seq for this collection
                return self._create_list_seq(coll_name)

        # Handle field access: (. obj field)
        if isinstance(coll_expr, SList) and is_form(coll_expr, '.') and len(coll_expr) >= 3:
            obj_expr = coll_expr[1]
            field_expr = coll_expr[2]

            # Build a unique name for this field access
            obj_name = obj_expr.name if isinstance(obj_expr, Symbol) else "_obj"
            field_name = field_expr.name if isinstance(field_expr, Symbol) else "_field"
            seq_name = self.field_collection_key(obj_name, field_name)

            if seq_name in self.list_seqs:
                return self.list_seqs[seq_name]
            else:
                return self._create_list_seq(seq_name)

        # (list-visited xs) is no collection outside the loop-invariant walk,
        # which binds it itself (#247); read as a call it would be some list
        # unrelated to xs.
        if is_form(coll_expr, 'list-visited'):
            return None

        # Handle function calls: (fn-name args...)
        # These are modeled as uninterpreted functions returning collections
        if isinstance(coll_expr, SList) and len(coll_expr) >= 1:
            head = coll_expr[0]
            if isinstance(head, Symbol) and self._is_function_call(coll_expr):
                # Build unique name from function and args using stable representation
                fn_name = head.name
                args_str = "_".join(
                    self._expr_to_stable_name(arg)
                    for arg in coll_expr.items[1:]
                )
                seq_name = f"_fn_{fn_name}_{args_str}" if args_str else f"_fn_{fn_name}"

                if seq_name in self.list_seqs:
                    return self.list_seqs[seq_name]
                else:
                    return self._create_list_seq(seq_name)

        return None

    def _expr_to_stable_name(self, expr: SExpr) -> str:
        """Convert an expression to a stable string name for Seq naming.

        This produces consistent names for expressions regardless of Python object identity.
        Important for self-referential postconditions where the same expression
        (e.g., (none)) may appear multiple times as different SList objects.
        """
        if isinstance(expr, Symbol):
            return expr.name
        elif isinstance(expr, Number):
            return str(expr.value)
        elif isinstance(expr, String):
            # Use hash for strings to avoid special characters in names
            return f"str{hash(expr.value) % 10000}"
        elif isinstance(expr, SList):
            if len(expr) == 0:
                return "nil"
            head = expr[0]
            if isinstance(head, Symbol):
                head_name = head.name
                # Handle common nullary constructors
                if head_name == 'none' and len(expr) == 1:
                    return "none"
                elif head_name == 'some' and len(expr) == 2:
                    return f"some_{self._expr_to_stable_name(expr[1])}"
                # General function call
                if len(expr) == 1:
                    return head_name
                args = "_".join(self._expr_to_stable_name(arg) for arg in expr.items[1:])
                return f"{head_name}_{args}"
        # Fallback for unknown expressions
        return f"expr{id(expr) % 10000}"

    def _is_function_call(self, expr: SExpr) -> bool:
        """Check if expression is a function call that could return a collection.

        This excludes special forms and operators that are handled elsewhere.
        """
        if not isinstance(expr, SList) or len(expr) < 1:
            return False
        head = expr[0]
        if not isinstance(head, Symbol):
            return False
        # Exclude special forms and operators
        special_forms = {
            'if', 'let', 'match', 'and', 'or', 'not', '.',
            'forall', 'exists', 'implies', 'quote',
            '+', '-', '*', '/', '%',
            '==', '!=', '>', '<', '>=', '<=',
        }
        if head.name.startswith('@') or head.name in special_forms:
            return False
        return True

    def _translate_forall_collection(self, expr: SList) -> Optional[z3.BoolRef]:
        """Translate (forall (elem coll) body) to a quantified formula.

        This is the collection-bound forall syntax:
            (forall (t $result) (is-valid t))
            (forall (dt (. delta triples)) (pred dt))

        Expansion:
            ForAll i: 0 <= i < Length(seq) => body[t/seq[i]]

        Args:
            expr: The forall expression (forall (elem coll) body)

        Returns:
            Z3 ForAll expression or None if not a collection-bound pattern
        """
        if len(expr) < 3:
            return None

        binding = expr[1]
        body = expr[2]

        # Check for collection-bound pattern: (elem collection)
        if not isinstance(binding, SList) or len(binding) != 2:
            return None

        # First element must be a symbol (the element variable)
        if not isinstance(binding[0], Symbol):
            return None

        elem_var = binding[0].name
        coll_expr = binding[1]

        # Check if this is a collection reference (not a type annotation)
        if isinstance(coll_expr, Symbol):
            coll_name = coll_expr.name
            # Skip if it looks like a type (uppercase first letter, not $result)
            if coll_name != '$result' and coll_name[0].isupper():
                return None
        elif isinstance(coll_expr, SList):
            # Allow field access (. obj field) or function calls (fn args...)
            if not (is_form(coll_expr, '.') or self._is_function_call(coll_expr)):
                return None
        else:
            return None

        # Get the sequence for the collection
        seq = self._get_or_create_collection_seq(coll_expr)
        if seq is None:
            return None

        # Create index variable
        idx_var = z3.Int(f'_idx_{elem_var}')

        # Get the element at index
        elem_at_idx = seq[idx_var]  # z3.Nth(seq, idx_var)

        # Save old binding if any
        old_binding = self.variables.get(elem_var)

        try:
            # Bind elem_var to the element expression
            self.variables[elem_var] = elem_at_idx

            # Translate the body with elem_var bound
            body_z3 = self.translate_expr(body)
            if body_z3 is None or not z3.is_bool(body_z3):
                return None

            # Flatten nested collection-bound foralls into a single multi-variable ForAll.
            # Z3 handles flat multi-variable quantifiers much better than nested ones.
            inner_vars, inner_constraints, inner_body, inner_elems = \
                self._decompose_collection_forall(body_z3)
            all_idx_vars = [idx_var] + inner_vars
            all_constraints = [z3.And(idx_var >= 0, idx_var < z3.Length(seq))] + inner_constraints
            all_elems = [elem_at_idx] + inner_elems
            actual_body = inner_body

            # Extract trigger patterns from the body
            # Patterns help Z3 know when to instantiate the quantifier
            patterns = (self._extract_patterns(actual_body, all_elems)
                        if self.use_quantifier_patterns else [])

            # Build the implication
            implication = z3.Implies(
                z3.And(*all_constraints) if len(all_constraints) > 1 else all_constraints[0],
                actual_body
            )

            # For flattened multi-variable foralls, build a multi-pattern
            # covering all bound variables
            if inner_vars and len(patterns) > 1:
                multi_pat = self._build_multi_pattern(patterns, all_elems)
                if multi_pat is not None:
                    return z3.ForAll(all_idx_vars, implication, patterns=[multi_pat])

            # Use patterns when we found exactly one trigger
            if len(patterns) == 1:
                return z3.ForAll(all_idx_vars, implication, patterns=patterns)
            return z3.ForAll(all_idx_vars, implication)
        finally:
            # Restore old binding
            if old_binding is not None:
                self.variables[elem_var] = old_binding
            elif elem_var in self.variables:
                del self.variables[elem_var]

    def _decompose_collection_forall(self, expr):
        """Decompose a collection-bound ForAll into its components for flattening.

        If expr is a ForAll of the form produced by _translate_forall_collection,
        recursively decompose it and return all bound variables, constraints,
        the innermost body, and element-at-index expressions.

        Returns:
            (idx_vars, constraints, body, elem_exprs) where idx_vars and constraints
            are lists that may be empty if expr is not a collection-bound ForAll.
        """
        if not (z3.is_quantifier(expr) and expr.is_forall() and expr.num_vars() >= 1):
            return [], [], expr, []

        qbody = expr.body()

        # Check body is Implies(And(idx >= 0, idx < Length(seq)), inner)
        if not (z3.is_app(qbody) and qbody.decl().kind() == z3.Z3_OP_IMPLIES):
            return [], [], expr, []

        antecedent = qbody.arg(0)
        consequent = qbody.arg(1)

        # Re-extract the bound variables as Z3 de-Bruijn indexed vars
        # and rebuild the constraint/elem info from the quantifier
        num_vars = expr.num_vars()
        bound_vars = []
        for i in range(num_vars):
            name = expr.var_name(i)
            sort = expr.var_sort(i)
            bound_vars.append(z3.Const(name, sort))

        # Substitute de-Bruijn indices with actual constants
        subst_list = list(reversed(bound_vars))
        antecedent_sub = z3.substitute_vars(antecedent, *subst_list)
        consequent_sub = z3.substitute_vars(consequent, *subst_list)

        # Collect element-at-index expressions (Nth(seq, idx)) from the antecedent
        # by looking for idx < Length(seq) patterns
        elem_exprs = []
        for var in bound_vars:
            elem_exprs.append(self._find_elem_at_idx(antecedent_sub, consequent_sub, var))

        # Filter out None entries
        elem_exprs = [e for e in elem_exprs if e is not None]

        # Recursively check if the consequent is also a collection-bound forall
        inner_vars, inner_constraints, inner_body, inner_elems = \
            self._decompose_collection_forall(consequent_sub)

        all_vars = bound_vars + inner_vars
        all_constraints = [antecedent_sub] + inner_constraints
        all_elems = elem_exprs + inner_elems

        return all_vars, all_constraints, inner_body, all_elems

    def _find_elem_at_idx(self, antecedent, body, idx_var):
        """Try to find a seq[idx_var] expression referenced in body.

        Scans the antecedent for idx_var < Length(seq) to identify the sequence,
        then returns seq[idx_var].
        """
        # Walk the antecedent looking for idx < Length(seq)
        def find_seq_in_expr(e):
            if not z3.is_app(e):
                return None
            # Check for pattern: idx < Length(seq) or Length(seq) > idx
            kind = e.decl().kind()
            if kind in (z3.Z3_OP_LT, z3.Z3_OP_LE):
                lhs, rhs = e.arg(0), e.arg(1)
                if lhs.eq(idx_var) and z3.is_app(rhs) and rhs.decl().name() == 'seq.len':
                    return rhs.arg(0)
            if kind in (z3.Z3_OP_GT, z3.Z3_OP_GE):
                lhs, rhs = e.arg(0), e.arg(1)
                if rhs.eq(idx_var) and z3.is_app(lhs) and lhs.decl().name() == 'seq.len':
                    return lhs.arg(0)
            # Recurse into children
            for i in range(e.num_args()):
                result = find_seq_in_expr(e.arg(i))
                if result is not None:
                    return result
            return None

        seq = find_seq_in_expr(antecedent)
        if seq is not None:
            return seq[idx_var]
        return None

    def _build_multi_pattern(self, patterns, elem_exprs):
        """Build a z3.MultiPattern covering all bound variables.

        For a flattened multi-variable ForAll, we need a pattern that references
        all bound variables. Select one pattern per element expression (bound var)
        and combine into a MultiPattern.

        Args:
            patterns: All candidate patterns found in the body
            elem_exprs: The element-at-index expressions (one per bound variable)

        Returns:
            z3.MultiPattern or None if we can't cover all variables
        """
        def references_elem(pattern, elem):
            """Check if pattern contains elem as a subexpression."""
            if pattern.eq(elem):
                return True
            if z3.is_app(pattern):
                for i in range(pattern.num_args()):
                    if references_elem(pattern.arg(i), elem):
                        return True
            return False

        # For each elem, find the first pattern that references it
        selected = []
        selected_ids = set()
        for elem in elem_exprs:
            for pat in patterns:
                pid = pat.get_id()
                if pid not in selected_ids and references_elem(pat, elem):
                    selected.append(pat)
                    selected_ids.add(pid)
                    break

        # Only build multi-pattern if we cover all elements
        if len(selected) == len(elem_exprs) and len(selected) > 1:
            return z3.MultiPattern(*selected)
        return None

    def _translate_exists_collection(self, expr: SList) -> Optional[z3.BoolRef]:
        """Translate (exists (elem coll) body) to existential quantifier.

        Similar to forall but uses existential:
            Exists i: 0 <= i < Length(seq) && body[elem/seq[i]]

        Handles both simple symbols and field access collections.
        """
        if len(expr) < 3:
            return None

        binding = expr[1]
        body = expr[2]

        # Check for collection-bound pattern
        if not isinstance(binding, SList) or len(binding) != 2:
            return None

        if not isinstance(binding[0], Symbol):
            return None

        elem_var = binding[0].name
        coll_expr = binding[1]

        # Check if this is a collection reference (not a type annotation)
        if isinstance(coll_expr, Symbol):
            coll_name = coll_expr.name
            if coll_name != '$result' and coll_name[0].isupper():
                return None
        elif isinstance(coll_expr, SList):
            # Allow field access (. obj field) or function calls (fn args...)
            if not (is_form(coll_expr, '.') or self._is_function_call(coll_expr)):
                return None
        else:
            return None

        # Get the sequence
        seq = self._get_or_create_collection_seq(coll_expr)
        if seq is None:
            return None

        idx_var = z3.Int(f'_idx_{elem_var}')
        elem_at_idx = seq[idx_var]

        old_binding = self.variables.get(elem_var)

        try:
            self.variables[elem_var] = elem_at_idx

            body_z3 = self.translate_expr(body)
            if body_z3 is None or not z3.is_bool(body_z3):
                return None

            # Build the conjunction: 0 <= i < Length(seq) && body
            conjunction = z3.And(
                idx_var >= 0,
                idx_var < z3.Length(seq),
                body_z3
            )

            # Note: No trigger patterns for Exists - patterns restrict instantiation,
            # which is helpful for ForAll (prevents unbounded instantiation) but harmful
            # for Exists (Z3 needs to freely search for a witness).
            return z3.Exists([idx_var], conjunction)
        finally:
            if old_binding is not None:
                self.variables[elem_var] = old_binding
            elif elem_var in self.variables:
                del self.variables[elem_var]

    def _translate_list_ref(self, expr: SList) -> Optional[z3.ExprRef]:
        """Translate (list-ref lst i) to z3.Select(arr, i).

        Pattern: (list-ref list index)
        Returns the element at the given index in the list.
        """
        if len(expr) < 3:
            return None

        lst_expr = expr[1]
        idx_expr = expr[2]

        # Translate the index
        idx = self.translate_expr(idx_expr)
        if idx is None:
            return None

        # Get the list - check if it's a known list variable with array encoding
        if isinstance(lst_expr, Symbol):
            lst_name = lst_expr.name
            if lst_name in self.list_arrays:
                arr, _ = self.list_arrays[lst_name]
                return z3.Select(arr, idx)

        # Fall back to translating the list expression
        lst = self.translate_expr(lst_expr)
        if lst is None:
            return None

        # If we have array encoding, lst might be an array
        if z3.is_array(lst):
            return z3.Select(lst, idx)

        # Fall back to uninterpreted function for element access
        func_name = "list_ref"
        if func_name not in self.variables:
            func = z3.Function(func_name, z3.IntSort(), z3.IntSort(), z3.IntSort())
            self.variables[func_name] = func
        else:
            func = self.variables[func_name]
        return func(lst, idx)

    def _translate_forall(self, expr: SList) -> Optional[z3.BoolRef]:
        """Translate (forall (var Type) body) to z3.ForAll.

        Patterns:
        - (forall (i Int) body) - explicit type annotation
        - (forall i body) - inferred type (defaults to Int)

        The body is translated with the bound variable in scope.
        """
        if len(expr) < 3:
            return None

        binding = expr[1]
        body = expr[2]

        # Extract variable name
        var_name: Optional[str] = None
        if isinstance(binding, SList) and len(binding) >= 1:
            # Pattern: (forall (i Int) body)
            if isinstance(binding[0], Symbol):
                var_name = binding[0].name
        elif isinstance(binding, Symbol):
            # Pattern: (forall i body)
            var_name = binding.name

        if var_name is None:
            return None

        # Create bound variable (always Int for now)
        bound_var = z3.Int(var_name)

        # Save old binding if any
        old_binding = self.variables.get(var_name)

        try:
            # Bind the variable for body translation
            self.variables[var_name] = bound_var

            # Translate the body
            body_z3 = self.translate_expr(body)
            if body_z3 is None or not z3.is_bool(body_z3):
                return None

            return z3.ForAll([bound_var], body_z3)
        finally:
            # Restore old binding
            if old_binding is not None:
                self.variables[var_name] = old_binding
            elif var_name in self.variables:
                del self.variables[var_name]

    def _translate_exists(self, expr: SList) -> Optional[z3.BoolRef]:
        """Translate (exists (var Type) body) to z3.Exists.

        Similar to forall but uses existential quantifier.
        """
        if len(expr) < 3:
            return None

        binding = expr[1]
        body = expr[2]

        # Extract variable name
        var_name: Optional[str] = None
        if isinstance(binding, SList) and len(binding) >= 1:
            if isinstance(binding[0], Symbol):
                var_name = binding[0].name
        elif isinstance(binding, Symbol):
            var_name = binding.name

        if var_name is None:
            return None

        # Create bound variable
        bound_var = z3.Int(var_name)

        # Save old binding if any
        old_binding = self.variables.get(var_name)

        try:
            # Bind the variable for body translation
            self.variables[var_name] = bound_var

            # Translate the body
            body_z3 = self.translate_expr(body)
            if body_z3 is None or not z3.is_bool(body_z3):
                return None

            return z3.Exists([bound_var], body_z3)
        finally:
            # Restore old binding
            if old_binding is not None:
                self.variables[var_name] = old_binding
            elif var_name in self.variables:
                del self.variables[var_name]

    def _translate_implies(self, expr: SList) -> Optional[z3.BoolRef]:
        """Translate (implies antecedent consequent) to z3.Implies."""
        if len(expr) < 3:
            return None

        antecedent = self._as_bool(self.translate_expr(expr[1]))
        consequent = self._as_bool(self.translate_expr(expr[2]))

        if antecedent is None or consequent is None:
            return None

        return z3.Implies(antecedent, consequent)

    def _expand_all_triples_have_predicate(self, expr: SList) -> Optional[z3.BoolRef]:
        """Expand (all-triples-have-predicate lst pred) to a quantified formula.

        Expansion:
        (forall (i Int)
          (implies (and (>= i 0) (< i (list-len lst)))
            (== (field_predicate (list-ref lst i)) pred_hash)))

        For array encoding, this becomes:
        (forall (i Int)
          (implies (and (>= i 0) (< i length))
            (== (field_predicate (Select arr i)) pred_hash)))
        """
        if len(expr) < 3:
            return None

        lst_expr = expr[1]
        pred_expr = expr[2]

        # Create bound variable for index
        i = z3.Int("_i_athp")

        # Get list length
        if isinstance(lst_expr, Symbol):
            lst_name = lst_expr.name
            if lst_name in self.list_arrays:
                # Array encoding: use stored length
                arr, length = self.list_arrays[lst_name]

                # Get predicate hash for comparison
                pred_hash: Optional[z3.ExprRef] = None
                if isinstance(pred_expr, Symbol):
                    # Look up constant value
                    if pred_expr.name in self.imported_defs.constants:
                        const = self.imported_defs.constants[pred_expr.name]
                        if isinstance(const.value, str):
                            pred_hash = z3.IntVal(_str_hash(const.value))
                    elif pred_expr.name in self.variables:
                        pred_hash = self.variables[pred_expr.name]
                elif isinstance(pred_expr, String):
                    pred_hash = z3.IntVal(_str_hash(pred_expr.value))

                if pred_hash is None:
                    pred_hash = self.translate_expr(pred_expr)
                    if pred_hash is None:
                        return None

                # Get or create predicate accessor function
                func_name = "field_predicate"
                if func_name not in self.variables:
                    func = z3.Function(func_name, z3.IntSort(), z3.IntSort())
                    self.variables[func_name] = func
                else:
                    func = self.variables[func_name]

                # Build the quantified formula
                element = z3.Select(arr, i)
                element_pred = func(element)

                # The condition: 0 <= i < length implies element has predicate
                condition = z3.And(i >= 0, i < length)
                body = z3.Implies(condition, element_pred == pred_hash)

                return z3.ForAll([i], body)

        # Fall back to uninterpreted function for non-array case
        # This returns Bool since all-triples-have-predicate returns Bool
        lst = self.translate_expr(lst_expr)
        pred = self.translate_expr(pred_expr)
        if lst is None or pred is None:
            return None

        func_key = "fn_all-triples-have-predicate_2"
        if func_key not in self.variables:
            func = z3.Function(func_key, z3.IntSort(), z3.IntSort(), z3.BoolSort())
            self.variables[func_key] = func
        else:
            func = self.variables[func_key]
        return func(lst, pred)

    def declare_variable(self, name: str, typ: Type) -> z3.ExprRef:
        """Create Z3 variable with appropriate sort and add range constraints"""
        if name in self.variables:
            return self.variables[name]

        var: z3.ExprRef

        if isinstance(typ, PrimitiveType):
            if typ.name == 'Bool':
                var = z3.Bool(name)
            elif typ.name in ('Int', 'I8', 'I16', 'I32', 'I64', 'U8', 'U16', 'U32', 'U64'):
                var = z3.Int(name)
                # Add unsigned constraints for unsigned types
                if typ.name.startswith('U'):
                    self.constraints.append(var >= 0)
            elif typ.name in ('Float', 'F32'):
                var = z3.Real(name)
            else:
                # Default to Int for other primitives
                var = z3.Int(name)

        elif isinstance(typ, RangeType):
            var = z3.Int(name)
            self._add_range_constraints(var, typ.bounds)

        elif isinstance(typ, PtrType):
            # Model pointers as integers (addresses)
            var = z3.Int(name)
            # Pointers are non-negative
            self.constraints.append(var >= 0)

        else:
            # For complex types, use Int as placeholder
            var = z3.Int(name)

        self._add_enum_bounds(var, typ)
        self.variables[name] = var
        self._declared_types[name] = typ
        return var

    def enum_size(self, typ: Optional[Type], depth: int = 0) -> Optional[int]:
        """How many variants `typ` has if it is (or names) an enum, else None."""
        if typ is None or depth > 16:
            return None
        if isinstance(typ, EnumType):
            return len(typ.variants) or None
        if isinstance(typ, PrimitiveType):
            target = self.type_env.type_registry.get(typ.name)
            if target is None:
                target = self.imported_defs.types.get(typ.name)
            if target is None or target is typ:
                return None
            return self.enum_size(target, depth + 1)
        return None

    def _add_enum_bounds(self, var: z3.ExprRef, typ: Optional[Type]) -> None:
        """An enum value is one of its variants: 0 <= var < count.

        A match over every variant takes its last arm whenever no earlier test
        holds; without the bound, a value past the last variant was a
        counterexample to any contract that relied on the match being
        exhaustive.
        """
        size = self.enum_size(typ)
        if size is not None and z3.is_expr(var) and var.sort() == z3.IntSort():
            self.constraints.append(z3.And(var >= 0, var < size))

    def _apply_declared_bounds(self, name: str, var: z3.ExprRef) -> None:
        """Re-state a name's type bounds for a new version of it.

        A fresh constant is fresh in every sense, including the constraints the
        declaration put on the first one. A `U8` stays non-negative across an
        assignment; forgetting that loses the type, not just the value.
        """
        typ = self._declared_types.get(name)
        if typ is None:
            return
        # A local may shadow a parameter of another sort entirely; the outer
        # declaration's bounds do not apply to it, and asking Z3 to compare a
        # Bool with 0 raises rather than failing to verify.
        if not (z3.is_expr(var) and var.sort() == z3.IntSort()):
            return
        if isinstance(typ, PrimitiveType) and typ.name.startswith('U'):
            self.constraints.append(var >= 0)
        elif isinstance(typ, RangeType):
            self._add_range_constraints(var, typ.bounds)
        elif isinstance(typ, PtrType):
            self.constraints.append(var >= 0)
        else:
            self._add_enum_bounds(var, typ)

    # What a cast to each sized integer can hold. U64 and I64 are left out:
    # their bounds are the model's own Int range, or beyond it.
    _CAST_WIDTH_BOUNDS = {
        'U8': (0, 255), 'U16': (0, 65535), 'U32': (0, 4294967295),
        'I8': (-128, 127), 'I16': (-32768, 32767), 'I32': (-2147483648, 2147483647),
    }

    def _translate_cast(self, expr: SList) -> Optional[z3.ExprRef]:
        """Translate (cast Type e).

        A cast used to be the identity, which says nothing of a cast to U8 -- a
        string byte read is (cast U8 ...) -- and is wrong when the value does
        not fit, since the cast truncates. A cast into a range type is checked
        at run time (#265), so execution goes on only with a value in range.

        Either way the result is a fresh value inside the target's bounds that
        equals the operand whenever the operand fits. Nothing is asserted of
        the operand itself: constraints here hold on every path, and the cast
        may sit in a branch the operand's other values take the other way.
        Proving a range cast cannot fail is an obligation not yet made.
        """
        inner = self.translate_expr(expr[2])
        if inner is None or not z3.is_int(inner):
            return inner
        target = expr[1]
        bounds: Optional[Tuple[Optional[int], Optional[int]]] = None
        if isinstance(target, Symbol) and target.name in self._CAST_WIDTH_BOUNDS:
            bounds = self._CAST_WIDTH_BOUNDS[target.name]
        else:
            from .type_builder import _parse_type_expr_simple
            registry = dict(self.type_env.type_registry)
            registry.update(self.imported_defs.types)
            typ = _parse_type_expr_simple(target, registry)
            if isinstance(typ, RangeType) and typ.base == 'Int':
                bounds = (typ.bounds.min_val, typ.bounds.max_val)
        if bounds is None or (bounds[0] is None and bounds[1] is None):
            return inner
        lo, hi = bounds
        self._cast_counter += 1
        result = z3.Int(f"_cast_{self._cast_counter}")
        fits = []
        if lo is not None:
            self.constraints.append(result >= lo)
            fits.append(inner >= lo)
        if hi is not None:
            self.constraints.append(result <= hi)
            fits.append(inner <= hi)
        self.constraints.append(z3.Implies(z3.And(*fits), result == inner))
        return result

    def _add_range_constraints(self, var: z3.ArithRef, bounds: RangeBounds):
        """Add constraints for range type bounds"""
        if bounds.min_val is not None:
            self.constraints.append(var >= bounds.min_val)
        if bounds.max_val is not None:
            self.constraints.append(var <= bounds.max_val)

    def translate_expr(self, expr: SExpr) -> Optional[z3.ExprRef]:
        """Translate SLOP expression to Z3 expression"""
        if self._pinned_terms:
            pinned = self._pinned_terms.get(id(expr))
            if pinned is not None:
                return pinned
        # Normalize native parser infix-in-parens pattern: ((a) op (b)) -> (op (a) (b))
        # Native parser can produce ((list-len ...) == 0) instead of (== (list-len ...) 0)
        if isinstance(expr, SList) and len(expr) == 3:
            mid = expr[1]
            if isinstance(mid, Symbol) and mid.name in ('==', '!=', '>', '<', '>=', '<=', 'and', 'or'):
                # Convert infix to prefix
                expr = SList([mid, expr[0], expr[2]])

        if isinstance(expr, Number):
            if isinstance(expr.value, float):
                return z3.RealVal(expr.value)
            return z3.IntVal(int(expr.value))

        if isinstance(expr, String):
            # Model string as unique integer ID with known length
            # Use a hash to create a unique identifier
            str_id = _str_hash(expr.value)
            str_var = z3.IntVal(str_id)
            # Track string length for this specific string value
            func_name = "string_len"
            if func_name not in self.variables:
                func = z3.Function(func_name, z3.IntSort(), z3.IntSort())
                self.variables[func_name] = func
            else:
                func = self.variables[func_name]
            # Add axiom: string_len(this_string_id) == actual_length. A SLOP
            # string's length is its byte count, which is what `.len` and
            # string-len return at run time: "é" is 2, not 1.
            length = z3.IntVal(_byte_length(expr.value))
            self.constraints.append(func(str_var) == length)
            # `(. s len)` reads the same length through the field accessor;
            # without this, a callee's `(@pre (> (. s len) 0))` could not be
            # established for a literal argument.
            len_accessor = self.field_accessor('len')
            if len_accessor.range() == z3.IntSort():
                self.constraints.append(len_accessor(str_var) == length)
            return str_var

        if isinstance(expr, Symbol):
            return self._translate_symbol(expr)

        if isinstance(expr, SList) and len(expr) > 0:
            head = expr[0]
            if isinstance(head, Symbol):
                op = head.name

                # Boolean literals
                if op == 'true':
                    return z3.BoolVal(True)
                if op == 'false':
                    return z3.BoolVal(False)

                if op == 'return' and id(expr) in self.walked_returns:
                    # Anything at all: the runs this model covers never take it.
                    result = self.variables.get('$result')
                    sort = result.sort() if isinstance(result, z3.ExprRef) else z3.IntSort()
                    return z3.FreshConst(sort, 'walked_return')

                if self.is_list_literal(expr):
                    return self._translate_list_literal(expr)

                # Comparison operators
                if op in ('>', '<', '>=', '<=', '==', '!='):
                    return self._translate_comparison(expr)

                # Arithmetic operators
                if op in ('+', '-', '*', '/', '%'):
                    return self._translate_arithmetic(expr)

                # min / max: transpiler intrinsics, not calls
                if op in ('min', 'max'):
                    return self._translate_min_max(expr)

                # Boolean operators
                if op in ('and', 'or', 'not'):
                    return self._translate_boolean(expr)

                # Field access
                if op == '.':
                    return self._translate_field_access(expr)

                # List length - equivalent to (. list len)
                if op == 'list-len':
                    if len(expr) >= 2:
                        lst_expr = expr[1]
                        # Check for Seq encoding first (preferred)
                        if self.use_seq_encoding:
                            seq_result = self._translate_list_len_seq(lst_expr)
                            if seq_result is not None:
                                return seq_result
                        # Check for array encoding
                        if self.use_array_encoding and isinstance(lst_expr, Symbol):
                            lst_name = lst_expr.name
                            if lst_name in self.list_arrays:
                                _, length = self.list_arrays[lst_name]
                                return length
                        lst = self.translate_expr(lst_expr)
                        if lst is None:
                            return None
                        # Use the same field accessor pattern as _translate_field_access
                        func_name = "field_len"
                        if func_name not in self.variables:
                            func = z3.Function(func_name, z3.IntSort(), z3.IntSort())
                            self.variables[func_name] = func
                        else:
                            func = self.variables[func_name]
                        result = func(lst)
                        # List length is always non-negative
                        self.constraints.append(result >= 0)
                        return result
                    return None

                # Map / Set size: an uninterpreted, non-negative count. Kept
                # apart from field_len so a map's size is never equated with
                # the length of a list that happens to share its term.
                if op in ('map-len', 'set-len'):
                    if len(expr) != 2:
                        return None
                    coll = self.translate_expr(expr[1])
                    if coll is None or not z3.is_int(coll):
                        return None
                    func_name = "map_len" if op == 'map-len' else "set_len"
                    if func_name not in self.variables:
                        self.variables[func_name] = z3.Function(func_name, z3.IntSort(), z3.IntSort())
                    result = self.variables[func_name](coll)
                    self.constraints.append(result >= 0)
                    return result

                # List element access (array/seq encoding)
                if op == 'list-ref':
                    # Try Seq encoding first
                    if self.use_seq_encoding:
                        seq_result = self._translate_list_ref_seq(expr)
                        if seq_result is not None:
                            return seq_result
                    return self._translate_list_ref(expr)

                # Quantifiers
                # A quantifier over (list-visited xs) outside the walk, which
                # binds it itself, ranges over nothing known (#247). The
                # type-bound fallback below would read the binder as ranging
                # over every value instead.
                if op in ('forall', 'exists') and len(expr) >= 2 \
                        and isinstance(expr[1], SList) and len(expr[1]) == 2 \
                        and is_form(expr[1][1], 'list-visited'):
                    return None

                if op in ('forall', 'exists'):
                    # A call in the body has the bound variable among its
                    # arguments: nothing about it may be stated outside.
                    self._quantifier_depth += 1
                    try:
                        if op == 'forall':
                            # Try collection-bound pattern first with Seq encoding
                            if self.use_seq_encoding:
                                coll_result = self._translate_forall_collection(expr)
                                if coll_result is not None:
                                    return coll_result
                            return self._translate_forall(expr)
                        # Try collection-bound pattern first with Seq encoding
                        if self.use_seq_encoding:
                            coll_result = self._translate_exists_collection(expr)
                            if coll_result is not None:
                                return coll_result
                        return self._translate_exists(expr)
                    finally:
                        self._quantifier_depth -= 1

                # Implication
                if op == 'implies':
                    return self._translate_implies(expr)

                # Option unwrap: (unwrap opt) → union_payload_some(opt)
                if op == 'unwrap' and len(expr) == 2:
                    inner = self.translate_expr(expr[1])
                    if inner is None:
                        return None
                    payload_func_name = "union_payload_some"
                    if payload_func_name not in self.variables:
                        payload_func = z3.Function(payload_func_name, z3.IntSort(), z3.IntSort())
                        self.variables[payload_func_name] = payload_func
                    else:
                        payload_func = self.variables[payload_func_name]
                    return payload_func(inner)

                # list-contains: verifier-only predicate
                # (list-contains lst elem) => Exists idx: 0 <= idx < Length(seq) && seq[idx] == elem
                if op == 'list-contains' and len(expr) == 3:
                    return self._translate_list_contains(expr)

                # list-visited: verifier-only, and only in a @loop-invariant of a
                # for-each over its list, where the loop-invariant walk binds it
                # to the prefix visited so far (#247). Anywhere else it names
                # nothing, so it does not translate rather than being read as
                # some collection.
                if op == 'list-visited':
                    return None

                # all-triples-have-predicate expansion
                if op == 'all-triples-have-predicate':
                    if self.use_array_encoding:
                        return self._expand_all_triples_have_predicate(expr)
                    # Fall through to function call handling

                # String length
                if op == 'string-len':
                    if len(expr) >= 2:
                        arg = expr[1]
                        # Handle string literals directly - return actual length
                        if isinstance(arg, String):
                            return z3.IntVal(_byte_length(arg.value))

                        s = self.translate_expr(arg)
                        if s is None:
                            return None
                        func_name = "string_len"
                        if func_name not in self.variables:
                            func = z3.Function(func_name, z3.IntSort(), z3.IntSort())
                            self.variables[func_name] = func
                        else:
                            func = self.variables[func_name]
                        result = func(s)
                        # String length is always non-negative
                        self.constraints.append(result >= 0)
                        return result
                    return None

                # is-form - check if SExpr is a specific form type
                if op == 'is-form':
                    if len(expr) >= 3:
                        form_expr = self.translate_expr(expr[1])
                        # The second arg is a string literal for the form name
                        # Model as uninterpreted function: form_type(expr) == form_name_hash
                        if form_expr is None:
                            return None
                        func_name = "form_type"
                        if func_name not in self.variables:
                            func = z3.Function(func_name, z3.IntSort(), z3.IntSort())
                            self.variables[func_name] = func
                        else:
                            func = self.variables[func_name]
                        # Get form name and hash it for comparison
                        form_name = expr[2]
                        if isinstance(form_name, String):
                            name_hash = _str_hash(form_name.value)
                        else:
                            name_hash = 0
                        return func(form_expr) == z3.IntVal(name_hash)
                    return None

                # Pointer dereference - pass through to inner expression
                if op == 'deref':
                    if len(expr) >= 2:
                        return self.translate_expr(expr[1])
                    return None

                # nil constant
                if op == 'nil':
                    return z3.IntVal(0)  # nil is address 0

                # Quote form - (quote x) is equivalent to 'x
                if op == 'quote' and len(expr) >= 2:
                    inner = expr[1]
                    if isinstance(inner, Symbol):
                        # Treat as quoted enum variant
                        name = inner.name
                        if name in self.enum_values:
                            return z3.IntVal(self.enum_values[name])
                        # Try with quote prefix
                        quoted_name = f"'{name}"
                        if quoted_name in self.enum_values:
                            return z3.IntVal(self.enum_values[quoted_name])
                    # If not found in enums, return the translated inner expression.
                    # Whatever it looks like, it is data: an assignment or loop
                    # inside a quote is not executed, so it must not version
                    # anything.
                    was_quoted = self._in_quoted_form
                    self._in_quoted_form = True
                    try:
                        return self.translate_expr(inner)
                    finally:
                        self._in_quoted_form = was_quoted

                # Control flow - path sensitive analysis
                if op == 'if':
                    return self._translate_if(expr)

                if op == 'cond':
                    return self._translate_cond(expr)

                if op == 'match':
                    return self._translate_match(expr)

                # A cast to a sized integer or a range bounds its result (#265)
                if op == 'cast' and len(expr) >= 3:
                    return self._translate_cast(expr)

                # do block - value is the last expression
                if op == 'do' and len(expr) >= 2:
                    # Every statement is walked, not just the last. The value of
                    # a do is its final expression, but the ones before it are
                    # where the assignments live - skipping them meant a `set!`
                    # or a `list-set` in a do block never versioned anything.
                    # _translate_let has always walked its body this way.
                    return self._translate_sequence(expr.items[1:])

                # let binding - declare variables and translate body
                if op == 'let' and len(expr) >= 3:
                    return self._translate_let(expr)

                # A loop gives the variables it assigns a new value
                if op in ('while', 'for-each') and len(expr) >= 2:
                    return self._translate_loop(expr)

                if op == 'set!' and len(expr) >= 3:
                    return self._translate_assignment(expr)

                if op == 'list-set' and len(expr) >= 4:
                    return self._translate_list_set(expr)

                # Option and Result constructors, with the axioms `match` and a
                # postcondition read them by: union_tag(ctor(x)) is ctor's tag
                # and union_payload_<ctor>(ctor(x)) == x. (ok x) and (error e)
                # had none, so a function returning (ok result) could prove
                # nothing about the Delta inside its Result.
                if op in ('some', 'ok', 'error') and len(expr) == 2:
                    inner = self.translate_expr(expr[1])
                    if inner is None:
                        return None
                    result = self._translate_function_call(expr)
                    if result is not None:
                        self._assert_constructed(result, op, inner)
                    return result

                # (is-none x), (is-some x), (is-ok x), (is-error x) are the tag
                # test (== x (none)) already makes. Left as uninterpreted calls,
                # (is-none (none)) could be false, so no contract stated with
                # them - (== (is-none $result) (pred ...)) on an Option-returning
                # check - could ever be proven.
                if op in ('is-none', 'is-some', 'is-ok', 'is-error') and len(expr) == 2:
                    inner = self.translate_expr(expr[1])
                    if inner is not None and z3.is_int(inner):
                        if "union_tag" not in self.variables:
                            self.variables["union_tag"] = z3.Function(
                                "union_tag", z3.IntSort(), z3.IntSort())
                        return self.variables["union_tag"](inner) == z3.IntVal(
                            self.constructor_tag(op[len('is-'):]))

                if op == 'none' and len(expr) == 1:
                    result = self._translate_function_call(expr)
                    if result is not None:
                        self._assert_constructed(result, op, None)
                    return result

                # arena-alloc always returns non-nil pointer (runtime aborts on OOM)
                if op == 'arena-alloc':
                    alloc_var = z3.Int(f"_arena_alloc_{self._alloc_counter}")
                    self._alloc_counter += 1
                    self.constraints.append(alloc_var != z3.IntVal(0))
                    return alloc_var

                if op == 'union-new':
                    return self._translate_union_new(expr)

                # record-new produces a fresh abstract value
                # (record-new TypeName (field1 val1) ...) -> fresh Int constant
                if op == 'record-new':
                    self._record_new_counter += 1
                    return z3.Int(f"record_new_{self._record_new_counter}")

                # Handle potential user-defined function calls
                # This is a fallback for functions not handled above
                return self._translate_function_call(expr)

        return None

    def _translate_symbol(self, sym: Symbol) -> Optional[z3.ExprRef]:
        """Translate a symbol reference"""
        name = sym.name

        # Once the body has been walked, `variables` holds each name's final
        # version, and the pattern phases that run afterwards re-translate
        # expressions from anywhere in it. A name a loop or an assignment
        # replaced has no single value to give them - the filter that excluded
        # `target` did so before `(set! target 999)`, not after - so it is
        # refused rather than answered with the wrong one (issue #116).
        if self._prefer_initial_versions and name in self._pre_loop_variables:
            return self._pre_loop_variables[name]
        if (self._versions_frozen and name in self._pre_loop_variables
                and not (self._prefer_final_versions
                         and name in self._final_version_names)):
            return None

        # Quoted enum variant: 'Fizz -> IntVal(0)
        if name.startswith("'"):
            if name in self.enum_values:
                return z3.IntVal(self.enum_values[name])
            # Try without quote prefix
            variant = name[1:]
            if variant in self.enum_values:
                return z3.IntVal(self.enum_values[variant])

        # Special variable for postconditions
        if name == '$result':
            return self.variables.get('$result')

        # Boolean literals
        if name == 'true':
            return z3.BoolVal(True)
        if name == 'false':
            return z3.BoolVal(False)
        if name == 'nil':
            return z3.IntVal(0)

        # Check imported constants
        if name in self.imported_defs.constants:
            const = self.imported_defs.constants[name]
            if isinstance(const.value, (int, float)):
                if isinstance(const.value, float):
                    return z3.RealVal(const.value)
                return z3.IntVal(int(const.value))
            elif isinstance(const.value, str):
                # For string constants, use a hash as a unique identifier
                return z3.IntVal(_str_hash(const.value))
            # If value is a symbol name, try to look it up
            elif const.value is not None:
                return z3.IntVal(_str_hash(str(const.value)))

        # Shorthand dot notation: t.field -> (. t field)
        if '.' in name and not name.startswith('.'):
            parts = name.split('.', 1)
            obj_name, field_name = parts
            # Get the object variable
            obj = self._translate_symbol(Symbol(obj_name))
            if obj is None:
                return None
            # Translate as field access using the same logic as _translate_field_access
            return self._translate_field_for_obj(obj, field_name)

        # Look up in variables
        if name in self.variables:
            bound = self.variables[name]
            # A function declaration is not a value. `variables` holds user
            # bindings and the verifier's own helpers in one namespace, so a
            # name may have been claimed for an accessor since the binding was
            # made. Handing that back leaves Z3 a declaration where a term
            # belongs, which raises rather than answering.
            if isinstance(bound, z3.FuncDeclRef):
                return None
            return bound

        # Try to look up type and create variable
        typ = self.type_env.lookup_var(name)
        if typ:
            return self.declare_variable(name, typ)

        # Check enum values for bare (unquoted) enum variants
        if name in self.enum_values:
            return z3.IntVal(self.enum_values[name])

        return None

    def _is_union_constructor_form(self, expr: SExpr) -> Optional[Tuple[str, Optional[SExpr]]]:
        """Check if expression is a union constructor like (none) or (some x).

        Returns:
            (constructor_name, payload_or_None) if it's a constructor, else None
        """
        if not isinstance(expr, SList) or len(expr) < 1:
            return None
        head = expr[0]
        if not isinstance(head, Symbol):
            return None
        constructors = {'none', 'some', 'ok', 'error'}
        if head.name not in constructors:
            return None
        payload = expr[1] if len(expr) >= 2 else None
        return (head.name, payload)

    def _try_translate_union_comparison(self, expr: SList) -> Optional[z3.BoolRef]:
        """Try to translate comparison with union constructor.

        Patterns:
        - (== var (none)) → union_tag(var) == none_idx
        - (== var (some x)) → union_tag(var) == some_idx AND payload == x
        - (!= var (none)) → union_tag(var) != none_idx
        """
        op = expr[0].name if isinstance(expr[0], Symbol) else None
        left_expr = expr[1]
        right_expr = expr[2]

        # Check if either side is a union constructor
        left_ctor = self._is_union_constructor_form(left_expr)
        right_ctor = self._is_union_constructor_form(right_expr)

        if left_ctor is None and right_ctor is None:
            return None  # Not a union constructor comparison

        # Normalize: put constructor on right, variable on left
        if left_ctor is not None:
            var_expr, (ctor_name, payload) = right_expr, left_ctor
        else:
            var_expr, (ctor_name, payload) = left_expr, right_ctor

        # Translate the variable
        var_z3 = self.translate_expr(var_expr)
        if var_z3 is None:
            return None

        # Get or create union_tag function
        tag_func_name = "union_tag"
        if tag_func_name not in self.variables:
            tag_func = z3.Function(tag_func_name, z3.IntSort(), z3.IntSort())
            self.variables[tag_func_name] = tag_func
        else:
            tag_func = self.variables[tag_func_name]

        # Get tag index
        tag_idx = self.enum_values.get(
            ctor_name,
            self.enum_values.get(f"'{ctor_name}", hash(ctor_name) % 256)
        )

        # Build comparison
        tag_cmp = tag_func(var_z3) == z3.IntVal(tag_idx)
        if op == '!=':
            tag_cmp = tag_func(var_z3) != z3.IntVal(tag_idx)

        # For constructors with payload, also compare payload
        if payload is not None and op == '==':
            payload_z3 = self.translate_expr(payload)
            if payload_z3 is not None:
                payload_func_name = f"union_payload_{ctor_name}"
                if payload_func_name not in self.variables:
                    payload_func = z3.Function(payload_func_name, z3.IntSort(), z3.IntSort())
                    self.variables[payload_func_name] = payload_func
                else:
                    payload_func = self.variables[payload_func_name]
                return z3.And(tag_cmp, payload_func(var_z3) == payload_z3)

        return tag_cmp

    def _translate_comparison(self, expr: SList) -> Optional[z3.BoolRef]:
        """Translate comparison expression"""
        if len(expr) < 3:
            return None

        op = expr[0].name if isinstance(expr[0], Symbol) else None

        # Check for union constructor comparison: (== var (none)) or (== (some x) var)
        if op in ('==', '!='):
            result = self._try_translate_union_comparison(expr)
            if result is not None:
                return result

        left = self.translate_expr(expr[1])
        right = self.translate_expr(expr[2])

        if left is None or right is None:
            return None

        # For equality/inequality, handle sort mismatches gracefully
        if op in ('==', '!='):
            left_is_bool = z3.is_bool(left)
            right_is_bool = z3.is_bool(right)

            # If sorts match, direct comparison works
            if left_is_bool == right_is_bool:
                return left == right if op == '==' else left != right

            # Sort mismatch: coerce Int to Bool (non-zero = true)
            if left_is_bool and not right_is_bool:
                right = right != 0
            elif right_is_bool and not left_is_bool:
                left = left != 0

            return left == right if op == '==' else left != right

        # Arithmetic comparisons require matching numeric sorts
        if op == '>':
            return left > right
        if op == '<':
            return left < right
        if op == '>=':
            return left >= right
        if op == '<=':
            return left <= right

        return None

    def _translate_arithmetic(self, expr: SList) -> Optional[z3.ArithRef]:
        """Translate arithmetic expression.

        Every operand counts, folded from the left as the transpiler emits
        it: (- a b c) is a - b - c, (/ a b c) is a / b / c (#348).
        """
        if len(expr) < 3:
            return None

        op = expr[0].name if isinstance(expr[0], Symbol) else None
        if op not in ('+', '-', '*', '/', '%'):
            return None

        operands = [self.translate_expr(e) for e in expr.items[1:]]
        if any(o is None for o in operands):
            return None

        result = operands[0]
        for right in operands[1:]:
            if op == '+':
                result = result + right
            elif op == '-':
                result = result - right
            elif op == '*':
                result = result * right
            else:
                # Each divisor must be non-zero for the expression to be defined
                if isinstance(right, z3.ArithRef):
                    self.add_definedness_constraint(right != 0, expr)
                result = result / right if op == '/' else result % right
        return result

    def _translate_min_max(self, expr: SList) -> Optional[z3.ExprRef]:
        """Translate (min a b ...) / (max a b ...).

        Every operand counts, folded from the left as the transpiler emits
        it: (min a b c) is (min (min a b) c), and each step is the C ternary
        x < y ? x : y (#349). The transpiler emits these ahead of any
        function lookup, so they are never calls.
        """
        if len(expr) < 3:
            return None

        op = expr[0].name if isinstance(expr[0], Symbol) else None
        if op not in ('min', 'max'):
            return None

        # Each operand is translated once, as it is evaluated once
        operands = [self.translate_expr(e) for e in expr.items[1:]]
        if any(o is None or not z3.is_arith(o) for o in operands):
            return None

        result = operands[0]
        for right in operands[1:]:
            keep = result < right if op == 'min' else result > right
            result = z3.If(keep, result, right)
        return result

    def _translate_boolean(self, expr: SList) -> Optional[z3.BoolRef]:
        """Translate boolean expression"""
        op = expr[0].name if isinstance(expr[0], Symbol) else None

        if op == 'not' and len(expr) >= 2:
            arg = self._as_bool(self.translate_expr(expr[1]))
            if arg is not None:
                return z3.Not(arg)
            return None

        if op in ('and', 'or') and len(expr) >= 3:
            # Short-circuit: an operand is evaluated only when every one
            # before it left the result open - true for `and`, false for `or` -
            # so a call in it is recorded as running only there.
            args: List[Optional[z3.BoolRef]] = []
            for e in expr.items[1:]:
                known = [a for a in args if a is not None]
                path = None if len(known) != len(args) else (
                    z3.BoolVal(True) if not known
                    else z3.And(*known) if op == 'and' else z3.Not(z3.Or(*known)))
                with self._on_path(path):
                    args.append(self._as_bool(self.translate_expr(e)))
            if all(a is not None for a in args):
                return z3.And(*args) if op == 'and' else z3.Or(*args)
            return None

        return None

    def _translate_field_access(self, expr: SList) -> Optional[z3.ExprRef]:
        """Translate field access (. obj field)"""
        if len(expr) < 3:
            return None

        # Model as uninterpreted function: field(obj)
        obj = self.translate_expr(expr[1])
        field_name = expr[2].name if isinstance(expr[2], Symbol) else None

        if obj is None or field_name is None:
            return None

        return self._translate_field_for_obj(obj, field_name)

    def is_list_literal(self, expr: SExpr) -> bool:
        """`(list T e1 ... en)`, unless the program defines a function `list`."""
        if not (isinstance(expr, SList) and len(expr) >= 2 and isinstance(expr[0], Symbol)
                and expr[0].name == 'list'):
            return False
        registry = self.function_registry
        if registry is not None and 'list' in registry.functions:
            return False
        return self.imported_defs is None or 'list' not in self.imported_defs.functions

    def _translate_list_literal(self, expr: SList) -> z3.ExprRef:
        """A list literal: a handle of its own, the same for every phase.

        Nothing is said of it here. Its length is its element count only
        until something pushes to it, and a literal bound to a name can be
        pushed to through that name or any alias - so the length is stated
        only where the literal is the value itself, with nothing after it
        (list_literal_length, used by the record-field facts and the walk).
        """
        handle = self._list_literals.get(id(expr))
        if handle is None:
            handle = z3.FreshConst(z3.IntSort(), 'list_literal')
            self._list_literals[id(expr)] = handle
        return handle

    def list_literal_length(self, expr: SList, handle: z3.ExprRef) -> Optional[z3.BoolRef]:
        """`field_len(handle) == n` for the literal `expr`, or None if the slot is taken."""
        func = self.variables.get('field_len')
        if func is None:
            func = z3.Function('field_len', z3.IntSort(), z3.IntSort())
            self.variables['field_len'] = func
        # A binding named field_len holds the slot (see field_len_term).
        if not (isinstance(func, z3.FuncDeclRef) and func.arity() == 1):
            return None
        return func(handle) == z3.IntVal(len(expr) - 2)

    def _translate_field_for_obj(self, obj: z3.ExprRef, field_name: str) -> z3.ExprRef:
        """Translate field access given an already-translated object and field name.

        Handles nested field access: if field_name contains dots (e.g., "ctx.formula-counter"),
        this recursively chains field accessors: field_formula-counter(field_ctx(obj))
        """
        # Handle nested field names by recursively chaining field accessors
        if '.' in field_name:
            first_dot = field_name.index('.')
            first_field = field_name[:first_dot]
            remaining = field_name[first_dot + 1:]
            # Get intermediate object by accessing first field
            intermediate = self._translate_field_for_obj(obj, first_field)
            # Recursively access remaining fields
            return self._translate_field_for_obj(intermediate, remaining)

        access = self.field_accessor(field_name)(obj)
        size = self.field_enum_size(field_name)
        if size is not None and access.sort() == z3.IntSort():
            # Stated about this read, once: the accessor is shared by every
            # record declaring the field, and each of them declares it as this
            # enum (field_enum_size).
            seen = self.__dict__.setdefault('_enum_bounded_reads', set())
            if access.get_id() not in seen:
                seen.add(access.get_id())
                self.constraints.append(z3.And(access >= 0, access < size))
        return access

    def field_enum_size(self, field_name: str) -> Optional[int]:
        """The variant count of the enum every declared record gives `field_name`.

        None unless at least one record declares the field and all of them
        declare it as the same enum - accessors are named by field alone, so a
        bound is only sound if it holds for every record that has the field.
        """
        cache = self.__dict__.setdefault('_field_enum_sizes', {})
        if field_name in cache:
            return cache[field_name]
        sizes = set()
        enums = set()
        declared = False
        for typ in list(self.type_env.type_registry.values()) + list(self.imported_defs.types.values()):
            if isinstance(typ, RecordType) and field_name in typ.fields:
                declared = True
                field_type = typ.fields[field_name]
                size = self.enum_size(field_type)
                sizes.add(size)
                if size is not None:
                    enums.add(getattr(field_type, 'name', None))
        result = None
        if declared and len(sizes) == 1 and None not in sizes and len(enums) == 1:
            result = next(iter(sizes))
        cache[field_name] = result
        return result

    def field_sort(self, field_name: str) -> Optional[z3.SortRef]:
        """The sort every declared record gives `field_name`, or None.

        Accessors are named by field alone, since the object's record type is
        not known where a field is read, so the sort can only come from the
        declarations if they agree. None when no record declares the field,
        when one declares it at an unresolved type, or when two declare it at
        different sorts.
        """
        cache = self.__dict__.setdefault('_field_sorts', {})
        if field_name in cache:
            return cache[field_name]
        sorts: List[z3.SortRef] = []
        unresolved = False
        for typ in list(self.type_env.type_registry.values()) + list(self.imported_defs.types.values()):
            if isinstance(typ, RecordType) and field_name in typ.fields:
                sort = self._sort_of_type(typ.fields[field_name])
                if sort is None:
                    unresolved = True
                elif not any(sort == s for s in sorts):
                    sorts.append(sort)
        result = sorts[0] if len(sorts) == 1 and not unresolved else None
        cache[field_name] = result
        return result

    def field_accessor(self, field_name: str) -> z3.FuncDeclRef:
        """The accessor function for a single (undotted) field name.

        Its range is the field's declared sort (#246): read as an Int, a Bool
        field could not be the operand of `not`, or the test of a filter, and a
        Float one could never equal 0.5. A field no record declares, or that
        records declare at different sorts, keeps the old guess from its name.
        An accessor that is not Int-ranged is suffixed `:<sort>`, as
        union_payload_accessor does, so it never meets an Int-ranged `field_x`
        some other site built by hand.
        """
        func_name = f"field_{field_name}"
        return_sort = self.field_sort(field_name)
        if return_sort is None:
            is_bool_field = field_name.startswith('is-') or field_name.startswith('has-') or field_name in ('open', 'closed', 'valid', 'enabled', 'active')
            return_sort = z3.BoolSort() if is_bool_field else z3.IntSort()
        if return_sort != z3.IntSort():
            func_name = f"{func_name}:{return_sort}"

        func = self.variables.get(func_name)
        if func is not None and not isinstance(func, z3.FuncDeclRef):
            # The name is taken by a user binding - `variables` holds user
            # variables and the verifier's own accessors in one namespace, so a
            # local called `field_x` sits exactly where this wants to be.
            # Calling it raises and takes the whole file down, so the accessor
            # moves aside to a name no SLOP identifier can spell. Derived the
            # same way every time, so every phase asking about this field gets
            # the same function. Same reasoning as field_len_term above.
            func_name = f"{func_name}!accessor"
            func = self.variables.get(func_name)
        if not isinstance(func, z3.FuncDeclRef):
            func = z3.Function(func_name, z3.IntSort(), return_sort)
            self.variables[func_name] = func
        return func

    @staticmethod
    def _as_bool(term: Optional[z3.ExprRef]) -> Optional[z3.BoolRef]:
        """A condition as a Bool term, or None if it is not one.

        The checker only lets a Bool reach `not`, `and`, `or` and `implies`, so
        an Int-sorted term there is a Bool this model holds as an Int - a call
        to a Bool function, a field nothing declares. It reads as nonzero, as
        `if`, `cond` and `(== x true)` already read it. Before, the whole
        contract became untranslatable (#250).
        """
        if term is None:
            return None
        if z3.is_bool(term):
            return term
        if z3.is_int(term):
            return term != 0
        return None

    def _translate_if(self, expr: SList) -> Optional[z3.ExprRef]:
        """Translate if expression to Z3 If()"""
        # (if cond then else). More operands than that is a compile error
        # (#233); translating the first three would prove the wrong program.
        if len(expr) < 3 or len(expr) > 4:
            return None

        cond = self.translate_expr(expr[1])
        # Coerce non-boolean conditions to boolean (non-zero = true)
        if cond is not None and not z3.is_bool(cond):
            cond = cond != 0
        # Each arm is translated on its own branch, so a call in it is recorded
        # as running only there. An untranslatable test leaves both arms
        # unrecorded, but they are still translated: their bindings are
        # declared there.
        with self._on_path(cond):
            then_expr = self.translate_expr(expr[2])

        if cond is None or then_expr is None:
            return None

        # else is optional, defaults to 0
        if len(expr) > 3:
            with self._on_path(z3.Not(cond)):
                else_expr = self.translate_expr(expr[3])
            if else_expr is None:
                return None
        else:
            # Default else to 0 (Unit)
            else_expr = z3.IntVal(0)

        return z3.If(cond, then_expr, else_expr)

    def _translate_cond(self, expr: SList) -> Optional[z3.ExprRef]:
        """Translate cond expression to nested Z3 If()"""
        # (cond (test1 e1) (test2 e2) (else default))
        # -> If(test1, e1, If(test2, e2, default))
        if len(expr) < 2:
            return None

        clauses = [clause for clause in expr.items[1:]
                   if isinstance(clause, SList) and len(clause) >= 2]
        if not clauses:
            return None

        # Every test once, in order, before any body: the branch each body is
        # translated on is built from the very terms the If chain tests, and a
        # test translated twice could mint two different fresh constants.
        tests: List[Optional[z3.BoolRef]] = []
        for position, clause in enumerate(clauses):
            first = clause[0]
            if isinstance(first, Symbol) and first.name == 'else':
                # An else before the last clause hides every clause after it;
                # nothing here would read them in the right order.
                if position != len(clauses) - 1:
                    return None
                tests.append(None)
                continue
            # Regular clause: (test body...). A test is evaluated only when
            # every earlier one failed.
            with self._on_path(z3.Not(z3.Or(*tests)) if tests else z3.BoolVal(True)):
                test = self.translate_expr(first)
            if test is None:
                return None
            # Coerce non-boolean test conditions to boolean (non-zero = true)
            if not z3.is_bool(test):
                test = test != 0
            tests.append(test)

        result: Optional[z3.ExprRef] = None
        # Process clauses in reverse order to build nested If
        for position in reversed(range(len(clauses))):
            clause = clauses[position]
            test = tests[position]
            earlier = tests[:position]
            none_earlier = z3.Not(z3.Or(*earlier)) if earlier else z3.BoolVal(True)
            # A clause runs when its test holds and no earlier one did; the
            # else clause when none did.
            path = none_earlier if test is None else z3.And(test, none_earlier)
            # Every form of the clause runs, and the last is its value (#229).
            # Translating only the first read `(c (set! x 1) 2)` as `(set! x 1)`.
            with self._on_path(path):
                body = self._translate_sequence(clause.items[1:])
            # A clause that does not translate cannot be left out: the clause
            # before it would become the default, and the If chain would claim
            # that clause's value where this one's runs.
            if body is None:
                return None
            if result is None:
                # The last clause is the default: an else, or (a clause without
                # one) the last test's body.
                result = body
            else:
                result = z3.If(test, body, result)

        return result

    def _translate_let(self, expr: SList) -> Optional[z3.ExprRef]:
        """Translate let binding: (let ((var1 val1) (var2 val2)...) body...)
        or (let (((mut var1) val1)...) body...) or (let ((mut var1 val1)...) body...)

        Declares bound variables and translates the body.
        The value of a let is the last expression in the body.
        """
        if len(expr) < 3:
            return None

        bindings = expr[1]
        if not isinstance(bindings, SList):
            return None

        # What each shadowing binding covers up, to be put back when the body
        # ends. A binding that shadows nothing is left in place: the phases that
        # run after the body re-translate expressions from inside it and read
        # its locals out of `variables`.
        shadowed: List[Tuple[str, Any, Any, Any]] = []

        # Process bindings - declare each variable
        for binding in bindings.items:
            if isinstance(binding, SList) and len(binding) >= 2:
                var_name = None
                init_value = None

                first = binding[0]
                if isinstance(first, Symbol):
                    if first.name == 'mut' and len(binding) >= 3:
                        # Pattern: (mut var value) - the SLOP pattern for mutable bindings
                        var_name = binding[1].name if isinstance(binding[1], Symbol) else None
                        init_value = binding[2]
                    else:
                        # Pattern: (var value) - immutable binding
                        var_name = first.name
                        init_value = binding[1]
                elif isinstance(first, SList) and len(first) >= 2:
                    # Pattern: ((mut var) value) - alternative mutable pattern
                    if isinstance(first[0], Symbol) and first[0].name == 'mut':
                        var_name = first[1].name if isinstance(first[1], Symbol) else None
                    init_value = binding[1]

                if var_name and init_value is not None:
                    # A new binding of the name, whatever the old one was: the
                    # type it was declared with and the version it held before
                    # any assignment both belong to that other binding. Keeping
                    # them re-states an outer parameter's bounds on this local,
                    # which can make the context contradictory (#118).
                    key = (id(binding), var_name)
                    outer = self.variables.get(var_name)
                    # `outer is not None` alone would call this binding a
                    # shadowing one on a *re-translation*: a binding that shadows
                    # nothing is deliberately left in `variables` when its scope
                    # ends, so the second walk over the same tree finds it there.
                    # It is only shadowing if what is there belongs to someone
                    # else.
                    shadowing = outer is not None and outer is not self._let_versions.get(key)
                    if shadowing and self._assigns_name(init_value, var_name):
                        # The initializer assigns the very name it is about to
                        # shadow. Whatever that did to the outer binding happens
                        # before this one exists, and separating the two needs a
                        # program point this has no way to place - so the name
                        # keeps one constant, as it did before, rather than the
                        # rename quietly losing the assignment.
                        shadowing = False
                    if shadowing:
                        self._let_shadowing.add(key)
                        shadowed.append((var_name, outer,
                                         self._declared_types.get(var_name),
                                         self._pre_loop_variables.get(var_name),
                                         key))
                    self._declared_types.pop(var_name, None)
                    self._pre_loop_variables.pop(var_name, None)
                    # Translate initial value, while the name still means
                    # whatever it meant outside: `(let ((x (+ x 1))) ...)` reads
                    # the outer x.
                    init_z3 = self.translate_expr(init_value)
                    # A binding that shadows one already in scope needs a
                    # constant of its own. Sharing `z3.Int(name)` with the outer
                    # binding makes this initializer a claim about *that* value -
                    # so `(let ((x 1)) x)` in a function taking a parameter x
                    # asserted the parameter is 1, and any contract saying so
                    # verified (#118). Keyed by the binding node, so a phase
                    # re-translating the same tree gets the same constant.
                    fresh = shadowing
                    # Whether the constant this binding gets is its own, rather
                    # than one it shares with the binding it fails to shadow.
                    own_constant = fresh or outer is None or outer is self._let_versions.get(key)
                    records = (own_constant and self._recording()
                               and not self._contains_return([init_value]))
                    if init_z3 is not None:
                        # Declare variable with same sort as initial value
                        if z3.is_bool(init_z3):
                            var = (self._shadow_constant(key, var_name, z3.BoolSort())
                                   if fresh else z3.Bool(var_name))
                        elif z3.is_real(init_z3):
                            var = (self._shadow_constant(key, var_name, z3.RealSort())
                                   if fresh else z3.Real(var_name))
                        else:
                            var = (self._shadow_constant(key, var_name, z3.IntSort())
                                   if fresh else z3.Int(var_name))
                        self.variables[var_name] = var
                        # Add constraint that variable equals initial value
                        self.constraints.append(var == init_z3)
                        # The same equality for Phase 12, which asserts it on
                        # every path: it defines this binding's own constant,
                        # so it says nothing where the binding does not exist.
                        # Only when the constant is the binding's own, and the
                        # initializer cannot leave the function first.
                        if records:
                            self._binding_facts.append(var == init_z3)
                    else:
                        # Can't translate init value - just declare as Int
                        self.variables[var_name] = (
                            self._shadow_constant(key, var_name, z3.IntSort())
                            if fresh else z3.Int(var_name))
                    # Recorded whether or not it is shadowing, so a second walk
                    # over the same tree can tell that this variable is this
                    # binding's own.
                    self._let_versions[key] = self.variables[var_name]
                    if records and self._on_binding is not None:
                        # The hook reads the initializer's arguments, so it
                        # sees the scope the initializer did: the name still
                        # means the outer binding - `(let ((x (make-triple
                        # arena s x o))) ...)` passes the outer x.
                        inner = self.variables[var_name]
                        if outer is None:
                            del self.variables[var_name]
                        else:
                            self.variables[var_name] = outer
                        try:
                            self._on_binding(var_name, init_value, inner, self._binding_facts)
                        finally:
                            self.variables[var_name] = inner

        # Translate body expressions - value is the last one
        body_exprs = expr.items[2:]
        if not body_exprs:
            return None

        result = self._translate_sequence(body_exprs)

        # The names this scope covered up mean what they meant again - and only
        # that. An assignment or a loop inside the scope may have given the
        # *local* a pre-loop entry or a declared type of its own; leaving those
        # behind would have `initial_versions()` read the local's starting value
        # for code that runs after the scope.
        for var_name, outer, declared, pre_loop, key in reversed(shadowed):
            current = self.variables.get(var_name)
            if current is not None:
                self._let_final[key] = current
                if current is not self._let_versions.get(key):
                    self._let_assigned.add(key)
            self.variables[var_name] = outer
            if declared is None:
                self._declared_types.pop(var_name, None)
            else:
                self._declared_types[var_name] = declared
            if pre_loop is None:
                self._pre_loop_variables.pop(var_name, None)
            else:
                self._pre_loop_variables[var_name] = pre_loop

        return result

    @contextmanager
    def binding_in_scope(self, binding, name: str, final: bool = False,
                         after_assignment: bool = False):
        """Read `name` as this binding meant it, for the length of the block.

        For a pass that re-derives what a binding was given long after its scope
        ended - `variables` holds whichever binding of the name is in scope where
        that pass happens to be looking, which for a shadowing binding is the one
        it shadowed (#118).

        `final` picks the value the name held where the scope *ended*, after any
        `set!` inside it, rather than what the binding was initialised to. A pass
        deriving what the binding was given wants the other.

        `after_assignment` says the reader is past a `set!` to this name. The
        binding then has more than one value and this pass has no program points
        fine enough to say which, so the name is marked versioned and the guards
        that already refuse a name in that state take over (#116's machinery).
        """
        key = (id(binding), name)
        if final:
            # Only a shadowing binding records one, and only that case needs
            # moving: for anything else `variables` already holds the right
            # version - the one a loop or an assignment left behind, which is
            # exactly what a pass over the whole scope should read.
            own = self._let_final.get(key)
        else:
            own = self._let_versions.get(key)
        if own is None:
            yield
            return
        had = name in self.variables
        outer = self.variables.get(name)
        # If something assigned this binding inside its own scope, the name has
        # more than one value there and nothing here can say which one a given
        # expression saw. Marking it versioned puts it behind the guards that
        # already refuse a name in that state - the same ones a loop's
        # reassignment goes behind (#116).
        assigned = after_assignment and key in self._let_assigned
        had_pre_loop = name in self._pre_loop_variables
        outer_pre_loop = self._pre_loop_variables.get(name)
        self.variables[name] = own
        # The outer binding's version marker goes with it. Leaving it would have
        # the frozen-version check refuse a perfectly ordinary reference to the
        # *inner* binding, which nothing assigned.
        # Only a shadowing binding has a scope to replay, and only for one is
        # the outer binding's version marker about a different value. For any
        # other binding the marker is its own and must stay.
        shadowing = key in self._let_shadowing
        touched_marker = shadowing
        if shadowing:
            if assigned:
                self._pre_loop_variables[name] = self._let_versions.get(key, own)
            else:
                # Nothing assigned this binding, so the name has one value here
                # and the outer binding's marker does not describe it. Leaving
                # it would have the frozen-version check refuse a perfectly
                # ordinary reference to the inner binding.
                self._pre_loop_variables.pop(name, None)
        try:
            yield
        finally:
            if had:
                self.variables[name] = outer
            else:
                self.variables.pop(name, None)
            # Only if entering touched it; otherwise something inside the
            # block owns whatever is there now.
            if touched_marker:
                if had_pre_loop:
                    self._pre_loop_variables[name] = outer_pre_loop
                else:
                    self._pre_loop_variables.pop(name, None)

    def binding_constant(self, binding, name: str):
        """The constant a particular `let` binding of `name` was given.

        A binding that shadows one already in scope has a constant of its own,
        so a phase re-deriving what it was initialised to has to attach that to
        the right one - `variables` holds whichever binding of the name is in
        scope where the phase happens to be looking (#118).

        A binding the translation never reached has none, and gets None rather
        than whatever else the name means: the parameter it shadows, say, which
        a fact about the binding would then constrain.
        """
        return self._let_versions.get((id(binding), name))

    def _assigns_name(self, expr, name: str) -> bool:
        """Whether anything under `expr` assigns the `name` bound *here*.

        A nested binding of the same name is a different variable, so an
        assignment under it is not to this one - and treating it as one would
        give up the rename for a binding that never touches the outer value.
        """
        if not isinstance(expr, SList) or not expr.items:
            return False
        head = expr[0]
        if isinstance(head, Symbol):
            if head.name in ('fn', 'quote'):
                # A callback's assignments are its own; a quoted form is data.
                return False
            if head.name == 'set!' and len(expr) >= 3:
                target = expr[1]
                if isinstance(target, Symbol) and target.name == name:
                    return True
                return self._assigns_name(expr[2], name)
            if head.name in ('let', 'let*') and len(expr) >= 3 and isinstance(expr[1], SList):
                rebinds = False
                for binding in expr[1].items:
                    if not (isinstance(binding, SList) and len(binding) >= 2):
                        continue
                    # Only until the name is rebound: after that an assignment
                    # in a later initializer targets the new binding.
                    if not rebinds:
                        for item in binding.items[1:]:
                            if self._assigns_name(item, name):
                                return True
                    if self._bound_name(binding) == name:
                        rebinds = True
                if rebinds:
                    return False
                return any(self._assigns_name(item, name) for item in expr.items[2:])
            if (head.name == 'for-each' and len(expr) >= 2
                    and isinstance(expr[1], SList) and expr[1].items
                    and isinstance(expr[1][0], Symbol)
                    and expr[1][0].name == name):
                return False
        return any(self._assigns_name(item, name) for item in expr.items)

    @staticmethod
    def _bound_name(binding) -> Optional[str]:
        """The name a `let` binding introduces, across the three spellings."""
        head = binding[0]
        if isinstance(head, Symbol):
            target = binding[1] if head.name == 'mut' and len(binding) >= 3 else head
        elif isinstance(head, SList) and len(head) >= 2:
            if not (isinstance(head[0], Symbol) and head[0].name == 'mut'):
                return None
            target = head[1]
        else:
            return None
        return target.name if isinstance(target, Symbol) else None

    def _shadow_constant(self, key, name: str, sort) -> z3.ExprRef:
        """A constant of this binding's own, stable across re-translations."""
        existing = self._let_versions.get(key)
        if existing is not None and existing.sort() == sort:
            return existing
        # Fresh rather than a name of our own construction: `x_shadow_1` is a
        # legal SLOP identifier, and colliding with a binding of that name would
        # tie the two together - the very thing this is here to prevent.
        if sort == z3.BoolSort():
            fresh = z3.FreshBool(f"{name}_shadowed")
        elif sort == z3.RealSort():
            fresh = z3.FreshReal(f"{name}_shadowed")
        else:
            fresh = z3.FreshInt(f"{name}_shadowed")
        self._let_versions[key] = fresh
        return fresh

    def _translate_loop(self, expr: SList) -> Optional[z3.ExprRef]:
        """Give the variables a loop assigns a value of their own after it.

        One Z3 constant per name cannot hold both what a counter started at and
        what it ended at. `(let ((mut i 0)) (while (< i 10) (set! i (+ i 1))) i)`
        asserted i == 0 and, from the loop's exit, not(i < 10) - a contradiction,
        which discharges every contract on the function (issue #116).

        So the assigned names are re-bound to fresh constants here, at the point
        in the body where the loop runs. Reads before the loop keep the old
        constant, reads after see the new one, and the exit condition is stated
        about the new one because that is what it constrains.

        Nothing is claimed about what the loop computed, with one exception: a
        counter every assignment moves the same way keeps its direction. A body
        that only ever does `(set! i (+ i k))` for non-negative k cannot lower i,
        however many times it runs - including none - so i_after >= i_before.
        """
        if self._in_quoted_form:
            return None
        if self._in_loop_body:
            # The enclosing loop's havoc already covered everything this one
            # assigns; versioning again would replace those constants.
            return None
        loop_id = id(expr)
        unconditional = loop_id in self._unconditional_loops
        body_items = expr.items[2:]

        assigned: Dict[str, List['SExpr']] = {}
        self._collect_assignments(body_items, assigned)

        # The condition as it reads on entry. If it is false there the body
        # never runs, and every name it assigns keeps the value it came in with.
        entry_condition = None
        if is_form(expr, 'while') and len(expr) >= 2:
            entry_condition = self.translate_expr(expr[1])
            if entry_condition is not None and not z3.is_bool(entry_condition):
                entry_condition = None
        elif is_form(expr, 'for-each') and len(expr) >= 2:
            # The same idea for a collection loop: no elements, no iterations.
            binder = expr[1]
            collection = binder[1] if isinstance(binder, SList) and len(binder) >= 2 else None
            if collection is not None:
                length = self._collection_length_term(collection)
                if length is not None:
                    entry_condition = length > 0

        for name, values in assigned.items():
            before = self.variables.get(name)
            if before is None or not z3.is_expr(before):
                continue
            self._pre_loop_variables.setdefault(name, before)
            key = (loop_id, name)
            after = self._loop_versions.get(key)
            if after is None:
                # Fresh rather than a name of our own construction:
                # `i_after_loop_1` is a legal SLOP identifier, and colliding
                # with a parameter of that name would tie the loop's result to
                # an unrelated input.
                prefix = f"{name}_after_loop"
                if z3.is_bool(before):
                    after = z3.FreshBool(prefix)
                elif z3.is_real(before):
                    after = z3.FreshReal(prefix)
                else:
                    after = z3.FreshInt(prefix)
                self._loop_versions[key] = after
                self._apply_declared_bounds(name, after)
                if unconditional:
                    direction = self._assignment_direction(name, values)
                    if direction > 0:
                        self.constraints.append(after >= before)
                    elif direction < 0:
                        self.constraints.append(after <= before)
                if entry_condition is not None:
                    self.constraints.append(
                        z3.Implies(z3.Not(entry_condition), after == before))
            self.variables[name] = after

        # The exit condition constrains the post-loop values, so it is stated
        # here rather than by a later pass that would not know which version of
        # each name a given loop ended with.
        # A `break` in this loop, or a `return` anywhere in it, can leave with
        # the condition still true - so the exit rule does not apply. Neither
        # changes the direction a counter moves, which is kept.
        exits_early = (self._contains_own_break(body_items)
                       or self._contains_return(body_items))

        if unconditional and not exits_early and is_form(expr, 'while') and len(expr) >= 2:
            cond_z3 = self.translate_expr(expr[1])
            if cond_z3 is not None and z3.is_bool(cond_z3):
                self.constraints.append(z3.Not(cond_z3))
        self.versioned_loops.add(loop_id)
        self.loop_exit_scopes.setdefault(loop_id, {
            n: v for n, v in self.variables.items()
            if z3.is_expr(v) and not isinstance(v, z3.FuncDeclRef)})

        # The body still gets walked so its inner bindings are declared, but its
        # assignments have already been accounted for by the havoc above and
        # must not version anything again.
        was_in_loop = self._in_loop_body
        self._in_loop_body = True
        try:
            for item in body_items:
                self.translate_expr(item)
        finally:
            self._in_loop_body = was_in_loop
        return None

    def note_body(self, body: 'SExpr') -> None:
        """Record which loops in `body` run unconditionally.

        A loop inside an `if` arm may not run at all, so its exit condition and
        the direction of its counters say nothing about the state afterwards.
        Only a loop on the body's own statement path can contribute those.
        """
        node = body
        while True:
            if is_form(node, 'let') and len(node) >= 3:
                statements = node.items[2:]
            elif is_form(node, 'do') and len(node) >= 2:
                statements = node.items[1:]
            else:
                statements = [node]
            for statement in statements:
                self._note_statement(statement)
            if len(statements) <= 1 and statements and statements[0] is node:
                return
            node = statements[-1]

    def _note_statement(self, statement: 'SExpr') -> None:
        """Mark one statement, and anything a plain block wraps.

        A `do` or a `let` in statement position runs whenever its enclosing
        block does, so a loop inside one is as unconditional as a bare one.
        """
        if is_form(statement, 'while') or is_form(statement, 'for-each'):
            self._unconditional_loops.add(id(statement))
        elif is_form(statement, 'set!'):
            self._unconditional_assignments.add(id(statement))
        elif is_form(statement, 'do') and len(statement) >= 2:
            for inner in statement.items[1:]:
                self._note_statement(inner)
        elif is_form(statement, 'let') and len(statement) >= 3:
            for inner in statement.items[2:]:
                self._note_statement(inner)

    @contextmanager
    def initial_versions(self):
        """Read every name as it stood before any loop or assignment.

        For a pass that runs after the body has been walked but is asking about
        something written near the top of it - an early-return guard, say, which
        tests the values in scope where it appears.
        """
        was = self._prefer_initial_versions
        self._prefer_initial_versions = True
        try:
            yield
        finally:
            self._prefer_initial_versions = was

    @contextmanager
    def final_versions(self, names):
        """Read `names` as they stand once the whole body has run.

        The counterpart to initial_versions. freeze_versions refuses a
        loop-versioned name because a pattern phase re-translating an arbitrary
        body expression cannot know which version it meant (issue #116). For a
        name written only where every run passes, the value at the end of the
        body is unambiguous, and it is what `variables` holds.

        An allow-list rather than a deny-list, because the unsafe case is the
        quiet one: the body is translated as one straight line with no program
        points, so a write the run skips still leaves its version in
        `variables`. The caller decides which names are safe; everything else
        keeps the refusal.
        """
        was_prefer = self._prefer_final_versions
        was_names = self._final_version_names
        self._prefer_final_versions = True
        self._final_version_names = set(names or ())
        try:
            yield
        finally:
            self._prefer_final_versions = was_prefer
            self._final_version_names = was_names

    @contextmanager
    def loop_exit_scope(self, loop: 'SExpr'):
        """Read every name as it stood where `loop` ended.

        Yields False, changing nothing, for a loop this translator never
        versioned - one nested in another, or never reached. Declarations made
        meanwhile (a field accessor, say) are kept: they are the translator's,
        not a binding of the scope.
        """
        snapshot = self.loop_exit_scopes.get(id(loop))
        if snapshot is None:
            yield False
            return
        saved = dict(self.variables)
        flags = (self._versions_frozen, self._prefer_initial_versions,
                 self._prefer_final_versions)
        self._versions_frozen = False
        self._prefer_initial_versions = False
        self._prefer_final_versions = False
        for name, value in list(self.variables.items()):
            if not isinstance(value, z3.FuncDeclRef):
                del self.variables[name]
        self.variables.update(snapshot)
        try:
            yield True
        finally:
            declared = {n: v for n, v in self.variables.items()
                        if isinstance(v, z3.FuncDeclRef) and n not in saved}
            self.variables.clear()
            self.variables.update(saved)
            self.variables.update(declared)
            (self._versions_frozen, self._prefer_initial_versions,
             self._prefer_final_versions) = flags

    def freeze_versions(self) -> None:
        """Stop answering for names that have more than one version.

        Called once the body has been walked. See _translate_symbol.
        """
        self._versions_frozen = True

    def initial_variable(self, name: str):
        """The constant `name` held before any loop or assignment replaced it.

        A phase that re-derives a binding's *initial* value has to attach it to
        that constant. Reading `variables` instead picks up whatever version is
        current, which after a loop or a `set!` means asserting the starting
        value of the thing that replaced it.
        """
        return self._pre_loop_variables.get(name, self.variables.get(name))

    def _constraint_context(self):
        guard = self._current_path()
        if self._constraint_guard is not None:
            guard = (z3.And(self._constraint_guard, guard)
                     if guard is not None else None)
        if self._quantifier_depth or self._closure_depth or self._in_loop_body:
            guard = None
        return guard, self._constraint_scope, self._past_exit

    @contextmanager
    def constraint_scope(self, scope, guard=None):
        """The origin and enclosing path of side facts a translation produces."""
        saved = self._constraint_scope, self._constraint_guard
        self._constraint_scope, self._constraint_guard = scope, guard
        try:
            yield
        finally:
            self._constraint_scope, self._constraint_guard = saved

    def add_definedness_constraint(self, constraint, source=None) -> None:
        """Record a constraint the code must establish, not one it may assume.

        Kept apart from the semantic facts so a universal @property can be given
        what the body *establishes* without also being handed what it is
        obliged to prove.
        """
        self.constraints.add(constraint, obligation=True, source=source)

    def union_new_tag(self, expr: SExpr) -> Optional[str]:
        """The variant a `(union-new T tag ...)` builds, if its index is known.

        The tag may be written bare or quoted - `'tag` reads as (quote tag)
        in that position.
        """
        if not (is_form(expr, 'union-new') and len(expr) >= 3):
            return None
        tag_expr = self._unquote_pattern(expr[2])
        if not isinstance(tag_expr, Symbol):
            return None
        tag = tag_expr.name.lstrip("'")
        return tag if self.is_known_tag(tag) else None

    def _translate_union_new(self, expr: SList) -> Optional[z3.ExprRef]:
        """`(union-new T tag p...)` as a term whose tag and payloads are pinned.

        It had no translation: the type name `T` does not translate, so the
        call fell through to None and a returned or nested variant's payload
        was unconstrained (#249). The term applies one function per variant
        to the payloads, so the same construction is the same term wherever
        it is written - in a body, a contract, a loop invariant - and its tag
        and payloads are asserted through the accessors `match` reads, at the
        sorts the union declares. A tag or payload this cannot pin gives no
        term at all, rather than one that says less than the program built.
        """
        tag = self.union_new_tag(expr)
        if tag is None:
            return None
        payloads = []
        for index, payload in enumerate(expr.items[3:]):
            sort = self.payload_sort(tag, index)
            value = self.translate_expr(payload)
            if sort is None or value is None:
                return None
            if value.sort() != sort:
                if sort == z3.RealSort() and z3.is_int(value):
                    value = z3.ToReal(value)
                else:
                    return None
            payloads.append(value)
        # `#` cannot occur in a SLOP symbol, so no user name collides
        name = f"union_new_{tag}#{len(payloads)}"
        if payloads:
            domain = [v.sort() for v in payloads]
            func = self.variables.get(name)
            if not (isinstance(func, z3.FuncDeclRef) and func.arity() == len(domain)
                    and all(func.domain(i) == s for i, s in enumerate(domain))):
                func = z3.Function(name, *domain, z3.IntSort())
                self.variables[name] = func
            term = func(*payloads)
        else:
            term = z3.Int(name)
        if "union_tag" not in self.variables:
            self.variables["union_tag"] = z3.Function("union_tag", z3.IntSort(), z3.IntSort())
        self.constraints.append(
            self.variables["union_tag"](term) == z3.IntVal(self.constructor_tag(tag)))
        for index, value in enumerate(payloads):
            accessor = self.union_payload_accessor(tag, index, value.sort())
            self.constraints.append(accessor(term) == value)
        return term

    def _assert_constructed(self, value, ctor: str, payload) -> None:
        """Constrain `value` to be `(ctor payload)`: its tag, and its payload if any."""
        if "union_tag" not in self.variables:
            self.variables["union_tag"] = z3.Function("union_tag", z3.IntSort(), z3.IntSort())
        self.constraints.append(
            self.variables["union_tag"](value) == z3.IntVal(self.constructor_tag(ctor)))
        if payload is not None:
            # The accessor `match` reads the payload back through
            accessor = self.union_payload_accessor(ctor, 0, payload.sort())
            self.constraints.append(accessor(value) == payload)

    def constructor_tag(self, name: str) -> int:
        """The tag index for a union constructor, as `match` will read it.

        enum_values carries the built-in Option/Result order until a user union
        declares variants of the same names, which the checker warns about but
        allows - and then that union's order wins here and in _translate_match.
        Everything that asserts a tag has to read the same map, or an arm the
        postcondition tests becomes unreachable and its claim discharges
        vacuously.
        """
        return self.enum_values.get(
            name, self.enum_values.get(f"'{name}", hash(name) % 256))

    def payload_sort(self, tag: str, index: int) -> Optional[z3.SortRef]:
        """The Z3 sort of payload `index` of variant `tag`, or None if unknown.

        A payload read at the wrong sort is not merely imprecise. Read as an Int,
        a Float payload can never equal 0.5, so `(implies (== b 0.5) ...)` holds
        vacuously and a false contract verifies. So the sort comes from the
        declaration, and a variant this cannot pin down - declared by two unions,
        or with fewer payloads than the pattern names - gets None, and its names
        stay untranslatable.

        The built-in Option/Result constructors keep the Int reading every other
        site gives them; their payload type is a type parameter this cannot see.
        """
        owners = {}
        for typ in list(self.type_env.type_registry.values()) + list(self.imported_defs.types.values()):
            if isinstance(typ, UnionType) and tag in typ.variants:
                owners[typ.name] = typ
        if not owners:
            return z3.IntSort() if tag in ('some', 'none', 'ok', 'error') else None
        if len(owners) != 1:
            return None
        union = next(iter(owners.values()))
        payloads = union.payload_types.get(tag)
        if payloads is None:
            first = union.variants.get(tag)
            payloads = (first,) if first is not None else ()
        if index >= len(payloads) or payloads[index] is None:
            return None
        return self._sort_of_type(payloads[index])

    _INT_PRIMITIVES = frozenset(('Int', 'I8', 'I16', 'I32', 'I64', 'U8', 'U16', 'U32', 'U64',
                                 'String', 'Unit', 'Void', 'Arena'))

    def _sort_of_type(self, typ: Type, depth: int = 0) -> Optional[z3.SortRef]:
        """The Z3 sort a value of `typ` is read at, or None if `typ` is unresolved.

        A type name declared after its first use - `(type T (union (pair Alias)))`
        before `(type Alias Float)` - is parsed as a bare PrimitiveType('Alias'),
        and reading that as an Int is exactly the wrong-sort read that proves
        false things about Floats. So a name that is not a built-in primitive is
        looked up again here, after every declaration is registered, and one
        that resolves to nothing gives None.
        """
        if depth > 16:
            return None
        if isinstance(typ, PrimitiveType):
            if typ.name == 'Bool':
                return z3.BoolSort()
            if typ.name in ('Float', 'F32', 'F64'):
                return z3.RealSort()
            if typ.name in self._INT_PRIMITIVES:
                return z3.IntSort()
            target = self.type_env.type_registry.get(typ.name)
            if target is None:
                target = self.imported_defs.types.get(typ.name)
            if target is None or target is typ:
                return None
            return self._sort_of_type(target, depth + 1)
        # Ranges are integers; records, unions, enums, collections and pointers
        # are all modelled as Int identities.
        return z3.IntSort()

    @staticmethod
    def _unquote_pattern(pattern: SExpr) -> SExpr:
        """A match pattern with a quoted tag, `(quote red)`, as the plain tag.

        The native parser reads `'red` in pattern position as (quote red). Taken
        as a list pattern its tag was `quote`, which is no variant, so every
        quoted arm tested the same made-up index and all but the first were
        unreachable: `(match c ('red 1) ('green 2) ('blue 3))` "never" returned
        2, and a postcondition saying so verified.
        """
        if (isinstance(pattern, SList) and len(pattern) == 2
                and isinstance(pattern[0], Symbol) and pattern[0].name == 'quote'
                and isinstance(pattern[1], Symbol)):
            return pattern[1]
        return pattern

    def is_known_tag(self, tag: str) -> bool:
        """True if `tag` names a variant whose index this translator knows.

        constructor_tag falls back to a hash for anything else. An arm tested
        against a hash is an arm tested against nothing the program means - and
        when two unknown tags hash alike, or one hashes onto a real index, arms
        shadow each other and contracts about them verify vacuously. A match
        with an unknown tag is therefore not translated at all.
        """
        return tag in self.enum_values or f"'{tag}" in self.enum_values

    def union_payload_accessor(self, tag: str, index: int = 0,
                               sort: Optional[z3.SortRef] = None) -> z3.FuncDeclRef:
        """The accessor for payload `index` of union variant `tag`.

        Position 0 keeps the historical name `union_payload_<tag>`, which
        `unwrap`, the Option/Result axioms and union_handling all read, so a
        single-payload variant means what it always meant. Later positions are
        `union_payload_<tag>#<i>`: `#` cannot occur in a SLOP symbol, so no user
        name and no other variant's accessor can collide with one (a suffix like
        `_1` would, with a variant named `foo_1`). A payload that is not an Int
        gets its own accessor, suffixed `:<sort>`, rather than reusing an
        Int-ranged one some other site created under the plain name.
        """
        if sort is None:
            sort = z3.IntSort()
        name = f"union_payload_{tag}" if index == 0 else f"union_payload_{tag}#{index}"
        if sort != z3.IntSort():
            name = f"{name}:{sort}"
        func = self.variables.get(name)
        if isinstance(func, z3.FuncDeclRef) and func.arity() == 1 and func.range() == sort:
            return func
        func = z3.Function(name, z3.IntSort(), sort)
        self.variables[name] = func
        return func

    def is_loop_versioned(self, name: str) -> bool:
        """True if a loop or a `set!` replaced `name`, so it has more than one value."""
        return name in self._pre_loop_variables

    def _translate_assignment(self, expr: SList) -> Optional[z3.ExprRef]:
        """`(set! name value)` outside a loop: the name takes a new value.

        Without this the name keeps whatever constant it had, so a `set!` after
        a loop left the loop's facts attached to a variable the program has
        since overwritten. Inside a loop body nothing is done - the loop already
        gave every name it assigns a fresh constant, and one more here would
        replace it.
        """
        if self._in_loop_body or self._in_quoted_form:
            return None
        target = expr[1]
        # A `set!` in a branch runs only if that branch does, and both arms are
        # translated into one shared map - so the last one translated would
        # otherwise become the current value whatever the condition said. The
        # name is still given a new constant, just an unconstrained one.
        carries_value = id(expr) in self._unconditional_assignments
        if not isinstance(target, Symbol):
            return None
        name = target.name
        before = self.variables.get(name)
        value_z3 = self.translate_expr(expr[2])
        if before is None or not z3.is_expr(before):
            return None
        # The constant it held before this assignment, so a phase that later
        # re-derives the binding's initial value attaches it there rather than
        # to what the assignment produced.
        self._pre_loop_variables.setdefault(name, before)
        # `(set! x (do (return 0) 1))` never completes: the return leaves the
        # function before the assignment lands.
        if self._contains_return([expr[2]]):
            carries_value = False
        prefix = f"{name}_after_set"
        if z3.is_bool(before):
            after = z3.FreshBool(prefix)
        elif z3.is_real(before):
            after = z3.FreshReal(prefix)
        else:
            after = z3.FreshInt(prefix)
        self._apply_declared_bounds(name, after)
        self.variables[name] = after
        if carries_value and value_z3 is not None and value_z3.sort() == after.sort():
            self.constraints.append(after == value_z3)
        return None

    def _contains_own_break(self, stmts) -> bool:
        """True if these statements break out of *this* loop.

        Stops at a nested loop, whose break belongs to that one, and at a
        `(fn ...)` or `(quote ...)`.
        """
        for stmt in stmts:
            if not isinstance(stmt, SList) or len(stmt) < 1:
                continue
            head = stmt[0]
            if isinstance(head, Symbol):
                if head.name == 'break':
                    return True
                if head.name in ('fn', 'quote', 'while', 'for-each'):
                    continue
            if self._contains_own_break(stmt.items):
                return True
        return False

    def _contains_return(self, stmts) -> bool:
        """True if these statements can return from the function.

        A `return` leaves every enclosing loop, so nested ones are walked.
        """
        for stmt in stmts:
            if not isinstance(stmt, SList) or len(stmt) < 1:
                continue
            head = stmt[0]
            if isinstance(head, Symbol):
                if head.name == 'return':
                    return True
                if head.name in ('fn', 'quote'):
                    continue
            if self._contains_return(stmt.items):
                return True
        return False

    def _collection_length_term(self, collection: 'SExpr'):
        """A length term for a loop's collection, if one can be named."""
        if isinstance(collection, Symbol):
            seq = self.list_seqs.get(collection.name)
            if seq is not None:
                return z3.Length(seq)
        handle = self.translate_expr(collection)
        if handle is None or not z3.is_expr(handle) or handle.sort() != z3.IntSort():
            return None
        func = self.variables.get("field_len")
        if func is None:
            func = z3.Function("field_len", z3.IntSort(), z3.IntSort())
            self.variables["field_len"] = func
        if not isinstance(func, z3.FuncDeclRef) or func.arity() != 1:
            return None
        return func(handle)

    def _translate_list_set(self, expr: SList) -> Optional[z3.ExprRef]:
        """`(list-set xs i v)` replaces an element, so xs gets a new sequence.

        Without this the list before and after share one Seq constant, and a
        @pre about what the caller passed in describes the list the body has
        since altered. The same shape as a counter holding its start and end at
        once (#116), for contents rather than length.

        The length is carried across, because a set does not change it.
        """
        if self._in_quoted_form:
            return None
        for item in expr.items[1:]:
            self.translate_expr(item)
        target = expr[1]
        if not isinstance(target, Symbol):
            return None
        before = self.list_seqs.get(target.name)
        if before is None:
            return None
        self._loop_version_counter += 1
        after = z3.Const(
            f"_seq_{target.name}_after_set_{self._loop_version_counter}", before.sort())
        self.list_seqs[target.name] = after
        self.constraints.append(z3.Length(after) == z3.Length(before))
        return None

    def _collect_assignments(self, stmts, assigned: Dict[str, List]):
        """Every `(set! name value)` under `stmts`, grouped by name.

        Stops at a nested `(fn ...)`: a callback's assignments are its own.
        """
        for stmt in stmts:
            if not isinstance(stmt, SList) or len(stmt) < 1:
                continue
            head = stmt[0]
            if isinstance(head, Symbol):
                # A callback's assignments are its own, and a quoted form is
                # data - neither assigns anything here.
                if head.name in ('fn', 'quote'):
                    continue
                if head.name == 'set!' and len(stmt) >= 3 and isinstance(stmt[1], Symbol):
                    assigned.setdefault(stmt[1].name, []).append(stmt[2])
                    # The assigned value can itself assign: keep walking it, or
                    # a write nested there keeps its pre-loop constant.
                    self._collect_assignments([stmt[2]], assigned)
                    continue
            self._collect_assignments(stmt.items, assigned)

    def _assignment_direction(self, name: str, values) -> int:
        """+1 if every assignment to `name` can only raise it, -1 to lower, else 0."""
        directions = set()
        for value in values:
            if not (isinstance(value, SList) and len(value) == 3):
                return 0
            head = value[0]
            if not (isinstance(head, Symbol) and head.name in ('+', '-')):
                return 0
            left, right = value[1], value[2]
            if head.name == '+' and isinstance(left, Number) and left.value >= 0:
                # (+ 1 i) is the same step as (+ i 1)
                left, right = right, left
            if not (isinstance(left, Symbol) and left.name == name):
                return 0
            if not isinstance(right, Number) or right.value < 0:
                return 0
            directions.add(1 if head.name == '+' else -1)
        if len(directions) != 1:
            return 0
        return directions.pop()

    def _translate_match(self, expr: SList) -> Optional[z3.ExprRef]:
        """Translate match expression for union and enum types.

        Pattern: (match expr ((tag1 var) body1) ((tag2 var) body2) ...)

        Translation strategy:
        - For union types: use union_tag(expr) -> Int as discriminator
        - For enum types: the scrutinee IS the tag value (integer), compare directly
        """
        if len(expr) < 3:
            return None

        scrutinee = self.translate_expr(expr[1])
        if scrutinee is None:
            return None

        # Detect if this is an enum match by checking arm tags
        is_enum_match = self._is_enum_match(expr)

        if is_enum_match:
            # For enums, the scrutinee value IS the discriminator
            tag_value = scrutinee
        else:
            # For unions, use uninterpreted union_tag() function
            tag_func_name = "union_tag"
            if tag_func_name not in self.variables:
                tag_func = z3.Function(tag_func_name, z3.IntSort(), z3.IntSort())
                self.variables[tag_func_name] = tag_func
            else:
                tag_func = self.variables[tag_func_name]
            tag_value = tag_func(scrutinee)

        # EVERY PAYLOAD POSITION IS BOUND, AND ONLY FOR ITS OWN ARM (#166).
        # Binding just pattern[1], and never undoing it, let a name in one arm
        # read another arm's payload: arms are translated in reverse, so in
        # `(match t ((triple a b c) b) ((one b) b))` the triple arm's `b` and
        # `c` were both `union_payload_one(t)`, and a postcondition claiming
        # the third field was returned verified against a body returning the
        # second. Now each arm binds all of its positions, a name the match
        # shadowed is restored after every arm, and a name more than one arm
        # binds is removed once the match is done - left in place it would
        # still read whichever arm happened to be translated last.
        _missing = object()
        entry_values: Dict[str, Any] = {}
        arm_binders: Dict[str, int] = {}

        def bind_arm(names_and_terms: List[Tuple[str, Any]]) -> None:
            for var_name, term in names_and_terms:
                if var_name not in entry_values:
                    entry_values[var_name] = self.variables.get(var_name, _missing)
                arm_binders[var_name] = arm_binders.get(var_name, 0) + 1
                self.variables[var_name] = term

        def end_arm(names_and_terms: List[Tuple[str, Any]]) -> None:
            for var_name, _ in names_and_terms:
                previous = entry_values[var_name]
                if previous is not _missing:
                    self.variables[var_name] = previous

        # Process clauses in reverse to build nested If
        result: Optional[z3.ExprRef] = None
        try:
            result = self._translate_match_clauses(expr, scrutinee, tag_value, bind_arm, end_arm)
        finally:
            for var_name, previous in entry_values.items():
                if previous is not _missing:
                    self.variables[var_name] = previous
                elif arm_binders.get(var_name, 0) > 1:
                    self.variables.pop(var_name, None)
        return result

    def _translate_match_clauses(self, expr: SList, scrutinee: z3.ExprRef, tag_value: z3.ExprRef,
                                 bind_arm, end_arm) -> Optional[z3.ExprRef]:
        """The arms of `_translate_match`, last to first, as a nested If.

        None - the whole match untranslatable - for any arm this cannot read
        exactly. Leaving one out is not neutral: the arm before it becomes the
        If chain's default, and the chain then claims that arm's value where
        the left-out one runs. That covers a literal pattern, `(0 ...)`, which
        nothing here tests against, a wildcard before the last arm, and an arm
        whose body does not translate.
        """
        clauses = [clause for clause in expr.items[2:]
                   if isinstance(clause, SList) and len(clause) >= 2]
        if not clauses:
            return None

        # (tag or None for the wildcard, binders) per arm, and each arm's test.
        arms: List[Tuple[Optional[str], List[SExpr]]] = []
        tests: List[Optional[z3.BoolRef]] = []
        for position, clause in enumerate(clauses):
            pattern = self._unquote_pattern(clause[0])
            if isinstance(pattern, Symbol) and pattern.name == '_':
                # Wildcard - default case. Anything after it never runs.
                if position != len(clauses) - 1:
                    return None
                arms.append((None, []))
                tests.append(None)
                continue
            tag: Optional[str] = None
            binders: List[SExpr] = []
            if isinstance(pattern, SList) and len(pattern) >= 1:
                # Handle pattern like (tag var) or ((quote tag) var)
                tag_elem = pattern[0]
                if isinstance(tag_elem, Symbol):
                    tag = tag_elem.name.lstrip("'")
                elif is_form(tag_elem, 'quote') and len(tag_elem) >= 2:
                    # Handle quoted pattern: ((quote ok) _)
                    inner = tag_elem[1]
                    tag = inner.name if isinstance(inner, Symbol) else None
                binders = list(pattern.items[1:])
            elif isinstance(pattern, Symbol):
                # Simple tag pattern without variable binding
                tag = pattern.name.lstrip("'")
            if not tag or not self.is_known_tag(tag):
                return None
            arms.append((tag, binders))
            tests.append(tag_value == self.constructor_tag(tag))

        # The If chain makes the last arm its default, taken whenever no
        # earlier test holds. That is when it runs only if the arms name every
        # variant of the scrutinee's type; otherwise it runs on its own test.
        last_tag_is_default = (
            tests[-1] is not None
            and self._arms_cover_type([tag for tag, _ in arms if tag is not None],
                                      self._is_enum_match(expr)))

        result: Optional[z3.ExprRef] = None
        for position in reversed(range(len(clauses))):
            tag, binders = arms[position]
            test = tests[position]
            earlier = tests[:position]
            none_earlier = z3.Not(z3.Or(*earlier)) if earlier else z3.BoolVal(True)
            if test is None or (position == len(clauses) - 1 and last_tag_is_default):
                path = none_earlier
            else:
                path = z3.And(test, none_earlier)

            # Every named payload position, each to its own accessor,
            # at the sort its declaration gives it. A position whose sort
            # cannot be pinned is bound to a marker that translates to
            # nothing: leaving the name unbound would let it read an
            # outer binding of the same name instead.
            bindings: List[Tuple[str, Any]] = []
            if tag is not None:
                for index, binder in enumerate(binders):
                    if isinstance(binder, Symbol) and binder.name != '_':
                        sort = self.payload_sort(tag, index)
                        if sort is None:
                            bindings.append((binder.name, _UNTRANSLATABLE))
                            continue
                        accessor = self.union_payload_accessor(tag, index, sort)
                        bindings.append((binder.name, accessor(scrutinee)))
            bind_arm(bindings)
            try:
                # Every form of the arm runs, and the last is its value (#229).
                with self._on_path(path):
                    body_z3 = self._translate_sequence(clauses[position].items[1:])
            finally:
                end_arm(bindings)
            if body_z3 is None:
                return None

            if result is None:
                result = body_z3
            else:
                result = z3.If(test, body_z3, result)

        return result

    def _arms_cover_type(self, tags: List[str], is_enum: bool) -> bool:
        """True if `tags` name every variant of the one type they can belong to.

        Conservative: if the tags fit more than one declared type, every one of
        those must be covered, and a type this cannot find covers nothing.
        """
        tagset = set(tags)
        if not tagset:
            return False
        candidates: List[Set[str]] = []
        for typ in list(self.type_env.type_registry.values()) + list(self.imported_defs.types.values()):
            if is_enum and isinstance(typ, EnumType):
                variants = set(typ.variants)
            elif not is_enum and isinstance(typ, UnionType):
                variants = set(typ.variants.keys())
            else:
                continue
            if tagset <= variants:
                candidates.append(variants)
        if not is_enum:
            for builtin in ({'some', 'none'}, {'ok', 'error'}):
                if tagset <= builtin:
                    candidates.append(builtin)
        return bool(candidates) and all(variants == tagset for variants in candidates)

    def _is_enum_match(self, expr: SList) -> bool:
        """Check if a match expression is matching on an enum type (not a union).

        For enum matches, the scrutinee IS the integer tag value and should be
        compared directly. For union matches, union_tag() must be used.

        Returns True if all non-wildcard arm patterns reference enum type variants.
        Returns False for empty clause lists.
        """
        has_enum_arm = False
        for clause in expr.items[2:]:
            if not isinstance(clause, SList) or len(clause) < 2:
                continue
            pattern = self._unquote_pattern(clause[0])
            if isinstance(pattern, Symbol):
                if pattern.name == '_':
                    continue
                # Simple tag pattern - check if it's an enum variant
                tag = pattern.name.lstrip("'")
                if tag not in self.enum_type_variants:
                    return False
                has_enum_arm = True
            elif isinstance(pattern, SList) and len(pattern) >= 1:
                tag_elem = pattern[0]
                tag = None
                if isinstance(tag_elem, Symbol):
                    tag = tag_elem.name.lstrip("'")
                elif is_form(tag_elem, 'quote') and len(tag_elem) >= 2:
                    inner = tag_elem[1]
                    tag = inner.name if isinstance(inner, Symbol) else None
                if tag is None or tag not in self.enum_type_variants:
                    return False
                has_enum_arm = True
            else:
                return False
        return has_enum_arm

    @contextmanager
    def recording_call_sites(self, on_binding=None):
        """Record the user calls and let bindings the translation inside passes.

        Phase 12 assumes a callee's contract at each of its call sites, under
        the condition that the call runs (callee_contracts.py). That condition
        comes from this translation - the branch tests as they were translated
        here, payload binders as the arm bound them - rather than from a second
        walk over the body afterwards, which has to rebuild every scope and gets
        it wrong where it cannot (#169).

        Yields (call_sites, binding_facts). The binding facts are
        `local == initializer` for each let binding outside a loop body, as it
        was translated where the binding is: the definition of the binding's own
        constant, true wherever the binding exists. `on_binding(name,
        initializer, constant, facts)` is called for each such binding too, in
        its scope, to add what the verifier knows of builtins.
        """
        saved = (self._call_sites, self._binding_facts, self._path_conditions,
                 self._past_exit, self._on_binding)
        sites: List[CallSite] = []
        facts: List[z3.BoolRef] = []
        self._call_sites, self._binding_facts = sites, facts
        self._path_conditions, self._past_exit = [], False
        self._on_binding = on_binding
        try:
            yield sites, facts
        finally:
            (self._call_sites, self._binding_facts, self._path_conditions,
             self._past_exit, self._on_binding) = saved

    def _recording(self) -> bool:
        """True where a call or binding met now is one the recorder keeps.

        Not in a loop body or a closure, which run any number of times over
        values this model has one constant for; not in quoted data; not under
        a contract quantifier, whose bound variable would escape it.
        """
        return (self._call_sites is not None and not self._in_loop_body
                and not self._in_quoted_form and self._quantifier_depth == 0
                and self._closure_depth == 0)

    @contextmanager
    def _on_path(self, condition):
        """Translate what is inside on the branch where `condition` holds.

        None means the branch's condition cannot be stated, and nothing under
        it is recorded.
        """
        self._path_conditions.append(_NO_PATH if condition is None else condition)
        try:
            yield
        finally:
            self._path_conditions.pop()

    def _current_path(self):
        """The enclosing branch conditions, conjoined; None if one cannot be stated."""
        if any(c is _NO_PATH for c in self._path_conditions):
            return None
        if not self._path_conditions:
            return z3.BoolVal(True)
        if len(self._path_conditions) == 1:
            return self._path_conditions[0]
        return z3.And(*self._path_conditions)

    def _record_call(self, expr: SList, fn_name: str, term, args) -> None:
        """Note a call to a user function with a contract, if this is a place to."""
        if not self._recording() or term is None:
            return
        # A name bound in scope - a parameter or local of function type, a
        # payload - is called here, not the module function of that name.
        bound = self.variables.get(fn_name)
        if bound is not None and not isinstance(bound, z3.FuncDeclRef):
            return
        if bound is None and self.type_env.lookup_var(fn_name) is not None:
            return
        from .callee_contracts import callee_has_contract
        if not callee_has_contract(self, fn_name):
            return
        path = self._current_path()
        if path is None:
            return
        self._call_sites.append(CallSite(expr, fn_name, term, list(args), path, self._past_exit))

    def _translate_sequence(self, items):
        """Translate statements in order; the value is the last one's.

        A statement after one that may return runs only on the paths that did
        not, which the recorder marks (`past_exit`). The mark belongs to this
        sequence: a branch translated after it is not past these statements.
        """
        saved_exit = self._past_exit
        result = None
        try:
            for item in items:
                result = self.translate_expr(item)
                if (self._call_sites is not None and not self._past_exit
                        and self._contains_return([item])):
                    self._past_exit = True
        finally:
            self._past_exit = saved_exit
        return result

    @contextmanager
    def without_quantifier_patterns(self):
        """Translate a hypothesis with no trigger patterns on its quantifiers (#248).

        The pattern _translate_forall_collection picks for `forall x in S` is
        `field(seq.nth S i)`, and Z3 rewrites a ground `seq.nth`, so the
        pattern never matches anything: a quantified fact asserted with it is
        never instantiated, and a proof that needs it times out. A goal is
        negated into an existential, where a pattern does nothing; a hypothesis
        is better left to Z3's own trigger selection.
        """
        saved = self.use_quantifier_patterns
        self.use_quantifier_patterns = False
        try:
            yield
        finally:
            self.use_quantifier_patterns = saved

    def _translate_with_substitution(self, expr: SExpr, param_map: Dict[str, 'z3.ExprRef']) -> Optional[z3.ExprRef]:
        """Translate expression with parameter substitution for function inlining.

        Args:
            expr: The expression to translate (function body)
            param_map: Map from parameter names to Z3 expressions

        This temporarily binds parameters to their argument values, translates
        the expression, then restores the original variable state.
        """
        # Save current variable bindings for parameters
        saved_vars: Dict[str, Optional[z3.ExprRef]] = {}
        for param, z3_val in param_map.items():
            saved_vars[param] = self.variables.get(param)
            self.variables[param] = z3_val

        try:
            # Translate the expression with substituted parameters
            result = self.translate_expr(expr)
            return result
        finally:
            # Restore original variable bindings
            for param, saved_val in saved_vars.items():
                if saved_val is None:
                    if param in self.variables:
                        del self.variables[param]
                else:
                    self.variables[param] = saved_val

    def _translate_function_call(self, expr: SList) -> Optional[z3.ExprRef]:
        """Translate user-defined function calls as uninterpreted functions.

        Strategy: model user-defined functions as uninterpreted functions.
        This allows Z3 to reason about their properties without knowing
        the implementation.

        For simple accessor functions (that just access a field), we inline
        the field access directly. This allows postconditions like
        (term-eq (triple-subject $result) subject) to be proven.
        """
        if len(expr) < 1:
            return None

        fn_name = expr[0].name if isinstance(expr[0], Symbol) else None
        if fn_name is None:
            return None

        # Try to inline simple accessor functions
        if self.function_registry and self.function_registry.is_simple_accessor(fn_name):
            accessor_info = self.function_registry.get_accessor_info(fn_name)
            if accessor_info and len(expr) >= 2:
                param_name, field_name = accessor_info
                # Translate the argument
                arg = self.translate_expr(expr[1])
                if arg is not None:
                    # Return field access on the argument
                    return self._translate_field_for_obj(arg, field_name)

        # A @pure function that builds a record stays a call: inlined, its
        # record-new was a fresh constant at every use, so `(. (f t q) b)` in a
        # body and `(. (f t q2) b)` in an invariant named unrelated values (#251).
        # What the body says about each field is asserted about the call below.
        record_def = None
        if self.function_registry:
            fn_def = self.function_registry.functions.get(fn_name)
            if (fn_def is not None and fn_def.is_pure and is_form(fn_def.body, 'record-new')
                    and len(fn_def.params) == len(expr.items) - 1):
                record_def = fn_def

        # Try to inline simple pure functions (e.g., iri-eq, blank-eq)
        # Skip inlining for -eq functions: they must remain as uninterpreted functions
        # so Phase 2 (reflexivity) and Phase 11 (union equality) axioms apply correctly.
        if (record_def is None and self.function_registry
                and self.function_registry.is_simple_inlinable(fn_name)
                and not fn_name.endswith('-eq')):
            fn_def = self.function_registry.functions[fn_name]
            if fn_def.body and len(fn_def.params) == len(expr.items) - 1:
                # Build parameter -> argument mapping
                param_map: Dict[str, z3.ExprRef] = {}
                all_args_translated = True
                for i, param in enumerate(fn_def.params):
                    arg_z3 = self.translate_expr(expr[i + 1])
                    if arg_z3 is None:
                        all_args_translated = False
                        break
                    param_map[param] = arg_z3

                if all_args_translated:
                    # Inline the function body with substituted parameters
                    result = self._translate_with_substitution(fn_def.body, param_map)
                    if result is not None:
                        return result
                    # Fall through to uninterpreted function if inlining fails

        # Translate arguments
        args = self._translate_call_args(expr, fn_name)
        if args is None:
            return None

        # Create uninterpreted function with unique key based on name and arity
        func_key = f"fn_{fn_name}_{len(args)}"

        # Check if we have imported signature with type info
        imported_sig = self.imported_defs.functions.get(fn_name)

        if func_key not in self.variables:
            # Determine return type based on imported signature or naming conventions
            return_sort = z3.IntSort()  # Default
            return_type: Optional[Type] = None

            if imported_sig:
                return_type = imported_sig.return_type
                if isinstance(return_type, PrimitiveType) and return_type.name == 'Bool':
                    return_sort = z3.BoolSort()
                elif isinstance(return_type, RangeType):
                    return_sort = z3.IntSort()  # Range types are integers
                # Other types default to IntSort
            else:
                # Use naming conventions for functions without imported signature
                is_predicate = (fn_name.endswith('-eq') or fn_name.endswith('?') or
                              fn_name.startswith('is-') or fn_name.endswith('-contains') or
                              '-contains-' in fn_name or  # matches string-contains-newline etc
                              fn_name == 'graph-contains' or fn_name == 'contains' or
                              fn_name.startswith('has-') or
                              # Builtin membership tests. As Ints they could not
                              # stand as a guard, so a branch on one fell back
                              # to a fresh Bool unrelated to the same test in a
                              # contract.
                              fn_name in ('set-has', 'map-has'))
                if is_predicate:
                    return_sort = z3.BoolSort()

            # Build argument sorts (default to Int for all args)
            if args:
                arg_sorts = [z3.IntSort()] * len(args)
                func = z3.Function(func_key, *arg_sorts, return_sort)
            else:
                # Zero-argument function
                func = z3.Function(func_key, return_sort)
            self.variables[func_key] = func
        else:
            func = self.variables[func_key]
            # Get return type from imported signature if available
            return_type = imported_sig.return_type if imported_sig else None

        # Apply the function to arguments
        if args:
            result = func(*args)
        else:
            result = func()

        # Add range constraints for imported functions with range return types
        if imported_sig and isinstance(imported_sig.return_type, RangeType):
            bounds = imported_sig.return_type.bounds
            if bounds.min_val is not None:
                self.constraints.append(result >= bounds.min_val)
            if bounds.max_val is not None:
                self.constraints.append(result <= bounds.max_val)

        if record_def is not None and func.arity() == len(record_def.params):
            if self._quantifier_depth == 0:
                self.constraints.extend(
                    self._record_call_facts(fn_name, record_def, result, args))
            else:
                self.constraints.extend(self._record_call_axioms(fn_name, record_def, func))

        self._record_call(expr, fn_name, result, args)
        return result

    def _translate_call_args(self, expr: SList, fn_name: str) -> Optional[List[z3.ExprRef]]:
        """The argument terms of a call, or None if one does not translate.

        `when` reaches here as a call too. Its body runs only where its test
        holds, and a closure's body whenever it is called - nowhere this can
        place - so the recorder sees calls in either on the right path (see
        recording_call_sites).
        """
        items = expr.items[1:]
        args: List[z3.ExprRef] = []
        if fn_name == 'when' and items:
            test = self.translate_expr(items[0])
            if test is None:
                return None
            args.append(test)
            condition = test if z3.is_bool(test) else test != 0
            saved_exit = self._past_exit
            try:
                with self._on_path(condition):
                    for item in items[1:]:
                        term = self.translate_expr(item)
                        if term is None:
                            return None
                        args.append(term)
                        if (self._call_sites is not None and not self._past_exit
                                and self._contains_return([item])):
                            self._past_exit = True
            finally:
                self._past_exit = saved_exit
            return args
        closure = fn_name in ('fn', 'lambda')
        if closure:
            self._closure_depth += 1
        try:
            for item in items:
                term = self.translate_expr(item)
                if term is None:
                    return None
                args.append(term)
        finally:
            if closure:
                self._closure_depth -= 1
        return args

    def _record_call_facts(self, fn_name: str, fn_def, call, args) -> List[z3.BoolRef]:
        """What a record-building @pure function's body says about this call's fields.

        `_record_call_axioms` states it for every call at once, as a quantifier.
        Outside a contract's quantifier the arguments are ordinary terms, and
        the facts are stated about this call alone: a quantified fact in the
        context leaves a counterexample to model-based instantiation, which
        rarely finds one in time - a false contract came back unknown rather
        than failed (the HOWL report behind #169).
        """
        if len(args) != len(fn_def.params):
            return []
        allowed = set()
        for arg in args:
            allowed.update(c.get_id() for c in self._free_constants(arg))
        facts: List[z3.BoolRef] = []
        for item in fn_def.body.items[2:]:
            if not (isinstance(item, SList) and len(item) == 2 and isinstance(item[0], Symbol)):
                continue
            start = len(self.constraints)
            saved_sites = self._call_sites
            # The callee's own body is not the caller's: a call in it is not
            # one of the caller's call sites.
            self._call_sites = None
            try:
                value = self._translate_with_substitution(item[1], dict(zip(fn_def.params, args)))
            finally:
                self._call_sites = saved_sites
            added = self.constraints[start:]
            del self.constraints[start:]
            self.definedness_constraints.difference_update(
                {i for i in self.definedness_constraints if i >= start})
            if value is None or added:
                continue
            # A field whose value names anything but the arguments - a nested
            # record-new's fresh constant, say - claims a value nothing else
            # pins down, which `_record_call_axioms` leaves out as well.
            if any(c.get_id() not in allowed for c in self._free_constants(value)):
                continue
            access = self.field_accessor(item[0].name)(call)
            if access.sort() != value.sort():
                if access.sort() == z3.RealSort() and z3.is_int(value):
                    value = z3.ToReal(value)
                else:
                    continue
            facts.append(access == value)
        return facts

    def _record_call_axioms(self, fn_name: str, fn_def, func: z3.FuncDeclRef) -> List[z3.BoolRef]:
        """What a record-building @pure function's body says about each field.

        For `(fn f ((t Int) (p P)) (record-new C (fires e1) (b e2)))`, one
        axiom per field, `forall t p: field_b(fn_f(t, p)) == e2`, triggered on
        the call. Quantified rather than stated about this call's arguments: a
        call inside a contract's quantifier has a bound variable for an
        argument, and a fact about that outside its quantifier means nothing.

        A field whose value names anything but the parameters - a nested
        record-new's fresh constant, say - is left out: under the quantifier
        it would claim one shared value for every call. So is one whose
        translation added side facts this cannot carry along.
        """
        bound = [z3.Int(f"{fn_name}#{param}") for param in fn_def.params]
        if any(func.domain(i) != b.sort() for i, b in enumerate(bound)):
            return []
        app = func(*bound) if bound else func()
        allowed = {b.get_id() for b in bound}
        axioms: List[z3.BoolRef] = []
        for item in fn_def.body.items[2:]:
            if not (isinstance(item, SList) and len(item) == 2 and isinstance(item[0], Symbol)):
                continue
            start = len(self.constraints)
            value = self._translate_with_substitution(item[1], dict(zip(fn_def.params, bound)))
            added = self.constraints[start:]
            del self.constraints[start:]
            if value is None or added:
                continue
            if any(c.get_id() not in allowed for c in self._free_constants(value)):
                continue
            access = self.field_accessor(item[0].name)(app)
            if access.sort() != value.sort():
                if access.sort() == z3.RealSort() and z3.is_int(value):
                    value = z3.ToReal(value)
                else:
                    continue
            fact = access == value
            axioms.append(z3.ForAll(bound, fact, patterns=[app]) if bound else fact)
        return axioms

    @staticmethod
    def _free_constants(term: z3.ExprRef) -> List[z3.ExprRef]:
        """The uninterpreted constants `term` mentions."""
        seen = set()
        found = []
        stack = [term]
        while stack:
            node = stack.pop()
            if node.get_id() in seen:
                continue
            seen.add(node.get_id())
            if z3.is_const(node) and node.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                found.append(node)
            stack.extend(node.children())
        return found




__all__ = [
    'Z3Translator',
]
