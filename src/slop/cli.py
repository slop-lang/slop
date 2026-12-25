#!/usr/bin/env python3
"""
SLOP CLI - Command-line interface for SLOP toolchain

Commands:
  parse      Parse and validate SLOP files
  transpile  Convert SLOP to C
  fill       Fill holes with LLM generation
  check      Validate types and contracts
  build      Full pipeline: fill → transpile → compile
  derive     Generate SLOP types from schemas (JSON Schema, OpenAPI, SQL)
"""

import argparse
import sys
import os
import shlex
import shutil
from pathlib import Path

from slop.parser import parse, parse_file, pretty_print, find_holes, is_form, SList, get_imports
from slop.hole_filler import HoleFiller, extract_hole, classify_tier, replace_holes_in_ast
from slop.formatter import format_source
from slop.providers import (
    MockProvider, create_default_configs, load_config, create_from_config, Tier,
    load_project_config, ProjectConfig, BuildConfig, TestConfig, VerifyConfig
)
from slop.resolver import (ModuleResolver, ResolverError, duplicate_module_message,
                           package_flags, package_flags_for_files)
from slop import __version__, paths


_WINDOWS = os.name == "nt"


def _cc_command():
    """The C compiler invocation every build step starts from.

    CC names the compiler, as for make. Unset, it is cc; on Windows, which
    has no cc of its own, the first of cc, gcc and clang on PATH (MinGW-w64
    gcc, or LLVM's clang, which targets MSVC there and takes the same flags).

    SLOP_CFLAGS is appended verbatim (shell-split), so a whole build -- the
    generated C and the runtime header it includes -- can be compiled with
    extra flags, e.g. SLOP_CFLAGS="-fsanitize=address,undefined -g".
    """
    cc = os.environ.get("CC")
    if cc:
        # A Windows CC is a program path, which may hold spaces and
        # backslashes; elsewhere it may carry a wrapper or flags ("ccache cc")
        cc_cmd = [cc] if _WINDOWS else shlex.split(cc)
    elif _WINDOWS:
        found = next((name for name in ("cc", "gcc", "clang") if shutil.which(name)), None)
        if found is None:
            sys.exit("Error: no C compiler found. Install MinGW-w64 gcc or LLVM clang "
                     "and put it on PATH, or set CC to one.")
        cc_cmd = [found]
    else:
        cc_cmd = ["cc"]
    return cc_cmd + shlex.split(os.environ.get("SLOP_CFLAGS", ""), posix=not _WINDOWS)


# Libraries a POSIX build links that Windows has no library for: the C
# runtime holds the math functions, and the runtime's threads and locks use
# the Win32 API rather than pthreads.
_WINDOWS_BUILTIN_LIBS = {"m", "pthread"}


def _link_lib_flags(libraries):
    """-l flags for the given library names, leaving out on Windows those
    the C runtime and Win32 already provide."""
    flags = []
    for lib in libraries:
        if _WINDOWS and lib in _WINDOWS_BUILTIN_LIBS:
            continue
        flags.extend(["-l", lib])
    return flags


def _exe_path(output):
    """The file an executable build writes. On Windows that is output with
    .exe added when it has no extension, so the name the CLI reports and
    runs is the file the linker wrote, whichever linker that is."""
    if _WINDOWS and not os.path.splitext(output)[1]:
        return output + ".exe"
    return output


def _shared_lib_path(output):
    """The file a shared-library build writes: output as given when it already
    names a shared library (m.so stays m.so on macOS too), otherwise output
    with this platform's extension added."""
    if output.endswith(('.so', '.dylib', '.dll')):
        return output
    return output + (".dylib" if sys.platform == "darwin" else ".so")


def _native_path(path):
    """A source path as the native tools get it. They split paths on '/'
    (a path-style import resolves against its importer's directory), and
    Windows accepts '/' as well as '\\'."""
    return Path(path).as_posix() if _WINDOWS else str(path)


def extract_requires_blocks(ast):
    """Extract @requires annotations from AST.

    Returns list of dicts with:
      - category: the requires category (e.g., 'storage')
      - has_prompt: whether it has an interactive :prompt
      - prompt: the prompt text if present
      - functions: list of required function signatures
    """
    requires = []
    for form in ast:
        if is_form(form, '@requires') and len(form) > 1:
            from slop.parser import Symbol, String
            category = form[1].name if isinstance(form[1], Symbol) else str(form[1])

            has_prompt = False
            prompt_text = None
            functions = []

            i = 2
            while i < len(form):
                item = form[i]
                if isinstance(item, Symbol) and item.name == ':prompt' and i + 1 < len(form):
                    has_prompt = True
                    prompt_text = form[i + 1].value if isinstance(form[i + 1], String) else str(form[i + 1])
                    i += 2
                elif isinstance(item, Symbol) and item.name == ':options':
                    i += 2  # Skip :options and its value
                elif isinstance(item, SList):
                    # This is a function signature
                    functions.append(pretty_print(item))
                    i += 1
                elif isinstance(item, Symbol) and str(item).startswith(';;'):
                    i += 1  # Skip comments
                else:
                    i += 1

            requires.append({
                'category': category,
                'has_prompt': has_prompt,
                'prompt': prompt_text,
                'functions': functions
            })
    return requires


def find_native_component(name: str):
    """Find a native SLOP component binary.

    Delegates to paths.find_native_binary() which respects SLOP_HOME.

    Args:
        name: Component name (e.g., 'parser', 'transpiler', 'checker')

    Returns:
        Path to binary if found, None otherwise
    """
    return paths.find_native_binary(name)


def parse_native(input_file: str):
    """Parse using native parser, returns (sexp_output, success).

    Returns tuple of (output, success). If native parser isn't available,
    returns (None, False).
    """
    import subprocess

    parser_bin = find_native_component('parser')
    if not parser_bin:
        return None, False

    try:
        result = subprocess.run(
            [str(parser_bin), input_file],
            capture_output=True,
            encoding='utf-8'
        )
        if result.returncode == 0:
            return result.stdout, True
        return result.stderr, False
    except Exception:
        return None, False


def _json_to_ast(json_data):
    """Convert JSON AST to Python AST objects.

    Args:
        json_data: Either a list (top-level) or a dict (single node)

    Returns:
        Corresponding Python AST object(s)
    """
    from slop.parser import Symbol, String, Number, SList

    if isinstance(json_data, list):
        return [_json_to_ast(item) for item in json_data]

    t = json_data['type']
    line = json_data.get('line', 0)
    col = json_data.get('col', 0)

    if t == 'Symbol':
        return Symbol(json_data['name'], line, col)
    elif t == 'String':
        return String(json_data['value'], line, col)
    elif t == 'Number':
        # is_float decides the Python type: json.loads may read a float
        # literal such as 1e3 or a fallback "2" as an int.
        value = json_data['value']
        value = float(value) if json_data.get('is_float') else int(value)
        node = Number(value, line, col)
        # The literal as written (1.0e+307, 2E-3), when the native parser
        # sends it. Number may not declare raw, so set it as an attribute.
        raw = json_data.get('raw')
        if raw:
            try:
                node.raw = raw
            except AttributeError:
                pass
        return node
    elif t == 'List':
        items = [_json_to_ast(item) for item in json_data['items']]
        return SList(items, line, col)
    else:
        raise ValueError(f"Unknown AST node type: {t}")


def parse_native_json(input_file: str):
    """Parse using native parser with JSON output, returns (ast, success).

    Args:
        input_file: Path to .slop file

    Returns:
        Tuple of (result, success). On success, result is list of AST nodes.
        On failure, result is error message string.
    """
    import subprocess
    import json

    parser_bin = find_native_component('parser')
    if not parser_bin:
        return None, False

    try:
        result = subprocess.run(
            [str(parser_bin), '--format', 'json', input_file],
            capture_output=True,
            encoding='utf-8'
        )
        if result.returncode != 0:
            # The native parser reports parse and file errors on stdout
            detail = '\n'.join(part for part in (result.stdout.strip(), result.stderr.strip()) if part)
            return detail or f"Native parser failed (exit status {result.returncode})", False

        # Parse JSON and convert to Python AST
        json_ast = json.loads(result.stdout)
        return _json_to_ast(json_ast), True

    except json.JSONDecodeError as e:
        return f"Failed to parse JSON output: {e}", False
    except Exception as e:
        return str(e), False


def parse_native_json_string(source: str):
    """Parse SLOP source string using native parser.

    Args:
        source: SLOP source code string

    Returns:
        Tuple of (result, success). On success, result is list of AST nodes.
        On failure, result is error message string.
    """
    import tempfile

    parser_bin = find_native_component('parser')
    if not parser_bin:
        return "Native parser not available", False

    # Write source to temp file for native parser
    with tempfile.NamedTemporaryFile(mode='w', suffix='.slop', delete=False,
                                     encoding='utf-8') as f:
        f.write(source)
        temp_path = f.name

    try:
        return parse_native_json(temp_path)
    finally:
        os.unlink(temp_path)


def _deduplicate_trampolines(code: str) -> str:
    """Remove duplicate trampoline definitions from combined C code.

    When multiple modules use the same function as a closure, each generates
    its own static trampoline. When combined into one file, these cause
    redefinition errors. This function keeps only the first definition.
    """
    import re

    # Match trampoline definitions: static <type> _wrap_<name>(...) { ... }
    # Pattern captures the full definition including the body
    trampoline_pattern = r'static [^\n]+ (_wrap_[a-zA-Z0-9_]+)\([^)]*\) \{ return [^}]+; \}'

    seen_trampolines = set()
    lines = code.split('\n')
    result_lines = []

    for line in lines:
        match = re.search(trampoline_pattern, line)
        if match:
            trampoline_name = match.group(1)
            if trampoline_name in seen_trampolines:
                # Skip duplicate trampoline
                continue
            seen_trampolines.add(trampoline_name)
        result_lines.append(line)

    return '\n'.join(result_lines)


def _report_native_compiler_failure(result) -> str:
    """Forward a failed `slop-compiler transpile` run's errors to stderr.

    The compiler prints transpiler errors to stderr, but file and parse errors
    (`file:line:col: error: ...`, `Error: Could not read file: f`) to stdout,
    interleaved with the JSON it was writing. Callers have already forwarded
    stderr; this forwards the error lines found on stdout and returns a short
    summary for the caller to print.
    """
    import re
    # An error starts a line, or follows the '{' / '}' of the JSON the
    # compiler had written so far (that JSON contains no newlines)
    error_re = re.compile(
        r'(?:^|(?<=[{}]))((?:Error|Usage): .*|[^\s{}"][^{}"]*:\d+:\d+: error: .*)$')
    found = False
    for line in result.stdout.splitlines():
        m = error_re.search(line)
        if m:
            print(m.group(1), file=sys.stderr)
            found = True
    if not found and not result.stderr.strip():
        return f"slop-compiler exited with status {result.returncode} and reported no error"
    return f"slop-compiler exited with status {result.returncode}"


def transpile_native(input_file: str, dep_files: list[str] = None, packages: dict = None):
    """Transpile using native transpiler, returns (c_code, success).

    Args:
        input_file: The main file to transpile
        dep_files: Optional list of dependency files (in dependency order)
        packages: {module name: path} of every module whose package the
            compiler should know (#360); defaults to the files given. Pass
            the whole dependency graph when the files do not cover the
            imports, or imported names come out unqualified.

    Returns tuple of (output, success). If native transpiler isn't available,
    returns (None, False). On failure the compiler's errors have already been
    printed to stderr and output is a short message for the caller to print.
    """
    import subprocess
    import json

    compiler_bin = find_native_component('compiler')
    if not compiler_bin:
        return None, False

    # Build file list: dependencies first, then main file
    all_files = [input_file]
    if dep_files:
        all_files = dep_files + [input_file]

    try:
        flags = package_flags(packages) if packages is not None else package_flags_for_files(all_files)
        cmd_prefix = [str(compiler_bin), 'transpile'] + flags
        result = subprocess.run(
            cmd_prefix + all_files,
            capture_output=True,
            encoding='utf-8'
        )
        # Forward any stderr (warnings) even on success
        if result.stderr:
            print(result.stderr, end='', file=sys.stderr)
        if result.returncode == 0:
            # Parse JSON output and combine into single C file
            data = json.loads(result.stdout)
            c_parts = ['#include "slop_runtime.h"', '']
            main_mod = None
            # Collect all module C names for stripping includes
            all_c_mod_names = [name.replace('-', '_').replace('/', '_') for name in data.keys()]
            for mod_name, mod_data in data.items():
                # Strip ALL inter-module includes when combining into single file
                # (all headers are now inline, so includes would fail or cause redefinitions)
                header = mod_data['header']
                impl = mod_data['impl']
                for c_mod_name in all_c_mod_names:
                    header = header.replace(f'#include "slop_{c_mod_name}.h"\n', '')
                    impl = impl.replace(f'#include "slop_{c_mod_name}.h"\n', '')
                c_parts.append(header)
                c_parts.append(impl)
                # Check if this module exports main
                if f'{mod_name}_main' in mod_data['header']:
                    main_mod = mod_name
            # Add main wrapper if module exports main
            if main_mod:
                c_parts.append(f'\nint main(void) {{ return (int){main_mod}_main(); }}\n')
            combined = '\n'.join(c_parts)
            # Deduplicate trampolines only when combining multiple modules (test mode)
            if dep_files:
                combined = _deduplicate_trampolines(combined)
            return combined, True
        return _report_native_compiler_failure(result), False
    except json.JSONDecodeError as e:
        return f"Failed to parse transpiler output: {e}", False
    except Exception as e:
        return str(e), False


def transpile_native_split(input_file: str):
    """Transpile using native transpiler, returns split headers/impls for library builds.

    Returns tuple of (results, success) where results is a dict of:
      module_name -> (header, impl)
    If native transpiler isn't available, returns (None, False). On any other
    failure the errors have been printed to stderr and it returns ({}, False).
    """
    import subprocess
    import json

    compiler_bin = find_native_component('compiler')
    if not compiler_bin:
        return None, False

    try:
        cmd = [str(compiler_bin), 'transpile'] + package_flags_for_files([input_file])
        cmd.append(input_file)
        result = subprocess.run(
            cmd,
            capture_output=True,
            encoding='utf-8'
        )
        # Forward any stderr (warnings) even on success
        if result.stderr:
            print(result.stderr, end='', file=sys.stderr)
        if result.returncode == 0:
            data = json.loads(result.stdout)
            results = {}
            for mod_name, mod_data in data.items():
                header = mod_data['header']
                impl = mod_data['impl']
                results[mod_name] = (header, impl)
            return results, True
        print(_report_native_compiler_failure(result), file=sys.stderr)
        return {}, False
    except json.JSONDecodeError as e:
        print(f"Failed to parse transpiler output: {e}", file=sys.stderr)
        return {}, False
    except Exception as e:
        print(f"Error running slop-compiler: {e}", file=sys.stderr)
        return {}, False


def transpile_to_cache(module_path: Path, cache_dir: Path, search_paths: list) -> bool:
    """Transpile a single module, outputting .h and .c to cache_dir.

    Args:
        module_path: Path to the .slop file to transpile
        cache_dir: Directory to write output files
        search_paths: Include paths for the transpiler

    Returns:
        True if transpilation succeeded, False otherwise
    """
    # Try native transpiler first
    results, success = transpile_native_split(str(module_path))
    if success and results:
        for mod_name, (header, impl) in results.items():
            c_mod_name = mod_name.replace('-', '_').replace('/', '_')
            header_path = cache_dir / f"slop_{c_mod_name}.h"
            impl_path = cache_dir / f"slop_{c_mod_name}.c"

            # Check if header is essentially empty (only guards + basic includes)
            # If so, move static const definitions from impl to header
            header_lines = header.strip().split('\n')
            has_declarations = any(
                not line.startswith('#') and
                not line.startswith('//') and
                line.strip() and
                line.strip() != '}'
                for line in header_lines
                if '#ifndef' not in line and '#define' not in line and '#endif' not in line
            )

            if not has_declarations:
                # Header is empty - this module likely only has constants
                # Move static const definitions to header (they can be in headers)
                impl_lines = impl.split('\n')
                const_lines = []
                other_lines = []
                for line in impl_lines:
                    if line.startswith('static const '):
                        const_lines.append(line)
                    else:
                        other_lines.append(line)

                if const_lines:
                    # Insert constants into header before #endif
                    header_parts = header.rsplit('#endif', 1)
                    if len(header_parts) == 2:
                        header = header_parts[0] + '\n'.join(const_lines) + '\n\n#endif' + header_parts[1]
                    impl = '\n'.join(other_lines)

            header_path.write_text(header, encoding='utf-8')
            # Prepend necessary includes to impl file (like build command does)
            impl_with_includes = f'#include "slop_runtime.h"\n#include "slop_{c_mod_name}.h"\n\n{impl}'
            impl_path.write_text(impl_with_includes, encoding='utf-8')
        return True

    if results is None:
        print("Error: Native SLOP compiler not found. Run 'make build-native' to build the native toolchain.", file=sys.stderr)
    elif success:
        print(f"Error: slop-compiler produced no modules for {module_path}", file=sys.stderr)
    # Otherwise transpile_native_split has already reported the errors
    return False


def test_native(input_file: str, dep_files: list = None):
    """Generate test harness using native tester.

    Args:
        input_file: Path to main .slop file to test
        dep_files: List of dependency file paths for import type extraction

    Returns tuple of (test_harness, test_count, module_name, success).
    test_harness is the C code string for the test harness.
    If native tester isn't available, returns (None, 0, '', False).
    """
    import subprocess
    import json

    tester_bin = find_native_component('tester')
    if not tester_bin:
        return None, 0, '', False

    try:
        all_files = [input_file] + list(dep_files or [])
        cmd = [str(tester_bin)] + package_flags_for_files(all_files) + all_files
        result = subprocess.run(
            cmd,
            capture_output=True,
            encoding='utf-8'
        )
        if result.returncode == 0:
            # Forward anything the tester reports on success (#201)
            if result.stderr:
                print(result.stderr, end='', file=sys.stderr)
            data = json.loads(result.stdout)
            if 'error' in data:
                return data['error'], 0, '', False
            test_harness = data.get('test_harness', '')
            test_count = data.get('test_count', 0)
            module_name = data.get('module_name', '')
            return test_harness, test_count, module_name, True
        # Non-zero return code - try to parse error from output
        try:
            data = json.loads(result.stdout)
            if 'error' in data:
                return data['error'], 0, '', False
        except json.JSONDecodeError:
            pass
        return result.stderr or "Unknown error", 0, '', False
    except json.JSONDecodeError as e:
        return f"Failed to parse tester output: {e}", 0, '', False
    except Exception as e:
        return str(e), 0, '', False


def parse_with_fallback(input_file: str, prefer_native: bool = False, verbose: bool = False):
    """Parse a file, optionally trying native parser first.

    Args:
        input_file: Path to .slop file
        prefer_native: If True, try native parser first
        verbose: If True, print which parser is being used

    Returns:
        Parsed AST (list of SExpr)
    """
    if prefer_native:
        ast, success = parse_native_json(input_file)
        if success:
            if verbose:
                print("Using native parser", file=sys.stderr)
            return ast
        elif verbose:
            if ast:  # ast contains error message on failure
                print(f"Native parser failed: {ast}", file=sys.stderr)
            else:
                print("Native parser not available, using Python parser", file=sys.stderr)

    # Fallback to Python parser
    return parse_file(input_file)


def _print_holes(ast) -> None:
    """Print every hole in an AST (for `slop parse --holes`)."""
    total = 0
    for form in ast:
        for h in find_holes(form):
            info = extract_hole(h)
            tier = classify_tier(info)
            total += 1
            print(f"Hole: {info.prompt}")
            print(f"  Type: {info.type_expr}")
            print(f"  Tier: {tier.name}")
            if info.context:
                print(f"  Context: {', '.join(info.context)}")
            if info.required:
                print(f"  Required: {', '.join(info.required)}")
            print()
    print(f"Found {total} holes", file=sys.stderr)


def cmd_parse(args):
    """Parse and display SLOP file"""
    try:
        import subprocess
        parser_bin = find_native_component('parser')
        if parser_bin:
            print(f"Using native parser: {parser_bin}", file=sys.stderr)
            if args.holes:
                ast, ok = parse_native_json(args.input)
                if ok:
                    _print_holes(ast)
                    return 0
                print(f"Native parser failed: {ast}", file=sys.stderr)
                print("Falling back to Python", file=sys.stderr)
            else:
                result = subprocess.run(
                    [str(parser_bin), args.input],
                    capture_output=True,
                    encoding='utf-8'
                )
                if result.returncode == 0:
                    if result.stdout:
                        print(result.stdout, end='')
                    return 0
                # The native parser reports its errors on stdout
                detail = (result.stdout + result.stderr).strip()
                if detail:
                    print(f"Native parser failed: {detail}", file=sys.stderr)
                print("Falling back to Python", file=sys.stderr)
        else:
            print("Native parser not found, falling back to Python", file=sys.stderr)

        # Python parser (fallback - parser.py still available)
        ast = parse_file(args.input)

        if args.holes:
            _print_holes(ast)
        else:
            for form in ast:
                print(pretty_print(form))
                print()

        return 0
    except Exception as e:
        print(f"Error: {e}", file=sys.stderr)
        return 1


def cmd_transpile(args):
    """Transpile SLOP to C (single or multi-module)"""
    try:
        input_path = Path(args.input)

        # Imported modules are not transpiled here, but their names are
        # emitted, so their packages must be known (#360). Resolution is best
        # effort: a module that cannot be found gets the compiler's own error.
        packages = None
        try:
            resolver = ModuleResolver(paths.get_stdlib_include_paths())
            graph = resolver.build_dependency_graph(input_path)
            packages = {name: info.path for name, info in graph.modules.items()}
        except ResolverError:
            pass
        c_code, success = transpile_native(str(input_path), packages=packages)
        if not success:
            if c_code is None:
                print("Error: Native SLOP compiler not found. Run 'make build-native' to build the native toolchain.", file=sys.stderr)
            else:
                # The compiler's own errors have already been printed
                print(f"Transpilation failed: {c_code}", file=sys.stderr)
            return 1

        if args.output:
            with open(args.output, 'w', encoding='utf-8') as f:
                f.write(c_code)
            print(f"Wrote {args.output}")
        else:
            print(c_code)
        return 0
    except Exception as e:
        print(f"Error: {e}", file=sys.stderr)
        return 1


def _extract_fn_spec(form: SList) -> dict:
    """Extract function name, params, and return type from fn form."""
    from slop.parser import Symbol
    if len(form) < 3:
        return None
    name = form[1].name if isinstance(form[1], Symbol) else str(form[1])
    params = str(form[2])  # ((x Type) (y Type))

    # Find @spec annotation for return type
    return_type = None
    for item in form.items[3:]:
        if is_form(item, '@spec') and len(item) > 1:
            spec = item[1]
            if hasattr(spec, 'items') and len(spec.items) >= 3:
                return_type = str(spec.items[-1])  # Last element is return type
            break

    return {'name': name, 'params': params, 'return_type': return_type}


def _extract_ffi_functions(ast) -> list:
    """Extract function names from FFI declarations.

    Handles both top-level (ffi ...) and (module ... (ffi ...)) forms.
    """
    from slop.parser import Symbol
    ffi_functions = []

    for form in ast:
        if is_form(form, 'ffi'):
            # (ffi "header.h" (func1 ...) (func2 ...) ...)
            for item in form.items[2:]:  # Skip 'ffi' and header
                if isinstance(item, SList) and len(item) >= 1:
                    if isinstance(item[0], Symbol):
                        ffi_functions.append(item[0].name)
        elif is_form(form, 'module'):
            # Look inside module for ffi declarations
            for subform in form.items:
                if is_form(subform, 'ffi'):
                    for item in subform.items[2:]:
                        if isinstance(item, SList) and len(item) >= 1:
                            if isinstance(item[0], Symbol):
                                ffi_functions.append(item[0].name)

    return ffi_functions


def _extract_const_names(ast) -> list:
    """Extract constant names from const declarations.

    Handles both top-level (const ...) and (module ... (const ...)) forms.
    Format: (const NAME Type value)
    """
    from slop.parser import Symbol
    const_names = []

    for form in ast:
        if is_form(form, 'const') and len(form) >= 2:
            if isinstance(form[1], Symbol):
                const_names.append(form[1].name)
        elif is_form(form, 'module'):
            for subform in form.items:
                if is_form(subform, 'const') and len(subform) >= 2:
                    if isinstance(subform[1], Symbol):
                        const_names.append(subform[1].name)

    return const_names


def _extract_const_specs(ast) -> list:
    """Extract constant specs (name + type) from const declarations.

    Format: (const NAME Type value)
    Returns list of dicts with 'name' and 'type_expr' (as string)
    """
    from slop.parser import Symbol
    const_specs = []

    def extract_const(form):
        if is_form(form, 'const') and len(form) >= 3:
            if isinstance(form[1], Symbol):
                name = form[1].name
                type_expr = pretty_print(form[2])
                const_specs.append({'name': name, 'type_expr': type_expr})

    for form in ast:
        extract_const(form)
        if is_form(form, 'module'):
            for subform in form.items:
                extract_const(subform)

    return const_specs


def _extract_ffi_specs(ast) -> list:
    """Extract full FFI function specs with return types.

    Handles both top-level (ffi ...) and (module ... (ffi ...)) forms.
    Returns list of dicts with 'name', 'params', 'return_type'.

    FFI form: (ffi "header.h" (func-name ((param Type)...) ReturnType) ...)
    """
    from slop.parser import Symbol, pretty_print
    ffi_specs = []

    def extract_from_ffi_form(ffi_form):
        for item in ffi_form.items[2:]:  # Skip 'ffi' and header
            if isinstance(item, SList) and len(item) >= 3:
                # (func-name ((param Type)...) ReturnType)
                fn_name = item[0].name if isinstance(item[0], Symbol) else str(item[0])
                params_list = item[1] if isinstance(item[1], SList) else SList([])
                return_type_expr = item[2]

                # Pretty-print params and return type for the validator
                params_str = pretty_print(params_list)
                return_type_str = pretty_print(return_type_expr)

                ffi_specs.append({
                    'name': fn_name,
                    'params': params_str,
                    'return_type': return_type_str
                })

    for form in ast:
        if is_form(form, 'ffi'):
            extract_from_ffi_form(form)
        elif is_form(form, 'module'):
            for subform in form.items:
                if is_form(subform, 'ffi'):
                    extract_from_ffi_form(subform)

    return ffi_specs


def _extract_imported_functions(ast) -> list:
    """Extract function and type names from import declarations.

    Handles both top-level (import ...) and (module ... (import ...)) forms.
    Supports two import formats:
      - (import mod func1 func2 Type1 Type2)  -- direct list
      - (import mod (func1 func2 Type1 Type2))  -- grouped in SList
    """
    from slop.parser import Symbol
    imported_names = []

    def extract_from_import(import_form):
        """Extract names from an import form."""
        # Skip 'import' keyword and module name
        for item in import_form.items[2:]:
            if isinstance(item, SList):
                # Grouped import list: (func1 func2 Type1 Type2)
                # Extract ALL names from the list
                for sub_item in item.items:
                    if isinstance(sub_item, Symbol):
                        imported_names.append(sub_item.name)
            elif isinstance(item, Symbol):
                # Direct import: bare symbol
                imported_names.append(item.name)

    for form in ast:
        if is_form(form, 'import'):
            extract_from_import(form)
        elif is_form(form, 'module'):
            for subform in form.items:
                if is_form(subform, 'import'):
                    extract_from_import(subform)

    return imported_names


def _parse_import_form(import_form) -> tuple:
    """Parse import form, return (module_name, [imported_names])."""
    from slop.parser import Symbol

    if len(import_form) < 2:
        return (None, [])

    module_name = import_form[1].name if isinstance(import_form[1], Symbol) else str(import_form[1])
    names = []

    for item in import_form.items[2:]:
        if isinstance(item, Symbol):
            names.append(item.name)
        elif isinstance(item, SList):
            for sub in item.items:
                if isinstance(sub, Symbol):
                    names.append(sub.name)

    return (module_name, names)


def _extract_imported_specs(ast, search_paths=None, from_path=None) -> list:
    """Extract function signatures from imported modules.

    Args:
        ast: Parsed AST of the importing file
        search_paths: List of paths to search for modules
        from_path: Path of the importing file (for relative resolution)

    Returns list of dicts: {'name': str, 'params': str, 'return_type': str}
    """
    from slop.resolver import ModuleResolver
    from slop.providers import load_project_config
    from slop.paths import find_project_config as _find_project_config

    # Build search paths for module resolution
    all_search_paths = [Path(p) for p in (search_paths or [])]
    all_search_paths.extend(paths.get_stdlib_include_paths())

    # Try to find project-local slop.toml with include paths
    if from_path:
        project_config_path = _find_project_config(from_path.parent)
        if project_config_path:
            _, build_cfg, _, _ = load_project_config(str(project_config_path))
            if build_cfg and build_cfg.include:
                config_dir = project_config_path.parent
                for p in build_cfg.include:
                    all_search_paths.append((config_dir / p).resolve())

        # Add parent directories as fallback
        all_search_paths.extend([from_path.parent, from_path.parent.parent])

    resolver = ModuleResolver(all_search_paths)
    imported_specs = []

    # Collect all import info: [(module_name, [imported_names]), ...]
    imports = []
    for form in ast:
        if is_form(form, 'import'):
            imports.append(_parse_import_form(form))
        elif is_form(form, 'module'):
            for subform in form.items:
                if is_form(subform, 'import'):
                    imports.append(_parse_import_form(subform))

    # For each imported module, load and extract specs
    for module_name, imported_names in imports:
        if not module_name:
            continue
        imported_set = set(imported_names)
        try:
            module_path = resolver.resolve_module(module_name, from_path)
            module_ast = parse_file(str(module_path))

            # Extract all fn specs from module
            for form in module_ast:
                if is_form(form, 'fn'):
                    spec = _extract_fn_spec(form)
                    if spec and spec['name'] in imported_set:
                        imported_specs.append(spec)
                elif is_form(form, 'module'):
                    for item in form.items:
                        if is_form(item, 'fn'):
                            spec = _extract_fn_spec(item)
                            if spec and spec['name'] in imported_set:
                                imported_specs.append(spec)
        except Exception:
            # Module not found - skip, will error during type checking
            pass

    return imported_specs


def _extract_imported_types(ast, search_paths=None, from_path=None) -> list:
    """Extract type definitions from imported modules.

    Args:
        ast: Parsed AST of the importing file
        search_paths: List of paths to search for modules
        from_path: Path of the importing file (for relative resolution)

    Returns list of dicts: {'name': str, 'type_def': str}
    where type_def is the pretty-printed (type Name ...) form.
    """
    from slop.resolver import ModuleResolver
    from slop.parser import Symbol
    from slop.providers import load_project_config
    from slop.paths import find_project_config as _find_project_config

    # Build search paths for module resolution
    all_search_paths = [Path(p) for p in (search_paths or [])]
    all_search_paths.extend(paths.get_stdlib_include_paths())

    # Try to find project-local slop.toml with include paths
    if from_path:
        project_config_path = _find_project_config(from_path.parent)
        if project_config_path:
            _, build_cfg, _, _ = load_project_config(str(project_config_path))
            if build_cfg and build_cfg.include:
                config_dir = project_config_path.parent
                for p in build_cfg.include:
                    all_search_paths.append((config_dir / p).resolve())

        # Add parent directories as fallback
        all_search_paths.extend([from_path.parent, from_path.parent.parent])

    resolver = ModuleResolver(all_search_paths)
    imported_types = []

    # Collect all import info: [(module_name, [imported_names]), ...]
    imports = []
    for form in ast:
        if is_form(form, 'import'):
            imports.append(_parse_import_form(form))
        elif is_form(form, 'module'):
            for subform in form.items:
                if is_form(subform, 'import'):
                    imports.append(_parse_import_form(subform))

    # For each imported module, load and extract type definitions
    for module_name, imported_names in imports:
        if not module_name:
            continue
        imported_set = set(imported_names)
        try:
            module_path = resolver.resolve_module(module_name, from_path)
            module_ast = parse_file(str(module_path))

            # Extract type definitions from module
            for form in module_ast:
                if is_form(form, 'type') and len(form) > 1:
                    name = form[1].name if isinstance(form[1], Symbol) else str(form[1])
                    if name in imported_set:
                        imported_types.append({
                            'name': name,
                            'type_def': pretty_print(form)
                        })
                elif is_form(form, 'module'):
                    for item in form.items:
                        if is_form(item, 'type') and len(item) > 1:
                            name = item[1].name if isinstance(item[1], Symbol) else str(item[1])
                            if name in imported_set:
                                imported_types.append({
                                    'name': name,
                                    'type_def': pretty_print(item)
                                })
        except Exception:
            # Module not found - skip, will error during type checking
            pass

    return imported_types


def extract_file_context(filepath: str, fn_name: str = None) -> dict:
    """Extract type checking context from a .slop file.

    Args:
        filepath: Path to the .slop file
        fn_name: If provided, also extract params from this function

    Returns:
        Context dictionary with type_defs, fn_specs, ffi_specs, const_specs,
        imported_specs, imported_types, and params (if fn_name provided).
    """
    from slop.parser import Symbol

    ast = parse_file(filepath)

    # Extract type definitions
    type_defs = []
    for form in ast:
        if is_form(form, 'type') and len(form) > 1:
            type_defs.append(pretty_print(form))
        elif is_form(form, 'record') and len(form) > 1:
            type_defs.append(pretty_print(form))
        elif is_form(form, 'enum') and len(form) > 1:
            type_defs.append(pretty_print(form))
        elif is_form(form, 'module'):
            for item in form.items:
                if is_form(item, 'type') and len(item) > 1:
                    type_defs.append(pretty_print(item))
                elif is_form(item, 'record') and len(item) > 1:
                    type_defs.append(pretty_print(item))
                elif is_form(item, 'enum') and len(item) > 1:
                    type_defs.append(pretty_print(item))

    # Extract function specs
    fn_specs = []
    for form in ast:
        if is_form(form, 'fn'):
            spec = _extract_fn_spec(form)
            if spec:
                fn_specs.append(spec)
        elif is_form(form, 'module'):
            for item in form.items:
                if is_form(item, 'fn'):
                    spec = _extract_fn_spec(item)
                    if spec:
                        fn_specs.append(spec)

    # Extract FFI specs
    ffi_specs = _extract_ffi_specs(ast)

    # Extract const specs
    const_specs = _extract_const_specs(ast)

    # Extract imported specs and types
    from_path = Path(filepath)
    imported_specs = _extract_imported_specs(ast, from_path=from_path)
    imported_types = _extract_imported_types(ast, from_path=from_path)

    context = {
        'type_defs': type_defs,
        'fn_specs': fn_specs,
        'ffi_specs': ffi_specs,
        'const_specs': const_specs,
        'imported_specs': imported_specs,
        'imported_types': imported_types,
        'params': '',
    }

    # If fn_name provided, find that function and extract its params
    if fn_name:
        for form in ast:
            if is_form(form, 'fn') and len(form) > 2:
                name = form[1].name if isinstance(form[1], Symbol) else str(form[1])
                if name == fn_name:
                    context['params'] = str(form[2])
                    break
            elif is_form(form, 'module'):
                for item in form.items:
                    if is_form(item, 'fn') and len(item) > 2:
                        name = item[1].name if isinstance(item[1], Symbol) else str(item[1])
                        if name == fn_name:
                            context['params'] = str(item[2])
                            break

    return context


def extract_documentation(ast) -> dict:
    """Extract structured documentation from SLOP AST.

    Returns a dict with the module's name, intent, doc and exports, and its
    types, functions, constants and FFI declarations. Every type expression is
    rendered on a single line; a type's `definition` is the formatted source.
    """
    from slop.parser import Symbol, String
    from slop.formatter import inline, format_expr

    doc = {
        'module': None,
        'intent': None,
        'doc': None,
        'exports': [],
        'types': [],
        'functions': [],
        'constants': [],
        'ffi': [],
        'ffi_structs': [],
    }

    def name_of(expr) -> str:
        return expr.name if isinstance(expr, Symbol) else inline(expr)

    def text_of(expr) -> str:
        return expr.value if isinstance(expr, String) else inline(expr)

    # Find module name, intent, doc and exports
    for form in ast:
        if is_form(form, 'module') and len(form) >= 2:
            if isinstance(form[1], Symbol):
                doc['module'] = form[1].name
            for item in form.items[2:]:
                if is_form(item, 'export'):
                    for exp in item.items[1:]:
                        if isinstance(exp, Symbol):
                            doc['exports'].append(exp.name)
                        elif isinstance(exp, SList) and len(exp) >= 1:
                            # (fn-name arity) form
                            if isinstance(exp[0], Symbol):
                                doc['exports'].append(exp[0].name)
                elif is_form(item, '@intent') and len(item) > 1:
                    doc['intent'] = text_of(item[1])
                elif is_form(item, '@doc') and len(item) > 1:
                    doc['doc'] = text_of(item[1])
            break

    export_set = set(doc['exports'])

    def is_exported(name: str) -> bool:
        # Without an export list every definition is public
        return name in export_set or not doc['exports']

    def is_range_form(body) -> bool:
        """(Int lo .. hi), (U8 .. 10), (String 1 ..), (Float 0.0 .. 1.0), ..."""
        return (isinstance(body, SList) and len(body) >= 2
                and isinstance(body[0], Symbol)
                and any(isinstance(x, Symbol) and x.name == '..' for x in body.items[1:]))

    def extract_type_info(type_form) -> dict:
        """Extract type definition info."""
        if len(type_form) < 2:
            return None

        name = name_of(type_form[1])
        type_info = {
            'name': name,
            'exported': is_exported(name),
            'definition': format_expr(type_form, 0),
        }

        if len(type_form) < 3:
            type_info['kind'] = 'alias'
            type_info['target'] = None
            return type_info

        body = type_form[2]
        if is_form(body, 'record'):
            type_info['kind'] = 'record'
            type_info['fields'] = []
            for field in body.items[1:]:
                if isinstance(field, SList) and len(field) >= 2:
                    type_info['fields'].append({
                        'name': name_of(field[0]),
                        'type': ' '.join(inline(t) for t in field.items[1:]),
                    })
        elif is_form(body, 'enum'):
            type_info['kind'] = 'enum'
            type_info['variants'] = []
            for v in body.items[1:]:
                if isinstance(v, Symbol):
                    type_info['variants'].append(v.name)
                elif isinstance(v, SList) and len(v) >= 1:
                    type_info['variants'].append(name_of(v[0]))
        elif is_form(body, 'union'):
            type_info['kind'] = 'union'
            type_info['variants'] = []
            for v in body.items[1:]:
                if isinstance(v, Symbol):
                    type_info['variants'].append({'name': v.name, 'types': []})
                elif isinstance(v, SList) and len(v) >= 1:
                    type_info['variants'].append({
                        'name': name_of(v[0]),
                        'types': [inline(t) for t in v.items[1:]],
                    })
        elif is_range_form(body):
            type_info['kind'] = 'range'
            items = body.items[1:]
            dots = next(i for i, x in enumerate(items)
                        if isinstance(x, Symbol) and x.name == '..')
            type_info['base'] = name_of(body[0])
            type_info['min'] = inline(items[dots - 1]) if dots > 0 else None
            type_info['max'] = inline(items[dots + 1]) if dots + 1 < len(items) else None
        else:
            # Map, Ptr, Option, a bare type name, ...
            type_info['kind'] = 'alias'
            type_info['target'] = inline(body)

        return type_info

    def render_example(item) -> dict:
        """(@example [:eq fn] (args...) -> result) as a call and its result."""
        parts = list(item.items[1:])
        eq_fn = None
        if (len(parts) >= 2 and isinstance(parts[0], Symbol)
                and parts[0].name == ':eq'):
            eq_fn = inline(parts[1])
            parts = parts[2:]
        # Tolerate the whole example wrapped in one list: (@example ((args) -> r))
        if (len(parts) == 1 and isinstance(parts[0], SList)
                and any(isinstance(x, Symbol) and x.name == '->' for x in parts[0].items)):
            parts = list(parts[0].items)
        arrow = next((i for i, x in enumerate(parts)
                      if isinstance(x, Symbol) and x.name == '->'), None)
        if arrow is None:
            args_exprs, result_exprs = parts, []
        else:
            args_exprs, result_exprs = parts[:arrow], parts[arrow + 1:]
        # The argument list is spliced into the call: (1 2) -> (f 1 2)
        if len(args_exprs) == 1 and isinstance(args_exprs[0], SList):
            args_exprs = list(args_exprs[0].items)
        case = {
            'args': ' '.join(inline(a) for a in args_exprs),
            'expected': ' '.join(inline(r) for r in result_exprs) if arrow is not None else None,
        }
        if eq_fn:
            case['eq'] = eq_fn
        return case

    def example_text(fn_name: str, case: dict) -> str:
        call = f"({fn_name} {case['args']})" if case['args'] else f"({fn_name})"
        text = call
        if case['expected'] is not None:
            text += f" ;=> {case['expected']}"
        if case.get('eq'):
            text += f" (:eq {case['eq']})"
        return text

    def extract_fn_info(fn_form) -> dict:
        """Extract function documentation info."""
        if len(fn_form) < 3:
            return None

        name = name_of(fn_form[1])

        fn_info = {
            'name': name,
            'exported': is_exported(name),
            'params': [],
            'intent': None,
            'doc': None,
            'spec': None,
            'generic': [],
            'pre': [],
            'post': [],
            'assume': [],
            'properties': [],
            'examples': [],
            'example_cases': [],
            'pure': False,
            'alloc': None,
            'deprecated': None,
        }

        # Extract parameters
        params_list = fn_form[2]
        if isinstance(params_list, SList):
            for p in params_list.items:
                if isinstance(p, SList) and len(p) >= 2:
                    if len(p) >= 3 and isinstance(p[0], Symbol):
                        # Mode param: (mode name Type), as the compiler reads any
                        # three-element form (in and mut are the modes)
                        fn_info['params'].append({
                            'name': name_of(p[1]),
                            'type': inline(p[2]),
                            'direction': p[0].name,
                        })
                    else:
                        # Regular param: (name Type)
                        fn_info['params'].append({'name': name_of(p[0]), 'type': inline(p[1])})

        # Extract annotations
        for item in fn_form.items[3:]:
            if is_form(item, '@intent') and len(item) > 1:
                fn_info['intent'] = text_of(item[1])
            elif is_form(item, '@doc') and len(item) > 1:
                fn_info['doc'] = text_of(item[1])
            elif is_form(item, '@spec') and len(item) > 1:
                fn_info['spec'] = inline(item[1])
            elif is_form(item, '@generic') and len(item) > 1:
                params = item[1].items if isinstance(item[1], SList) else item.items[1:]
                fn_info['generic'].extend(name_of(t) for t in params)
            elif is_form(item, '@pre') and len(item) > 1:
                fn_info['pre'].append(inline(item[1]))
            elif is_form(item, '@post') and len(item) > 1:
                fn_info['post'].append(inline(item[1]))
            elif is_form(item, '@assume') and len(item) > 1:
                fn_info['assume'].append(inline(item[1]))
            elif is_form(item, '@property') and len(item) > 1:
                fn_info['properties'].append(inline(item[1]))
            elif is_form(item, '@example') and len(item) > 1:
                case = render_example(item)
                fn_info['example_cases'].append(case)
                fn_info['examples'].append(example_text(name, case))
            elif is_form(item, '@pure'):
                fn_info['pure'] = True
            elif is_form(item, '@alloc') and len(item) > 1:
                fn_info['alloc'] = name_of(item[1])
            elif is_form(item, '@deprecated') and len(item) > 1:
                fn_info['deprecated'] = text_of(item[1])

        return fn_info

    def extract_const_info(const_form) -> dict:
        """Extract constant documentation info."""
        if len(const_form) < 4:
            return None

        name = name_of(const_form[1])
        return {
            'name': name,
            'exported': is_exported(name),
            'type': inline(const_form[2]),
            'value': inline(const_form[3]),
        }

    def extract_ffi_info(ffi_form) -> dict:
        """(ffi "header.h" (fn ((p T)) Ret) (CONST Type) ...)"""
        if len(ffi_form) < 2:
            return None
        info = {'header': text_of(ffi_form[1]), 'functions': [], 'constants': []}
        for decl in ffi_form.items[2:]:
            if not (isinstance(decl, SList) and len(decl) >= 2):
                continue
            name = name_of(decl[0])
            if isinstance(decl[1], SList) and (len(decl[1]) == 0 or isinstance(decl[1][0], SList)):
                # Function: (name ((param Type)...) ReturnType [:variadic])
                params = [{'name': name_of(p[0]), 'type': inline(p[1])}
                          for p in decl[1].items
                          if isinstance(p, SList) and len(p) >= 2]
                rest = decl.items[2:]
                variadic = any(isinstance(x, Symbol) and x.name == ':variadic' for x in rest)
                returns = [x for x in rest
                           if not (isinstance(x, Symbol) and x.name.startswith(':'))]
                info['functions'].append({
                    'name': name,
                    'exported': is_exported(name),
                    'params': params,
                    'returns': inline(returns[0]) if returns else 'Unit',
                    'variadic': variadic,
                    'signature': inline(decl),
                })
            else:
                # Constant: (NAME Type)
                info['constants'].append({'name': name, 'type': inline(decl[1])})
        return info

    def extract_ffi_struct_info(form) -> dict:
        """(ffi-struct "header.h" name [:c-name "c"] (field Type)...)"""
        if len(form) < 3:
            return None
        name = name_of(form[2])
        info = {
            'header': text_of(form[1]),
            'name': name,
            'exported': is_exported(name),
            'c_name': None,
            'fields': [],
        }
        items = form.items[3:]
        i = 0
        while i < len(items):
            x = items[i]
            if isinstance(x, Symbol) and x.name == ':c-name' and i + 1 < len(items):
                info['c_name'] = text_of(items[i + 1])
                i += 2
                continue
            if isinstance(x, SList) and len(x) >= 2:
                info['fields'].append({'name': name_of(x[0]), 'type': inline(x[1])})
            i += 1
        return info

    def process(form):
        if is_form(form, 'type'):
            target, info = doc['types'], extract_type_info(form)
        elif is_form(form, 'fn') or is_form(form, 'impl'):
            target, info = doc['functions'], extract_fn_info(form)
        elif is_form(form, 'const'):
            target, info = doc['constants'], extract_const_info(form)
        elif is_form(form, 'ffi'):
            target, info = doc['ffi'], extract_ffi_info(form)
        elif is_form(form, 'ffi-struct'):
            target, info = doc['ffi_structs'], extract_ffi_struct_info(form)
        else:
            return
        if info:
            target.append(info)

    # Process top-level forms, and the forms inside a module
    for form in ast:
        if is_form(form, 'module'):
            for item in form.items:
                process(item)
        else:
            process(form)

    return doc


def render_markdown(doc: dict) -> str:
    """Render documentation dict as Markdown."""
    lines = []

    def heading(level: str, name: str, exported: bool = True) -> str:
        return f"{level} {name}" if exported else f"{level} {name} *(internal)*"

    # Module header
    if doc['module']:
        lines.append(f"# {doc['module']}")
    else:
        lines.append("# Module Documentation")
    lines.append("")

    if doc.get('intent'):
        lines.append(f"> {doc['intent']}")
        lines.append("")
    if doc.get('doc'):
        lines.append(doc['doc'])
        lines.append("")

    # Types section
    if doc['types']:
        lines.append("## Types")
        lines.append("")

        for t in doc['types']:
            lines.append(heading("###", t['name'], t.get('exported', True)))
            lines.append("")
            lines.append(f"**Kind:** {t['kind']}")
            lines.append("")
            lines.append("```lisp")
            lines.append(t['definition'])
            lines.append("```")

            if t['kind'] == 'record' and t.get('fields'):
                lines.append("")
                lines.append("**Fields:**")
                for f in t['fields']:
                    lines.append(f"- `{f['name']}` — `{f['type']}`")
            elif t['kind'] == 'enum' and t.get('variants'):
                lines.append("")
                lines.append("**Variants:** " + ", ".join(f"`{v}`" for v in t['variants']))
            elif t['kind'] == 'union' and t.get('variants'):
                lines.append("")
                lines.append("**Variants:**")
                for v in t['variants']:
                    if v['types']:
                        payload = ", ".join(f"`{ty}`" for ty in v['types'])
                        lines.append(f"- `{v['name']}` — {payload}")
                    else:
                        lines.append(f"- `{v['name']}`")
            elif t['kind'] == 'range':
                bounds = " ".join(x for x in (t.get('min'), '..', t.get('max')) if x)
                lines.append("")
                lines.append(f"**Range:** `{t['base']}` `{bounds}`")
            elif t['kind'] == 'alias' and t.get('target'):
                lines.append("")
                lines.append(f"**Alias of:** `{t['target']}`")

            lines.append("")
            lines.append("---")
            lines.append("")

    # Constants section
    if doc['constants']:
        lines.append("## Constants")
        lines.append("")

        for c in doc['constants']:
            lines.append(heading("###", c['name'], c.get('exported', True)))
            lines.append("")
            lines.append(f"**Type:** `{c['type']}`")
            lines.append("")
            lines.append(f"**Value:** `{c['value']}`")
            lines.append("")
            lines.append("---")
            lines.append("")

    # FFI section
    if doc.get('ffi') or doc.get('ffi_structs'):
        lines.append("## FFI")
        lines.append("")

        for block in doc.get('ffi', []):
            lines.append(f"### `{block['header']}`")
            lines.append("")
            if block['functions']:
                lines.append("**Functions:**")
                for f in block['functions']:
                    marker = "" if f.get('exported', True) else " *(internal)*"
                    lines.append(f"- `{f['signature']}`{marker}")
                lines.append("")
            if block['constants']:
                lines.append("**Constants:**")
                for c in block['constants']:
                    lines.append(f"- `{c['name']}` — `{c['type']}`")
                lines.append("")
            lines.append("---")
            lines.append("")

        for s in doc.get('ffi_structs', []):
            lines.append(heading("###", s['name'], s.get('exported', True)))
            lines.append("")
            c_name = f", C name `{s['c_name']}`" if s.get('c_name') else ""
            lines.append(f"C struct from `{s['header']}`{c_name}")
            if s['fields']:
                lines.append("")
                lines.append("**Fields:**")
                for f in s['fields']:
                    lines.append(f"- `{f['name']}` — `{f['type']}`")
            lines.append("")
            lines.append("---")
            lines.append("")

    # Functions section
    if doc['functions']:
        lines.append("## Functions")
        lines.append("")

        for fn in doc['functions']:
            lines.append(heading("###", fn['name'], fn['exported']))
            lines.append("")

            # Deprecation warning
            if fn['deprecated']:
                lines.append(f"**DEPRECATED:** {fn['deprecated']}")
                lines.append("")

            # Intent
            if fn['intent']:
                lines.append(f"> {fn['intent']}")
                lines.append("")

            # Doc (extended documentation)
            if fn['doc']:
                lines.append(fn['doc'])
                lines.append("")

            # Signature
            if fn['spec']:
                lines.append(f"**Signature:** `{fn['spec']}`")
                lines.append("")

            if fn.get('generic'):
                lines.append("**Type parameters:** " + ", ".join(f"`{g}`" for g in fn['generic']))
                lines.append("")

            # Parameters
            if fn['params']:
                lines.append("**Parameters:**")
                for p in fn['params']:
                    direction = f" *({p['direction']})* " if p.get('direction') else " "
                    lines.append(f"- `{p['name']}`{direction}— `{p['type']}`")
                lines.append("")

            for key, title in (('pre', 'Preconditions'),
                               ('post', 'Postconditions'),
                               ('assume', 'Assumptions'),
                               ('properties', 'Properties')):
                if fn.get(key):
                    lines.append(f"**{title}:**")
                    for expr in fn[key]:
                        lines.append(f"- `{expr}`")
                    lines.append("")

            # Examples
            if fn['examples']:
                lines.append("**Examples:**")
                lines.append("```lisp")
                for ex in fn['examples']:
                    lines.append(ex)
                lines.append("```")
                lines.append("")

            # Notes (pure, alloc)
            notes = []
            if fn['pure']:
                notes.append("Pure function")
            if fn['alloc']:
                notes.append(f"Allocates in `{fn['alloc']}`")
            if notes:
                lines.append("*" + " | ".join(notes) + "*")
                lines.append("")

            lines.append("---")
            lines.append("")

    return "\n".join(lines)


def cmd_doc(args):
    """Generate documentation from SLOP source."""
    import json
    from slop import paths

    # Resolve stdlib shortcuts (e.g., "strlib" -> lib/std/strlib/strlib.slop)
    input_path = args.input
    if not os.path.exists(input_path) and '/' not in input_path and '\\' not in input_path:
        # Looks like a module name, check stdlib
        module_path = paths.find_stdlib_module(input_path)
        if module_path:
            input_path = str(module_path)

    try:
        ast = parse_file(input_path)
        doc = extract_documentation(ast)

        if args.format == 'json':
            output = json.dumps(doc, indent=2)
        else:
            output = render_markdown(doc)

        if args.output:
            Path(args.output).write_text(output, encoding='utf-8')
            print(f"Wrote {args.output}")
        else:
            print(output)

        return 0
    except Exception as e:
        print(f"Error: {e}", file=sys.stderr)
        return 1


def cmd_fill(args):
    """Fill holes with LLM"""
    import logging
    if args.verbose >= 2:
        logging.basicConfig(
            level=logging.DEBUG,
            format='%(name)s %(levelname)s: %(message)s'
        )
    elif args.verbose >= 1 or not args.quiet:
        logging.basicConfig(
            level=logging.INFO,
            format='%(message)s'
        )

    logger = logging.getLogger(__name__)
    quiet = args.quiet

    try:
        # Load project config for entry point
        config_path = getattr(args, 'config', None)
        project_cfg, build_cfg, _, _ = load_project_config(config_path)

        # Determine input file
        if hasattr(args, 'input') and args.input:
            input_file = args.input
        elif project_cfg and project_cfg.entry:
            input_file = project_cfg.entry
            if not quiet:
                print(f"Using entry from slop.toml: {input_file}")
        else:
            print("Error: No input file specified and no [project].entry in slop.toml", file=sys.stderr)
            return 1

        # Build include paths: CLI -I args + slop.toml [build].include + stdlib
        include_paths = list(getattr(args, 'include', None) or [])

        if build_cfg and build_cfg.include:
            config_dir = Path(config_path).parent if config_path else Path('.')
            for p in build_cfg.include:
                resolved = str((config_dir / p).resolve())
                if resolved not in include_paths:
                    include_paths.append(resolved)

        for stdlib_path in paths.get_stdlib_include_paths():
            sp = str(stdlib_path)
            if sp not in include_paths:
                include_paths.append(sp)

        parent = str(Path(input_file).parent.resolve())
        if parent not in include_paths:
            include_paths.append(parent)

        from slop.parser import read_source
        # The fills are spliced into this text at the holes' offsets
        source_text = read_source(input_file)
        ast = parse_file(input_file)

        # Pre-check scaffold for type errors before filling
        if not quiet:
            print("  Pre-checking scaffold...")

        # Try native checker first
        from slop.verifier import run_native_checker_diagnostics
        diagnostics, native_available = run_native_checker_diagnostics(
            input_file, include_paths=[Path(p) for p in include_paths]
        )
        if not native_available:
            print("Warning: Native type checker not available, skipping pre-fill type check", file=sys.stderr)
            diagnostics = []
        type_errors = [d for d in diagnostics if d.severity == 'error']
        type_warnings = [d for d in diagnostics if d.severity == 'warning']

        # Filter out "Unfilled hole" errors - those are what we're trying to fill!
        real_errors = [e for e in type_errors if 'Unfilled hole' not in str(e)]

        # Show warnings but don't block
        if type_warnings and not quiet:
            for w in type_warnings:
                print(f"  warning: {w}")

        if real_errors:
            print(f"Scaffold has {len(real_errors)} type error(s) that must be fixed before filling:", file=sys.stderr)
            for e in real_errors:
                print(f"  {e}", file=sys.stderr)
            print("\nFix these errors in the scaffold file first.", file=sys.stderr)
            return 1

        # Check for @requires blocks
        requires_blocks = extract_requires_blocks(ast)
        requires_fns = []  # Function signatures from @requires for context

        for req in requires_blocks:
            if req['has_prompt']:
                # Interactive @requires - warn user
                print(f"Warning: File contains (@requires {req['category']} ...) with interactive :prompt", file=sys.stderr)
                print(f"  Prompt: {req['prompt']}", file=sys.stderr)
                print("  This scaffold needs resolution before holes can be filled reliably.", file=sys.stderr)
                print("  Use Claude Code or another LLM to resolve this @requires first.", file=sys.stderr)
                print("", file=sys.stderr)
            else:
                # Non-interactive @requires - add function signatures to context
                if not quiet:
                    print(f"Found (@requires {req['category']}) - adding {len(req['functions'])} function signatures to context")

            # Add function signatures for LLM context
            requires_fns.extend(req['functions'])

        # Collect type definitions and names from module for context
        type_defs = []
        type_names = []
        error_variants = {}  # Maps enum type name -> list of variant names

        def _extract_enum_variants(type_form):
            """Extract enum variants from a type definition.

            Handles both (type Name (enum v1 v2 ...)) and (enum v1 v2 ...) forms.
            """
            from slop.parser import Symbol
            name = None
            enum_form = None

            if is_form(type_form, 'type') and len(type_form) > 2:
                # (type Name (enum v1 v2 ...))
                if isinstance(type_form[1], Symbol):
                    name = type_form[1].name
                enum_expr = type_form[2]
                if is_form(enum_expr, 'enum'):
                    enum_form = enum_expr
            elif is_form(type_form, 'enum') and len(type_form) > 1:
                # (enum v1 v2 ...) - no name
                name = None
                enum_form = type_form

            if enum_form is not None:
                variants = []
                for v in enum_form.items[1:]:
                    if isinstance(v, Symbol):
                        variants.append(v.name)
                if name and variants:
                    error_variants[name] = variants
                return variants
            return []

        for form in ast:
            if is_form(form, 'type') and len(form) > 1:
                type_defs.append(pretty_print(form))
                from slop.parser import Symbol
                if isinstance(form[1], Symbol):
                    type_names.append(form[1].name)
                # Check if this type is an enum
                if len(form) > 2 and is_form(form[2], 'enum'):
                    variants = _extract_enum_variants(form)
                    for v in variants:
                        type_names.append(v)
            elif is_form(form, 'record') and len(form) > 1:
                type_defs.append(pretty_print(form))
                from slop.parser import Symbol
                if isinstance(form[1], Symbol):
                    type_names.append(form[1].name)
            elif is_form(form, 'enum') and len(form) > 1:
                type_defs.append(pretty_print(form))
                from slop.parser import Symbol
                if isinstance(form[1], Symbol):
                    type_names.append(form[1].name)
                # Also add enum variant names
                for item in form.items[2:]:
                    if isinstance(item, Symbol):
                        type_names.append(item.name)
            elif is_form(form, 'module'):
                for item in form.items:
                    if is_form(item, 'type') and len(item) > 1:
                        type_defs.append(pretty_print(item))
                        from slop.parser import Symbol
                        if isinstance(item[1], Symbol):
                            type_names.append(item[1].name)
                        # Check if this type is an enum
                        if len(item) > 2 and is_form(item[2], 'enum'):
                            variants = _extract_enum_variants(item)
                            for v in variants:
                                type_names.append(v)
                    elif is_form(item, 'record') and len(item) > 1:
                        type_defs.append(pretty_print(item))
                        from slop.parser import Symbol
                        if isinstance(item[1], Symbol):
                            type_names.append(item[1].name)
                    elif is_form(item, 'enum') and len(item) > 1:
                        type_defs.append(pretty_print(item))
                        from slop.parser import Symbol
                        if isinstance(item[1], Symbol):
                            type_names.append(item[1].name)
                        # Also add enum variant names
                        for variant in item.items[2:]:
                            if isinstance(variant, Symbol):
                                type_names.append(variant.name)

        # Collect function specs for context (name + params + return type)
        fn_specs = []
        for form in ast:
            if is_form(form, 'fn'):
                spec = _extract_fn_spec(form)
                if spec:
                    fn_specs.append(spec)
            elif is_form(form, 'module'):
                for item in form.items:
                    if is_form(item, 'fn'):
                        spec = _extract_fn_spec(item)
                        if spec:
                            fn_specs.append(spec)

        # Collect FFI function names/specs and imported names for validation
        ffi_functions = _extract_ffi_functions(ast)
        ffi_specs = _extract_ffi_specs(ast)
        imported_names = _extract_imported_functions(ast)
        const_names = _extract_const_names(ast)
        const_specs = _extract_const_specs(ast)
        # Extract full signatures from imported modules
        imported_specs = _extract_imported_specs(ast, search_paths=include_paths, from_path=Path(input_file))
        imported_types = _extract_imported_types(ast, search_paths=include_paths, from_path=Path(input_file))
        if not quiet:
            if imported_specs:
                print(f"  Extracted {len(imported_specs)} imported function specs")
                if args.verbose >= 2:  # -vv shows details
                    for spec in imported_specs:
                        print(f"    {spec['name']}: {spec['params']} -> {spec.get('return_type', '?')}")
            else:
                print("  Warning: No imported function specs extracted")
            if imported_types and args.verbose >= 2:
                print(f"  Extracted {len(imported_types)} imported type definitions")
                for t in imported_types:
                    print(f"    {t['name']}")

        # Collect all holes with their parent function forms for context
        all_holes = []
        for form in ast:
            if is_form(form, 'module'):
                # Look inside module for functions containing holes
                for item in form.items:
                    if is_form(item, 'fn') or is_form(item, 'impl'):
                        holes = find_holes(item)
                        for h in holes:
                            all_holes.append((item, h))  # item is the fn form
            else:
                # Top-level function
                holes = find_holes(form)
                for h in holes:
                    all_holes.append((form, h))

        if not all_holes:
            if not quiet:
                print("No holes to fill")
            if args.output:
                with open(args.output, 'w', newline='', encoding='utf-8') as f:
                    f.write(source_text)
            return 0

        if not quiet:
            print(f"Found {len(all_holes)} holes")

        # Create filler from config or use mock
        # If --config specified, use it; otherwise look for slop.toml in:
        #   1. Same directory as the input file
        #   2. Current working directory
        config_file = args.config
        if not config_file:
            input_dir_config = Path(input_file).resolve().parent / "slop.toml"
            if input_dir_config.exists():
                config_file = str(input_dir_config)
            elif Path("slop.toml").exists():
                config_file = "slop.toml"

        routing_config = {}
        if config_file:
            try:
                config = load_config(config_file)
                configs, provider, routing_config = create_from_config(config)
                if not quiet:
                    print(f"Loaded config from {config_file}")
            except Exception as e:
                print(f"Error loading config: {e}", file=sys.stderr)
                return 1
        else:
            configs = create_default_configs()
            provider = MockProvider()
            if not quiet:
                print("Note: No slop.toml found. Using mock provider.")
                print("      Create slop.toml from slop.toml.example for real LLM generation.")

        max_retries = routing_config.get('max_retries', 2)
        filler = HoleFiller(configs, provider, max_retries=max_retries)
        if not quiet:
            print("Filling holes...")

        # Fill holes and track replacements
        replacements = {}  # id(hole) -> filled_expr
        success_count = 0
        fail_count = 0

        # Check if batch mode should be used
        batch_mode = getattr(args, 'batch_interactive', False)

        if batch_mode and hasattr(provider, 'is_interactive'):
            # Group holes by tier for batch processing
            tier_groups = {}  # tier -> [(form, hole, info, context), ...]
            for form, hole in all_holes:
                info = extract_hole(hole)
                tier = classify_tier(info)
                context = _extract_context(form)
                context['type_defs'] = type_defs
                context['fn_specs'] = fn_specs
                context['ffi_specs'] = ffi_specs
                context['const_specs'] = const_specs
                context['requires_fns'] = requires_fns
                context['imported_specs'] = imported_specs
                context['imported_types'] = imported_types
                context['defined_functions'] = [s['name'] for s in fn_specs] + type_names + ffi_functions + imported_names + const_names
                context['error_variants'] = error_variants
                context['context_file'] = str(Path(input_file).resolve())
                if tier not in tier_groups:
                    tier_groups[tier] = []
                tier_groups[tier].append((form, hole, info, context))

            # Process each tier
            for tier in sorted(tier_groups.keys(), key=lambda t: t.value):
                group = tier_groups[tier]
                tier_config = configs.get(tier)

                # Check if this tier uses an interactive provider
                is_interactive = (
                    tier_config and
                    hasattr(provider, 'is_interactive') and
                    provider.is_interactive(tier_config.provider)
                )

                if is_interactive and len(group) > 1:
                    # Batch fill for interactive providers
                    if not quiet:
                        print(f"\n{tier.name} ({len(group)} holes): Batching for interactive provider...")
                    batch_data = [(info, context) for (form, hole, info, context) in group]
                    results = filler.fill_batch(batch_data, tier)

                    for i, (form, hole, info, context) in enumerate(group):
                        result = results[i] if i < len(results) else None
                        if result and result.success and result.expression:
                            replacements[id(hole)] = result.expression
                            logger.debug(f"Replacement added: id={id(hole)}")
                            success_count += 1
                            if not quiet:
                                print(f"  + {info.prompt[:50]}...")
                        else:
                            fail_count += 1
                            error_info = f": {result.error}" if result and result.error else ""
                            if not quiet:
                                print(f"  x {info.prompt[:50]}...{error_info}")
                else:
                    # Individual fill for non-interactive or single holes
                    if not quiet:
                        print(f"\n{tier.name} ({len(group)} holes):")
                    for form, hole, info, context in group:
                        result = filler.fill(info, context)
                        if result.success and result.expression:
                            replacements[id(hole)] = result.expression
                            logger.debug(f"Replacement added: id={id(hole)}")
                            success_count += 1
                            if not quiet:
                                model_info = f" [{result.model_used}]" if result.model_used else ""
                                print(f"  + {info.prompt[:50]}...{model_info}")
                        else:
                            fail_count += 1
                            if not quiet:
                                error_info = f": {result.error}" if result.error else ""
                                print(f"  x {info.prompt[:50]}...{error_info}")
        elif getattr(args, 'parallel', False):
            # Parallel mode with per-tier rate limiting
            if not quiet:
                print("Filling holes in parallel...")

            # Build all contexts upfront
            hole_data = []  # List of (form, hole, info, context) tuples
            for form, hole in all_holes:
                info = extract_hole(hole)
                context = _extract_context(form)
                context['type_defs'] = type_defs
                context['fn_specs'] = fn_specs
                context['ffi_specs'] = ffi_specs
                context['const_specs'] = const_specs
                context['requires_fns'] = requires_fns
                context['imported_specs'] = imported_specs
                context['imported_types'] = imported_types
                context['defined_functions'] = [s['name'] for s in fn_specs] + type_names + ffi_functions + imported_names + const_names
                context['error_variants'] = error_variants
                context['context_file'] = str(Path(input_file).resolve())
                hole_data.append((form, hole, info, context))

            # Prepare for parallel fill
            fill_inputs = [(info, context) for (form, hole, info, context) in hole_data]

            # Progress callback for real-time output
            import threading
            print_lock = threading.Lock()

            def progress_callback(completed: int, total: int, result):
                nonlocal success_count, fail_count
                with print_lock:
                    if result.success:
                        success_count += 1
                        if not quiet:
                            model_info = f" [{result.model_used}]" if result.model_used else ""
                            print(f"  [{completed}/{total}] + ...{model_info}")
                    else:
                        fail_count += 1
                        if not quiet:
                            error_info = f": {result.error}" if result.error else ""
                            print(f"  [{completed}/{total}] x ...{error_info}")

            # Run parallel fill
            max_workers = getattr(args, 'max_workers', None)
            results = filler.fill_parallel(fill_inputs, max_workers=max_workers, progress_callback=progress_callback)

            # Process results
            for i, (form, hole, info, context) in enumerate(hole_data):
                result = results[i]
                if result and result.success and result.expression:
                    replacements[id(hole)] = result.expression
                    logger.debug(f"Replacement added: id={id(hole)}")

        else:
            # Original sequential mode
            for form, hole in all_holes:
                info = extract_hole(hole)
                tier = classify_tier(info)

                # Build context from parent function
                context = _extract_context(form)
                context['type_defs'] = type_defs
                context['fn_specs'] = fn_specs
                context['ffi_specs'] = ffi_specs
                context['const_specs'] = const_specs
                context['requires_fns'] = requires_fns
                context['imported_specs'] = imported_specs
                context['imported_types'] = imported_types
                context['defined_functions'] = [s['name'] for s in fn_specs] + type_names + ffi_functions + imported_names + const_names
                context['error_variants'] = error_variants
                context['context_file'] = str(Path(input_file).resolve())

                result = filler.fill(info, context)
                if result.success and result.expression:
                    replacements[id(hole)] = result.expression
                    logger.debug(f"Replacement added: id={id(hole)}")
                    success_count += 1
                    if not quiet:
                        model_info = f" [{result.model_used}]" if result.model_used else ""
                        print(f"  + {info.prompt[:50]}... ({tier.name}){model_info}")
                else:
                    fail_count += 1
                    if not quiet:
                        error_info = f": {result.error}" if result.error else ""
                        print(f"  x {info.prompt[:50]}... ({tier.name}){error_info}")

        logger.debug(f"Replacements: {len(replacements)} entries, ids={list(replacements.keys())}")
        output_text = _splice_fills(source_text, all_holes, replacements)

        if output_text is None:
            # Nothing was filled: leave the file (and any --output) alone
            if not quiet:
                target = args.output or input_file
                where = "" if args.stdout else f"; {target} not written"
                print(f"\nNo holes were filled{where}", file=sys.stderr)
        elif args.stdout:
            # Explicit stdout output
            if not quiet:
                print("\n--- Filled source ---")
            sys.stdout.write(output_text)
        else:
            # --output, or by default back to the input file (in place).
            # newline='' writes CRLF and \r in strings back as they were read.
            target = args.output or input_file
            with open(target, 'w', newline='', encoding='utf-8') as f:
                f.write(output_text)
            if not quiet:
                print(f"\nWrote {target}")

        if not quiet:
            print(f"\n{success_count} filled, {fail_count} failed")
        return 0 if fail_count == 0 else 1
    except Exception as e:
        print(f"Error: {e}", file=sys.stderr)
        if args.verbose:
            import traceback
            traceback.print_exc()
        return 1


def _splice_fills(source_text: str, holes, replacements: dict):
    """Write each fill over its hole's text in source_text.

    holes is the (parent form, hole) pairs cmd_fill collected from a parse
    of source_text; replacements maps id(hole) to its filled expression.
    Everything outside the filled holes, comments and layout included, is
    kept byte for byte. Returns the new text, or None when nothing was
    filled.
    """
    from slop.formatter import format_expr, INDENT

    hole_by_id = {id(h): h for _, h in holes}
    spans = sorted(((hole_by_id[k].start, hole_by_id[k].end, expr)
                    for k, expr in replacements.items() if k in hole_by_id),
                   key=lambda s: (s[0], -s[1]))
    # A hole inside another filled hole goes away with the outer one
    kept = []
    for span in spans:
        if kept and span[0] < kept[-1][1]:
            continue
        kept.append(span)
    if not kept:
        return None

    crlf = source_text.count('\r\n') > 0 and source_text.count('\r\n') == source_text.count('\n')
    text = source_text
    for start, end, expr in reversed(kept):
        col = start - (text.rfind('\n', 0, start) + 1)
        fill = format_expr(expr, col // INDENT)
        # format_expr indents continuation lines from col rounded down to
        # an indent step; move them to the hole's own column
        shift = col % INDENT
        if shift:
            fill = fill.replace('\n', '\n' + ' ' * shift)
        if crlf:
            fill = fill.replace('\n', '\r\n')
        text = text[:start] + fill + text[end:]

    # Each fill is a whole expression, so this only fails on a bug here
    parse(text)
    return text


def _extract_context(form: SList) -> dict:
    """Extract context from a function form for hole filling"""
    context = {}

    if is_form(form, 'fn') or is_form(form, 'impl'):
        if len(form) > 1:
            context['fn_name'] = str(form[1])
        if len(form) > 2:
            context['params'] = str(form[2])

        for item in form.items[3:]:
            if is_form(item, '@intent') and len(item) > 1:
                context['intent'] = item[1].value if hasattr(item[1], 'value') else str(item[1])
            elif is_form(item, '@spec') and len(item) > 1:
                spec = item[1]
                if hasattr(spec, 'items') and len(spec.items) >= 3:
                    context['return_type'] = str(spec.items[-1])

    return context


def cmd_check(args):
    """Validate SLOP file with type checking"""
    try:
        # Prefer merged slop-compiler binary, fall back to standalone slop-checker
        compiler_bin = find_native_component('compiler')
        checker_bin = compiler_bin or find_native_component('checker')
        if not checker_bin:
            print("Error: Native SLOP compiler not found. Run 'make build-native' to build the native toolchain.", file=sys.stderr)
            return 1

        import subprocess
        cmd = [str(checker_bin)]
        if compiler_bin:
            # stderr, so `slop check --json` prints only the JSON on stdout (#319)
            print(f"  Using merged compiler: {compiler_bin}", file=sys.stderr)
            cmd.append('check')
        if getattr(args, 'json', False):
            cmd.append('--json')

        # Resolve multi-module dependencies
        source_files = _resolve_check_files(args.input, getattr(args, 'include', []))
        cmd.extend(source_files)

        result = subprocess.run(
            cmd,
            capture_output=True,
            encoding='utf-8',
        )
        # Print native checker output
        if result.stdout:
            print(result.stdout, end='')
        if result.stderr:
            print(result.stderr, end='', file=sys.stderr)
        return result.returncode
    except Exception as e:
        print(f"Error: {e}", file=sys.stderr)
        return 1


def cmd_check_hole(args):
    """Validate expression against expected type."""
    from slop.hole_filler import check_hole_impl

    # Get expression from arg or stdin
    if args.expr:
        expr_str = args.expr
    else:
        if sys.stdin.isatty():
            print("Error: No expression provided. Use positional arg or pipe to stdin.",
                  file=sys.stderr)
            return 1
        expr_str = sys.stdin.read().strip()

    if not expr_str:
        print("Error: Empty expression", file=sys.stderr)
        return 1

    # Validate --fn requires --context
    if args.fn and not args.context:
        print("Error: --fn requires --context", file=sys.stderr)
        return 1

    # Call the API
    result = check_hole_impl(
        expr_str=expr_str,
        expected_type=args.expected_type,
        context_file=args.context,
        fn_name=args.fn,
        params=args.params,
    )

    if result.valid:
        if args.verbose:
            print(f"OK: {result.inferred_type} matches {result.expected_type}")
        else:
            print("OK")
        return 0
    else:
        for err in result.errors:
            print(f"Error: {err}", file=sys.stderr)
        if args.verbose and result.inferred_type:
            print(f"Inferred: {result.inferred_type}", file=sys.stderr)
            print(f"Expected: {result.expected_type}", file=sys.stderr)
        return 1


def _get_runtime_path() -> Path:
    """Get path to bundled runtime header.

    SLOP_RUNTIME_DIR overrides it: the native build compiles the output of a
    compiler against the runtime header of the ABI that compiler generates
    for, which across an ABI bump is not the current one (see
    scripts/build_native.sh).
    """
    override = os.environ.get('SLOP_RUNTIME_DIR')
    if override:
        return Path(override)
    try:
        from importlib.resources import files
        return files('slop.runtime')
    except (ImportError, TypeError):
        # Fallback for older Python or development
        return Path(__file__).parent / "runtime"


def _has_imports(ast) -> bool:
    """Check if AST contains import declarations."""
    for form in ast:
        if is_form(form, 'module'):
            for item in form.items[2:]:
                if is_form(item, 'import'):
                    return True
        elif is_form(form, 'import'):
            return True
    return False


def _resolve_check_files(input_path_str: str, include_paths: list) -> list:
    """Resolve module dependencies for type checking.
    Returns list of file paths in topological order."""
    return resolve_check_files(input_path_str, include_paths)[0]


def resolve_check_files(input_path_str: str, include_paths: list):
    """Resolve module dependencies for type checking.

    Returns (files, error): the file paths in topological order, and the
    ResolverError that made resolution fall back to the input file alone
    (an imported module that does not parse, a cycle), or None. The input
    file's own read or parse failure is not returned: the native checker
    reports that one.
    """
    input_path = Path(input_path_str).resolve()

    try:
        with open(input_path, encoding='utf-8') as f:
            source = f.read()
        ast = parse(source)
    except Exception:
        return [str(input_path)], None

    if not _has_imports(ast):
        return [str(input_path)], None

    search_paths = [Path(p) for p in include_paths]
    search_paths.extend(paths.get_stdlib_include_paths())
    search_paths.append(input_path.parent)

    resolver = ModuleResolver(search_paths)
    try:
        graph = resolver.build_dependency_graph(input_path)
        order = resolver.topological_sort(graph)
        return [_native_path(graph.modules[name].path) for name in order], None
    except Exception as e:
        return [str(input_path)], e


def _has_exports(ast) -> bool:
    """Check if AST contains export declarations (module with exports)."""
    for form in ast:
        if is_form(form, 'module') and len(form.items) > 2:
            # Check for (export ...) form in module declaration
            for item in form.items[2:]:
                if is_form(item, 'export'):
                    return True
    return False


def _build_library_from_sources(
    source_files: list,
    output: str,
    include_paths: list,
    debug: bool,
    opt_level: str,
    library_mode: str,
    link_libraries: list,
    link_paths: list,
    native_compiler_bin,
    native_checker_bin,
    arena_cap: int = 0,
    no_arena_cap: bool = False,
    no_range_checks: bool = False,
) -> int:
    """Build a library from multiple source files.

    This handles the case where [build].sources is specified in slop.toml,
    allowing users to build an entire directory of source files into a library.

    Returns:
        0 on success, non-zero on failure
    """
    import subprocess
    import tempfile
    import json

    search_paths = [Path(p) for p in include_paths]
    search_paths.extend(paths.get_stdlib_include_paths())

    # Build dependency graph from all source files
    print("  Resolving modules...")
    resolver = ModuleResolver(search_paths)

    # Build a combined graph from all source files
    # Each build_dependency_graph call resolves dependencies recursively
    from slop.resolver import ModuleGraph
    combined_graph = ModuleGraph()

    for source_file in source_files:
        try:
            graph = resolver.build_dependency_graph(source_file)
            # Merge modules and dependencies from this graph
            for mod_name, mod_info in graph.modules.items():
                existing = combined_graph.modules.get(mod_name)
                if existing is None:
                    combined_graph.modules[mod_name] = mod_info
                    combined_graph.dependencies[mod_name] = graph.dependencies.get(mod_name, [])
                elif existing.path != mod_info.path:
                    # The first one used to win silently (#165)
                    raise ResolverError(duplicate_module_message(mod_name, [existing.path, mod_info.path]))
        except ResolverError as e:
            sys.stdout.flush()
            print(f"  Module resolution failed: {e}", file=sys.stderr)
            return 1

    if not combined_graph.modules:
        print("Error: No modules found in source files", file=sys.stderr)
        return 1

    # Get build order
    try:
        order = resolver.topological_sort(combined_graph)
        print(f"    Build order: {', '.join(order)}")
    except ResolverError as e:
        sys.stdout.flush()
        print(f"  Dependency resolution failed: {e}", file=sys.stderr)
        return 1

    # Use combined_graph.modules as all_modules for the rest of the function
    all_modules = combined_graph.modules

    # Check for holes across all modules
    total_holes = 0
    for mod_name in order:
        info = all_modules[mod_name]
        for form in info.ast:
            total_holes += len(find_holes(form))
    if total_holes > 0:
        print(f"  Warning: {total_holes} unfilled holes")

    # Type check all modules
    print("  Type checking...")
    total_errors = 0
    total_warnings = 0

    if not native_checker_bin:
        print("Error: Native SLOP compiler not found. Run 'make build-native' to build the native toolchain.", file=sys.stderr)
        return 1

    # Use native type checker - pass files in dependency order
    source_files_ordered = [_native_path(all_modules[name].path) for name in order]
    cmd = [native_checker_bin, '--json'] + source_files_ordered
    result = subprocess.run(cmd, capture_output=True, encoding='utf-8')
    try:
        stdout = result.stdout
        stdout = stdout.replace('Error: Could not read file\n', '')
        all_diagnostics_json = json.loads(stdout)
        for mod_name, data in all_diagnostics_json.items():
            for diag in data.get('diagnostics', []):
                level = diag.get('level', 'error')
                msg = diag.get('message', '')
                line = diag.get('line', 0)
                col = diag.get('col', 0)
                if level == 'warning':
                    print(f"    [{mod_name}] warning at {line}:{col}: {msg}")
                    total_warnings += 1
                else:
                    print(f"    [{mod_name}] error at {line}:{col}: {msg}")
                    total_errors += 1
    except json.JSONDecodeError:
        if result.stderr:
            print(f"Native type checker output:\n{result.stderr}")
        if result.returncode != 0:
            print(f"  Type check failed with exit code {result.returncode}")
            return 1

    if total_errors > 0:
        print(f"  Type check failed: {total_errors} error(s)")
        return 1

    if total_warnings > 0:
        print(f"  Type check passed with {total_warnings} warning(s)")
    else:
        print("  Type check passed")

    # Transpile all modules to separate files
    print("  Transpiling to C...")
    results = {}
    if native_compiler_bin:
        # Use native compiler - it outputs JSON with per-module header/impl
        source_files_ordered = [_native_path(all_modules[name].path) for name in order]
        cmd = [str(native_compiler_bin), 'transpile'] + package_flags(
            {name: info.path for name, info in all_modules.items()}) + source_files_ordered
        result = subprocess.run(cmd, capture_output=True, encoding='utf-8')
        if result.returncode != 0:
            # Check if stderr contains actual errors (not just warnings)
            has_errors = False
            if result.stderr:
                for line in result.stderr.strip().split('\n'):
                    if ': error:' in line:
                        has_errors = True
            if has_errors or not result.stdout or not result.stdout.strip().startswith('{'):
                print(f"Native transpiler failed:")
                if result.stderr:
                    for line in result.stderr.strip().split('\n'):
                        print(f"    {line}")
                return 1
            print(f"  Warning: transpiler reported warnings, attempting to use output anyway")
            if result.stderr:
                for line in result.stderr.strip().split('\n')[:5]:
                    print(f"    {line}")
        elif result.stderr:
            # Forward warnings on success, as the single-file path does (#201)
            print(result.stderr, end='', file=sys.stderr)
        try:
            stdout = result.stdout
            # Strip noise from compiler output
            stdout = stdout.replace('Error: Could not read file\n', '')
            stdout = stdout.replace('Error: Could not open file\n', '')
            # Strip error messages embedded in stdout (file:line:col: error: ...)
            import re
            stdout = re.sub(r'[^\n{}"]+:\d+:\d+: error: [^\n]*\n', '', stdout)
            # Fix corrupted JSON start
            if stdout.startswith('{,'):
                stdout = '{' + stdout[2:]
            results = json.loads(stdout)
            # Convert from {"mod": {"header": ..., "impl": ...}} to {"mod": (header, impl)}
            results = {name: (data['header'], data['impl']) for name, data in results.items()}
        except json.JSONDecodeError as e:
            print(f"Failed to parse native transpiler output: {e}")
            return 1
    else:
        print("Error: Native SLOP compiler not found. Run 'make build-native' to build the native toolchain.", file=sys.stderr)
        return 1

    # Write to temp directory and compile
    runtime_path = _get_runtime_path()

    with tempfile.TemporaryDirectory() as tmpdir:
        c_files = []
        header_files = []
        for mod_name, (header, impl) in results.items():
            # Prefix with slop_ to avoid C stdlib conflicts
            c_mod_name = mod_name.replace('-', '_').replace('/', '_')
            header_path = os.path.join(tmpdir, f"slop_{c_mod_name}.h")
            impl_path = os.path.join(tmpdir, f"slop_{c_mod_name}.c")
            # Patch type errors in generated C - replace __type_error__ with __auto_type
            header = header.replace('__type_error__', '__auto_type')
            impl = impl.replace('__type_error__', '__auto_type')
            with open(header_path, 'w', encoding='utf-8') as f:
                f.write(header)
            with open(impl_path, 'w', encoding='utf-8') as f:
                if native_compiler_bin:
                    f.write('#include "slop_runtime.h"\n')
                    f.write(f'#include "slop_{c_mod_name}.h"\n\n')
                f.write(impl)
            c_files.append(impl_path)
            header_files.append((header_path, f"slop_{c_mod_name}.h"))

        print("  Compiling...")

        # Build link flags from config
        link_flags = []
        for lpath in link_paths:
            link_flags.extend(["-L", lpath])
        link_flags.extend(_link_lib_flags(link_libraries))

        if library_mode == 'static':
            # Compile to object files, then create static library
            obj_files = []
            for c_file in c_files:
                obj_file = c_file.replace('.c', '.o')
                compile_cmd = _cc_command() + ["-c", f"-O{opt_level}", "-I", str(runtime_path), "-I", tmpdir, "-o", obj_file, c_file]
                if debug:
                    compile_cmd.insert(1, "-g")
                    compile_cmd.insert(2, "-DSLOP_DEBUG")
                if no_range_checks:
                    compile_cmd.insert(1, "-DSLOP_NO_RANGE_CHECKS")
                if "pthread" in link_libraries:
                    compile_cmd.insert(1, "-DSLOP_INTERN_THREADSAFE")
                result = subprocess.run(compile_cmd, capture_output=True, encoding='utf-8', errors='replace')
                if result.returncode != 0:
                    print(f"Compilation failed:\n{result.stderr}")
                    return 1
                obj_files.append(obj_file)

            lib_file = f"{output}.a" if not output.endswith('.a') else output
            ar_cmd = ["ar", "rcs", lib_file] + obj_files
            result = subprocess.run(ar_cmd, capture_output=True, encoding='utf-8', errors='replace')
            if result.returncode != 0:
                print(f"Archive failed:\n{result.stderr}")
                return 1

            # Copy header files to output directory
            output_dir = Path(lib_file).parent
            for header_path, header_name in header_files:
                dest = output_dir / header_name
                import shutil
                shutil.copy(header_path, dest)
                print(f"  Header: {dest}")

            # Generate clean FFI header
            from slop.ffi import generate_ffi_header
            project_name = Path(output).stem.removeprefix("lib")
            ffi_header = generate_ffi_header(project_name, results, source_files_ordered)
            if ffi_header:
                ffi_path = output_dir / f"{project_name}.h"
                ffi_path.write_text(ffi_header, encoding='utf-8')
                print(f"  FFI header: {ffi_path}")

            print(f"✓ Built {lib_file}")

        elif library_mode == 'shared':
            lib_file = _shared_lib_path(output)
            compile_cmd = _cc_command() + ["-shared", "-fPIC", f"-O{opt_level}", "-I", str(runtime_path), "-I", tmpdir,
                          "-o", lib_file] + c_files + link_flags
            if debug:
                compile_cmd.insert(1, "-g")
                compile_cmd.insert(2, "-DSLOP_DEBUG")
            if no_range_checks:
                compile_cmd.insert(1, "-DSLOP_NO_RANGE_CHECKS")
            if "pthread" in link_libraries:
                compile_cmd.insert(1, "-DSLOP_INTERN_THREADSAFE")
            result = subprocess.run(compile_cmd, capture_output=True, encoding='utf-8', errors='replace')
            if result.returncode != 0:
                print(f"Compilation failed:\n{result.stderr}")
                return 1

            # Copy header files to output directory
            output_dir = Path(lib_file).parent
            for header_path, header_name in header_files:
                dest = output_dir / header_name
                import shutil
                shutil.copy(header_path, dest)
                print(f"  Header: {dest}")

            # Generate clean FFI header
            from slop.ffi import generate_ffi_header
            project_name = Path(output).stem.removeprefix("lib")
            ffi_header = generate_ffi_header(project_name, results, source_files_ordered)
            if ffi_header:
                ffi_path = output_dir / f"{project_name}.h"
                ffi_path.write_text(ffi_header, encoding='utf-8')
                print(f"  FFI header: {ffi_path}")

            print(f"✓ Built {lib_file}")

        else:
            # Default to static for library builds
            print("Error: sources-based build requires library mode (static or shared)", file=sys.stderr)
            return 1

    return 0


def cmd_build(args):
    """Full build pipeline"""
    try:
        # Load project config (auto-detect slop.toml or use explicit -c)
        config_path = getattr(args, 'config', None)
        project_cfg, build_cfg, _, _ = load_project_config(config_path)

        # Determine input file(s)
        # Priority: CLI argument > [build].sources > [project].entry
        input_path = None
        source_files = []  # For library builds from sources

        if hasattr(args, 'input') and args.input:
            input_path = Path(args.input)
        elif build_cfg and build_cfg.sources:
            # Library build from sources configuration
            from slop.discovery import discover_slop_files
            source_files = discover_slop_files(
                build_cfg.sources,
                pattern="*.slop",
                base_dir=Path.cwd()
            )
            if not source_files:
                print("Error: No .slop files found in [build].sources", file=sys.stderr)
                return 1
            print(f"Building library from {len(source_files)} source file(s)")
        elif project_cfg and project_cfg.entry:
            input_path = Path(project_cfg.entry)
            print(f"Using entry from slop.toml: {input_path}")
        else:
            print("Error: No input file specified, no [build].sources, and no [project].entry in slop.toml", file=sys.stderr)
            return 1

        # Merge config with CLI args (CLI wins)
        if build_cfg:
            # Determine default output name
            if input_path:
                default_output = input_path.stem
            elif project_cfg and project_cfg.name:
                default_output = project_cfg.name
            else:
                default_output = "output"

            output = args.output or build_cfg.output or default_output
            include_paths = (args.include or []) + build_cfg.include
            debug = args.debug or build_cfg.debug
            opt_level = args.optimize or build_cfg.optimize
            arena_cap = getattr(args, 'arena_cap', 0) or build_cfg.arena_cap
            no_arena_cap = getattr(args, 'no_arena_cap', False) or build_cfg.no_arena_cap
            no_range_checks = getattr(args, 'no_range_checks', False) or build_cfg.no_range_checks
            # Map build_type to library flag format
            if build_cfg.build_type == "static":
                library_mode = getattr(args, 'library', None) or "static"
            elif build_cfg.build_type == "shared":
                library_mode = getattr(args, 'library', None) or "shared"
            else:
                library_mode = getattr(args, 'library', None)
            link_libraries = build_cfg.libraries
            link_paths = build_cfg.library_paths
        else:
            output = args.output or (input_path.stem if input_path else "output")
            include_paths = args.include or []
            debug = args.debug
            opt_level = args.optimize or "2"
            arena_cap = getattr(args, 'arena_cap', 0)
            no_arena_cap = getattr(args, 'no_arena_cap', False)
            no_range_checks = getattr(args, 'no_range_checks', False)
            library_mode = getattr(args, 'library', None)
            link_libraries = []
            link_paths = []

        # libm is part of libc on macOS but separate on Linux, where mathlib
        # and any (ffi "math.h" ...) fail to link without it (#177). A copy,
        # so build_cfg's list is left as configured.
        if "m" not in link_libraries:
            link_libraries = list(link_libraries) + ["m"]

        # Add standard library paths by default
        stdlib_paths = paths.get_stdlib_include_paths()
        for stdlib_path in stdlib_paths:
            if str(stdlib_path) not in include_paths:
                include_paths.append(str(stdlib_path))

        # For sources-based library build, force library mode if not set
        if source_files and not library_mode and build_cfg.build_type != "executable":
            library_mode = "static"
            print(f"  Defaulting to static library for sources-based build")

        # Library builds use ar and -shared -fPIC with .a/.so names, which
        # Windows toolchains don't take as they are
        if library_mode and _WINDOWS:
            print("Error: library builds aren't supported on Windows yet. Build an "
                  "executable, or compile the C from 'slop transpile' with your own "
                  "toolchain.", file=sys.stderr)
            return 1

        if source_files:
            print(f"Building library -> {output}")
        else:
            print(f"Building {input_path} -> {output}")

        # Find native toolchain components
        native_checker_bin = None
        native_compiler_bin = None
        parser_bin = find_native_component('parser')
        if parser_bin:
            print(f"  Using native parser: {parser_bin}")
        native_checker_bin = find_native_component('checker')
        # Prefer merged slop-compiler (runs checker+transpiler with AST annotations)
        # Skip merged compiler when --skip-check is used (it integrates checking)
        skip_check = getattr(args, 'skip_check', False)
        native_compiler_bin = find_native_component('compiler') if not skip_check else None
        if native_compiler_bin:
            print(f"  Using native compiler: {native_compiler_bin}")
        elif native_checker_bin:
            print(f"  Using native type checker: {native_checker_bin}")
        if not native_compiler_bin and not skip_check:
            print("Error: Native SLOP compiler not found. Run 'make build-native' to build the native toolchain.", file=sys.stderr)
            return 1

        # Create output directory if needed
        output_dir = Path(output).parent
        if output_dir and str(output_dir) != '.':
            output_dir.mkdir(parents=True, exist_ok=True)

        # Handle sources-based library build (multiple source files)
        if source_files:
            return _build_library_from_sources(
                source_files=source_files,
                output=output,
                include_paths=include_paths,
                debug=debug,
                opt_level=opt_level,
                library_mode=library_mode,
                link_libraries=link_libraries,
                link_paths=link_paths,
                native_compiler_bin=native_compiler_bin,
                native_checker_bin=native_checker_bin,
                arena_cap=arena_cap,
                no_arena_cap=no_arena_cap,
                no_range_checks=no_range_checks,
            )

        # Parse
        print("  Parsing...")
        ast = parse_file(str(input_path))

        # Check if this is a multi-module build
        search_paths = [Path(p) for p in include_paths]
        is_multi_module = _has_imports(ast)

        if is_multi_module:
            # Multi-module build
            print("  Resolving modules...")
            resolver = ModuleResolver(search_paths)
            try:
                graph = resolver.build_dependency_graph(input_path)
                order = resolver.topological_sort(graph)
                print(f"    Build order: {', '.join(order)}")
            except ResolverError as e:
                print(f"  Module resolution failed: {e}")
                return 1

            # Validate imports
            errors = resolver.validate_imports(graph)
            if errors:
                for e in errors:
                    print(f"    {e}")
                print(f"  Import validation failed: {len(errors)} error(s)")
                return 1

            # Check for holes across all modules
            total_holes = 0
            for mod_name in order:
                info = graph.modules[mod_name]
                for form in info.ast:
                    total_holes += len(find_holes(form))
            if total_holes > 0:
                print(f"  Warning: {total_holes} unfilled holes")

            # Type check all modules
            total_errors = 0
            total_warnings = 0

            skip_check = getattr(args, 'skip_check', False)
            if skip_check:
                print("  Type check skipped (--skip-check)")
            elif native_compiler_bin:
                # Merged compiler integrates checking into transpile step
                print("  Type checking (integrated into transpile step)")
            elif native_checker_bin:
                # Use native type checker - pass files in dependency order
                import subprocess
                import json
                source_files = [_native_path(graph.modules[name].path) for name in order]
                cmd = [native_checker_bin, '--json'] + source_files
                result = subprocess.run(cmd, capture_output=True, encoding='utf-8')
                # Note: native checker returns non-zero on errors, but we still
                # want to parse the JSON to show the diagnostics
                try:
                    stdout = result.stdout
                    stdout = stdout.replace('Error: Could not read file\n', '')
                    all_diagnostics_json = json.loads(stdout)
                    for mod_name, data in all_diagnostics_json.items():
                        for diag in data.get('diagnostics', []):
                            level = diag.get('level', 'error')
                            msg = diag.get('message', '')
                            line = diag.get('line', 0)
                            col = diag.get('col', 0)
                            if level == 'warning':
                                print(f"    [{mod_name}] warning at {line}:{col}: {msg}")
                                total_warnings += 1
                            else:
                                print(f"    [{mod_name}] error at {line}:{col}: {msg}")
                                total_errors += 1
                except json.JSONDecodeError as e:
                    # If JSON parsing fails, show stderr
                    if result.stderr:
                        print(f"Native type checker output:\n{result.stderr}")
                    if result.returncode != 0:
                        print(f"  Type check failed with exit code {result.returncode}")
                        return 1
            if total_errors > 0:
                print(f"  Type check failed: {total_errors} error(s)")
                return 1

            if total_warnings > 0:
                print(f"  Type check passed with {total_warnings} warning(s)")
            else:
                print("  Type check passed")

            # Transpile all modules to separate files
            print("  Transpiling to C...")
            import tempfile
            import subprocess
            import json

            results = {}
            if native_compiler_bin:
                # Use native compiler - it outputs JSON with per-module header/impl
                source_files = [_native_path(graph.modules[name].path) for name in order]
                cmd = [str(native_compiler_bin), 'transpile'] + package_flags(
                    {name: info.path for name, info in graph.modules.items()}) + source_files
                result = subprocess.run(cmd, capture_output=True, encoding='utf-8')
                if result.returncode != 0:
                    # Check if stderr contains actual errors (not just warnings)
                    has_errors = False
                    if result.stderr:
                        for line in result.stderr.strip().split('\n'):
                            if ': error:' in line:
                                has_errors = True
                    if has_errors or not result.stdout or not result.stdout.strip().startswith('{'):
                        print(f"Native transpiler failed:")
                        if result.stderr:
                            for line in result.stderr.strip().split('\n'):
                                print(f"    {line}")
                        return 1
                    print(f"  Warning: transpiler reported warnings, attempting to use output anyway")
                    if result.stderr:
                        for line in result.stderr.strip().split('\n')[:5]:
                            print(f"    {line}")
                elif result.stderr:
                    # Forward warnings on success, as the single-file path does (#201)
                    print(result.stderr, end='', file=sys.stderr)
                try:
                    stdout = result.stdout
                    # Strip noise from compiler output
                    stdout = stdout.replace('Error: Could not read file\n', '')
                    stdout = stdout.replace('Error: Could not open file\n', '')
                    import re
                    stdout = re.sub(r'[^\n{}"]+:\d+:\d+: error: [^\n]*\n', '', stdout)
                    if stdout.startswith('{,'):
                        stdout = '{' + stdout[2:]
                    results = json.loads(stdout)
                    # Convert from {"mod": {"header": ..., "impl": ...}} to {"mod": (header, impl)}
                    results = {name: (data['header'], data['impl']) for name, data in results.items()}
                except json.JSONDecodeError as e:
                    print(f"Failed to parse native transpiler output: {e}")
                    return 1
            else:
                print("Error: Native SLOP compiler not found. Run 'make build-native' to build the native toolchain.", file=sys.stderr)
                return 1

            # Write to temp directory and compile
            runtime_path = _get_runtime_path()

            with tempfile.TemporaryDirectory() as tmpdir:
                c_files = []
                for mod_name, (header, impl) in results.items():
                    # Prefix with slop_ to avoid C stdlib conflicts (e.g., ctype.h)
                    c_mod_name = mod_name.replace('-', '_').replace('/', '_')
                    header_path = os.path.join(tmpdir, f"slop_{c_mod_name}.h")
                    impl_path = os.path.join(tmpdir, f"slop_{c_mod_name}.c")
                    # Patch type errors in generated C
                    header = header.replace('__type_error__', '__auto_type')
                    impl = impl.replace('__type_error__', '__auto_type')
                    with open(header_path, 'w', encoding='utf-8') as f:
                        f.write(header)
                    with open(impl_path, 'w', encoding='utf-8') as f:
                        # Native transpiler impl doesn't include headers, add them
                        if native_compiler_bin:
                            f.write('#include "slop_runtime.h"\n')
                            f.write(f'#include "slop_{c_mod_name}.h"\n\n')
                        f.write(impl)
                    c_files.append(impl_path)

                print("  Compiling...")

                # Build link flags from config
                link_flags = []
                for lpath in link_paths:
                    link_flags.extend(["-L", lpath])
                link_flags.extend(_link_lib_flags(link_libraries))

                if library_mode == 'static':
                    # Compile to object files, then create static library
                    obj_files = []
                    for c_file in c_files:
                        obj_file = c_file.replace('.c', '.o')
                        compile_cmd = _cc_command() + ["-c", f"-O{opt_level}", "-I", str(runtime_path), "-I", tmpdir, "-o", obj_file, c_file]
                        if debug:
                            compile_cmd.insert(1, "-g")
                            compile_cmd.insert(2, "-DSLOP_DEBUG")
                        if no_range_checks:
                            compile_cmd.insert(1, "-DSLOP_NO_RANGE_CHECKS")
                        if no_arena_cap:
                            compile_cmd.insert(1, "-DSLOP_ARENA_NO_CAP")
                        elif arena_cap:
                            compile_cmd.insert(1, f"-DSLOP_ARENA_MAX_TOTAL_BYTES={arena_cap}")
                        if "pthread" in link_libraries:
                            compile_cmd.insert(1, "-DSLOP_INTERN_THREADSAFE")
                        result = subprocess.run(compile_cmd, capture_output=True, encoding='utf-8', errors='replace')
                        if result.returncode != 0:
                            print(f"Compilation failed:\n{result.stderr}")
                            return 1
                        obj_files.append(obj_file)

                    lib_file = f"{output}.a" if not output.endswith('.a') else output
                    ar_cmd = ["ar", "rcs", lib_file] + obj_files
                    result = subprocess.run(ar_cmd, capture_output=True, encoding='utf-8', errors='replace')
                    if result.returncode != 0:
                        print(f"Archive failed:\n{result.stderr}")
                        return 1
                    print(f"✓ Built {lib_file}")

                elif library_mode == 'shared':
                    lib_file = _shared_lib_path(output)
                    compile_cmd = _cc_command() + ["-shared", "-fPIC", f"-O{opt_level}", "-I", str(runtime_path), "-I", tmpdir,
                                  "-o", lib_file] + c_files + link_flags
                    if debug:
                        compile_cmd.insert(1, "-g")
                        compile_cmd.insert(2, "-DSLOP_DEBUG")
                    if no_range_checks:
                        compile_cmd.insert(1, "-DSLOP_NO_RANGE_CHECKS")
                    if no_arena_cap:
                        compile_cmd.insert(1, "-DSLOP_ARENA_NO_CAP")
                    elif arena_cap:
                        compile_cmd.insert(1, f"-DSLOP_ARENA_MAX_TOTAL_BYTES={arena_cap}")
                    if "pthread" in link_libraries:
                        compile_cmd.insert(1, "-DSLOP_INTERN_THREADSAFE")
                    result = subprocess.run(compile_cmd, capture_output=True, encoding='utf-8', errors='replace')
                    if result.returncode != 0:
                        print(f"Compilation failed:\n{result.stderr}")
                        return 1
                    print(f"✓ Built {lib_file}")

                else:
                    # Default: build executable
                    output = _exe_path(output)
                    compile_cmd = _cc_command() + [f"-O{opt_level}", "-I", str(runtime_path), "-I", tmpdir, "-o", output] + c_files + link_flags
                    if debug:
                        compile_cmd.insert(1, "-g")
                        compile_cmd.insert(2, "-DSLOP_DEBUG")
                    if no_range_checks:
                        compile_cmd.insert(1, "-DSLOP_NO_RANGE_CHECKS")
                    if no_arena_cap:
                        compile_cmd.insert(1, "-DSLOP_ARENA_NO_CAP")
                    elif arena_cap:
                        compile_cmd.insert(1, f"-DSLOP_ARENA_MAX_TOTAL_BYTES={arena_cap}")
                    if "pthread" in link_libraries:
                        compile_cmd.insert(1, "-DSLOP_INTERN_THREADSAFE")
                    result = subprocess.run(compile_cmd, capture_output=True, encoding='utf-8', errors='replace')
                    if result.returncode != 0:
                        print(f"Compilation failed:\n{result.stderr}")
                        return 1
                    print(f"✓ Built {output}")

            return 0

        else:
            # Single-file build (backward compatible)
            # Check for holes
            total_holes = sum(len(find_holes(form)) for form in ast)
            if total_holes > 0:
                print(f"  Warning: {total_holes} unfilled holes")

            # Type check
            print("  Type checking...")
            if native_checker_bin:
                # Use native type checker
                import subprocess
                check_result = subprocess.run(
                    [str(native_checker_bin), str(input_path)],
                    capture_output=True,
                    encoding='utf-8',
                )
                # Print output (contains warnings/errors)
                if check_result.stdout:
                    for line in check_result.stdout.strip().split('\n'):
                        if line:
                            print(f"    {line}")
                if check_result.returncode != 0:
                    print(f"  Type check failed")
                    return 1
            # Transpile using native transpiler
            print("  Transpiling to C...")
            native_module_headers = {}  # Module headers from native transpiler (for library builds)

            if library_mode and native_compiler_bin:
                # For library builds with native transpiler, use split output to get separate header
                split_results, success = transpile_native_split(str(input_path))
                # Name the header after the (module ...) form, which need not
                # match the file name (#304)
                module_name = input_path.stem
                if success and module_name not in split_results:
                    if len(split_results) != 1:
                        names = ', '.join(sorted(split_results)) or 'none'
                        print(f"  Error: expected one module in {input_path}, the transpiler "
                              f"produced {len(split_results)} ({names})", file=sys.stderr)
                        return 1
                    module_name = next(iter(split_results))
                if success:
                    c_mod_name = module_name.replace('-', '_').replace('/', '_')
                    header, impl = split_results[module_name]
                    native_module_headers[module_name] = header
                    # Build C file with proper includes
                    c_code = f'#include "slop_runtime.h"\n#include "slop_{c_mod_name}.h"\n\n{impl}'
                else:
                    print("  Native transpiler failed", file=sys.stderr)
                    return 1
            elif native_compiler_bin:
                c_code, success = transpile_native(str(input_path))
                if not success:
                    # transpile_native has already forwarded the errors to stderr
                    print("  Native transpiler failed", file=sys.stderr)
                    return 1

        c_file = f"{output}.c"
        with open(c_file, 'w', encoding='utf-8') as f:
            f.write(c_code)

        # Write module header for library builds (needed for C interop)
        if library_mode and native_module_headers:
            # Use same directory as output for header files
            output_dir = os.path.dirname(output) or '.'
            for mod_name, header in native_module_headers.items():
                c_mod_name = mod_name.replace('-', '_').replace('/', '_')
                header_path = os.path.join(output_dir, f"slop_{c_mod_name}.h")
                with open(header_path, 'w', encoding='utf-8') as f:
                    f.write(header)
                print(f"  Module header: {header_path}")

            # Generate clean FFI header
            from slop.ffi import generate_ffi_header
            project_name = Path(output).stem.removeprefix("lib")
            results_for_ffi = {mod_name: (h, "") for mod_name, h in native_module_headers.items()}
            ffi_header = generate_ffi_header(project_name, results_for_ffi, [str(input_path)])
            if ffi_header:
                ffi_path = os.path.join(output_dir, f"{project_name}.h")
                Path(ffi_path).write_text(ffi_header, encoding='utf-8')
                print(f"  FFI header: {ffi_path}")

        # Compile
        print("  Compiling...")
        import subprocess

        runtime_path = _get_runtime_path()

        # Build link flags from config
        link_flags = []
        for lpath in link_paths:
            link_flags.extend(["-L", lpath])
        link_flags.extend(_link_lib_flags(link_libraries))

        if library_mode == 'static':
            # Compile to object file, then create static library
            obj_file = f"{output}.o"
            # Keep a suffix -o already has: -o m.a writes m.a, not m.a.a (#304)
            lib_file = f"{output}.a" if not output.endswith('.a') else output

            compile_cmd = _cc_command() + ["-c", f"-O{opt_level}", "-I", str(runtime_path), "-o", obj_file, c_file]
            if debug:
                compile_cmd.insert(1, "-g")
                compile_cmd.insert(2, "-DSLOP_DEBUG")
            if no_range_checks:
                compile_cmd.insert(1, "-DSLOP_NO_RANGE_CHECKS")
            if no_arena_cap:
                compile_cmd.insert(1, "-DSLOP_ARENA_NO_CAP")
            elif arena_cap:
                compile_cmd.insert(1, f"-DSLOP_ARENA_MAX_TOTAL_BYTES={arena_cap}")
            if "pthread" in link_libraries:
                compile_cmd.insert(1, "-DSLOP_INTERN_THREADSAFE")

            result = subprocess.run(compile_cmd, capture_output=True, encoding='utf-8', errors='replace')
            if result.returncode != 0:
                print(f"Compilation failed:\n{result.stderr}")
                return 1

            ar_cmd = ["ar", "rcs", lib_file, obj_file]
            result = subprocess.run(ar_cmd, capture_output=True, encoding='utf-8', errors='replace')
            if result.returncode != 0:
                print(f"Archive failed:\n{result.stderr}")
                return 1

            # Clean up the object file and the intermediate C. A debug build
            # keeps the C: its debug info names that file
            Path(obj_file).unlink(missing_ok=True)
            if not debug:
                Path(c_file).unlink(missing_ok=True)
            print(f"✓ Built {lib_file}")

        elif library_mode == 'shared':
            # Compile to shared library
            lib_file = _shared_lib_path(output)

            compile_cmd = _cc_command() + ["-shared", "-fPIC", f"-O{opt_level}", "-I", str(runtime_path),
                          "-o", lib_file, c_file] + link_flags
            if debug:
                compile_cmd.insert(1, "-g")
                compile_cmd.insert(2, "-DSLOP_DEBUG")
            if no_range_checks:
                compile_cmd.insert(1, "-DSLOP_NO_RANGE_CHECKS")
            if no_arena_cap:
                compile_cmd.insert(1, "-DSLOP_ARENA_NO_CAP")
            elif arena_cap:
                compile_cmd.insert(1, f"-DSLOP_ARENA_MAX_TOTAL_BYTES={arena_cap}")
            if "pthread" in link_libraries:
                compile_cmd.insert(1, "-DSLOP_INTERN_THREADSAFE")

            result = subprocess.run(compile_cmd, capture_output=True, encoding='utf-8', errors='replace')
            if result.returncode != 0:
                print(f"Compilation failed:\n{result.stderr}")
                return 1

            if not debug:
                Path(c_file).unlink(missing_ok=True)
            print(f"✓ Built {lib_file}")

        else:
            # Default: build executable
            output = _exe_path(output)
            compile_cmd = _cc_command() + [
                f"-O{opt_level}",
                "-I", str(runtime_path),
                "-o", output,
                c_file,
            ] + link_flags

            if debug:
                compile_cmd.insert(1, "-g")
                compile_cmd.insert(2, "-DSLOP_DEBUG")
            if no_range_checks:
                compile_cmd.insert(1, "-DSLOP_NO_RANGE_CHECKS")
            if no_arena_cap:
                compile_cmd.insert(1, "-DSLOP_ARENA_NO_CAP")
            elif arena_cap:
                compile_cmd.insert(1, f"-DSLOP_ARENA_MAX_TOTAL_BYTES={arena_cap}")
            if "pthread" in link_libraries:
                compile_cmd.insert(1, "-DSLOP_INTERN_THREADSAFE")

            result = subprocess.run(compile_cmd, capture_output=True, encoding='utf-8', errors='replace')

            if result.returncode != 0:
                print(f"Compilation failed:\n{result.stderr}")
                return 1

            print(f"✓ Built {output}")
        return 0
    except Exception as e:
        print(f"Error: {e}", file=sys.stderr)
        return 1


def cmd_derive(args):
    """Derive SLOP types from external schemas

    The output is one module named after the output file (or, printing to
    stdout, the input file), so it can be imported under that name. Schema
    constructs with no SLOP equivalent are reported as warnings on stderr.
    """
    from slop.schema_converter import convert_json_schema, convert_sql, convert_openapi

    input_path = Path(args.input)

    # Auto-detect format
    if args.format:
        fmt = args.format
    else:
        fmt = _detect_format(input_path)

    # Get storage mode (only applies to OpenAPI)
    storage_mode = getattr(args, 'storage', None) or 'stub'
    module_name = Path(args.output).stem if args.output else input_path.stem
    warnings = []

    try:
        if fmt == 'sql':
            output = convert_sql(str(input_path), module_name=module_name,
                                 warnings=warnings)
        elif fmt == 'openapi':
            output = convert_openapi(str(input_path), storage_mode=storage_mode,
                                     module_name=module_name, warnings=warnings)
        else:  # jsonschema
            output = convert_json_schema(str(input_path), module_name=module_name,
                                         warnings=warnings)

        for warning in warnings:
            print(f"warning: {warning}", file=sys.stderr)

        if args.output:
            Path(args.output).write_text(output, encoding='utf-8')
            print(f"Wrote {args.output}")
        else:
            print(output)

        return 0
    except Exception as e:
        print(f"Error: {e}", file=sys.stderr)
        return 1


def _detect_format(path: Path) -> str:
    """Auto-detect schema format from file"""
    suffix = path.suffix.lower()

    if suffix == '.sql':
        return 'sql'
    elif suffix in ('.yaml', '.yml', '.json'):
        # Check content for OpenAPI vs JSON Schema
        try:
            data = _load_spec(str(path))
            if 'openapi' in data or 'swagger' in data or 'paths' in data:
                return 'openapi'
            else:
                return 'jsonschema'
        except Exception:
            return 'jsonschema'
    else:
        return 'jsonschema'


def _load_spec(path: str) -> dict:
    """Load spec from JSON or YAML file"""
    from slop.schema_converter import load_spec
    return load_spec(path)


def cmd_format(args):
    """Format SLOP source code."""
    from slop.formatter import format_source
    from slop.parser import read_source

    exit_code = 0
    for filepath in args.input:
        try:
            # newline='' both ways, so a \r in a string literal or a CRLF
            # line ending is written back as it was read
            source = read_source(filepath)
            formatted = format_source(source)

            if args.check:
                # Check mode - just report if file needs formatting
                if source != formatted:
                    print(f"{filepath}: needs formatting")
                    exit_code = 1
            elif args.stdout:
                # Print to stdout
                print(formatted, end='')
            else:
                # Default - format in place
                if source != formatted:
                    with open(filepath, 'w', newline='', encoding='utf-8') as f:
                        f.write(formatted)
                    print(f"Formatted {filepath}")
                else:
                    print(f"{filepath} unchanged")

        except Exception as e:
            print(f"Error formatting {filepath}: {e}", file=sys.stderr)
            exit_code = 1

    return exit_code


def cmd_ref(args):
    """Display language reference for AI assistants"""
    from slop.reference import get_reference, list_topics, TOPICS
    from slop import paths

    # Build stdlib module mapping
    stdlib_modules = {p.stem: p for p in paths.list_stdlib_modules()}

    if args.list:
        # Static topics
        for topic in list_topics():
            print(topic)
        # Dynamic stdlib modules
        for module_name in sorted(stdlib_modules.keys()):
            print(f"{module_name} (stdlib)")
        return 0

    topic = args.topic or 'all'

    # Check if it's a stdlib module - generate docs dynamically
    module_path = (paths.find_stdlib_module(topic)
                   if topic != 'all' and topic not in TOPICS else None)
    if module_path:
        try:
            ast = parse_file(str(module_path))
            doc = extract_documentation(ast)
            print(render_markdown(doc))
            return 0
        except Exception as e:
            print(f"Error generating docs for {topic}: {e}", file=sys.stderr)
            return 1

    # Existing static topic handling
    if topic != 'all' and topic not in TOPICS:
        print(f"Unknown topic: {topic}", file=sys.stderr)
        print(f"Available: {', '.join(list_topics())}", file=sys.stderr)
        print(f"Stdlib modules: {', '.join(sorted(stdlib_modules.keys()))}", file=sys.stderr)
        return 1

    print(get_reference(topic))
    return 0


def _run_tests_multi(args, test_files: list, toml_cfg, config_dir, build_cfg, test_cfg) -> int:
    """Run tests on multiple files and aggregate results.

    Args:
        args: CLI arguments
        test_files: List of Path objects for files to test
        toml_cfg: Loaded TOML config dict
        config_dir: Path to config directory
        build_cfg: BuildConfig instance
        test_cfg: TestConfig instance

    Returns:
        0 if all tests pass, 1 if any fail
    """
    import io
    import contextlib

    total_files = len(test_files)
    passed_files = 0
    failed_files = 0
    no_tests_files = 0
    total_tests = 0
    failed_tests = 0
    error_files = 0

    print(f"Running tests on {total_files} file(s)...")
    print()

    for i, test_file in enumerate(test_files, 1):
        rel_path = test_file
        try:
            rel_path = test_file.relative_to(Path.cwd())
        except ValueError:
            pass

        print(f"[{i}/{total_files}] Testing {rel_path}")

        # Create a copy of args with the single file
        class SingleFileArgs:
            pass

        single_args = SingleFileArgs()
        single_args.input = str(test_file)
        single_args.include = list(args.include) if args.include else []
        single_args.verbose = getattr(args, 'verbose', False)
        single_args.rebuild = getattr(args, 'rebuild', False)

        # Add include paths from build config
        if build_cfg and build_cfg.include and config_dir:
            for p in build_cfg.include:
                inc_path = (config_dir / p).resolve()
                if inc_path.exists() and str(inc_path) not in single_args.include:
                    single_args.include.append(str(inc_path))

        # Run test on single file by calling cmd_test directly
        # Capture stdout/stderr to parse results
        stdout_capture = io.StringIO()
        stderr_capture = io.StringIO()

        try:
            with contextlib.redirect_stdout(stdout_capture), contextlib.redirect_stderr(stderr_capture):
                returncode = cmd_test(single_args)
        except Exception as e:
            returncode = 1
            stderr_capture.write(str(e))

        output = stdout_capture.getvalue()
        stderr_output = stderr_capture.getvalue()

        # Parse results from output
        import re

        # Extract individual test results for verbose output
        # Patterns: "fn-name(...) -> PASS" or "fn-name(...) -> FAIL"
        test_results = []
        for line in output.split('\n'):
            if '-> PASS' in line or '-> FAIL' in line:
                test_results.append(line.strip())

        if returncode != 0:
            failed_files += 1
            if test_results:
                # Some tests ran but there were failures
                matches = re.findall(r'FAIL', output)
                failed_in_file = len(matches)
                failed_tests += failed_in_file
                match = re.search(r'(\d+) test case\(s\)', output)
                if match:
                    total_tests += int(match.group(1))
                print(f"  FAILED")
                # Always show individual test results for failed files
                for result in test_results:
                    if '-> FAIL' in result:
                        print(f"    ✗ {result}")
                    elif args.verbose:
                        print(f"    {result}")
            else:
                # No tests ran — error during resolution/transpilation/compilation
                error_files += 1
                print(f"  ERROR (failed before tests ran)")
            # Show stderr for failures, filtering out compiler warnings
            if stderr_output.strip():
                stderr_lines = [l for l in stderr_output.strip().split('\n')
                                if l.strip() and not l.strip().startswith('warning:')]
                if stderr_lines:
                    if args.verbose:
                        for line in stderr_lines:
                            print(f"    {line}")
                    else:
                        for line in stderr_lines[:3]:
                            print(f"    {line}")
                        if len(stderr_lines) > 3:
                            print(f"    ... ({len(stderr_lines) - 3} more lines, use -v for full output)")
            # For ERROR files, also extract error diagnostics from stdout
            if not test_results and output.strip():
                error_lines = [l.strip() for l in output.split('\n')
                               if any(kw in l for kw in ['failed:', 'error:', 'Error:'])]
                for line in error_lines[:5]:
                    print(f"    {line}")
        elif "No @example annotations found" in output or "No testable @example" in output:
            no_tests_files += 1
            print(f"  No tests found")
            # Show stderr in verbose mode, excluding compiler warnings
            if args.verbose and stderr_output.strip():
                for line in stderr_output.strip().split('\n'):
                    if line.strip() and not line.strip().startswith('warning:'):
                        print(f"    {line}")
        else:
            # Extract test count from output
            match = re.search(r'(\d+) test case\(s\)', output)
            if match:
                tests_in_file = int(match.group(1))
                total_tests += tests_in_file
            # Also check for "X passed" pattern
            match = re.search(r'(\d+) passed', output)
            if match:
                tests_in_file = int(match.group(1))
                if tests_in_file > 0:
                    total_tests = max(total_tests, tests_in_file)
            passed_files += 1
            if test_results:
                print(f"  PASSED ({len(test_results)} tests)")
            else:
                print(f"  PASSED (no test output captured)")
            # Show individual test results in verbose mode
            if args.verbose and test_results:
                for result in test_results:
                    print(f"    {result}")
            # Show stderr in verbose mode, excluding compiler warnings
            if args.verbose and stderr_output.strip():
                for line in stderr_output.strip().split('\n'):
                    if line.strip() and not line.strip().startswith('warning:'):
                        print(f"    {line}")

    # Print summary
    print()
    print("=" * 50)
    print(f"Test Summary:")
    print(f"  Files tested:  {total_files}")
    print(f"  Files passed:  {passed_files}")
    print(f"  Files failed:  {failed_files}")
    if error_files > 0:
        print(f"    (of which {error_files} failed before tests ran)")
    print(f"  Files skipped: {no_tests_files} (no @example annotations)")
    if total_tests > 0:
        print(f"  Total tests:   {total_tests}")
        if failed_tests > 0:
            print(f"  Tests failed:  {failed_tests}")

    if failed_files > 0:
        if error_files > 0 and error_files == failed_files:
            print(f"\n{failed_files} file(s) had errors (no tests ran)")
        elif error_files > 0:
            print(f"\n{failed_files} file(s) had failures ({error_files} errors, {failed_files - error_files} test failures)")
        else:
            print(f"\n{failed_files} file(s) had failing tests")
        return 1
    elif passed_files > 0:
        print(f"\nAll {passed_files} file(s) passed")
        return 0
    else:
        print(f"\nNo tests were run")
        return 0


def cmd_test(args):
    """Run tests from @example annotations"""
    import subprocess
    import tempfile
    from slop.parser import Symbol, Number, String

    try:
        # Determine what to test:
        # 1. CLI argument (file or directory)
        # 2. [test].sources from slop.toml
        input_arg = getattr(args, 'input', None)

        # Load project config
        config_dir = None
        toml_cfg = None
        project_cfg, build_cfg, test_cfg, _ = load_project_config()

        if project_cfg:
            config_dir = Path.cwd()
            try:
                import tomllib
                with open(config_dir / 'slop.toml', 'rb') as f:
                    toml_cfg = tomllib.load(f)
            except Exception:
                pass

        # Determine files to test
        test_files = []

        if input_arg:
            input_path = Path(input_arg)
            if input_path.is_dir():
                # Directory specified - discover all .slop files
                from slop.discovery import discover_slop_files
                pattern = test_cfg.pattern if test_cfg else "*.slop"
                exclude = test_cfg.exclude if test_cfg else []
                test_files = discover_slop_files(
                    [str(input_path)],
                    pattern=pattern,
                    exclude=exclude,
                    base_dir=Path.cwd()
                )
                if not test_files:
                    print(f"No .slop files found in {input_path}")
                    return 0
            else:
                # Single file specified
                test_files = [input_path.resolve()]
        elif test_cfg and test_cfg.sources:
            # Use [test].sources from slop.toml
            from slop.discovery import discover_slop_files
            test_files = discover_slop_files(
                test_cfg.sources,
                pattern=test_cfg.pattern,
                exclude=test_cfg.exclude,
                base_dir=Path.cwd()
            )
            if not test_files:
                print("No .slop files found in [test].sources")
                return 0
            print(f"Testing {len(test_files)} file(s) from [test].sources")
        else:
            print("Error: No input file specified and no [test].sources in slop.toml", file=sys.stderr)
            return 1

        # Run tests on multiple files or single file
        if len(test_files) > 1:
            return _run_tests_multi(args, test_files, toml_cfg, config_dir, build_cfg, test_cfg)

        # Single file mode - use original logic
        input_path = test_files[0]

        # Re-find config_dir relative to input file if not already set
        if not config_dir:
            for parent in input_path.resolve().parents:
                if (parent / 'slop.toml').exists():
                    config_dir = parent
                    break

        if not toml_cfg and config_dir:
            import tomllib
            with open(config_dir / 'slop.toml', 'rb') as f:
                toml_cfg = tomllib.load(f)

        if toml_cfg and config_dir:
            # Collect include paths from both [build] and [test] sections
            # [test].include takes precedence for test command
            build_section = toml_cfg.get('build', {})
            test_section = toml_cfg.get('test', {})

            # Add [test].include paths first (higher priority)
            test_include_paths = test_section.get('include', [])
            for p in test_include_paths:
                inc_path = (config_dir / p).resolve()
                if inc_path.exists() and str(inc_path) not in [str(Path(x).resolve()) for x in args.include]:
                    args.include.append(str(inc_path))

            # Then add [build].include paths (if not already present)
            build_include_paths = build_section.get('include', [])
            for p in build_include_paths:
                inc_path = (config_dir / p).resolve()
                if inc_path.exists() and str(inc_path) not in [str(Path(x).resolve()) for x in args.include]:
                    args.include.append(str(inc_path))

        # ===== Auto-resolve and transpile dependencies =====
        # Set up search paths for module resolution
        search_paths = [Path(p) for p in args.include]
        search_paths.append(input_path.resolve().parent)
        # Add standard library paths
        search_paths.extend(paths.get_stdlib_include_paths())

        # Determine cache directory from config or use default
        test_section = toml_cfg.get('test', {}) if toml_cfg else {}
        cache_dir = Path(test_section.get('cache', '.slop-test'))
        if config_dir:
            cache_dir = config_dir / cache_dir

        # Build dependency graph for the test file
        resolver = ModuleResolver(search_paths)
        try:
            graph = resolver.build_dependency_graph(input_path.resolve())
        except ResolverError as e:
            print(f"Module resolution error: {e}", file=sys.stderr)
            return 1

        # Validate imports
        errors = resolver.validate_imports(graph)
        if errors:
            for err in errors:
                print(f"Import error: {err}", file=sys.stderr)
            return 1

        # Get build order (dependencies first)
        try:
            build_order = resolver.topological_sort(graph)
        except ResolverError as e:
            print(f"Dependency error: {e}", file=sys.stderr)
            return 1

        # Find native tester
        native_tester_bin = find_native_component('tester')
        use_native = native_tester_bin is not None

        # Transpile each dependency (except the test file itself)
        # SKIP for native path - native transpiler handles deps internally with full
        # cross-module type information, avoiding incorrect fallback to memcmp for unions
        test_module_name = input_path.stem
        if not use_native:
            cache_dir.mkdir(exist_ok=True)
            for mod_name in build_order:
                if graph.modules[mod_name].path == input_path.resolve():
                    continue  # Skip the test file itself

                module_info = graph.modules[mod_name]
                c_mod_name = mod_name.replace('-', '_').replace('/', '_')
                header_path = cache_dir / f"slop_{c_mod_name}.h"

                # Check if needs retranspile (mtime-based caching)
                force_rebuild = getattr(args, 'rebuild', False)
                if not force_rebuild and header_path.exists() and header_path.stat().st_mtime > module_info.path.stat().st_mtime:
                    continue  # Already up to date

                print(f"  Transpiling dependency: {mod_name}")
                if not transpile_to_cache(module_info.path, cache_dir, search_paths):
                    print(f"Failed to transpile dependency: {mod_name}", file=sys.stderr)
                    return 1

        # Add cache dir to include paths for compilation
        if str(cache_dir) not in args.include:
            args.include.append(str(cache_dir))

        # Collect dependency source files for linking
        dep_sources = []
        for mod_name in build_order:
            if graph.modules[mod_name].path == input_path.resolve():
                continue  # Skip the test file itself
            c_mod_name = mod_name.replace('-', '_').replace('/', '_')
            c_path = cache_dir / f"slop_{c_mod_name}.c"
            if c_path.exists():
                dep_sources.append(str(c_path))

        # Collect dependency file paths (used by both tester and transpiler)
        dep_files = [str(graph.modules[mod_name].path)
                     for mod_name in build_order
                     if graph.modules[mod_name].path != input_path.resolve()]

        # Try native tester first
        # use_native was determined earlier (before cache generation)
        if use_native:
            print(f"  Using native tester: {native_tester_bin}")
            test_harness, test_count, module_name, tester_success = test_native(str(input_path), dep_files=dep_files)
            if tester_success and test_count > 0:
                # Native tester succeeded - now get transpiled code
                print(f"Found {test_count} test case(s)")
                print("  Transpiling...")
                c_code, transpiler_success = transpile_native(str(input_path), dep_files=dep_files)
                if transpiler_success:
                    # Combine transpiled code (without main) with test harness
                    c_code_stripped = _strip_main_function(c_code)
                    # Strip inter-module includes from test harness (headers already inline)
                    harness_stripped = test_harness
                    for mod_name in build_order:
                        c_mod_name = mod_name.replace('-', '_').replace('/', '_')
                        harness_stripped = harness_stripped.replace(f'#include "slop_{c_mod_name}.h"\n', '')
                    test_code = c_code_stripped + "\n\n" + harness_stripped

                    # Write to temp file and compile
                    with tempfile.TemporaryDirectory() as tmpdir:
                        test_c_path = os.path.join(tmpdir, "test.c")
                        test_bin_path = _exe_path(os.path.join(tmpdir, "test_runner"))

                        with open(test_c_path, 'w', encoding='utf-8') as f:
                            f.write(test_code)

                        # Compile
                        print("  Compiling...")
                        runtime_path = _get_runtime_path()
                        # Native transpiler combines all modules, so don't include
                        # cached deps (they'd cause redefinition errors)
                        compile_cmd = _cc_command() + [
                            "-O0", "-g",
                            "-I", str(runtime_path),
                            "-o", test_bin_path,
                            test_c_path,
                        ] + _link_lib_flags(["m"])

                        result = subprocess.run(compile_cmd, capture_output=True, encoding='utf-8', errors='replace')
                        if result.returncode != 0:
                            print(f"Compilation failed:\n{result.stderr}")
                            if args.verbose:
                                print("\n--- Generated test code ---")
                                print(test_code)
                            return 1

                        # Run tests
                        print("  Running tests...")
                        result = subprocess.run([test_bin_path], capture_output=True)
                        stdout = result.stdout.decode('utf-8', errors='replace')
                        stderr = result.stderr.decode('utf-8', errors='replace')
                        print(stdout, end='')
                        if stderr:
                            print(stderr, end='', file=sys.stderr)
                        return result.returncode
                else:
                    print("  Native transpiler failed", file=sys.stderr)
                    if c_code:
                        print(f"    Error: {c_code}", file=sys.stderr)
                    return 1
            elif tester_success and test_count == 0:
                print("No @example annotations found")
                return 0
            else:
                # Native tester failed. Falling through to the Python extractor below
                # would run the dead Python transpiler and bury the real diagnostic,
                # so report it and stop.
                print(f"  Native tester failed: {test_harness or 'unknown error'}",
                      file=sys.stderr)
                return 1

        ast = parse_file(str(input_path))

        # Extract functions with @example annotations
        test_cases = []

        def extract_examples_from_fn(fn_form, module_name=None):
            """Extract test cases from a function with @example annotations."""
            if len(fn_form) < 3:
                return

            fn_name = fn_form[1].name if isinstance(fn_form[1], Symbol) else str(fn_form[1])

            # Check if any parameter is (arena Arena) - needs arena allocation in test
            # Also track position to inject arena arg correctly
            needs_arena = False
            arena_position = None
            params = fn_form[2] if len(fn_form) > 2 and hasattr(fn_form[2], 'items') else None
            if params and len(params.items) > 0:
                for idx, param in enumerate(params.items):
                    if hasattr(param, 'items') and len(param.items) >= 2:
                        # Handle both (name Type) and (in name Type) forms
                        if len(param.items) == 2:
                            param_name, param_type = param[0], param[1]
                        else:  # (in name Type) form
                            param_name, param_type = param[1], param[2]
                        if isinstance(param_name, Symbol) and param_name.name == 'arena':
                            if isinstance(param_type, Symbol) and param_type.name == 'Arena':
                                needs_arena = True
                                arena_position = idx
                                break

            # Get return type from @spec if available
            return_type = None
            for item in fn_form.items[3:]:
                if is_form(item, '@spec') and len(item) > 1:
                    spec = item[1]
                    if hasattr(spec, 'items') and len(spec.items) >= 3:
                        return_type = pretty_print(spec.items[-1])
                    break

            # Find @example annotations
            for item in fn_form.items[3:]:
                if is_form(item, '@example') and len(item) > 1:
                    # Format: (@example arg1 arg2 ... -> expected)
                    # or: (@example (arg1 arg2) -> expected)
                    example_items = list(item.items[1:])

                    # Find the -> separator
                    arrow_idx = None
                    for i, ex_item in enumerate(example_items):
                        if isinstance(ex_item, Symbol) and ex_item.name == '->':
                            arrow_idx = i
                            break

                    if arrow_idx is not None and arrow_idx < len(example_items) - 1:
                        args_part = example_items[:arrow_idx]
                        expected = example_items[arrow_idx + 1]

                        # Handle grouped arguments: (@example (arg1 arg2) -> expected)
                        # If args_part is a single list containing non-symbol items, unpack it
                        if len(args_part) == 1 and hasattr(args_part[0], 'items'):
                            inner = args_part[0]
                            first_item = inner.items[0] if len(inner.items) > 0 else None
                            # Special case: (arena arg1 arg2 ...) - arena is a marker for test arena
                            # Skip the 'arena' symbol and use remaining args
                            if isinstance(first_item, Symbol) and first_item.name == 'arena':
                                args_part = list(inner.items[1:])  # Skip the arena marker
                            # Check if first item is not a symbol (i.e., not a function call)
                            elif len(inner.items) > 0 and not isinstance(first_item, Symbol):
                                args_part = list(inner.items)

                        test_cases.append({
                            'fn_name': fn_name,
                            'module': module_name,
                            'args': args_part,
                            'expected': expected,
                            'return_type': return_type,
                            'needs_arena': needs_arena,
                            'arena_position': arena_position,
                        })

        # Process top-level and module forms
        for form in ast:
            if is_form(form, 'fn'):
                extract_examples_from_fn(form)
            elif is_form(form, 'module'):
                module_name = form[1].name if isinstance(form[1], Symbol) else None
                for item in form.items:
                    if is_form(item, 'fn'):
                        extract_examples_from_fn(item, module_name)

        if not test_cases:
            print("No @example annotations found")
            return 0

        # Filter out test cases with unsupported syntax (e.g., list literals)
        def has_unsupported_syntax(tc):
            """Check if test case uses syntax we can't compile."""
            # Check args for list literals
            for arg in tc['args']:
                if hasattr(arg, 'items') and len(arg.items) > 0:
                    if hasattr(arg[0], 'name') and arg[0].name == 'list':
                        return True
            # Check expected value for list literals (bare lists like (0 1 1 2 3))
            expected = tc.get('expected')
            if expected and hasattr(expected, 'items') and len(expected.items) > 0:
                first = expected[0]
                # Bare list of numbers: (0 1 1 2 3) - first element is a Number
                if isinstance(first, Number):
                    return True
                # Explicit list call: (list ...)
                if hasattr(first, 'name') and first.name == 'list':
                    return True
            return False

        supported_cases = [tc for tc in test_cases if not has_unsupported_syntax(tc)]
        skipped = len(test_cases) - len(supported_cases)
        test_cases = supported_cases

        if skipped > 0:
            print(f"  Skipping {skipped} test(s) with unsupported syntax (list literals)")

        if not test_cases:
            print("No testable @example annotations found")
            return 0

        print(f"Found {len(test_cases)} test case(s)")

        # Check if this is a multi-module file (has imports) or has exports
        # Modules with exports need prefixing to avoid C standard library name collisions
        is_multi_module = _has_imports(ast)
        has_exports = _has_exports(ast)

        # Transpile the source
        print("  Transpiling...")
        c_code = None
        used_native_transpiler = False  # Track if native transpiler was used (always prefixes)

        native_compiler_bin = find_native_component('compiler')
        if native_compiler_bin:
            print(f"  Using native compiler: {native_compiler_bin}")
            # Collect dependency file paths for native compiler
            dep_files = [str(graph.modules[mod_name].path)
                         for mod_name in build_order
                         if graph.modules[mod_name].path != input_path.resolve()]
            c_code, success = transpile_native(str(input_path), dep_files=dep_files)
            if not success:
                if c_code:  # c_code contains error message on failure
                    print(f"  Transpilation failed: {c_code}", file=sys.stderr)
                else:
                    print("  Transpilation failed", file=sys.stderr)
                return 1
            used_native_transpiler = True  # Native compiler always uses module prefixes
        else:
            print("Error: Native SLOP compiler not found. Run 'make build-native' to build the native toolchain.", file=sys.stderr)
            return 1

        # Generate test harness
        # Prefixing needed for: native transpiler (always), multi-module, or modules with exports
        print("  Generating test harness...")
        test_code = generate_test_harness(test_cases, c_code, enable_prefixing=(used_native_transpiler or is_multi_module or has_exports))

        # Write to temp file and compile
        with tempfile.TemporaryDirectory() as tmpdir:
            test_c_path = os.path.join(tmpdir, "test.c")
            test_bin_path = _exe_path(os.path.join(tmpdir, "test_runner"))

            with open(test_c_path, 'w', encoding='utf-8') as f:
                f.write(test_code)

            # Compile
            print("  Compiling...")
            runtime_path = _get_runtime_path()
            compile_cmd = _cc_command() + [
                "-O0", "-g",
                "-I", str(runtime_path),
                "-I", str(cache_dir),
                "-o", test_bin_path,
                test_c_path,
            ] + _link_lib_flags(["m"])  # Link math library for math.h functions

            result = subprocess.run(compile_cmd, capture_output=True, encoding='utf-8', errors='replace')
            if result.returncode != 0:
                print(f"Compilation failed:\n{result.stderr}")
                if args.verbose:
                    print("\n--- Generated test code ---")
                    print(test_code)
                return 1

            # Run tests
            print("  Running tests...")
            result = subprocess.run([test_bin_path], capture_output=True)
            # Decode with error handling for non-UTF-8 output from string tests
            stdout = result.stdout.decode('utf-8', errors='replace')
            stderr = result.stderr.decode('utf-8', errors='replace')
            print(stdout, end='')
            if stderr:
                print(stderr, end='', file=sys.stderr)

            return result.returncode

    except Exception as e:
        print(f"Error: {e}", file=sys.stderr)
        if args.verbose:
            import traceback
            traceback.print_exc()
        return 1


def _is_pointer_predicate(expected):
    """Check if expected value is a pointer predicate like (!= nil) or (-> field val)."""
    from slop.parser import Symbol, SList

    if not isinstance(expected, SList) or len(expected) < 2:
        return False

    head = expected[0]
    if not isinstance(head, Symbol):
        return False

    op = head.name
    # (!= nil) or (== nil) - null checks
    if op in ('!=', '==') and len(expected) == 2:
        arg = expected[1]
        if isinstance(arg, Symbol) and arg.name == 'nil':
            return True

    # (-> field expected) - dereference and field access
    if op == '->' and len(expected) == 3:
        return True

    # (. field expected) - same as -> but using dot notation
    if op == '.' and len(expected) == 3:
        return True

    return False


def _parse_pointer_predicate(expected, return_type):
    """Parse a pointer predicate and return comparison info for test harness."""
    from slop.parser import Symbol, SList

    head = expected[0]
    op = head.name

    if op == '!=' and len(expected) == 2:
        arg = expected[1]
        if isinstance(arg, Symbol) and arg.name == 'nil':
            # (!= nil) - check pointer is not null
            return {
                'compare_expr': 'result != NULL',
                'result_fmt': '%p',
                'result_args': '(void*)result',
                'expected_fmt': '%s',
                'expected_args': '"!= NULL"',
            }

    if op == '==' and len(expected) == 2:
        arg = expected[1]
        if isinstance(arg, Symbol) and arg.name == 'nil':
            # (== nil) - check pointer is null
            return {
                'compare_expr': 'result == NULL',
                'result_fmt': '%p',
                'result_args': '(void*)result',
                'expected_fmt': '%s',
                'expected_args': '"NULL"',
            }

    if op in ('->', '.') and len(expected) == 3:
        # (-> field expected) or (. field expected) - dereference and check field
        field = expected[1]
        field_expected = expected[2]

        if isinstance(field, Symbol):
            field_name = field.name.replace('-', '_')
            c_expected_val = sexpr_to_c(field_expected)

            # Determine field type from expected value
            if isinstance(field_expected, Symbol):
                if field_expected.name in ('true', 'false'):
                    return {
                        'compare_expr': f'result != NULL && result->{field_name} == {c_expected_val}',
                        'result_fmt': '%s',
                        'result_args': f'result ? (result->{field_name} ? "true" : "false") : "NULL"',
                        'expected_fmt': '%s',
                        'expected_args': f'{c_expected_val} ? "true" : "false"',
                    }

            # Check if expected is a string
            from slop.parser import String as SlopString
            if isinstance(field_expected, SlopString):
                return {
                    'compare_expr': f'result != NULL && slop_string_eq(result->{field_name}, {c_expected_val})',
                    'result_fmt': '%s',
                    'result_args': f'result ? "..." : "NULL"',
                    'expected_fmt': '%s',
                    'expected_args': f'"{field_expected.value}"',
                }

            # Default: integer comparison
            return {
                'compare_expr': f'result != NULL && result->{field_name} == {c_expected_val}',
                'result_fmt': '%lld',
                'result_args': f'result ? (long long)result->{field_name} : 0',
                'expected_fmt': '%lld',
                'expected_args': f'(long long){c_expected_val}',
            }

    # Fallback - should not reach here if _is_pointer_predicate was true
    return {
        'compare_expr': 'false',
        'result_fmt': '%s',
        'result_args': '"error"',
        'expected_fmt': '%s',
        'expected_args': '"error"',
    }


def _strip_main_function(c_code):
    """Remove main() function from C code to avoid conflict with test harness main."""
    import re
    # Match: int main(void) { ... } or int64_t main(void) { ... }
    # Use line-by-line parsing for balanced braces
    lines = c_code.split('\n')
    result = []
    in_main = False
    brace_depth = 0
    for line in lines:
        # Detect start of main function
        if not in_main and re.match(r'^(int|int64_t)\s+main\s*\(', line):
            in_main = True
            brace_depth = line.count('{') - line.count('}')
            continue
        if in_main:
            brace_depth += line.count('{') - line.count('}')
            if brace_depth <= 0:
                in_main = False
            continue
        result.append(line)
    return '\n'.join(result)


def generate_test_harness(test_cases, c_code, enable_prefixing=True):
    """Generate C test harness code from test cases.

    Args:
        test_cases: List of test case dictionaries
        c_code: The transpiled C code
        enable_prefixing: Whether to add module prefixes to function names
                         (should match the transpiler's prefixing setting)
    """
    from slop.parser import Symbol, Number, String as SlopString

    lines = []

    # Include the transpiled code inline (but remove main function to avoid conflict)
    lines.append("// ===== Transpiled SLOP code =====")
    c_code_stripped = _strip_main_function(c_code)
    lines.append(c_code_stripped)
    lines.append("")
    lines.append("// ===== Test harness =====")
    lines.append("#include <stdio.h>")
    lines.append("#include <string.h>")
    lines.append("")

    # Test result tracking
    lines.append("static int tests_passed = 0;")
    lines.append("static int tests_failed = 0;")
    lines.append("")

    # Check if any tests need arena
    any_needs_arena = any(tc.get('needs_arena', False) for tc in test_cases)
    if any_needs_arena:
        lines.append("// Global test arena for functions that need one")
        lines.append("static slop_arena test_arena_storage;")
        lines.append("static slop_arena* test_arena = NULL;")
        lines.append("")

    # Generate test functions
    for i, tc in enumerate(test_cases):
        fn_name = tc['fn_name']
        c_fn_name = fn_name.replace('-', '_')
        # Add module prefix only if prefixing is enabled (matches transpiler behavior)
        # Single-file builds: enable_prefixing=False (no module prefix)
        # Multi-file builds: enable_prefixing=True (add module prefix)
        if enable_prefixing and tc['module']:
            c_fn_name = f"{tc['module'].replace('-', '_')}_{c_fn_name}"

        # Convert args to C expressions, injecting arena at correct position
        c_args = []
        needs_arena = tc.get('needs_arena', False)
        arena_position = tc.get('arena_position', 0)
        for idx, arg in enumerate(tc['args']):
            # Inject arena at the correct position
            if needs_arena and idx == arena_position:
                c_args.append('test_arena')
            c_args.append(sexpr_to_c(arg))
        # Handle case where arena is last param (after all args)
        if needs_arena and arena_position >= len(tc['args']):
            c_args.append('test_arena')

        # Determine comparison based on return type
        return_type = tc.get('return_type', 'Int')
        expected = tc['expected']

        # Convert expected to C expression (skip for pointer predicates - handled separately)
        c_expected = sexpr_to_c(expected) if not _is_pointer_predicate(expected) else None

        # Check if this is an Option type
        is_option_type = return_type and 'Option' in return_type
        is_some = hasattr(expected, 'items') and len(expected) > 0 and hasattr(expected[0], 'name') and expected[0].name == 'some'
        # (none) parses as a list with single symbol 'none', or as symbol 'none' directly
        is_none = (hasattr(expected, 'name') and expected.name == 'none') or \
                  (hasattr(expected, 'items') and len(expected) == 1 and hasattr(expected[0], 'name') and expected[0].name == 'none')

        # Check if this is a Result type
        is_result_type = return_type and 'Result' in return_type
        is_ok = hasattr(expected, 'items') and len(expected) > 0 and hasattr(expected[0], 'name') and expected[0].name == 'ok'
        is_error = hasattr(expected, 'items') and len(expected) > 0 and hasattr(expected[0], 'name') and expected[0].name == 'error'

        if is_result_type and is_ok:
            # (ok value) -> check result.is_ok && compare value
            inner_expected = sexpr_to_c(expected[1]) if len(expected) > 1 else '0'
            compare_expr = f'result.is_ok && result.data.ok == {inner_expected}'
            result_fmt = '%s'
            result_args = 'result.is_ok ? "ok(...)" : "error(...)"'
            expected_fmt = '%s'
            expected_args = '"ok(...)"'
        elif is_result_type and is_error:
            # (error value) -> check !result.is_ok && compare error value
            # Handle quoted symbols like 'invalid-format
            # Extract the error type from Result return type: "(Result I64 ParseError)" -> "ParseError"
            error_type_prefix = ''
            if return_type:
                # Parse "(Result OkType ErrType)" to get ErrType
                parts = return_type.replace('(', '').replace(')', '').split()
                if len(parts) >= 3:
                    error_type_prefix = parts[2].replace('-', '_') + '_'
            if len(expected) > 1:
                err_val = expected[1]
                if isinstance(err_val, Symbol) and err_val.name.startswith("'"):
                    # Quoted symbol like 'invalid-format -> strip quote and convert to enum variant
                    variant_name = err_val.name[1:].replace('-', '_')
                    inner_expected = error_type_prefix + variant_name
                else:
                    inner_expected = sexpr_to_c(err_val)
            else:
                inner_expected = '0'
            compare_expr = f'!result.is_ok && result.data.err == {inner_expected}'
            result_fmt = '%s'
            result_args = 'result.is_ok ? "ok(...)" : "error(...)"'
            expected_fmt = '%s'
            expected_args = '"error(...)"'
        elif is_option_type and is_none:
            # (none) -> check !result.has_value
            compare_expr = '!result.has_value'
            result_fmt = '%s'
            result_args = 'result.has_value ? "some(...)" : "none"'
            expected_fmt = '%s'
            expected_args = '"none"'
        elif is_option_type and is_some:
            # (some value) -> check result.has_value && compare value
            inner_expected = sexpr_to_c(expected[1]) if len(expected) > 1 else '0'
            if 'String' in return_type:
                compare_expr = f'result.has_value && slop_string_eq(result.value, {inner_expected})'
                result_fmt = '%s'
                result_args = f'result.has_value ? "some(...)" : "none"'
                expected_fmt = '%s'
                expected_args = '"some(...)"'
            else:
                compare_expr = f'result.has_value && result.value == {inner_expected}'
                result_fmt = '%s'
                result_args = 'result.has_value ? "some(...)" : "none"'
                expected_fmt = '%s'
                expected_args = '"some(...)"'
        elif _is_pointer_predicate(expected):
            # Handle pointer predicates: (!= nil), (== nil), (-> field expected)
            pred_info = _parse_pointer_predicate(expected, return_type)
            compare_expr = pred_info['compare_expr']
            result_fmt = pred_info['result_fmt']
            result_args = pred_info['result_args']
            expected_fmt = pred_info['expected_fmt']
            expected_args = pred_info['expected_args']
        elif return_type and 'String' in return_type:
            compare_expr = f'slop_string_eq(result, {c_expected})'
            result_fmt = '\\\"%.*s\\\"'  # Escaped quotes for printf inside C string
            result_args = '(int)result.len, result.data'
            expected_fmt = '\\\"%.*s\\\"'
            expected_args = f'(int)({c_expected}).len, ({c_expected}).data'
        elif return_type and 'Bool' in return_type:
            compare_expr = f'result == {c_expected}'
            result_fmt = '%s'
            result_args = 'result ? "true" : "false"'
            expected_fmt = '%s'
            expected_args = f'{c_expected} ? "true" : "false"'
        elif return_type and 'Float' in return_type:
            # Float comparison with epsilon for approximate equality
            # Use relative epsilon for larger values, absolute for small values
            compare_expr = f'fabs(result - {c_expected}) < (fabs({c_expected}) * 1e-6 + 1e-9)'
            result_fmt = '%g'
            result_args = 'result'
            expected_fmt = '%g'
            expected_args = f'{c_expected}'
        else:
            # Default to integer comparison
            compare_expr = f'result == {c_expected}'
            result_fmt = '%lld'
            result_args = '(long long)result'
            expected_fmt = '%lld'
            expected_args = f'(long long){c_expected}'

        args_str = ', '.join(c_args) if c_args else ''

        # Build args display string with escaped quotes (only show user-provided args)
        args_display = ", ".join(pretty_print(a) for a in tc["args"])
        args_display = args_display.replace('\\', '\\\\').replace('"', '\\"')

        lines.append(f"void test_{i}(void) {{")
        lines.append(f'    printf("  {fn_name}({args_display}) -> ");')
        lines.append(f"    typeof({c_fn_name}({args_str})) result = {c_fn_name}({args_str});")
        lines.append(f"    if ({compare_expr}) {{")
        lines.append(f'        printf("PASS\\n");')
        lines.append(f"        tests_passed++;")
        lines.append(f"    }} else {{")
        lines.append(f'        printf("FAIL (got {result_fmt}, expected {expected_fmt})\\n", {result_args}, {expected_args});')
        lines.append(f"        tests_failed++;")
        lines.append(f"    }}")
        lines.append(f"}}")
        lines.append("")

    # Main function
    lines.append("int main(void) {")
    if any_needs_arena:
        lines.append("    // Create test arena (1MB)")
        lines.append("    test_arena_storage = slop_arena_new(1024 * 1024);")
        lines.append("    test_arena = &test_arena_storage;")
    lines.append('    printf("Running %d test(s)...\\n", ' + str(len(test_cases)) + ');')
    for i in range(len(test_cases)):
        lines.append(f"    test_{i}();")
    lines.append('    printf("\\n%d passed, %d failed\\n", tests_passed, tests_failed);')
    if any_needs_arena:
        lines.append("    slop_arena_free(test_arena);")
    lines.append("    return tests_failed > 0 ? 1 : 0;")
    lines.append("}")

    return '\n'.join(lines)


def sexpr_to_c(expr):
    """Convert a SLOP s-expression to a C expression string."""
    from slop.parser import Symbol, Number, String as SlopString

    if isinstance(expr, Number):
        return str(expr.value)
    elif isinstance(expr, SlopString):
        # Return as SLOP_STR macro
        return f'SLOP_STR("{expr.value}")'
    elif isinstance(expr, Symbol):
        name = expr.name
        if name == 'true':
            return 'true'
        elif name == 'false':
            return 'false'
        elif name == 'nil':
            return 'NULL'
        else:
            return name.replace('-', '_')
    elif isinstance(expr, SList):
        if len(expr) == 0:
            return '(void)0'

        head = expr[0]
        if isinstance(head, Symbol):
            op = head.name

            # Arithmetic operators
            if op in ('+', '-', '*', '/', '%'):
                if len(expr) == 2:
                    # Unary
                    return f"({op}{sexpr_to_c(expr[1])})"
                else:
                    # Binary
                    return f"({sexpr_to_c(expr[1])} {op} {sexpr_to_c(expr[2])})"

            # Comparison operators
            if op in ('==', '!=', '<', '<=', '>', '>='):
                return f"({sexpr_to_c(expr[1])} {op} {sexpr_to_c(expr[2])})"

            # Logical operators
            if op == 'and':
                return f"({sexpr_to_c(expr[1])} && {sexpr_to_c(expr[2])})"
            if op == 'or':
                return f"({sexpr_to_c(expr[1])} || {sexpr_to_c(expr[2])})"
            if op == 'not':
                return f"(!{sexpr_to_c(expr[1])})"

            # Function call
            c_fn = op.replace('-', '_')
            args = ', '.join(sexpr_to_c(a) for a in expr.items[1:])
            return f"{c_fn}({args})"

        # Fallback
        return pretty_print(expr)
    else:
        return str(expr)


def _run_verify_multi(args, verify_files: list, verify_cfg, search_paths: list = None) -> int:
    """Run verification on multiple files and aggregate results.

    Args:
        args: CLI arguments
        verify_files: List of Path objects for files to verify
        verify_cfg: VerifyConfig instance
        search_paths: List of Paths to search for imported modules

    Returns:
        0 if all verifications pass, 1 if any fail
    """
    try:
        from slop.verifier import verify_file, Z3_AVAILABLE
    except ImportError as e:
        print(f"Error: cannot load the verifier: {e}", file=sys.stderr)
        return 1

    if not Z3_AVAILABLE:
        _print_z3_unavailable()
        return 1

    if search_paths is None:
        search_paths = []

    total_files = len(verify_files)
    passed_files = 0
    failed_files = 0
    no_contracts_files = 0
    total_verified = 0
    total_failed = 0
    total_warnings = 0
    total_unknown = 0

    mode = args.mode if args.mode else "error"
    timeout = verify_cfg.timeout if verify_cfg else args.timeout

    print(f"Verifying {total_files} file(s)...")
    print()

    for i, verify_file_path in enumerate(verify_files, 1):
        rel_path = verify_file_path
        try:
            rel_path = verify_file_path.relative_to(Path.cwd())
        except ValueError:
            pass

        print(f"[{i}/{total_files}] Verifying {rel_path}")

        # Run verification on single file (include file's directory in search paths)
        file_search_paths = [verify_file_path.parent] + search_paths
        results = verify_file(str(verify_file_path), mode=mode, timeout_ms=timeout,
                              search_paths=file_search_paths)

        # Categorize results
        verified = [r for r in results if r.status == 'verified']
        failed = [r for r in results if r.status == 'failed']
        unknown = [r for r in results if r.status in ('unknown', 'timeout')]
        warnings = [r for r in results if r.status == 'warning']
        errors = [r for r in results if r.status == 'error']

        total_verified += len(verified)
        total_failed += len(failed) + len(errors)
        total_warnings += len(warnings)
        total_unknown += len(unknown)

        file_total = len(verified) + len(failed) + len(unknown) + len(warnings) + len(errors)
        if file_total == 0:
            no_contracts_files += 1
            print(f"  No contracts to verify")
        elif errors and not verified and not failed and not unknown and not warnings:
            # File has only errors (e.g., type errors), no contracts to verify
            failed_files += 1
            print(f"  ERROR: {len(errors)} error(s)")
            if args.verbose:
                for r in errors:
                    print(f"    error: {r.name} - {r.message}")
        elif failed or errors:
            failed_files += 1
            print(f"  FAILED: {len(verified)} verified, {len(failed)} failed")
            if args.verbose:
                for r in failed:
                    print(f"    failed: {r.name} - {r.message}")
                for r in errors:
                    print(f"    error: {r.name} - {r.message}")
        else:
            passed_files += 1
            summary_parts = [f"{len(verified)} verified"]
            if warnings:
                summary_parts.append(f"{len(warnings)} warning(s)")
            if unknown:
                summary_parts.append(f"{len(unknown)} unknown")
            print(f"  PASSED: {', '.join(summary_parts)}")

    # Print summary
    print()
    print("=" * 50)
    print(f"Verification Summary:")
    print(f"  Files verified:  {total_files}")
    print(f"  Files passed:    {passed_files}")
    print(f"  Files failed:    {failed_files}")
    print(f"  Files skipped:   {no_contracts_files} (no contracts)")
    print()
    print(f"  Total verified:  {total_verified}")
    print(f"  Total failed:    {total_failed}")
    if total_warnings > 0:
        print(f"  Total warnings:  {total_warnings}")
    if total_unknown > 0:
        print(f"  Total unknown:   {total_unknown}")

    if failed_files > 0:
        print(f"\n{failed_files} file(s) had verification failures")
        if mode == "error":
            return 1
        return 0
    elif passed_files > 0:
        print(f"\nAll {passed_files} file(s) verified successfully")
        return 0
    else:
        print(f"\nNo contracts were verified")
        return 0


def _print_z3_unavailable():
    """Tell the user how to give the Python running slop the Z3 solver."""
    print("Error: slop verify needs the Z3 solver, which this slop's Python does not have.",
          file=sys.stderr)
    print("", file=sys.stderr)
    print("Install it into that Python (Homebrew, release archive or source install):",
          file=sys.stderr)
    print(f"  {shlex.quote(sys.executable)} -m pip install 'z3-solver>=4.12.0'", file=sys.stderr)
    print("In a uv checkout of slop:", file=sys.stderr)
    print("  uv sync --extra verify", file=sys.stderr)


def cmd_verify(args):
    """Verify contracts and range safety with Z3"""
    try:
        from slop.verifier import verify_file, verify_ast, Z3_AVAILABLE
    except ImportError as e:
        print(f"Error: cannot load the verifier: {e}", file=sys.stderr)
        return 1

    if not Z3_AVAILABLE:
        _print_z3_unavailable()
        return 1

    # Determine what to verify:
    # 1. CLI argument (file or directory)
    # 2. [verify].sources from slop.toml
    input_arg = getattr(args, 'input', None)

    # Load project config
    project_cfg, build_cfg, _, verify_cfg = load_project_config()

    # Collect include paths from CLI and config
    # Priority: CLI args > [verify].include > [build].include
    config_dir = Path.cwd()
    search_paths: List[Path] = []

    # Add CLI include paths first (highest priority)
    for p in getattr(args, 'include', []):
        inc_path = Path(p).resolve()
        if inc_path.exists() and inc_path not in search_paths:
            search_paths.append(inc_path)

    # Add [verify].include paths
    if verify_cfg and verify_cfg.include:
        for p in verify_cfg.include:
            inc_path = (config_dir / p).resolve()
            if inc_path.exists() and inc_path not in search_paths:
                search_paths.append(inc_path)

    # Add [build].include paths as fallback
    if build_cfg and build_cfg.include:
        for p in build_cfg.include:
            inc_path = (config_dir / p).resolve()
            if inc_path.exists() and inc_path not in search_paths:
                search_paths.append(inc_path)

    # Add standard library paths
    search_paths.extend(paths.get_stdlib_include_paths())

    # Add [verify].sources directories to search paths for module resolution
    # This ensures modules in different source directories can import from each other
    if verify_cfg and verify_cfg.sources:
        for src_dir in verify_cfg.sources:
            src_path = (config_dir / src_dir).resolve()
            if src_path.exists() and src_path.is_dir() and src_path not in search_paths:
                search_paths.append(src_path)

    # Determine files to verify
    verify_files = []

    if input_arg:
        input_path = Path(input_arg)
        if input_path.is_dir():
            # Directory specified - discover all .slop files
            from slop.discovery import discover_slop_files
            pattern = verify_cfg.pattern if verify_cfg else "*.slop"
            exclude = verify_cfg.exclude if verify_cfg else []
            verify_files = discover_slop_files(
                [str(input_path)],
                pattern=pattern,
                exclude=exclude,
                base_dir=Path.cwd()
            )
            if not verify_files:
                print(f"No .slop files found in {input_path}")
                return 0
        else:
            # Single file specified
            verify_files = [input_path.resolve()]
    elif verify_cfg and verify_cfg.sources:
        # Use [verify].sources from slop.toml
        from slop.discovery import discover_slop_files
        verify_files = discover_slop_files(
            verify_cfg.sources,
            pattern=verify_cfg.pattern,
            exclude=verify_cfg.exclude,
            base_dir=Path.cwd()
        )
        if not verify_files:
            print("No .slop files found in [verify].sources")
            return 0
        print(f"Verifying {len(verify_files)} file(s) from [verify].sources")
    else:
        print("Error: No input file specified and no [verify].sources in slop.toml", file=sys.stderr)
        return 1

    # Run verification on multiple files or single file
    if len(verify_files) > 1:
        return _run_verify_multi(args, verify_files, verify_cfg, search_paths)

    # Single file mode - use original logic
    input_file = str(verify_files[0])
    input_path = verify_files[0]

    # Add the file's directory to search paths
    file_search_paths = [input_path.parent] + search_paths

    # Determine failure mode
    mode = args.mode if args.mode else "error"

    # Use native parser
    use_native = True
    ast, success = parse_native_json(input_file)
    if not success:
        # ast contains error message on failure
        if ast:
            print(f"Native parser failed: {ast}", file=sys.stderr)
            return 1
        else:
            print("Native parser not available, falling back to Python", file=sys.stderr)
            # Fall back to Python parser (still available)
            results = verify_file(input_file, mode=mode, timeout_ms=args.timeout,
                                  search_paths=file_search_paths)
            use_native = False
    if use_native and success:
            if args.verbose:
                print("Using native parser", file=sys.stderr)
            # Run native type checker first
            from slop.verifier import _run_native_checker, VerificationResult
            check_success, diagnostics = _run_native_checker(input_file, file_search_paths)
            if not check_success:
                error_msgs = [d.get('message', 'Unknown error') for d in diagnostics if d.get('level') == 'error']
                results = [VerificationResult(
                    name="typecheck",
                    verified=False,
                    status="error",
                    message=f"Type errors found: {'; '.join(error_msgs) if error_msgs else 'check failed'}"
                )]
            else:
                results = verify_ast(ast, filename=input_file, mode=mode, timeout_ms=args.timeout,
                                     search_paths=file_search_paths)
    else:
        # Run verification with Python parser
        results = verify_file(input_file, mode=mode, timeout_ms=args.timeout,
                              search_paths=file_search_paths)

    # Categorize results
    verified = [r for r in results if r.status == 'verified']
    failed = [r for r in results if r.status == 'failed']
    unknown = [r for r in results if r.status in ('unknown', 'timeout')]
    warnings = [r for r in results if r.status == 'warning']
    errors = [r for r in results if r.status == 'error']
    skipped = [r for r in results if r.status == 'skipped']

    # Print results
    for r in verified:
        print(f"  verified: {r.name}")

    for r in skipped:
        if args.verbose:
            print(f"  skipped: {r.name} - {r.message}")

    for r in warnings:
        print(f"  warning: {r.name} - {r.message}")

    for r in unknown:
        print(f"  unknown: {r.name} - {r.message}")

    for r in failed:
        print(f"  failed: {r.name} - {r.message}")
        if r.counterexample:
            ce_str = ", ".join(f"{k}={v}" for k, v in r.counterexample.items())
            print(f"    counterexample: {ce_str}")
        if r.suggestions:
            print(f"    Suggestions:")
            for suggestion in r.suggestions:
                # Indent multi-line suggestions properly
                lines = suggestion.split('\n')
                print(f"      • {lines[0]}")
                for line in lines[1:]:
                    print(f"        {line}")

    for r in errors:
        print(f"  error: {r.name} - {r.message}")

    # Summary
    total = len(verified) + len(failed) + len(unknown) + len(warnings)
    if total == 0:
        print("No contracts to verify")
        return 0

    if failed or errors:
        summary = f"\n{len(verified)} verified, {len(failed)} failed"
        if warnings:
            summary += f", {len(warnings)} warning(s)"
        if unknown:
            summary += f", {len(unknown)} unknown"
        print(summary)
        if mode == "error":
            return 1
        return 0

    if unknown or warnings:
        summary = f"\n{len(verified)} verified"
        if warnings:
            summary += f", {len(warnings)} warning(s)"
        if unknown:
            summary += f", {len(unknown)} unknown (timeout)"
        print(summary)
        return 0

    print(f"\nAll {len(verified)} contract(s) verified")
    return 0


def cmd_init(args):
    """Lay out a new SLOP project, with files that set coding agents up for it."""
    from slop import scaffold
    directory = Path(args.directory)
    name = args.name or scaffold.default_name(directory)
    if not name:
        print("Error: cannot take a project name from the directory; pass --name", file=sys.stderr)
        return 1
    agents = None
    if args.agents is not None:
        agents = tuple(a.strip() for a in args.agents.split(',') if a.strip())
    opts = scaffold.Options(directory=directory, name=name, lib=args.lib, agents=agents,
                            no_agents=args.no_agents, agents_only=args.agents_only,
                            force=args.force)
    try:
        scaffold.init_project(opts, lambda action, what: print(f"  {action:<8} {what}"))
    except (scaffold.InitError, OSError) as e:
        print(f"Error: {e}", file=sys.stderr)
        return 1
    print("\nNext:")
    for step in scaffold.next_steps(opts, Path.cwd()):
        print(f"  {step}")
    return 0


def cmd_mcp(args):
    """Serve the ref, doc, check and format tools over MCP (stdio)."""
    from slop.mcp_server import main as mcp_main
    return mcp_main()


def cmd_paths(args):
    """Show resolved SLOP paths for debugging."""
    resolved = paths.get_resolved_paths()

    print("SLOP Path Resolution")
    print("=" * 50)

    # SLOP_HOME status
    slop_home_env = resolved.get('slop_home_env')
    slop_home = resolved.get('slop_home')
    if slop_home_env:
        if slop_home:
            print(f"SLOP_HOME: {slop_home} (set and valid)")
        else:
            print(f"SLOP_HOME: {slop_home_env} (set but invalid/missing)")
    else:
        print("SLOP_HOME: (not set)")

    print()
    print("Resolved Directories:")
    print("-" * 50)

    # Show each resolved directory
    dirs = [
        ('Spec dir', 'spec_dir'),
        ('Examples dir', 'examples_dir'),
        ('Stdlib dir', 'stdlib_dir'),
        ('Bin dir', 'bin_dir'),
        ('Package root', 'package_root'),
    ]

    for label, key in dirs:
        value = resolved.get(key)
        if value:
            print(f"  {label:15} {value}")
        else:
            print(f"  {label:15} (not found)")

    # Show native binaries
    print()
    print("Native Binaries:")
    print("-" * 50)

    binaries = ['parser', 'checker', 'compiler', 'tester']
    for name in binaries:
        binary_path = paths.find_native_binary(name)
        if binary_path:
            print(f"  slop-{name:12} {binary_path}")
        else:
            print(f"  slop-{name:12} (not found)")

    # Show stdlib modules
    print()
    print("Stdlib Modules:")
    print("-" * 50)

    stdlib_modules = paths.list_stdlib_modules()
    if stdlib_modules:
        for module_path in stdlib_modules:
            print(f"  {module_path.name}")
    else:
        print("  (none found)")

    # Show examples
    if args.verbose:
        print()
        print("Examples:")
        print("-" * 50)

        examples = paths.list_examples()
        if examples:
            for example_path in examples:
                print(f"  {example_path.name}")
        else:
            print("  (none found)")

    return 0


def _use_utf8_stdio():
    """Make stdin, stdout and stderr UTF-8 whatever the locale says.

    On Windows a redirected stream defaults to the ANSI code page, where a
    non-ASCII diagnostic or the build's own check mark cannot be written.
    """
    for stream in (sys.stdin, sys.stdout, sys.stderr):
        reconfigure = getattr(stream, 'reconfigure', None)
        encoding = (getattr(stream, 'encoding', None) or '').lower().replace('-', '')
        if reconfigure and encoding != 'utf8':
            reconfigure(encoding='utf-8', errors=stream.errors)


def main():
    _use_utf8_stdio()
    parser = argparse.ArgumentParser(
        description='SLOP - Symbolic LLM-Optimized Programming',
        formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument('-v', '--verbose', action='store_true')
    parser.add_argument('--version', action='version', version=f'slop {__version__}')

    subparsers = parser.add_subparsers(dest='command')

    # parse
    p = subparsers.add_parser('parse', help='Parse SLOP file')
    p.add_argument('input')
    p.add_argument('--holes', action='store_true', help='Show only holes')

    # transpile
    p = subparsers.add_parser('transpile', help='Convert to C')
    p.add_argument('input')
    p.add_argument('-o', '--output')

    # fill
    p = subparsers.add_parser('fill', help='Fill holes with LLM')
    p.add_argument('input', nargs='?', default=None,
                   help='Input file (optional if slop.toml has [project].entry)')
    p.add_argument('-o', '--output', help='Write to specified file instead of modifying input')
    p.add_argument('--stdout', action='store_true',
        help='Print to stdout instead of modifying the input file')
    p.add_argument('-c', '--config', help='Path to TOML config file')
    p.add_argument('-v', '--verbose', action='count', default=0,
        help='Increase verbosity (-v for info, -vv for debug with imported specs)')
    p.add_argument('-q', '--quiet', action='store_true',
        help='Output only the filled source, no status messages')
    p.add_argument('--batch-interactive', action='store_true',
        help='Batch interactive provider holes into single sessions')
    p.add_argument('-p', '--parallel', action='store_true',
        help='Fill holes in parallel (respects per-tier rate limits)')
    p.add_argument('--max-workers', type=int, default=None,
        help='Max parallel workers (default: auto based on tier limits)')
    p.add_argument('-I', '--include', action='append', default=[],
                   help='Add search path for imports (can be repeated)')

    # check
    p = subparsers.add_parser('check', help='Validate')
    p.add_argument('input')
    p.add_argument('--json', action='store_true',
                   help='Output diagnostics as JSON')
    p.add_argument('-I', '--include', action='append', default=[],
                   help='Add search path for imports (can be repeated)')

    # check-hole
    p = subparsers.add_parser('check-hole', help='Validate expression against expected type')
    p.add_argument('expr', nargs='?', default=None,
                   help='Expression to check (reads from stdin if not provided)')
    p.add_argument('-t', '--type', required=True, dest='expected_type',
                   help='Expected type (e.g., "Int", "(Ptr User)", "(Result Int Error)")')
    p.add_argument('-c', '--context',
                   help='Context .slop file for types and functions')
    p.add_argument('-f', '--fn',
                   help='Function name to extract params from (requires --context)')
    p.add_argument('-p', '--params',
                   help='Parameter list like "((x Int) (y String))" (overrides --fn)')
    p.add_argument('-v', '--verbose', action='store_true',
                   help='Show inferred and expected types')

    # build
    p = subparsers.add_parser('build', help='Full pipeline')
    p.add_argument('input', nargs='?', default=None,
                   help='Input file (optional if slop.toml has [project].entry)')
    p.add_argument('-o', '--output')
    p.add_argument('-c', '--config', help='Path to TOML config file')
    p.add_argument('-I', '--include', action='append',
                   help='Add search path for imports (can be repeated)')
    p.add_argument('--debug', action='store_true')
    p.add_argument('--arena-cap', type=int, default=0,
                   help='Arena allocation cap in bytes (default: 256MB)')
    p.add_argument('--no-arena-cap', action='store_true',
                   help='Disable arena allocation cap (default: 256MB limit)')
    p.add_argument('--no-range-checks', action='store_true',
                   help='Compile out range-type checks; a value outside its range is then undefined')
    p.add_argument('--library', choices=['static', 'shared'],
                   help='Build as library instead of executable')
    p.add_argument('-O', '--optimize', choices=['0', '1', '2', '3', 's'],
                   default=None, help='Optimization level (default: 2)')
    p.add_argument('--skip-check', action='store_true',
                   help='Skip type checking (for bootstrapping)')

    # derive
    p = subparsers.add_parser('derive', help='Generate SLOP from schemas')
    p.add_argument('input', help='Schema file (JSON, YAML, or SQL)')
    p.add_argument('-o', '--output', help='Output file')
    p.add_argument('-f', '--format',
        choices=['jsonschema', 'openapi', 'sql'],
        help='Force schema format (auto-detected by default)')
    p.add_argument('-s', '--storage',
        choices=['stub', 'map', 'none'],
        default='stub',
        help='Storage mode for OpenAPI: stub (default, with @requires), map (in-memory), none (holes only)')

    # format
    p = subparsers.add_parser('format', help='Format SLOP source code')
    p.add_argument('input', nargs='+', help='Input file(s)')
    p.add_argument('--stdout', action='store_true',
        help='Print to stdout instead of modifying files')
    p.add_argument('--check', action='store_true',
        help='Check if files are formatted (exit 1 if not)')

    # verify
    p = subparsers.add_parser('verify', help='Verify contracts with Z3')
    p.add_argument('input', nargs='?', default=None,
        help='Input file or directory (optional if [verify].sources in slop.toml)')
    p.add_argument('-I', '--include', action='append', default=[],
        help='Add search path for module imports')
    p.add_argument('--mode', choices=['error', 'warn'],
        help='Failure mode: error (block, default) or warn')
    p.add_argument('--timeout', type=int, default=5000,
        help='Z3 solver timeout in milliseconds (default: 5000)')
    p.add_argument('-v', '--verbose', action='store_true',
        help='Show counterexamples and skipped contracts')

    # ref
    from slop.reference import list_topics
    p = subparsers.add_parser('ref', help='Language reference for AI assistants')
    p.add_argument('topic', nargs='?', default='all',
        help=f"Topic: {', '.join(list_topics())}; or a stdlib module name "
             "(e.g. strlib) for its generated docs (default: all)")
    p.add_argument('--list', action='store_true',
        help='List available topics')

    # doc
    p = subparsers.add_parser('doc', help='Generate documentation from SLOP source')
    p.add_argument('input', help='Input SLOP file')
    p.add_argument('-o', '--output', help='Output file (default: stdout)')
    p.add_argument('-f', '--format', choices=['markdown', 'json'], default='markdown',
        help='Output format (default: markdown)')

    # test
    p = subparsers.add_parser('test', help='Run tests from @example annotations')
    p.add_argument('input', nargs='?', default=None,
        help='Input file or directory (optional if [test].sources in slop.toml)')
    p.add_argument('-I', '--include', action='append', default=[],
        help='Add search path for module imports')
    p.add_argument('-v', '--verbose', action='store_true',
        help='Show generated C code on failure')
    p.add_argument('--rebuild', action='store_true',
        help='Force rebuild of all dependencies (ignore cache)')

    # paths - diagnostic command
    p = subparsers.add_parser('paths', help='Show resolved SLOP paths')
    p.add_argument('-v', '--verbose', action='store_true',
        help='Show additional details (examples list)')

    # init - new project
    p = subparsers.add_parser('init',
        help='Create a new SLOP project, set up for coding agents')
    p.add_argument('directory', nargs='?', default='.',
        help='Project directory (default: current directory; created if missing)')
    p.add_argument('--name', help='Project name (default: the directory name)')
    p.add_argument('--lib', action='store_true',
        help='A static library instead of an executable')
    p.add_argument('--agents', metavar='LIST',
        help='Comma-separated agents to register the slop MCP server for: '
             'claude,codex,cursor,vscode (default: all of them, or in a project '
             'that has an AGENTS.md, the ones already set up)')
    p.add_argument('--no-agents', action='store_true',
        help='Skip AGENTS.md, skills and MCP configs')
    p.add_argument('--agents-only', action='store_true',
        help='Only refresh the agent files (skills, MCP configs) in an existing project')
    p.add_argument('--force', action='store_true',
        help='Replace files that already exist')

    # mcp - tools for coding agents
    subparsers.add_parser('mcp',
        help='Run an MCP server on stdio with ref, doc, check and format tools for coding agents')

    args = parser.parse_args()

    if not args.command:
        parser.print_help()
        return 0

    commands = {
        'parse': cmd_parse,
        'transpile': cmd_transpile,
        'fill': cmd_fill,
        'check': cmd_check,
        'check-hole': cmd_check_hole,
        'build': cmd_build,
        'derive': cmd_derive,
        'format': cmd_format,
        'verify': cmd_verify,
        'ref': cmd_ref,
        'doc': cmd_doc,
        'test': cmd_test,
        'paths': cmd_paths,
        'init': cmd_init,
        'mcp': cmd_mcp,
    }

    return commands[args.command](args)


if __name__ == '__main__':
    sys.exit(main())
