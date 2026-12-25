#!/bin/bash
# Native SLOP Compiler Test Runner
# Runs @example unit tests and integration tests using native toolchain

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
BUILD_DIR="$REPO_ROOT/build/test"
RUNTIME_DIR="$REPO_ROOT/src/slop/runtime"

# Colors
RED='\033[0;31m'
GREEN='\033[0;32m'
YELLOW='\033[0;33m'
NC='\033[0m'

PASS_COUNT=0
FAIL_COUNT=0
SKIP_COUNT=0

mkdir -p "$BUILD_DIR"

echo "=== SLOP Native Test Runner ==="
echo ""

# ============================================================
# Part 1: Unit Tests (@example annotations)
# ============================================================
echo "=== Running @example Unit Tests ==="
echo ""

run_unit_tests() {
    local dir="$1"
    local name="$2"

    if [ -d "$REPO_ROOT/$dir" ]; then
        echo -n "Testing $name... "
        local output
        output=$(uv run slop test "$REPO_ROOT/$dir" 2>&1)
        local exit_code=$?

        if [ $exit_code -eq 0 ]; then
            echo -e "${GREEN}PASS${NC}"
            PASS_COUNT=$((PASS_COUNT + 1))
        else
            # Check if it's a "no tests found" situation (single file with no @example)
            if echo "$output" | grep -q "No @example annotations found"; then
                echo -e "${YELLOW}SKIP (no @example)${NC}"
                SKIP_COUNT=$((SKIP_COUNT + 1))
            else
                echo -e "${RED}FAIL${NC}"
                FAIL_COUNT=$((FAIL_COUNT + 1))
            fi
        fi
    fi
}

# Run unit tests on lib directories
run_unit_tests "lib/std/strlib" "strlib"
run_unit_tests "lib/std/math" "mathlib"
run_unit_tests "lib/std/io" "io"
run_unit_tests "lib/std/os" "os"
run_unit_tests "lib/std/path" "path"
run_unit_tests "lib/std/json" "json"
run_unit_tests "lib/std/xml" "xml"
run_unit_tests "tests/example-harness" "example-harness"
# The harness prescans each module again per @example: pick's Pt is beta's
# and its 'red is tint's (#174)
run_unit_tests "tests/type-resolution" "type-resolution-examples"
# The test-harness generator, covered by the mechanism it implements. Meaningful only
# alongside the negative fixture below, which independently proves the harness still
# tells a pass from a skip from a failure.
run_unit_tests "lib/compiler/tester" "tester"
# Shared C-type/identifier helpers. These @example blocks predate this entry and were
# never run by anything; the naming rules they pin (type-to-identifier, and the
# Ptr-container unwrapping) are what issues #72 and #82 turned on.
run_unit_tests "lib/compiler/common" "ctype"
# Transpiler-side pure predicates. The directory had no @example blocks at all
# until #89/#66, so nothing here was ever run; the classification rules these
# pin -- which C types are containers, which payload types need a widening cast
# before hashing -- are what those two issues turned on.
run_unit_tests "lib/compiler/transpiler" "transpiler"

# A run whose @examples fail or cannot be compiled must exit non-zero and account
# for each outcome separately. Before issue #71 was fixed an un-runnable @example
# incremented tests_passed, so a suite could read "N passed, 0 failed" having
# asserted nothing at all - which a fixture that merely passes cannot detect.
run_negative_unit_tests() {
    local dir="$1"
    local name="$2"

    if [ -d "$REPO_ROOT/$dir" ]; then
        echo -n "Testing $name (expected to fail)... "
        local output
        output=$(uv run slop test "$REPO_ROOT/$dir" 2>&1)
        local exit_code=$?
        local problem=""

        if [ $exit_code -eq 0 ]; then
            problem="expected a non-zero exit"
        elif ! echo "$output" | grep -q "0 passed, 4 failed, 2 unrunnable"; then
            problem="expected '0 passed, 4 failed, 2 unrunnable' in the summary"
        elif ! echo "$output" | grep -q "undefined function 'no-such-fixture'"; then
            problem="expected the unresolved fixture to be named"
        elif ! echo "$output" | grep -q "precondition violated: (> n 0)"; then
            problem="expected the violated @pre to be named"
        elif ! echo "$output" | grep -q "diagonal(2) -> FAIL (got <record>, expected <expected>)"; then
            problem="expected the wrong record-new field to fail (#252)"
        elif ! echo "$output" | grep -q "cannot compare the Pt result with this expected value"; then
            problem="expected the uncomparable record result to be reported (#252)"
        elif ! echo "$output" | grep -qF "box-v-plus((Box 7)) -> FAIL (got 8, expected 7)"; then
            problem="expected a field-access expected value to be compared (#77)"
        fi

        if [ -z "$problem" ]; then
            echo -e "${GREEN}PASS${NC}"
            PASS_COUNT=$((PASS_COUNT + 1))
        else
            echo -e "${RED}FAIL${NC} ($problem)"
            echo "$output"
            FAIL_COUNT=$((FAIL_COUNT + 1))
        fi
    fi
}

run_negative_unit_tests "tests/example-harness-negative" "example-harness-negative"

# Every stdlib module must pass slop check, which is what a user's import of it
# (and the MCP check tool) runs. slop build and slop test don't stop at checker
# errors in an imported module, so json.slop built a variant bare for a release
# and failed every importer's slop check (#350).
echo -n "Checking stdlib modules... "
std_failures=""
while IFS= read -r module; do
    if ! uv run slop check "$module" > /dev/null 2>&1; then
        std_failures="$std_failures ${module#$REPO_ROOT/}"
    fi
done < <(find "$REPO_ROOT/lib/std" -name '*.slop' -not -path '*/tests/*' | sort)
if [ -z "$std_failures" ]; then
    echo -e "${GREEN}PASS${NC}"
    PASS_COUNT=$((PASS_COUNT + 1))
else
    echo -e "${RED}FAIL${NC} (slop check fails on:$std_failures)"
    FAIL_COUNT=$((FAIL_COUNT + 1))
fi

echo ""

# ============================================================
# Part 1b: Runtime C tests (tests/runtime/*.c)
# ============================================================
# The runtime header is exercised directly, under ASan and UBSan, where a
# SLOP program cannot reach: forced hash collisions, removal across the
# table's wrap-around, what a grow allocates. *_tsan.c tests run under TSan.
echo "=== Running Runtime Tests ==="
echo ""

run_runtime_test() {
    local test_file="$1"
    local test_name=$(basename "$test_file" .c)
    local exe_path="$BUILD_DIR/$test_name"

    # *_tsan.c tests are about threads, and run under ThreadSanitizer, which
    # cannot be combined with ASan
    local sanitize="-fsanitize=address,undefined -fno-sanitize-recover=undefined"
    local run_prefix=()
    case "$test_name" in
        *_tsan)
            sanitize="-fsanitize=thread -pthread"
            # TSan's shadow memory cannot cope with the high-entropy ASLR of
            # recent Linux kernels ("unexpected memory mapping"): run it
            # with randomization off
            if [ "$(uname -s)" = "Linux" ] && command -v setarch >/dev/null 2>&1; then
                run_prefix=(setarch "$(uname -m)" -R)
            fi
            ;;
        *_ubsan)
            # Under ASan the runtime keeps every arena block in malloc, and
            # ASan's allocator and shadow distort resident size: tests of
            # blocks mapped from the OS run under UBSan alone
            sanitize="-fsanitize=undefined -fno-sanitize-recover=undefined"
            ;;
    esac

    # A test that needs more than one translation unit keeps the others in a
    # directory named after it
    local srcs=("$test_file")
    if [ -d "${test_file%.c}" ]; then
        srcs+=("${test_file%.c}"/*.c)
    fi

    echo -n "Testing $test_name... "
    local output
    if ! output=$(cc -g -O1 $sanitize \
            -I "$RUNTIME_DIR" -o "$exe_path" "${srcs[@]}" 2>&1); then
        echo -e "${RED}FAIL (build)${NC}"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
        return
    fi
    if output=$("${run_prefix[@]}" "$exe_path" 2>&1); then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC}"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

for test_file in "$REPO_ROOT"/tests/runtime/*.c; do
    if [ -f "$test_file" ]; then
        run_runtime_test "$test_file"
    fi
done
echo ""

# ============================================================
# Part 2: Integration Tests (tests/*.slop)
# ============================================================
echo "=== Running Integration Tests ==="
echo ""

run_integration_test() {
    local test_file="$1"
    local test_name=$(basename "$test_file" .slop)
    local exe_path="$BUILD_DIR/$test_name"

    echo -n "Testing $test_name... "

    # Build the test
    if ! uv run slop build "$test_file" -o "$exe_path" 2>/dev/null; then
        echo -e "${RED}FAIL (build)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
        return
    fi

    # Run the test
    if "$exe_path" >/dev/null 2>&1; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL (exit $?)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

# Run each integration test
for test_file in "$REPO_ROOT"/tests/*.slop; do
    if [ -f "$test_file" ]; then
        run_integration_test "$test_file"
    fi
done

# ============================================================
# Part 3: Library Tests (tests with -I flags)
# ============================================================
echo "=== Running Library Tests ==="
echo ""

run_lib_test() {
    local test_file="$1"
    local test_name="$2"
    shift 2
    local exe_path="$BUILD_DIR/$test_name"

    echo -n "Testing $test_name... "

    # Build the test with extra flags
    if ! uv run slop build "$test_file" "$@" -o "$exe_path" 2>/dev/null; then
        echo -e "${RED}FAIL (build)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
        return
    fi

    # Run the test
    if "$exe_path" >/dev/null 2>&1; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL (exit $?)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

run_lib_test "$REPO_ROOT/lib/std/json/tests/json_test.slop" "json" \
    -I "$REPO_ROOT/lib/std/json" -I "$REPO_ROOT/lib/std/strlib"

run_lib_test "$REPO_ROOT/lib/std/xml/tests/xml_test.slop" "xml" \
    -I "$REPO_ROOT/lib/std/xml" -I "$REPO_ROOT/lib/std/strlib"

# A program that must build, exit 0 and print exactly the expected lines
run_output_test() {
    local test_file="$1"
    local test_name="$2"
    local expected="$3"
    local exe_path="$BUILD_DIR/$test_name"

    echo -n "Testing $test_name (output)... "
    if ! uv run slop build "$test_file" -o "$exe_path" > /dev/null 2>&1; then
        echo -e "${RED}FAIL (build)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
        return
    fi
    local output
    output=$("$exe_path" 2>&1)
    local exit_code=$?
    if [ $exit_code -ne 0 ]; then
        echo -e "${RED}FAIL (exit $exit_code)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    elif [ "$output" != "$expected" ]; then
        echo -e "${RED}FAIL${NC} (expected:"
        echo "$expected"
        echo "got:"
        echo "$output)"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    else
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    fi
}

# A Unit main exits 0: its last statement is not its exit status, and a bare
# (return) out of a with-arena frees the arena and still exits 0 (#387)
run_output_test "$REPO_ROOT/tests/output/unit-main.slop" "unit-main" "early"
# A record field named none, which the runtime #defines (#352)
run_output_test "$REPO_ROOT/tests/output/none-field.slop" "none-field" "7
true"
# print of an if/cond whose branches are String, Float, Bool or a String
# alias; and a String argument evaluated once (#376)
run_output_test "$REPO_ROOT/tests/output/print-if.slop" "print-if" "yes
2.500000
true
few
some
called
noisy"
# Source that is not ASCII builds whatever encoding the locale gives Python:
# the CLI reads the tools' output and writes the C as UTF-8 (#331). An ASCII
# locale stands in here for the Windows code page.
LC_ALL=C LANG=C PYTHONCOERCECLOCALE=0 PYTHONUTF8=0 \
    run_output_test "$REPO_ROOT/tests/output/non-ascii.slop" "non-ascii" "kākā ✓"

# ============================================================
# Generated C and the runtime header must be warning-free (#361): a
# list-set whose Bool is discarded is cast to void, a main without
# parameters does not leave argc and argv unused, and the runtime header
# gives gcc no inline function with noinline.
WF="$REPO_ROOT/tests/warning-free"
WF_BUILD="$BUILD_DIR/warning-free"
rm -rf "$WF_BUILD"
mkdir -p "$WF_BUILD"
echo -n "Testing warning-free-list-set... "
wf_output=$( (uv run slop transpile "$WF/list_set_stmt.slop" -o "$WF_BUILD/list_set_stmt.c" \
    && cc -Wall -Wextra -Werror -I "$RUNTIME_DIR" -c -o "$WF_BUILD/list_set_stmt.o" "$WF_BUILD/list_set_stmt.c" \
    && uv run slop build "$WF/list_set_stmt.slop" -o "$WF_BUILD/list_set_stmt" \
    && "$WF_BUILD/list_set_stmt") 2>&1 )
if [ $? -eq 0 ]; then
    echo -e "${GREEN}PASS${NC}"
    PASS_COUNT=$((PASS_COUNT + 1))
else
    echo -e "${RED}FAIL${NC}"
    echo "$wf_output"
    FAIL_COUNT=$((FAIL_COUNT + 1))
fi
echo -n "Testing warning-free-runtime-header... "
if wf_output=$(cc -Wall -Werror=attributes -I "$RUNTIME_DIR" -c -o "$WF_BUILD/runtime_only.o" "$WF/runtime_only.c" 2>&1); then
    echo -e "${GREEN}PASS${NC}"
    PASS_COUNT=$((PASS_COUNT + 1))
else
    echo -e "${RED}FAIL${NC}"
    echo "$wf_output"
    FAIL_COUNT=$((FAIL_COUNT + 1))
fi

# Package-qualified C names and the runtime ABI (#360)
# ============================================================
# Two libraries, pkg-a and pkg-b, each have a module named engine that
# defines run and Rule. Each builds to a static library, and one C program
# links both: the package qualifier keeps pkg_a_engine_run apart from
# pkg_b_engine_run, while the :c-name functions come out exactly as written.
PQ="$REPO_ROOT/tests/package-qualified"
PQ_BUILD="$BUILD_DIR/package-qualified"
rm -rf "$PQ_BUILD"
mkdir -p "$PQ_BUILD/a" "$PQ_BUILD/b"
echo -n "Testing package-qualified-link... "
pq_output=$( (uv run slop build "$PQ/pkg-a/engine.slop" --library static -o "$PQ_BUILD/a/libpkga" \
    && uv run slop build "$PQ/pkg-b/engine.slop" --library static -o "$PQ_BUILD/b/libpkgb" \
    && cc -I "$RUNTIME_DIR" -o "$PQ_BUILD/link_both" "$PQ/link_both.c" \
        "$PQ_BUILD/a/libpkga.a" "$PQ_BUILD/b/libpkgb.a" -lm \
    && "$PQ_BUILD/link_both") 2>&1 )
if [ $? -eq 0 ]; then
    echo -e "${GREEN}PASS${NC}"
    PASS_COUNT=$((PASS_COUNT + 1))
else
    echo -e "${RED}FAIL${NC}"
    echo "$pq_output"
    FAIL_COUNT=$((FAIL_COUNT + 1))
fi

# An executable in pkg-a importing its engine and, through it, the std
# library: every call site emits the qualified name its module defines
run_lib_test "$PQ/pkg-a/main.slop" "package-qualified-exe" -I "$PQ/pkg-a"

# A package named slop-c: its types start with slop_ like the runtime's own,
# and the transpiler must still emit and order them, and their containers, as
# user types on both sides of an import
run_lib_test "$PQ/slop-c/main.slop" "package-qualified-slop-prefix" -I "$PQ/slop-c"

# A module named like its package: its names are pkg_X and its sibling's
# pkg_types_X, so the prefix cannot tell the two apart. The sibling's types
# held by value, in records, a union and containers, must still be emitted
# and ordered on the importing side (#371)
run_lib_test "$PQ/pkg/pkg.slop" "package-qualified-module-named-like-package" -I "$PQ/pkg"

# What the names are: qualified by the package when the module has one, by
# the module alone when it has none, and a :c-name untouched either way
echo -n "Testing package-qualified-names... "
pq_problem=""
pq_a=$(uv run slop transpile "$PQ/pkg-a/engine.slop" 2>&1)
pq_none=$(uv run slop transpile "$PQ/unpackaged/engine.slop" 2>&1)
pq_c=$(uv run slop transpile "$PQ/slop-c/engine.slop" 2>&1)
if ! echo "$pq_a" | grep -q "^int64_t pkg_a_engine_run(pkg_a_engine_Rule r)"; then
    pq_problem="expected pkg_a_engine_run(pkg_a_engine_Rule r)"
elif ! echo "$pq_a" | grep -q "std_strlib_trim("; then
    pq_problem="expected the std library's trim to be std_strlib_trim"
elif ! echo "$pq_a" | grep -q "^int64_t engine_entry_a(int64_t x)"; then
    pq_problem="expected the :c-name engine_entry_a as written"
elif echo "$pq_a" | grep -q "^int64_t pkg_a_engine_public_entry(\|^int64_t pkg_a_engine_entry_a("; then
    pq_problem="a :c-name function must be defined under its :c-name only"
elif ! echo "$pq_none" | grep -q "^int64_t engine_run(int64_t x)"; then
    pq_problem="expected engine_run for a module in no package"
elif ! echo "$pq_c" | grep -q "^slop_option_slop_c_engine_Rule slop_c_engine_first_heavy(slop_list_slop_c_engine_Rule rules)"; then
    pq_problem="expected the containers of a slop-c type to keep its slop_c_ prefix"
fi
if [ -z "$pq_problem" ]; then
    echo -e "${GREEN}PASS${NC}"
    PASS_COUNT=$((PASS_COUNT + 1))
else
    echo -e "${RED}FAIL${NC} ($pq_problem)"
    FAIL_COUNT=$((FAIL_COUNT + 1))
fi

# The number the transpiler writes into every module's ABI check must be the
# number in slop_runtime.h
echo -n "Testing runtime-abi-in-sync... "
if abi_output=$("$REPO_ROOT/scripts/check_runtime_abi.sh" 2>&1); then
    echo -e "${GREEN}PASS${NC}"
    PASS_COUNT=$((PASS_COUNT + 1))
else
    echo -e "${RED}FAIL${NC}"
    echo "$abi_output"
    FAIL_COUNT=$((FAIL_COUNT + 1))
fi

# A changed slop_runtime.h must bump the ABI number or declare it unchanged;
# the CI check for that, run here against copies of the header and HEAD
echo -n "Testing runtime-abi-bump-check... "
BUMP_DIR="$BUILD_DIR/runtime-abi-bump"
rm -rf "$BUMP_DIR"
mkdir -p "$BUMP_DIR"
BUMP_CHECK="$REPO_ROOT/scripts/check_runtime_abi_bump.sh"
bump_problem=""
head_abi=$(sed -n 's/^#define SLOP_RUNTIME_ABI \([0-9][0-9]*\).*/\1/p' "$RUNTIME_DIR/slop_runtime.h")
git -C "$REPO_ROOT" show "HEAD:src/slop/runtime/slop_runtime.h" > "$BUMP_DIR/same.h"
{ cat "$BUMP_DIR/same.h"; echo "/* touched */"; } > "$BUMP_DIR/touched.h"
sed "s/^#define SLOP_RUNTIME_ABI $head_abi\$/#define SLOP_RUNTIME_ABI $((head_abi + 1))/" "$BUMP_DIR/same.h" > "$BUMP_DIR/bumped.h"
sed "s/^#define SLOP_RUNTIME_ABI $head_abi\$/#define SLOP_RUNTIME_ABI $((head_abi - 100))/" "$BUMP_DIR/same.h" > "$BUMP_DIR/backwards.h"
if ! SLOP_RUNTIME_HEADER="$BUMP_DIR/same.h" "$BUMP_CHECK" HEAD >/dev/null 2>&1; then
    bump_problem="rejected an unchanged header"
elif SLOP_RUNTIME_HEADER="$BUMP_DIR/touched.h" ABI_NOTE="" "$BUMP_CHECK" HEAD >/dev/null 2>&1; then
    bump_problem="accepted a changed header with no bump and no declaration"
elif ! SLOP_RUNTIME_HEADER="$BUMP_DIR/touched.h" ABI_NOTE="ABI: unchanged, a comment" "$BUMP_CHECK" HEAD >/dev/null 2>&1; then
    bump_problem="rejected a changed header declared unchanged"
elif ! SLOP_RUNTIME_HEADER="$BUMP_DIR/bumped.h" ABI_NOTE="" "$BUMP_CHECK" HEAD >/dev/null 2>&1; then
    bump_problem="rejected a bumped header"
elif SLOP_RUNTIME_HEADER="$BUMP_DIR/bumped.h" ABI_NOTE="ABI: unchanged" "$BUMP_CHECK" HEAD >/dev/null 2>&1; then
    bump_problem="accepted a bump declared unchanged"
elif SLOP_RUNTIME_HEADER="$BUMP_DIR/backwards.h" ABI_NOTE="" "$BUMP_CHECK" HEAD >/dev/null 2>&1; then
    bump_problem="accepted an ABI number going backwards"
fi
if [ -z "$bump_problem" ]; then
    echo -e "${GREEN}PASS${NC}"
    PASS_COUNT=$((PASS_COUNT + 1))
else
    echo -e "${RED}FAIL${NC} ($bump_problem)"
    FAIL_COUNT=$((FAIL_COUNT + 1))
fi

# Generated C compiled against a runtime header of another ABI must fail to
# compile, whether that header has a different SLOP_RUNTIME_ABI or none
echo -n "Testing runtime-abi-mismatch (expected to fail)... "
ABI_DIR="$BUILD_DIR/runtime-abi"
rm -rf "$ABI_DIR"
mkdir -p "$ABI_DIR/newer" "$ABI_DIR/older"
abi_problem=""
if ! uv run slop transpile "$PQ/pkg-b/engine.slop" -o "$ABI_DIR/engine.c" >/dev/null 2>&1; then
    abi_problem="could not transpile the fixture"
else
    sed 's/^#define SLOP_RUNTIME_ABI [0-9]*$/#define SLOP_RUNTIME_ABI 999999/' "$RUNTIME_DIR/slop_runtime.h" > "$ABI_DIR/newer/slop_runtime.h"
    sed '/^#define SLOP_RUNTIME_ABI [0-9]*$/d' "$RUNTIME_DIR/slop_runtime.h" > "$ABI_DIR/older/slop_runtime.h"
    if cc -c -I "$ABI_DIR/newer" -o "$ABI_DIR/x.o" "$ABI_DIR/engine.c" >"$ABI_DIR/newer.log" 2>&1; then
        abi_problem="compiled against a header of another ABI"
    elif ! grep -q "SLOP_RUNTIME_ABI differs" "$ABI_DIR/newer.log"; then
        abi_problem="expected the ABI mismatch to be named"
    elif cc -c -I "$ABI_DIR/older" -o "$ABI_DIR/x.o" "$ABI_DIR/engine.c" >"$ABI_DIR/older.log" 2>&1; then
        abi_problem="compiled against a header with no ABI version"
    elif ! grep -q "predates runtime ABI versioning" "$ABI_DIR/older.log"; then
        abi_problem="expected the missing ABI version to be named"
    elif ! cc -c -I "$RUNTIME_DIR" -o "$ABI_DIR/x.o" "$ABI_DIR/engine.c" >"$ABI_DIR/same.log" 2>&1; then
        abi_problem="did not compile against the matching header"
    fi
fi
if [ -z "$abi_problem" ]; then
    echo -e "${GREEN}PASS${NC}"
    PASS_COUNT=$((PASS_COUNT + 1))
else
    echo -e "${RED}FAIL${NC} ($abi_problem)"
    FAIL_COUNT=$((FAIL_COUNT + 1))
fi

# The same suite with contracts compiled in. xml's @post matches on $result and
# reads a field of the (Ptr Document) it binds, which is the shape that made
# --debug unbuildable for anything importing xml (#80). Contracts are no-ops in
# an ordinary build, so only this invocation covers the postcondition path.
run_lib_test "$REPO_ROOT/lib/std/xml/tests/xml_test.slop" "xml-contracts" \
    -I "$REPO_ROOT/lib/std/xml" -I "$REPO_ROOT/lib/std/strlib" --debug

# A multi-module build. Two header passes emit SLOP_LIST_DEFINE for the same type
# -- the struct-key pass and the ordinary list pass -- and ctx-is-type-emitted
# only interlocks them within one module. Across modules the #ifndef guard is all
# that is left, so the guard names have to agree. Nothing in tests/*.slop can
# reach this: it needs one module to register the type and another to import it.
run_lib_test "$REPO_ROOT/tests/struct-key-list-guard/main.slop" "struct-key-list-guard" \
    -I "$REPO_ROOT/tests/struct-key-list-guard"

# println of an imported String constant: the importer binds it without its
# type, and it was printed as an integer (#237)
run_lib_test "$REPO_ROOT/tests/const-import/main.slop" "const-import" \
    -I "$REPO_ROOT/tests/const-import"

# A call resolves within the calling module: its own definitions, then what it
# imports. Several modules export f and join here; before, the one registered
# last in the build won, whatever the caller imported, so each import order
# broke a different call. Both orders are built.
run_lib_test "$REPO_ROOT/tests/import-resolution/main.slop" "import-resolution" \
    -I "$REPO_ROOT/tests/import-resolution"
run_lib_test "$REPO_ROOT/tests/import-resolution/main_swapped.slop" "import-resolution-swapped" \
    -I "$REPO_ROOT/tests/import-resolution"

# The names the transpiler lowers to strlib's and thread's functions resolve
# the same way (#207, #312): main imports send, recv and parse-int from wire,
# and pipe, in the same build, imports thread's and strlib's through a module
# that re-exports them, on a Float channel, which only thread's lowering gets
# right. Before, main's calls were emitted as thread_send, thread_recv and
# strlib_parse_int.
# tests/test_own_module_names.slop covers a module's own definitions of the
# names. sockets.slop covers its own FFI declarations: libc's recv and send on
# a socket pair, which were emitted as thread_recv(fd) and thread_send(fd, buf).
# It is here and not in tests/*.slop because the Windows run builds those.
run_lib_test "$REPO_ROOT/tests/own-module-names/main.slop" "own-module-names-imported" \
    -I "$REPO_ROOT/tests/own-module-names"
run_lib_test "$REPO_ROOT/tests/own-module-names/sockets.slop" "own-module-names-ffi"

# A type name resolves the same way (#174): alpha and beta each define Pt,
# delta and epsilon each define Scores. Before, the transpiler used the Pt
# registered last in the build, and looked fields up by bare name, so
# (. p y) on beta's Pt could be emitted against alpha's struct and cc
# rejected it. Both import orders are built.
run_lib_test "$REPO_ROOT/tests/type-resolution/main.slop" "type-resolution-build" \
    -I "$REPO_ROOT/tests/type-resolution"
run_lib_test "$REPO_ROOT/tests/type-resolution/main_swapped.slop" "type-resolution-build-swapped" \
    -I "$REPO_ROOT/tests/type-resolution"
# Variants and aliases too: hue and tint each have a red and a dot variant,
# an Ids alias and a Res Result alias. The first registration in the build
# used to win, so one module's code named the other's enum constants and
# Result type, and a variant could take the name of a module's own function.
run_lib_test "$REPO_ROOT/tests/type-resolution/variants.slop" "type-resolution-variants" \
    -I "$REPO_ROOT/tests/type-resolution"
run_lib_test "$REPO_ROOT/tests/type-resolution/variants_swapped.slop" "type-resolution-variants-swapped" \
    -I "$REPO_ROOT/tests/type-resolution"

# A build that must fail with exactly one error: the expected message at the
# expected file:line:col. Exactly one, because a module's errors used to be
# reported again under the file name of every module transpiled after it.
run_negative_build_test() {
    local test_file="$1"
    local test_name="$2"
    local expected="$3"
    shift 3

    echo -n "Testing $test_name (expected to fail)... "
    local output
    output=$(uv run slop build "$test_file" "$@" -o "$BUILD_DIR/$test_name" 2>&1)
    local exit_code=$?
    local problem=""

    if [ $exit_code -eq 0 ]; then
        problem="expected the build to fail"
    elif ! echo "$output" | grep -qF "$expected"; then
        problem="expected: $expected"
    elif [ "$(echo "$output" | grep -c ': error:')" -ne 1 ]; then
        problem="expected exactly one error"
    fi

    if [ -z "$problem" ]; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} ($problem)"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

NEG="$REPO_ROOT/tests/import-resolution-negative"
run_negative_build_test "$NEG/ambiguous.slop" "import-ambiguous" \
    "amb-mid.slop:8:17: error: 'f' is imported from both 'alpha' and 'beta'" \
    -I "$NEG" -I "$REPO_ROOT/tests/import-resolution"
run_negative_build_test "$NEG/local-and-import.slop" "import-local-and-import" \
    "local-and-import.slop:6:7: error: 'f' is defined in module 'main' and also imported from 'beta'" \
    -I "$NEG" -I "$REPO_ROOT/tests/import-resolution"
run_negative_build_test "$NEG/unimported.slop" "import-unimported" \
    "unimported.slop:9:15: error: undefined function 'f' - check imports" \
    -I "$NEG" -I "$REPO_ROOT/tests/import-resolution"

# Two files that both declare (module index) in one build (#165). Before, the
# graph kept one of them: on two search paths, the first silently won and the
# other importer was told its names were not exported; beside their importers,
# both were built and one's C overwrote the other's.
DUP="$REPO_ROOT/tests/duplicate-module-negative"
run_negative_build_test "$DUP/sibling/app/main.slop" "duplicate-module-siblings" \
    "sibling/app/index.slop: error: module 'index' is also defined by tests/duplicate-module-negative/sibling/a/index.slop" \
    -I "$DUP/sibling/a"

# On two search paths the first still wins (builds rely on the order), but an
# import the winner cannot satisfy now names the file it shadowed, rather than
# only blaming the importer.
echo -n "Testing duplicate-module-shadowed (expected to fail)... "
dup_output=$(uv run slop build "$DUP/ambiguous/app/main.slop" -o "$BUILD_DIR/duplicate-module-shadowed" \
    -I "$DUP/ambiguous/a" -I "$DUP/ambiguous/b" -I "$DUP/ambiguous/app" 2>&1)
dup_exit=$?
if [ $dup_exit -ne 0 ] && echo "$dup_output" | grep -qF "'Rules' not exported from 'index' (resolved to" \
        && echo "$dup_output" | grep -qF "ambiguous/b/index.slop also defines a module of that name and is shadowed by search order"; then
    echo -e "${GREEN}PASS${NC}"
    PASS_COUNT=$((PASS_COUNT + 1))
else
    echo -e "${RED}FAIL${NC} (exit $dup_exit)"
    echo "$dup_output"
    FAIL_COUNT=$((FAIL_COUNT + 1))
fi

TNEG="$REPO_ROOT/tests/type-resolution-negative"
# A field type nothing defines: the transpiler names it, rather than leaving
# the C compiler to find a typedef with no struct body (#371)
run_negative_build_test "$TNEG/field-undefined.slop" "type-field-undefined" \
    "field-undefined.slop:4:3: error: type Holder cannot be defined: no definition was emitted for its field type(s) Missing" \
    -I "$TNEG" -I "$REPO_ROOT/tests/type-resolution"
run_negative_build_test "$TNEG/both.slop" "type-import-ambiguous" \
    "both.slop:4:17: error: 'Pt' is imported from both 'alpha' and 'beta'" \
    -I "$TNEG" -I "$REPO_ROOT/tests/type-resolution"
run_negative_build_test "$TNEG/shadow.slop" "type-local-and-import" \
    "shadow.slop:3:17: error: 'Pt' is defined in module 'main' and also imported from 'beta'" \
    -I "$TNEG" -I "$REPO_ROOT/tests/type-resolution"
run_negative_build_test "$TNEG/unimported.slop" "type-unimported-ambiguous" \
    "unimported.slop:10:32: error: type 'Scores' is defined in modules 'epsilon' and 'delta' - import it from the one you mean" \
    -I "$TNEG" -I "$REPO_ROOT/tests/type-resolution"
run_negative_build_test "$TNEG/variant-both.slop" "variant-import-ambiguous" \
    "variant-both.slop:9:17: error: variant 'red' is ambiguous: imported from both 'tint' (Paint) and 'hue' (Color)" \
    -I "$TNEG" -I "$REPO_ROOT/tests/type-resolution"
run_negative_build_test "$TNEG/variant-unimported.slop" "variant-unimported-ambiguous" \
    "variant-unimported.slop:10:14: error: variant 'red' belongs to types in modules 'tint' (Paint) and 'hue' (Color) - import the type you mean" \
    -I "$TNEG" -I "$REPO_ROOT/tests/type-resolution"

# A list literal with no arena in scope was a compound literal in the
# function's own frame, so returning it dangled (#245).
run_negative_build_test "$REPO_ROOT/tests/arena-negative/list_literal_no_arena.slop" "list-literal-no-arena" \
    "list_literal_no_arena.slop:10:6: error: list: no arena in scope"
run_negative_build_test "$REPO_ROOT/tests/arena-negative/list_const_non_literal.slop" "list-const-non-literal" \
    "list_const_non_literal.slop:8:31: error: list: a module-level list literal needs literal elements"
# With two arenas in scope and none named arena, the innermost one used to
# take a literal or a closure env, so a let-bound scratch arena could take
# what the function returned (#277). It is an error; :arena names one.
run_negative_build_test "$REPO_ROOT/tests/arena-negative/list_literal_ambiguous.slop" "list-literal-ambiguous" \
    "list_literal_ambiguous.slop:9:8: error: list: 2 arenas in scope (scratch, a) and none is named arena"
run_negative_build_test "$REPO_ROOT/tests/arena-negative/closure_env_ambiguous.slop" "closure-env-ambiguous" \
    "closure_env_ambiguous.slop:13:15: error: closure env: 2 arenas in scope (scratch, a) and none is named arena"

# A closure passed to spawn captures a mut local by reference, so the thread
# read a stack slot its scope had moved on from (#193). It is an error; the
# copy the message suggests is tests/test_spawn_capture_copy.slop.
run_negative_build_test "$REPO_ROOT/tests/thread-capture-negative/spawn_mut.slop" "spawn-captures-mut" \
    "spawn_mut.slop:22:53: error: closure passed to spawn captures mutable 'part' by reference"

# A key type with no structural hash is a transpiler error. Every compound key
# but (Ptr T) used to be hashed as a String, whatever its size.
run_negative_build_test "$REPO_ROOT/tests/key-type-negative/list_key.slop" "list-key" \
    "list_key.slop:8:31: error: '(List Int)' cannot be a Map key or Set element - it has no structural hash"

# A break or continue outside any loop is a transpiler error, not one for cc.
# Inside a lambda that is the case even in a loop: its body is a C function of
# its own, so it cannot leave the loop around it (#214).
run_negative_build_test "$REPO_ROOT/tests/loop-negative/break_in_lambda.slop" "break-in-lambda" \
    "break_in_lambda.slop:14:48: error: break outside a loop"

# The checker's half of the same rule, for types, variants and re-exports.
# `slop build` drops checker diagnostics (#93), so these run `slop check`.
run_check_clean_test() {
    local test_file="$1"
    local test_name="$2"
    shift 2

    echo -n "Testing $test_name (check)... "
    local output
    output=$(uv run slop check "$test_file" "$@" 2>&1)
    local exit_code=$?

    if [ $exit_code -eq 0 ] && ! echo "$output" | grep -q ': error:'; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} (expected no errors)"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

# A check that must fail with exactly one error: the expected message at the
# expected file:line:col.
run_negative_check_test() {
    local test_file="$1"
    local test_name="$2"
    local expected="$3"
    shift 3

    echo -n "Testing $test_name (check, expected to fail)... "
    local output
    output=$(uv run slop check "$test_file" "$@" 2>&1)
    local exit_code=$?
    local problem=""

    if [ $exit_code -eq 0 ]; then
        problem="expected the check to fail"
    elif ! echo "$output" | grep -qF "$expected"; then
        problem="expected: $expected"
    elif [ "$(echo "$output" | grep -c ': error:')" -ne 1 ]; then
        problem="expected exactly one error"
    fi

    if [ -z "$problem" ]; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} ($problem)"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

# A check that must pass with no errors and no warnings at all.
run_check_quiet_test() {
    local test_file="$1"
    local test_name="$2"
    shift 2

    echo -n "Testing $test_name (check, no warnings)... "
    local output
    output=$(uv run slop check "$test_file" "$@" 2>&1)
    local exit_code=$?

    if [ $exit_code -eq 0 ] && ! echo "$output" | grep -q ': error:\|: warning:'; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} (expected no errors and no warnings)"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

# A check that must pass with no errors and report the expected warning.
run_check_warning_test() {
    local test_file="$1"
    local test_name="$2"
    local expected="$3"
    shift 3

    echo -n "Testing $test_name (check, expected warning)... "
    local output
    output=$(uv run slop check "$test_file" "$@" 2>&1)
    local exit_code=$?
    local problem=""

    if [ $exit_code -ne 0 ] || echo "$output" | grep -q ': error:'; then
        problem="expected no errors"
    elif ! echo "$output" | grep -qF "$expected"; then
        problem="expected: $expected"
    fi

    if [ -z "$problem" ]; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} ($problem)"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

# << and the bitwise operators type as Int, and a (list T ...) literal is a
# (List T) for for-each (#362): the check is silent and the program runs
IC="$REPO_ROOT/tests/infer-clean"
run_check_quiet_test "$IC/shift_list.slop" "infer-shift-list-literal"
run_lib_test "$IC/shift_list.slop" "infer-shift-list-literal-run"

# alpha and beta each define Pt, Color and Shape. Before, the checker took
# whichever module registered a name first: beta's own Pt could be "Unknown
# type", its fields were appended to alpha's Pt, and an import could bind
# the wrong module's type. Both import orders are checked.
TRC="$REPO_ROOT/tests/type-resolution-check"
run_check_clean_test "$TRC/main.slop" "type-resolution" -I "$TRC"
run_check_clean_test "$TRC/main_swapped.slop" "type-resolution-swapped" -I "$TRC"

# An enum arm is 'red: (red) used to lower as a union variant and fail in cc (#196)
run_negative_check_test "$REPO_ROOT/tests/enum-pattern-negative/paren_arm.slop" "enum-paren-arm" \
    "paren_arm.slop:11:8: error: a match on enum 'Paint' names a variant as 'red, not (red)"
run_negative_build_test "$REPO_ROOT/tests/enum-pattern-negative/paren_arm.slop" "enum-paren-arm" \
    "paren_arm.slop:11:8: error: a match on enum 'Paint' names a variant as 'red, not (red)"

# A literal pattern whose kind C cannot compare with the value it sits on: a
# string literal on anything but a String, a number or a boolean on a String
# or a struct. Each passed the checker and failed in cc (#150). The pairings
# that do build are pinned by tests/test_match_literal_kinds.slop.
MPN="$REPO_ROOT/tests/match-pattern-negative"
while IFS='|' read -r mp_name mp_expected <&3; do
    run_negative_check_test "$MPN/$mp_name.slop" "match-pattern-check-$mp_name" "$mp_expected"
    run_negative_build_test "$MPN/$mp_name.slop" "match-pattern-build-$mp_name" "$mp_expected"
done 3<<'MP_CASES'
string_on_int_payload|string_on_int_payload.slop:11:13: error: a string literal pattern cannot match the payload of 'num', which is Int
number_on_string_payload|number_on_string_payload.slop:10:14: error: a numeric literal pattern cannot match the payload of 'word', which is String
string_on_int_scrutinee|string_on_int_scrutinee.slop:8:8: error: a string literal pattern cannot match a value of type Int
number_on_string_scrutinee|number_on_string_scrutinee.slop:8:19: error: a numeric literal pattern cannot match a value of type String
string_on_enum_payload|string_on_enum_payload.slop:10:13: error: a string literal pattern cannot match the payload of 'dot', which is Paint
number_on_record_payload|number_on_record_payload.slop:11:12: error: a numeric literal pattern cannot match the payload of 'at', which is Pt
boolean_on_string_payload|boolean_on_string_payload.slop:10:14: error: a boolean literal pattern cannot match the payload of 'word', which is String
string_on_second_payload|string_on_second_payload.slop:10:16: error: a string literal pattern cannot match the payload of 'kv', which is Int
number_on_ranged_string_alias|number_on_ranged_string_alias.slop:13:10: error: a numeric literal pattern cannot match a value of type ShortName
number_on_ranged_string_alias_payload|number_on_ranged_string_alias_payload.slop:12:15: error: a numeric literal pattern cannot match the payload of 'short', which is Nick
MP_CASES

# An arm after a catch-all (_ or else) closed the if-chain twice: `} else if`
# with no `if` before it, which only cc rejected (#151). The transpiler reports
# it, at the arm, in the lowerings that emitted it; `slop check` has no error
# for it yet, so these are build tests only. The last case is a multi-module
# build. Catch-all last, and the used-value match that still builds, are
# tests/test_match_catch_all_order.slop.
while IFS='|' read -r ao_name ao_expected <&3; do
    run_negative_build_test "$MPN/$ao_name.slop" "match-arm-order-$ao_name" \
        "$ao_name.slop:$ao_expected: error: an arm after a catch-all (_ or else) can never match" -I "$MPN"
done 3<<'ARM_ORDER_CASES'
arm_after_else|10:7
arm_after_wildcard_string|9:7
arm_after_wildcard_enum|11:7
arm_after_wildcard_option|8:7
arm_after_wildcard_result|18:7
arm_after_wildcard_payload_literal|11:7
wildcard_after_wildcard|11:9
arm_after_wildcard_mm|12:7
ARM_ORDER_CASES

# A union match with no payload literal, and a match on bare enum names, lower
# to a switch, where a variant arm after the catch-all is an ordinary `case`
# and builds (tests/test_match_catch_all_order.slop). A second catch-all was a
# second `default:`, and cc said "multiple default labels in one switch", as a
# statement and as a used value alike (#151).
while IFS='|' read -r sc_name sc_expected <&3; do
    run_negative_build_test "$MPN/$sc_name.slop" "match-arm-order-$sc_name" \
        "$sc_name.slop:$sc_expected: error: a second catch-all arm (_ or else) can never match"
done 3<<'SECOND_CATCH_ALL_CASES'
second_catch_all_enum|13:7
second_catch_all_union|13:9
second_catch_all_enum_used|12:18
second_catch_all_union_used|13:18
SECOND_CATCH_ALL_CASES

# map-len / set-len count the collection they name; the checker rejects the
# other one, and a well-typed use checks clean.
run_negative_check_test "$REPO_ROOT/tests/collection-len-negative/map_len_of_set.slop" "map-len-of-set" \
    "map_len_of_set.slop:9:9: error: map-len: expected Map, got Set"
run_check_clean_test "$REPO_ROOT/tests/test_collection_len.slop" "collection-len"
# A local or constant named bit-not hides the builtin even when it cannot be
# called (#308): the transpiler calls whatever has the name, so the checker
# must not take the call for the builtin and leave an Int called in cc.
run_negative_check_test "$REPO_ROOT/tests/bit-not-negative/local.slop" "bit-not-int-local" \
    "local.slop:8:18: error: Unknown function: 'bit-not' - did you forget to import it?"
run_negative_check_test "$REPO_ROOT/tests/bit-not-negative/param.slop" "bit-not-int-param" \
    "param.slop:6:5: error: Unknown function: 'bit-not' - did you forget to import it?"
run_negative_check_test "$REPO_ROOT/tests/bit-not-negative/const.slop" "bit-not-int-const" \
    "const.slop:8:16: error: Unknown function: 'bit-not' - did you forget to import it?"
# A (Map K (Set T)) parameter's map-get payload, and a (for-each ((k v) m)) body,
# are typed by the checker; before, the one was untyped and the other unchecked.
run_check_clean_test "$REPO_ROOT/tests/test_map_get_values.slop" "map-get-values"

TRN="$REPO_ROOT/tests/type-resolution-check-negative"
run_negative_check_test "$TRN/both.slop" "type-imported-from-both" \
    "both.slop:4:17: error: 'Pt' is imported from both 'alpha' and 'beta'" \
    -I "$TRN" -I "$TRC"
run_negative_check_test "$TRN/shadow.slop" "type-defined-and-imported" \
    "shadow.slop:3:17: error: 'Pt' is defined in module 'main' and also imported from 'beta'" \
    -I "$TRN" -I "$TRC"
run_negative_check_test "$TRN/noexport.slop" "type-not-exported" \
    "noexport.slop:4:18: error: module 'alpha' does not export 'Qt'" \
    -I "$TRN" -I "$TRC"
run_negative_check_test "$TRN/notimported.slop" "type-not-imported" \
    "notimported.slop:7:14: error: type 'Pt' is defined in module 'alpha' but not imported" \
    -I "$TRN" -I "$TRC"
run_negative_check_test "$TRN/mismatch.slop" "type-module-mismatch" \
    "mismatch.slop:8:5: error: argument 1 to 'beta:show-b': expected beta:Pt, got alpha:Pt" \
    -I "$TRN" -I "$TRC"
run_negative_check_test "$TRN/nofield.slop" "type-fields-not-merged" \
    "nofield.slop:9:14: error: Record 'Pt' has no field 'y'" \
    -I "$TRN" -I "$TRC"
run_negative_check_test "$TRN/variant.slop" "variant-imported-from-both" \
    "variant.slop:8:14: error: variant 'red' is ambiguous: imported from both" \
    -I "$TRN" -I "$TRC"

echo ""

# A @generic call's return type is specialised from its arguments. The
# bindings used to be pushed onto List parameters (copies) and lost, so T was
# never replaced and anything passed through a generic call type-checked (#180).
run_negative_check_test "$REPO_ROOT/tests/generic-negative/first_or.slop" "generic-return-specialised" \
    "first_or.slop:21:9: error: argument 1 to 'string-len': expected String, got Int"

# A @generic body is emitted once, with T unresolved. Where the transpiler
# needs the C type of a value whose type names T it says so; it used to write
# the type as __typevar_error__ and leave cc to reject the generated C (#182).
run_negative_build_test "$REPO_ROOT/tests/generic-negative/list_get.slop" "generic-list-get" \
    "list_get.slop:11:22: error: list-get on a (List T) inside a @generic function is not supported yet"
run_negative_build_test "$REPO_ROOT/tests/generic-negative/some_list.slop" "generic-some-list" \
    "some_list.slop:10:20: error: some of a (List T) inside a @generic function is not supported yet"

# An empty (do) is the unit value in a Unit slot only (tests/test_ok_empty_do.slop).
# The checker does not hold an ok or error payload to the Result's type, so in
# any other slot the transpiler reports it; cc used to, from the void (#301).
run_negative_build_test "$REPO_ROOT/tests/unit-payload-negative/ok_do_int.slop" "unit-payload-ok-int" \
    "ok_do_int.slop:12:9: error: (ok (do)): an empty (do) is the unit value, but this Result's ok type is Int"
run_negative_build_test "$REPO_ROOT/tests/unit-payload-negative/error_do_enum.slop" "unit-payload-error-enum" \
    "error_do_enum.slop:12:14: error: (error (do)): an empty (do) is the unit value, but this Result's error type is E"
run_negative_build_test "$REPO_ROOT/tests/unit-payload-negative/ok_do_alias.slop" "unit-payload-ok-alias" \
    "ok_do_alias.slop:12:11: error: (ok (do)): an empty (do) is the unit value, but this Result's ok type is String"

# Arithmetic operands (#264). They were inferred and thrown away, and the
# result was always Int, so (+ n "x") reached cc. A build drops checker
# diagnostics (#93), so these run `slop check` only.
ARN="$REPO_ROOT/tests/arith-negative"
while IFS='|' read -r ar_name ar_expected <&3; do
    run_negative_check_test "$ARN/$ar_name.slop" "arith-$ar_name" "$ar_expected"
done 3<<'AR_CASES'
string_operand|string_operand.slop:8:10: error: '+' needs a numeric operand: expected Int or Float, got String
bool_operand|bool_operand.slop:7:10: error: '-' needs a numeric operand: expected Int or Float, got Bool
record_operand|record_operand.slop:9:10: error: '*' needs a numeric operand: expected Int or Float, got Pt
enum_operand|enum_operand.slop:9:8: error: '+' needs a numeric operand: expected Int or Float, got Color
float_mod|float_mod.slop:7:17: error: '%' needs an integer operand: expected Int, got Float
ptr_operand|ptr_operand.slop:8:17: error: '+' does not do pointer arithmetic: got Ptr_U8; cast the pointer to Int first
AR_CASES
run_check_clean_test "$REPO_ROOT/tests/test_arith_operands.slop" "arith-operands"

# Range types (#265). A value known at compile time -- a literal, a constant,
# arithmetic on them -- is checked at every narrowing point into a range type.
# A value whose interval can never fit is a warning. A build drops checker
# diagnostics (#93), so these run `slop check` only.
RGN="$REPO_ROOT/tests/range-negative"
while IFS='|' read -r rg_name rg_expected <&3; do
    run_negative_check_test "$RGN/$rg_name.slop" "range-$rg_name" "$rg_expected"
done 3<<'RG_CASES'
arg_literal|arg_literal.slop:14:11: error: argument 1 to 'main:bump': 130 is outside Pct (Int 0 .. 100)
arg_constant|arg_constant.slop:15:11: error: argument 1 to 'main:bump': 130 is outside Pct (Int 0 .. 100)
arg_folded|arg_folded.slop:14:11: error: argument 1 to 'main:bump': 101 is outside Pct (Int 0 .. 100)
return_tail|return_tail.slop:7:5: error: return value of 'ascii': 200 is outside (Int 0 .. 127)
return_early|return_early.slop:9:29: error: return value: 101 is outside Pct (Int 0 .. 100)
typed_let|typed_let.slop:9:18: error: 'p': 150 is outside Pct (Int 0 .. 100)
set_var|set_var.slop:10:15: error: assignment: 300 is outside Pct (Int 0 .. 100)
set_field|set_field.slop:10:23: error: assignment: 0 is outside (Int 1 .. 64)
record_field|record_field.slop:9:39: error: field 'workers' of Cfg: 65 is outside (Int 1 .. 64)
positional_field|positional_field.slop:10:23: error: field 'workers' of Cfg: 0 is outside (Int 1 .. 64)
list_push|list_push.slop:10:21: error: 'list-push' element: 101 is outside Pct (Int 0 .. 100)
map_put|map_put.slop:10:22: error: 'map-put' value: 101 is outside Pct (Int 0 .. 100)
cast|cast.slop:9:24: error: cast: 101 is outside Pct (Int 0 .. 100)
constant_decl|constant_decl.slop:5:20: error: constant 'LIMIT': 130 is outside Pct (Int 0 .. 100)
symbolic_bound|symbolic_bound.slop:6:13: error: range bounds must be integer literals
empty_range|empty_range.slop:4:15: error: this range admits no value: its lower bound is above its upper bound
two_dots|two_dots.slop:4:13: error: a range type is written (Int lo .. hi), with a single ..
RG_CASES
run_check_warning_test "$RGN/always_out.slop" "range-always-out" \
    "always_out.slop:10:5: warning: return value of 'always-out': value is always outside Pct (Int 0 .. 100) (it is in [200 .. 300]); this aborts at run time"
run_check_warning_test "$RGN/unchecked_base.slop" "range-unchecked-base" \
    "unchecked_base.slop:4:13: warning: a U8 range is not enforced yet: only (Int lo .. hi) is checked"
run_check_clean_test "$REPO_ROOT/tests/test_range_static.slop" "range-static"
run_check_clean_test "$REPO_ROOT/tests/range-clean/generic_default.slop" "range-generic-default"
run_check_clean_test "$REPO_ROOT/tests/range-clean/width_into_range.slop" "range-width-into-range"
# strlib checks clean on its own: a U8 byte read passed for its Byte range was
# an error in every module importing it, and nothing checked the library itself
run_check_clean_test "$REPO_ROOT/lib/std/strlib/strlib.slop" "strlib-clean"
# Likewise common/types.slop, which every compiler module imports: #267's
# interval helpers returned Int literals as I64, an error in all of them
run_check_clean_test "$REPO_ROOT/lib/compiler/common/types.slop" "common-types-clean"

# Range checks at run time (#265 phase 2). A value only known at run time that
# is outside its range type aborts at the narrowing point, tested at int64_t
# width so it cannot wrap first. They are on in every build;
# --no-range-checks removes them.
run_runtime_abort_test() {
    local test_file="$1"
    local test_name="$2"
    local expected="$3"
    local exe_path="$BUILD_DIR/$test_name"

    echo -n "Testing $test_name (expected to abort)... "
    if ! uv run slop build "$test_file" -o "$exe_path" >/dev/null 2>&1; then
        echo -e "${RED}FAIL (build)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
        return
    fi
    local output
    output=$("$exe_path" 2>&1)
    local exit_code=$?
    if [ $exit_code -ne 0 ] && echo "$output" | grep -qF "$expected"; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} (exit $exit_code; expected: $expected)"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

run_range_unchecked_test() {
    local test_file="$1"
    local test_name="$2"
    local exe_path="$BUILD_DIR/$test_name"

    echo -n "Testing $test_name (--no-range-checks)... "
    if ! uv run slop build --no-range-checks "$test_file" -o "$exe_path" >/dev/null 2>&1; then
        echo -e "${RED}FAIL (build)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
        return
    fi
    local output
    output=$("$exe_path" 2>&1)
    local exit_code=$?
    if [ $exit_code -eq 0 ] && ! echo "$output" | grep -q "range check failed"; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} (exit $exit_code; expected the check to be compiled out)"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

# Transpile and count a pattern in the generated C.
run_codegen_count_test() {
    local test_file="$1"
    local test_name="$2"
    local pattern="$3"
    local expected="$4"
    local c_path="$BUILD_DIR/$test_name.c"

    echo -n "Testing $test_name (codegen)... "
    if ! uv run slop transpile "$test_file" -o "$c_path" >/dev/null 2>&1; then
        echo -e "${RED}FAIL (transpile)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
        return
    fi
    local count
    count=$(grep -c "$pattern" "$c_path")
    if [ "$count" -eq "$expected" ]; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} (expected $expected '$pattern', found $count)"
        grep -n "$pattern" "$c_path"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

RGR="$REPO_ROOT/tests/range-runtime"
while IFS='|' read -r rr_name rr_expected <&3; do
    run_runtime_abort_test "$RGR/$rr_name.slop" "range-runtime-$rr_name" "$rr_expected"
done 3<<'RR_CASES'
arg|SLOP range check failed: 300 is not in Pct (Int 0 .. 100) at arg.slop:17:11
ret|SLOP range check failed: 130 is not in Pct (Int 0 .. 100) at ret.slop:10:5
wrap|SLOP range check failed: 300 is not in Byte (Int 0 .. 255) at wrap.slop:12:19
set_var|SLOP range check failed: 150 is not in Pct (Int 0 .. 100) at set_var.slop:13:15
set_field|SLOP range check failed: 0 is not in (Int 1 .. 64) at set_field.slop:13:23
record|SLOP range check failed: 65 is not in (Int 1 .. 64) at record.slop:12:39
list_push|SLOP range check failed: 101 is not in Pct (Int 0 .. 100) at list_push.slop:14:23
map_put|SLOP range check failed: 101 is not in (Int 0 .. 100) at map_put.slop:14:24
cast|SLOP range check failed: -1 is not in Pct (Int 0 .. 100) at cast.slop:12:24
early_return|SLOP range check failed: 500 is not in Pct (Int 0 .. 100) at early_return.slop:12:29
lower_only|SLOP range check failed: 0 is not in (Int 1 ..) at lower_only.slop:15:15
min_nary|SLOP range check failed: 3 is not in Band (Int 10 .. 20) at min_nary.slop:11:5
max_nary|SLOP range check failed: 31 is not in Band (Int 10 .. 20) at max_nary.slop:10:5
RR_CASES
run_range_unchecked_test "$RGR/wrap.slop" "range-unchecked-wrap"
# A multi-module build drops checker diagnostics (#93), so the transpiler
# reports an out-of-range literal itself.
run_negative_build_test "$REPO_ROOT/tests/range-build-negative/main.slop" "range-build-literal" \
    "main.slop:11:11: error: argument 1 to 'bump': 130 is outside Pct (Int 0 .. 100)" \
    -I "$REPO_ROOT/tests/range-build-negative"
# Checks the checker proves unnecessary are not emitted
run_codegen_count_test "$REPO_ROOT/tests/range-codegen/proved.slop" "range-proved" "SLOP_RANGE" 1
# slop transpile of one file of a program: the modules it imports from are
# not loaded, so an import through a re-exporting module cannot be told from
# the library's function and keeps the library's lowering, as on 0.5.3. pipe
# imports thread's send and strlib's parse-int through hub; they were emitted
# as hub_send(ch, x) and hub_parse_int(s) (#207, #312).
run_codegen_count_test "$REPO_ROOT/tests/own-module-names/pipe.slop" "own-module-names-transpile-send" \
    "thread_send_slop_chan_float(ch, x)" 1
run_codegen_count_test "$REPO_ROOT/tests/own-module-names/pipe.slop" "own-module-names-transpile-parse-int" \
    "std_strlib_parse_int(s)" 1

echo ""

# A collection grows in the arena it was made in, and a spawned closure's env
# goes in spawn's arena (#276). Each program frees the arena that used to be
# chosen before reading what was put there, so these build under ASan, where
# the old placement is a use after free.
run_asan_integration_test() {
    local test_file="$1"
    local test_name="$2"
    local exe_path="$BUILD_DIR/$test_name"

    echo -n "Testing $test_name (ASan)... "
    if ! SLOP_CFLAGS="-fsanitize=address,undefined -fno-sanitize-recover=undefined -g" \
            uv run slop build "$test_file" -o "$exe_path" >/dev/null 2>&1; then
        echo -e "${RED}FAIL (build)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
        return
    fi
    local output
    if output=$("$exe_path" 2>&1); then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC}"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

AOWN="$REPO_ROOT/tests/arena-own"
run_asan_integration_test "$AOWN/collections.slop" "arena-own-collections"
run_asan_integration_test "$AOWN/spawn_env.slop" "arena-own-spawn-env"
run_asan_integration_test "$AOWN/push_no_arena_in_scope.slop" "arena-own-push-no-arena-in-scope"
run_runtime_abort_test "$AOWN/const_push.slop" "arena-own-const-push" \
    "SLOP: list-push on a list with no arena (zero-initialized, or a copy of a module constant)"
AONEG="$REPO_ROOT/tests/arena-own-negative"
while IFS='|' read -r ao_name ao_expected <&3; do
    run_negative_check_test "$AONEG/$ao_name.slop" "arena-option-$ao_name" "$ao_expected"
    run_negative_build_test "$AONEG/$ao_name.slop" "arena-option-$ao_name" "$ao_expected"
done 3<<'AO_CASES'
not_arena|not_arena.slop:9:32: error: 'list-push' :arena: expected Arena, got Int
missing_arena|missing_arena.slop:9:9: error: 'map-put' :arena needs exactly one arena after it
unknown_option|unknown_option.slop:9:9: error: 'set-put' has no option :in; the only one is :arena
AO_CASES

echo ""


# Parameter modes (#180). An unmarked parameter's own value is read-only, a
# mut parameter is a local copy of a value type, and out is gone. The checker
# and the transpiler both enforce it, with the same message, since a build
# drops checker diagnostics (#93): each case runs through both.
PMN="$REPO_ROOT/tests/param-modes-negative"
while IFS='|' read -r pm_name pm_expected <&3; do
    run_negative_check_test "$PMN/$pm_name.slop" "param-mode-$pm_name" "$pm_expected"
    run_negative_build_test "$PMN/$pm_name.slop" "param-mode-$pm_name" "$pm_expected"
done 3<<'PM_CASES'
assign_param|assign_param.slop:11:11: error: cannot assign to parameter 'n' - it is read-only; declare it (mut n T) to modify a local copy, or pass a (Ptr T) to change the caller's value
assign_ptr_param|assign_ptr_param.slop:11:11: error: cannot assign to parameter 'p' - it is read-only; declare it (mut p T) to modify a local copy, or pass a (Ptr T) to change the caller's value
field_set|field_set.slop:11:11: error: cannot change a field of parameter 'b' - it is read-only; declare it (mut b T) to modify a local copy, or pass a (Ptr T) to change the caller's value
field_set_dot|field_set_dot.slop:11:11: error: cannot change a field of parameter 'b' - it is read-only; declare it (mut b T) to modify a local copy, or pass a (Ptr T) to change the caller's value
field_set_dotted|field_set_dotted.slop:11:11: error: cannot change a field of parameter 'b' - it is read-only; declare it (mut b T) to modify a local copy, or pass a (Ptr T) to change the caller's value
field_set_typed|field_set_typed.slop:11:11: error: cannot change a field of parameter 'b' - it is read-only; declare it (mut b T) to modify a local copy, or pass a (Ptr T) to change the caller's value
mut_list|mut_list.slop:8:15: error: 'mut' is not allowed on parameter 'xs' - a copy of a List, Map or Set shares the caller's storage; use (Ptr (List T)) to change the caller's list
mut_map_alias|mut_map_alias.slop:8:15: error: 'mut' is not allowed on parameter 'm' - a copy of a List, Map or Set shares the caller's storage; use (Ptr (List T)) to change the caller's list
mut_set|mut_set.slop:8:15: error: 'mut' is not allowed on parameter 's' - a copy of a List, Map or Set shares the caller's storage; use (Ptr (List T)) to change the caller's list
out_param|out_param.slop:8:15: error: 'out' parameter 'r' is not supported - use a (Ptr T) parameter and pass (addr x)
pop_param|pop_param.slop:11:15: error: cannot pop from parameter 'xs' - it is read-only, and a change to a copy is lost to the caller; pass a (Ptr (List T)) and use (deref xs), or return the new list
push_field|push_field.slop:11:16: error: cannot push to a field of parameter 'b' - it is read-only, and a change to a copy is lost to the caller; declare it (mut b T) and return it, or pass a (Ptr T)
push_param|push_param.slop:11:16: error: cannot push to parameter 'xs' - it is read-only, and a change to a copy is lost to the caller; pass a (Ptr (List T)) and use (deref xs), or return the new list
ref_param|ref_param.slop:8:15: error: unknown parameter mode 'ref' - write (name Type) or (mut name Type)
set_expr|set_expr.slop:11:24: error: cannot assign to parameter 'n' - it is read-only; declare it (mut n T) to modify a local copy, or pass a (Ptr T) to change the caller's value
PM_CASES
run_check_clean_test "$REPO_ROOT/tests/test_param_modes.slop" "param-modes"
# A lambda's parameters follow the same rules (#189); the transpiler used to
# read them as (name Type) whatever their length, so a mode reached cc as a
# parameter's name. These are multi-module builds: the checker's diagnostics
# are dropped there (#93), which leaves the transpiler's as the only report.
LPMN="$REPO_ROOT/tests/lambda-param-modes-negative"
run_negative_build_test "$LPMN/out_param.slop" "lambda-param-mode-out" \
    "out_param.slop:10:24: error: 'out' parameter 'r' is not supported - use a (Ptr T) parameter and pass (addr x)" \
    -I "$LPMN"
run_negative_build_test "$LPMN/unknown_mode.slop" "lambda-param-mode-unknown" \
    "unknown_mode.slop:10:24: error: unknown parameter mode 'ref' - write (name Type) or (mut name Type)" \
    -I "$LPMN"
run_negative_build_test "$LPMN/mut_list.slop" "lambda-param-mode-mut-list" \
    "mut_list.slop:11:26: error: 'mut' is not allowed on parameter 'xs' - a copy of a List, Map or Set shares the caller's storage; use (Ptr (List T)) to change the caller's list" \
    -I "$LPMN"
# `check --expr EXPR --params PARAMS` is what `slop check-hole -p` and the hole
# filler check a candidate expression with. It binds each parameter the way fn
# binds its own, so a mode is read as a mode: (mut n Int) used to bind a
# variable mut of type n, and any hole in a function with a mode failed with
# "Unknown type: n" (#316). The Python callers strip modes before they call,
# so only a direct call reaches this; both binaries carry the expression mode.
run_check_params_test() {
    local name="$1" params="$2" expr="$3" expected="$4"
    local tool sub output
    for tool in slop-compiler slop-checker; do
        sub=""
        [ "$tool" = "slop-compiler" ] && sub="check"
        echo -n "Testing check-params-$name ($tool)... "
        output=$("$REPO_ROOT/bin/$tool" $sub --expr "$expr" --type Int --params "$params" 2>&1)
        if echo "$output" | grep -qF -- "$expected"; then
            echo -e "${GREEN}PASS${NC}"
            PASS_COUNT=$((PASS_COUNT + 1))
        else
            echo -e "${RED}FAIL${NC}"
            echo "  expected: $expected"
            echo "  got:      $output" | head -3
            FAIL_COUNT=$((FAIL_COUNT + 1))
        fi
    done
}
CHECK_PARAMS_OK='{"valid":true,"inferred_type":"Int","expected_type":"Int","diagnostics":[]}'
run_check_params_test "plain" '((n Int))' '(+ n 1)' "$CHECK_PARAMS_OK"
run_check_params_test "mut" '((mut n Int))' '(+ n 1)' "$CHECK_PARAMS_OK"
run_check_params_test "in-after-plain" '((s String) (in n Int))' '(+ n (string-len s))' "$CHECK_PARAMS_OK"
run_check_params_test "mut-compound-type" '((mut o (Option Int)))' '(match o ((some v) v) ((none) 0))' "$CHECK_PARAMS_OK"
run_check_params_test "mut-is-assignable" '((mut n Int))' '(do (set! n 2) n)' "$CHECK_PARAMS_OK"
run_check_params_test "plain-is-read-only" '((n Int))' '(do (set! n 2) n)' \
    "cannot assign to parameter 'n' - it is read-only"
run_check_params_test "out" '((out n Int))' 'n' \
    "'out' parameter 'n' is not supported - use a (Ptr T) parameter and pass (addr x)"
run_check_params_test "unknown-mode" '((ref n Int))' 'n' \
    "unknown parameter mode 'ref' - write (name Type) or (mut name Type)"
run_check_params_test "mut-list" '((mut xs (List Int)))' '(cast Int (list-len xs))' \
    "'mut' is not allowed on parameter 'xs'"
# A Map or Set alias is the type it names: an inferred (Map String Int) passes
# where Ids is expected (#197). The build ignores that checker error, so only
# the check catches it.
run_check_clean_test "$REPO_ROOT/tests/test_map_alias_param.slop" "map-alias-param"
run_check_clean_test "$REPO_ROOT/tests/test_mutation_allowed.slop" "mutation-allowed"

# Immutable bindings (#180): a let without mut, a for / for-each / match /
# with-arena name, and a constant cannot be set!, in check and build alike.
# Pushing onto a local's own list stays allowed (tests/test_mutation_allowed).
LMN="$REPO_ROOT/tests/let-mutability-negative"
while IFS='|' read -r lm_name lm_expected <&3; do
    run_negative_check_test "$LMN/$lm_name.slop" "binding-$lm_name" "$lm_expected"
    run_negative_build_test "$LMN/$lm_name.slop" "binding-$lm_name" "$lm_expected"
done 3<<'LM_CASES'
const_reassign|const_reassign.slop:10:15: error: cannot assign to constant 'LIMIT'
for_each_field_set|for_each_field_set.slop:10:104: error: cannot change a field of 'p' - names bound by for, for-each, match and with-arena are immutable; copy it into (let ((mut p ...)))
for_reassign|for_reassign.slop:10:45: error: cannot assign to 'i' - names bound by for, for-each, match and with-arena are immutable; copy it into (let ((mut i ...)))
let_field_set|let_field_set.slop:10:31: error: cannot change a field of 'p' - it is immutable; declare it (let ((mut p ...)))
let_reassign|let_reassign.slop:10:24: error: cannot assign to 'x' - it is immutable; declare it (let ((mut x ...)))
match_reassign|match_reassign.slop:10:37: error: cannot assign to 'v' - names bound by for, for-each, match and with-arena are immutable; copy it into (let ((mut v ...)))
LM_CASES

# A push or pop on a for-each or match binding of a List, or on a List field
# of one, changes a copy and was silently lost (#191). Both compilers report
# it; tests/test_mutation_allowed.slop covers the pointer-holding bindings
# that stay allowed.
BPN="$REPO_ROOT/tests/bound-push-negative"
while IFS='|' read -r bp_name bp_expected <&3; do
    run_negative_check_test "$BPN/$bp_name.slop" "bound-push-check-$bp_name" "$bp_expected"
    run_negative_build_test "$BPN/$bp_name.slop" "bound-push-build-$bp_name" "$bp_expected"
done 3<<'BP_CASES'
for_each_push|for_each_push.slop:10:44: error: cannot push to 'inner' - a for-each or match binding is a copy, so the change would be lost
match_payload_pop|match_payload_pop.slop:13:36: error: cannot pop from 'ys' - a for-each or match binding is a copy, so the change would be lost
for_each_field_push|for_each_field_push.slop:12:39: error: cannot push to a field of 'b' - a for-each or match binding is a copy, so the change would be lost
BP_CASES

# The same in a multi-module build, where the transpiler's check is the one
# that has to report it (a single-file build stops at the checker)
BPM="$REPO_ROOT/tests/malformed-negative-mm"
while IFS='|' read -r bpm_name bpm_expected <&3; do
    run_negative_build_test "$BPM/$bpm_name.slop" "bound-push-mm-$bpm_name" "$bpm_expected" -I "$BPM"
done 3<<'BPM_CASES'
for_each_push|for_each_push.slop:10:44: error: cannot push to 'inner' - a for-each or match binding is a copy, so the change would be lost
match_payload_pop|match_payload_pop.slop:12:36: error: cannot pop from 'ys' - a for-each or match binding is a copy, so the change would be lost
for_each_field_push|for_each_field_push.slop:11:39: error: cannot push to a field of 'b' - a for-each or match binding is a copy, so the change would be lost
BPM_CASES

# A program that must abort with the expected message on stderr, built with
# extra cc flags. Its exit code alone would not do: a run that carried on
# past the failure can exit non-zero too.
run_abort_test() {
    local test_file="$1"
    local test_name="$2"
    local cflags="$3"
    local expected="$4"

    echo -n "Testing $test_name (expected to abort)... "
    if ! SLOP_CFLAGS="$cflags" uv run slop build "$test_file" -o "$BUILD_DIR/$test_name" >/dev/null 2>&1; then
        echo -e "${RED}FAIL (build)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
        return
    fi
    local output
    output=$("$BUILD_DIR/$test_name" 2>&1)
    local exit_code=$?

    if [ $exit_code -ne 0 ] && echo "$output" | grep -qF "$expected" \
            && ! echo "$output" | grep -qF "spawn returned"; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} (exit $exit_code; expected: $expected)"
        echo "$output"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

# spawn when the thread cannot start (#192): failing_create.h makes every
# pthread_create fail. Before, spawn ignored the error and join waited on an
# unset thread id and returned an unwritten result. Both spawn lowerings are
# covered: the inline one for a capturing closure, and the thread library's.
SPF="$REPO_ROOT/tests/spawn-failure"
for spf in closure function; do
    run_abort_test "$SPF/$spf.slop" "spawn-failure-$spf" "-include $SPF/failing_create.h" \
        "SLOP: spawn: cannot start a thread"
done

# An expression-position match that no arm covers traps (#147). Before, a
# literal match took its last arm untested, and an Option/Result or union match
# handed back a zero nobody wrote. A value cond with no else traps the same
# way; it used to end in "t ? v : )", which cc rejected.
MTR="$REPO_ROOT/tests/match-trap"
for mtr in literal option union cond; do
    run_abort_test "$MTR/$mtr.slop" "match-trap-$mtr" "" "SLOP: non-exhaustive match reached"
done

# Forms the transpiler used to lower by ignoring part of them: an if with a
# fourth operand (#233), a union called by its type name with the variant
# unwrapped or a payload missing (#208), and a number with a suffix glued on
# (#100). Each is reported by check and by build, since a build drops checker
# diagnostics (#93); the number is a parse error, so both report it first.
MFN="$REPO_ROOT/tests/malformed-negative"
while IFS='|' read -r mf_name mf_expected <&3; do
    run_negative_check_test "$MFN/$mf_name.slop" "malformed-check-$mf_name" "$mf_expected"
    run_negative_build_test "$MFN/$mf_name.slop" "malformed-build-$mf_name" "$mf_expected"
done 3<<'MF_CASES'
if_extra_operand|if_extra_operand.slop:7:15: error: 'if' takes a condition, a then branch and an optional else branch, but has 4 operands
union_type_ctor|union_type_ctor.slop:9:24: error: 'Node' is a union; construct it with (union-new Node variant value ...)
union_ctor_payload_count|union_ctor_payload_count.slop:9:18: error: variant 'link' of 'Edge' takes 2 payload(s), got 1
number_suffix|number_suffix.slop:7:15: error: invalid number literal: '3.14' is followed by 'f'
compare_extra_operand|compare_extra_operand.slop:8:20: error: '>' compares two operands, but has 3
union_not_variant|union_not_variant.slop:10:18: error: 'circle' is not a variant of 'Node'
union_bare_variant|union_bare_variant.slop:9:12: error: 'circle' is a variant of 'Shape'; build it with (Shape (circle ...)) or (union-new Shape circle ...)
MF_CASES

# The same forms in a multi-module build. A single-file build stops at the
# checker, so only here does the transpiler's own check have to report them.
MFM="$REPO_ROOT/tests/malformed-negative-mm"
while IFS='|' read -r mm_name mm_expected <&3; do
    run_negative_build_test "$MFM/$mm_name.slop" "malformed-mm-$mm_name" "$mm_expected" -I "$MFM"
done 3<<'MFM_CASES'
if_extra_operand|if_extra_operand.slop:7:25: error: 'if' takes a condition, a then branch and an optional else branch, but has 4 operands
compare_extra_operand|compare_extra_operand.slop:7:20: error: '<' compares two operands, but has 3
union_type_ctor|union_type_ctor.slop:8:22: error: 'Node' is a union; construct it with (union-new Node variant value ...)
union_not_variant|union_not_variant.slop:9:18: error: 'circle' is not a variant of 'Node'
MFM_CASES

# min and max fold over every operand (#349); with fewer than two there is
# nothing to fold. The checker passes it, so the transpiler reports it.
run_negative_build_test "$MFN/min_one_operand.slop" "malformed-build-min_one_operand" \
    "min_one_operand.slop:7:6: error: min: need at least 2 arguments"

# A binding or definition named like a literal (true, false, nil, none, unit)
# was accepted, and every read of it compiled to the literal (#354). Each is
# reported at the name by check and by build.
LNN="$REPO_ROOT/tests/literal-name-negative"
while IFS='|' read -r ln_name ln_expected <&3; do
    run_negative_check_test "$LNN/$ln_name.slop" "literal-name-check-$ln_name" "$ln_expected"
    run_negative_build_test "$LNN/$ln_name.slop" "literal-name-build-$ln_name" "$ln_expected"
done 3<<'LN_CASES'
param|param.slop:4:14: error: 'unit' is a literal and cannot name a parameter
mut_param|mut_param.slop:4:18: error: 'none' is a literal and cannot name a parameter
lambda_param|lambda_param.slop:7:20: error: 'false' is a literal and cannot name a parameter
let|let.slop:7:12: error: 'unit' is a literal and cannot name a variable
let_mut|let_mut.slop:7:16: error: 'nil' is a literal and cannot name a variable
for|for.slop:7:15: error: 'unit' is a literal and cannot name a variable
for_each|for_each.slop:7:20: error: 'none' is a literal and cannot name a variable
for_each_entries|for_each_entries.slop:7:23: error: 'nil' is a literal and cannot name a variable
match_payload|match_payload.slop:12:13: error: 'unit' is a literal and cannot name a variable
with_arena|with_arena.slop:7:21: error: 'unit' is a literal and cannot name a variable
const|const.slop:4:10: error: 'none' is a literal and cannot name a constant
fn_name|fn_name.slop:4:3: error: 'nil' is a literal and cannot name a function
type_name|type_name.slop:4:9: error: 'unit' is a literal and cannot name a type
ffi_fn|ffi_fn.slop:4:19: error: 'true' is a literal and cannot name a foreign function
ffi_struct|ffi_struct.slop:4:25: error: 'false' is a literal and cannot name a foreign struct
LN_CASES

# The same names read in a multi-module build, where the checker's diagnostics
# are dropped (#93), so the transpiler reports each read itself.
LNM="$REPO_ROOT/tests/literal-name-negative-mm"
while IFS='|' read -r lm_name lm_expected <&3; do
    run_negative_build_test "$LNM/$lm_name.slop" "literal-name-mm-$lm_name" "$lm_expected" -I "$LNM"
done 3<<'LNM_CASES'
param|param.slop:8:9: error: 'unit' is a literal and cannot name a parameter
let|let.slop:9:11: error: 'true' is a literal and cannot name a variable
const|const.slop:10:8: error: 'none' is a literal and cannot name a constant
LNM_CASES

# true and false in a payload are still literal patterns, not bindings, and a
# read of either in the arm is the literal, in a multi-module build too
LPM="$REPO_ROOT/tests/literal-pattern-mm"
run_check_clean_test "$LPM/main.slop" "literal-pattern-mm" -I "$LPM"
run_lib_test "$LPM/main.slop" "literal-pattern-mm" -I "$LPM"

# Forms the checker used to pass and cc then rejected. Each is reported once,
# at the form, by check and by build.
CRN="$REPO_ROOT/tests/checker-reject-negative"
while IFS='|' read -r cr_name cr_expected <&3; do
    run_negative_check_test "$CRN/$cr_name.slop" "checker-reject-check-$cr_name" "$cr_expected"
    run_negative_build_test "$CRN/$cr_name.slop" "checker-reject-build-$cr_name" "$cr_expected"
done 3<<'CRN_CASES'
unwrap_result|unwrap_result.slop:12:8: error: 'unwrap' takes an (Option T), got a Result - take the value with (match r ((ok v) ...) ((error e) ...))
list_no_type|list_no_type.slop:8:23: error: a list literal needs its element type before its elements, as in (list Int 1 2 3)
set_field_not_name|set_field_not_name.slop:8:15: error: set!: the field of (set! target field value) must be a field name; assign a variable with (set! x value), without a type
union_new_result|union_new_result.slop:9:16: error: union-new does not build a Result; write (ok v) or (error e)
union_new_option|union_new_option.slop:7:16: error: union-new does not build an Option; write (some v) or (none)
CRN_CASES

# The same set! in a multi-module build, where the checker's diagnostics are
# dropped (#93), so the transpiler reports it: as a statement, in a match arm,
# and where an expression is expected, which builds the statement's assignment (#187).
CRM="$REPO_ROOT/tests/checker-reject-negative-mm"
while IFS='|' read -r crm_name crm_expected <&3; do
    run_negative_build_test "$CRM/$crm_name.slop" "checker-reject-mm-$crm_name" "$crm_expected" -I "$CRM"
done 3<<'CRM_CASES'
set_field_not_name|set_field_not_name.slop:9:15: error: set!: the field of (set! target field value) must be a field name; assign a variable with (set! x value), without a type
set_field_not_name_arm|set_field_not_name_arm.slop:11:27: error: set!: the field of (set! target field value) must be a field name; assign a variable with (set! x value), without a type
set_field_not_name_expr|set_field_not_name_expr.slop:9:26: error: set!: the field of (set! target field value) must be a field name; assign a variable with (set! x value), without a type
CRM_CASES

# Built with SLOP_DEBUG, so contracts are compiled in and checked at run time.
run_debug_contract_test() {
    local test_file="$1"
    local test_name="$2"

    echo -n "Testing $test_name (SLOP_DEBUG)... "
    if ! SLOP_CFLAGS="-DSLOP_DEBUG" uv run slop build "$test_file" -o "$BUILD_DIR/$test_name" >/dev/null 2>&1; then
        echo -e "${RED}FAIL (build)${NC}"
        FAIL_COUNT=$((FAIL_COUNT + 1))
        return
    fi
    if "$BUILD_DIR/$test_name" >/dev/null 2>&1; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} (exit $?)"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

# A multi-payload match in a @post bound only its first name, to the whole
# payload, so the checked contract did not compile (#171).
run_debug_contract_test "$REPO_ROOT/tests/contract-debug/post_multi_payload.slop" "contract-debug-post-multi-payload"

# ============================================================
# Parser Output Tests
# ============================================================
# slop-parser's sexp printer showed every float as <float>, and its JSON
# printer formatted floats with %.15f, which zeroed 1e-20 and overran the
# format buffer for 1e300, so the JSON did not parse. Strings with a raw
# control byte other than \n \r \t also made invalid JSON.
run_parser_output_test() {
    local name="parser-output-literals"
    local parser="$REPO_ROOT/bin/slop-parser"
    local src="$REPO_ROOT/tests/test_number_literals.slop"
    local edge="$BUILD_DIR/parser_edge.slop"
    local problem=""
    local sexp json

    echo -n "Testing $name... "
    printf '(a 007.5 1e-20 1e300 "cr\\rlf" "ctl\001x" "q\\xz")\n' > "$edge"

    sexp=$("$parser" "$src" 2>&1)
    if [ $? -ne 0 ]; then
        problem="slop-parser failed on $src"
    elif echo "$sexp" | grep -qF '<float>'; then
        problem="sexp output still has <float>"
    elif ! echo "$sexp" | grep -qF '1.0e+307' || ! echo "$sexp" | grep -qF '2E-3'; then
        problem="sexp output lacks the float literals 1.0e+307 and 2E-3"
    fi

    if [ -z "$problem" ]; then
        json=$("$parser" --format json "$src" 2>&1)
        if ! echo "$json" | python3 -c '
import json, sys
nums = []
def walk(n):
    if isinstance(n, list):
        for x in n: walk(x)
    elif n["type"] == "List":
        walk(n["items"])
    elif n["type"] == "Number" and n["is_float"]:
        nums.append(n["value"])
walk(json.load(sys.stdin))
sys.exit(0 if 1e307 in nums and 2e-3 in nums else 1)'; then
            problem="JSON output is invalid or lacks 1e307 and 2e-3"
        fi
    fi

    if [ -z "$problem" ]; then
        json=$("$parser" --format json "$edge" 2>&1)
        if ! echo "$json" | python3 -c '
import json, sys
items = [n.get("value") for n in json.load(sys.stdin)[0]["items"]]
want = [None, 7.5, 1e-20, 1e300, "cr\rlf", "ctl\x01x", "q\\xz"]
sys.exit(0 if items == want else 1)'; then
            problem="JSON for $edge does not hold the literal values: $json"
        fi
    fi

    if [ -z "$problem" ]; then
        # The printed form re-parses to the same printed form
        "$parser" "$edge" > "$BUILD_DIR/parser_edge2.slop" 2>&1
        sexp=$("$parser" "$BUILD_DIR/parser_edge2.slop" 2>&1)
        if [ "$sexp" != "$(cat "$BUILD_DIR/parser_edge2.slop")" ]; then
            problem="sexp output does not round-trip: $sexp"
        elif ! echo "$sexp" | grep -qF '"cr\rlf"'; then
            problem="carriage return not printed as \\r: $sexp"
        fi
    fi

    if [ -z "$problem" ]; then
        echo -e "${GREEN}PASS${NC}"
        PASS_COUNT=$((PASS_COUNT + 1))
    else
        echo -e "${RED}FAIL${NC} ($problem)"
        FAIL_COUNT=$((FAIL_COUNT + 1))
    fi
}

run_parser_output_test

# The shipped tools must not inherit the runtime's 256 MB arena cap (#372).
# A module of a thousand small functions (5,000 lines) makes a capped
# slop-parser abort with "arena allocation cap exceeded"; uncapped it parses
# in well under a second. The compiler needs a far larger program to reach
# the cap, so its run here only shows the binary built with the same config
# still works.
echo -n "Testing native-tools-uncapped... "
big_module="$BUILD_DIR/big_module.slop"
{
    echo "(module big"
    i=0
    while [ $i -lt 1000 ]; do
        echo "  (fn f$i ((a Int) (b Int))"
        echo "    (@intent \"add then scale\")"
        echo "    (@spec ((Int Int) -> Int))"
        echo "    (let ((s (+ a b)) (t (* a b)))"
        echo "      (if (> s t) (+ s $i) (- t $i))))"
        i=$((i + 1))
    done
    echo ")"
} > "$big_module"
big_output=$( ("$REPO_ROOT/bin/slop-parser" "$big_module" > /dev/null \
    && "$REPO_ROOT/bin/slop-compiler" transpile "$big_module" > /dev/null) 2>&1 )
if [ $? -eq 0 ]; then
    echo -e "${GREEN}PASS${NC}"
    PASS_COUNT=$((PASS_COUNT + 1))
else
    echo -e "${RED}FAIL${NC}"
    echo "$big_output" | head -5
    FAIL_COUNT=$((FAIL_COUNT + 1))
fi

# ============================================================
# Cleanup and Summary
# ============================================================
echo ""
rm -rf "$BUILD_DIR"

echo "=== Results ==="
echo "Passed:  $PASS_COUNT"
echo "Failed:  $FAIL_COUNT"
echo "Skipped: $SKIP_COUNT"

if [ $FAIL_COUNT -gt 0 ]; then
    echo ""
    echo -e "${RED}$FAIL_COUNT test(s) failed${NC}"
    exit 1
else
    echo ""
    echo -e "${GREEN}All tests passed${NC}"
    exit 0
fi
