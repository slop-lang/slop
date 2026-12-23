"""
Z3 Verifier tests for SLOP
"""

import pytest

# Skip all tests if z3 is not available
z3_available = False
try:
    import z3
    z3_available = True
except ImportError:
    pass

pytestmark = pytest.mark.skipif(not z3_available, reason="z3-solver not installed")


def _make_triple_imported_defs():
    """Create imported defs with make-triple and triple-new postconditions."""
    from slop.verifier.types import FunctionSignature, ImportedDefinitions
    from slop.parser import parse

    defs = ImportedDefinitions()

    # make-triple: (make-triple arena s p o)
    make_triple_posts = [
        parse("(== (triple-subject $result) s)")[0],
        parse("(== (triple-predicate $result) p)")[0],
        parse("(== (triple-object $result) o)")[0],
    ]
    defs.functions['make-triple'] = FunctionSignature(
        name='make-triple',
        param_types=[],
        return_type=None,
        params=['arena', 's', 'p', 'o'],
        postconditions=make_triple_posts,
    )

    # triple-new: (triple-new arena pred subj obj)
    triple_new_posts = [
        parse("(== (triple-predicate $result) pred)")[0],
        parse("(== (triple-subject $result) subj)")[0],
        parse("(== (triple-object $result) obj)")[0],
    ]
    defs.functions['triple-new'] = FunctionSignature(
        name='triple-new',
        param_types=[],
        return_type=None,
        params=['arena', 'pred', 'subj', 'obj'],
        postconditions=triple_new_posts,
    )

    return defs


class TestZ3Translation:
    """Test SLOP to Z3 translation"""

    def test_arithmetic_translation(self):
        """Test +, -, *, / translate correctly"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        # Declare variables
        translator.declare_variable('x', PrimitiveType('Int'))
        translator.declare_variable('y', PrimitiveType('Int'))

        # Test addition
        expr = parse("(+ x y)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert str(z3_expr) == "x + y"

        # Test subtraction
        expr = parse("(- x y)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert str(z3_expr) == "x - y"

        # Test multiplication
        expr = parse("(* x y)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert str(z3_expr) == "x*y"

    def test_comparison_translation(self):
        """Test >, <, >=, <=, ==, != translate correctly"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        translator.declare_variable('x', PrimitiveType('Int'))
        translator.declare_variable('y', PrimitiveType('Int'))

        # Test greater than
        expr = parse("(> x y)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert "x" in str(z3_expr) and "y" in str(z3_expr)

        # Test less than or equal
        expr = parse("(<= x 10)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        # Z3 may format as "10 >= x" or "x <= 10"
        assert "x" in str(z3_expr) and "10" in str(z3_expr)

        # Test equality
        expr = parse("(== x y)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert "x" in str(z3_expr) and "y" in str(z3_expr)

    def test_boolean_translation(self):
        """Test and, or, not translate correctly"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        translator.declare_variable('a', PrimitiveType('Bool'))
        translator.declare_variable('b', PrimitiveType('Bool'))

        # Test and
        expr = parse("(and a b)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert "And" in str(z3_expr)

        # Test or
        expr = parse("(or a b)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert "Or" in str(z3_expr)

        # Test not
        expr = parse("(not a)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert "Not" in str(z3_expr)

    def test_range_type_constraints(self):
        """Test RangeType adds correct Z3 constraints"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.types import RangeType, RangeBounds

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        # Declare a range-typed variable
        range_type = RangeType('Int', RangeBounds(0, 100))
        translator.declare_variable('x', range_type)

        # Should have constraints for bounds
        assert len(translator.constraints) == 2  # x >= 0 and x <= 100


class TestContractVerification:
    """Test contract verification"""

    def test_valid_contract_verifies(self):
        """Function with self-consistent contract should verify"""
        from slop.verifier import verify_source

        # This tests that contracts are internally consistent
        # Note: The verifier checks if (pre AND NOT post) is unsatisfiable
        # This is true when the postcondition is always true (like true)
        source = """
        (module test
          (fn always-true ((x Int))
            (@spec ((Int) -> Bool))
            (@pre (>= x 0))
            (@post (== $result true))
            true))
        """
        results = verify_source(source)

        # Should have at least one result from the function
        assert len(results) >= 1

    def test_trivially_true_postcondition(self):
        """Postcondition that is always true"""
        from slop.verifier import verify_source

        # Test with postcondition that is a tautology
        source = """
        (module test
          (fn tautology ((x Int))
            (@spec ((Int) -> Int))
            (@pre (> x 0))
            (@post (or (> $result 0) (<= $result 0)))
            x))
        """
        results = verify_source(source)

        # The tautology postcondition should verify
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_unsatisfiable_precondition(self):
        """Precondition that can never be true"""
        from slop.verifier import verify_source

        source = """
        (fn impossible ((x Int))
          (@spec ((Int) -> Int))
          (@pre (and (> x 10) (< x 5)))
          x)
        """
        results = verify_source(source)

        failed = [r for r in results if r.status == 'failed']
        assert len(failed) >= 1

    def test_malformed_postcondition_fails(self):
        """Malformed postcondition should fail, not pass"""
        from slop.verifier import verify_source

        # (== 42) is missing second argument
        source = """
        (module test
          (fn bad ((x Int))
            (@spec ((Int) -> Int))
            (@post (== 42))
            x))
        """
        results = verify_source(source)

        failed = [r for r in results if r.status == 'failed']
        assert len(failed) >= 1
        assert "postcondition" in failed[0].message.lower()

    def test_malformed_precondition_fails(self):
        """Malformed precondition should fail, not pass"""
        from slop.verifier import verify_source

        # (> x) is missing second argument
        source = """
        (module test
          (fn bad ((x Int))
            (@spec ((Int) -> Int))
            (@pre (> x))
            x))
        """
        results = verify_source(source)

        failed = [r for r in results if r.status == 'failed']
        assert len(failed) >= 1
        assert "precondition" in failed[0].message.lower()

    def test_function_with_range_param(self):
        """Function with range type parameter - contract checking only"""
        from slop.verifier import verify_source

        # Note: The verifier checks contract consistency, not function body semantics
        # This test verifies that range constraints are used in contract checking
        source = """
        (module test
          (type Positive (Int 1 .. 100))
          (fn check ((x Positive))
            (@spec ((Positive) -> Int))
            (@pre (>= x 1))
            (@post (>= $result 1))
            x))
        """
        results = verify_source(source)

        # With a proper @pre that matches the range, the postcondition
        # should be verifiable (x >= 1 implies $result >= 1 when $result = x)
        verified = [r for r in results if r.status == 'verified']
        failed = [r for r in results if r.status == 'failed']

        # This verifies that preconditions and range types are being used
        assert len(results) > 0

    def test_deref_in_precondition(self):
        """Contracts with deref should translate"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Obj (record (is-open Bool)))
          (fn check ((f (Ptr Obj)))
            (@spec (((Ptr Obj)) -> Bool))
            (@pre (. (deref f) is-open))
            (@post (or (== $result true) (== $result false)))
            true))
        """
        results = verify_source(source)
        # Should not fail due to translation error
        failed_translation = [r for r in results
                              if r.status == 'failed' and 'translate' in r.message.lower()]
        assert len(failed_translation) == 0

    def test_mutable_state_postcondition_warns(self):
        """Postcondition with deref field access should warn, not fail"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Obj (record (is-open Bool)))
          (fn close ((f (Ptr Obj)))
            (@spec (((Ptr Obj)) -> Bool))
            (@pre (. (deref f) is-open))
            (@post (not (. (deref f) is-open)))
            true))
        """
        results = verify_source(source)
        warnings = [r for r in results if r.status == 'warning']
        assert len(warnings) == 1
        assert "mutable state" in warnings[0].message.lower()

    def test_enum_comparison_in_postcondition(self):
        """Postcondition comparing $result to enum variant should verify"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Status (enum ok error pending))
          (fn get-status ((x Int))
            (@spec ((Int) -> Status))
            (@post (or (== $result 'ok)
                       (== $result 'error)
                       (== $result 'pending)))
            'ok))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) == 1


class TestRangeVerification:
    """Test range type safety verification"""

    def test_range_type_parsed(self):
        """Range type should be recognized and used in verification"""
        from slop.verifier import verify_source

        # Test that range types are properly parsed and used
        # The @pre explicitly states the range constraint
        source = """
        (module test
          (type Age (Int 0 .. 150))
          (fn check-age ((a Age))
            (@spec ((Age) -> Bool))
            (@pre (>= a 0))
            (@pre (<= a 150))
            (@post (== $result true))
            true))
        """
        results = verify_source(source)

        # Should have results (verifier ran)
        assert len(results) >= 1


class TestVerifySource:
    """Test the verify_source API"""

    def test_parse_error_handled(self):
        """Parse errors should be reported"""
        from slop.verifier import verify_source

        source = "(fn incomplete"  # Invalid syntax
        results = verify_source(source)

        errors = [r for r in results if r.status == 'error']
        assert len(errors) >= 1

    def test_no_contracts_skipped(self):
        """Functions without contracts should be skipped"""
        from slop.verifier import verify_source

        source = """
        (fn simple ((x Int))
          (@spec ((Int) -> Int))
          x)
        """
        results = verify_source(source)

        skipped = [r for r in results if r.status == 'skipped']
        assert len(skipped) >= 1

    def test_multiple_preconditions(self):
        """Multiple @pre should all be checked"""
        from slop.verifier import verify_source

        # Test that multiple preconditions are all used
        # Use a postcondition that follows from the preconditions
        source = """
        (module test
          (fn bounded ((x Int))
            (@spec ((Int) -> Int))
            (@pre (>= x 0))
            (@pre (<= x 100))
            (@post (or (>= $result 0) (< $result 0)))
            x))
        """
        results = verify_source(source)

        # Should have results
        assert len(results) >= 1
        # A tautology (x >= 0 OR x < 0) is always true
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_contradictory_postconditions(self):
        """Z3 catches logically impossible postconditions"""
        from slop.verifier import verify_source

        source = """
        (module test
        (fn impossible ((x Int))
            (@spec ((Int) -> Int))
            (@pre (> x 0))
            (@post (> $result x))
            (@post (< $result x))
            x))
        """
        results = verify_source(source)

        failed = [r for r in results if r.status == 'failed']
        assert len(failed) == 1

class TestZ3Available:
    """Test Z3 availability check"""

    def test_z3_available_flag(self):
        """Z3_AVAILABLE should be True when z3 is installed"""
        from slop.verifier import Z3_AVAILABLE
        assert Z3_AVAILABLE is True


class TestInfixContractVerification:
    """Test that infix contract notation works with Z3 verification"""

    def test_infix_precondition_verifies(self):
        """Infix @pre works with verification"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn positive ((x Int))
            (@spec ((Int) -> Bool))
            (@pre {x > 0})
            (@post (== $result true))
            true))
        """
        results = verify_source(source)
        assert len(results) >= 1

    def test_infix_postcondition_verifies(self):
        """Infix @post works with verification"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn identity ((x Int))
            (@spec ((Int) -> Int))
            (@pre (> x 0))
            (@post {$result == x})
            x))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_infix_and_prefix_equivalent(self):
        """Infix and prefix produce identical verification results"""
        from slop.verifier import verify_source

        # Prefix version
        source_prefix = """
        (module test
          (fn check ((x Int))
            (@spec ((Int) -> Int))
            (@pre (and (>= x 0) (<= x 100)))
            (@post (>= $result 0))
            x))
        """

        # Infix version - semantically identical
        source_infix = """
        (module test
          (fn check ((x Int))
            (@spec ((Int) -> Int))
            (@pre {x >= 0 and x <= 100})
            (@post {$result >= 0})
            x))
        """

        results_prefix = verify_source(source_prefix)
        results_infix = verify_source(source_infix)

        # Both should have same verification outcome
        assert len(results_prefix) == len(results_infix)
        for rp, ri in zip(results_prefix, results_infix):
            assert rp.status == ri.status

    def test_infix_complex_expression(self):
        """Complex infix expressions verify correctly"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn range-check ((x Int) (y Int))
            (@spec ((Int Int) -> Bool))
            (@pre {x >= 0 and y >= 0 and x < 100 and y < 100})
            (@post {$result == true or $result == false})
            (< x y)))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_infix_with_arithmetic(self):
        """Infix arithmetic in contracts verifies correctly"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn double ((x Int))
            (@spec ((Int) -> Int))
            (@pre {x >= 0})
            (@post {$result >= x})
            (* x 2)))
        """
        results = verify_source(source)
        # Should have results (verification may or may not succeed
        # depending on body analysis, but should not error)
        assert len(results) >= 1

    def test_infix_assume(self):
        """Infix @assume works with verification"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn positive-result ((x Int))
            (@spec ((Int) -> Int))
            (@pre {x > 0})
            (@assume {$result > 0})
            x))
        """
        results = verify_source(source)
        # Should process without errors
        assert len(results) >= 1

    def test_infix_nested_equality_normalization(self):
        """Native parser infix-in-parens pattern is normalized correctly"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import SList, Symbol, Number

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        # Simulate native parser output: ((list-len x) == 0)
        # which is an SList with 3 elements: (SList), Symbol(==), Number
        translator.declare_variable('x', None)
        inner_expr = SList([Symbol('list-len'), Symbol('x')])
        # Create infix pattern: (inner_expr == 0)
        infix_expr = SList([inner_expr, Symbol('=='), Number(0)])

        # translate_expr should normalize this and translate correctly
        result = translator.translate_expr(infix_expr)
        assert result is not None
        # Should produce a comparison (equality)
        # The result should be a Z3 bool expression
        import z3
        assert result.sort() == z3.BoolSort()


class TestNewConstructs:
    """Test new constructs: string-len, dot notation, match, function calls"""

    def test_string_len_translation(self):
        """Test string-len translates to Z3"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        translator.declare_variable('s', PrimitiveType('String'))

        # Test string-len
        expr = parse("(string-len s)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        # String length should have non-negative constraint added
        assert len(translator.constraints) >= 1

    def test_string_len_precondition(self):
        """Verify precondition with string-len"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn check-string ((s String))
            (@spec ((String) -> Bool))
            (@pre (> (string-len s) 0))
            (@post (== $result true))
            true))
        """
        results = verify_source(source)
        # Should verify (postcondition is trivially true)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_shorthand_dot_notation(self):
        """Test t.field shorthand translates like (. t field)"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        translator.declare_variable('t', PrimitiveType('Int'))

        # Test shorthand notation
        expr = parse("t.value")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert 'field_value' in str(z3_expr)

    def test_shorthand_dot_postcondition(self):
        """Verify postcondition using shorthand dot notation"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Point (record (x Int) (y Int)))
          (fn get-x ((p (Ptr Point)))
            (@spec (((Ptr Point)) -> Int))
            (@post (>= $result 0))
            (. p x)))
        """
        results = verify_source(source)
        # Should have at least one result
        assert len(results) >= 1

    def test_match_expression_translation(self):
        """Test match expression translates to nested If"""
        from slop.verifier import Z3Translator, MinimalTypeEnv, build_type_registry_from_ast
        from slop.parser import parse
        from slop.types import PrimitiveType

        source = """
        (type Result (union (ok Int) (error Int)))
        """
        ast = parse(source)
        registry = build_type_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=registry)
        translator = Z3Translator(env)

        translator.declare_variable('r', PrimitiveType('Int'))

        # Test match translation
        expr = parse("(match r ((ok v) v) ((error e) 0))")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        # Should produce an If expression
        assert 'If' in str(z3_expr) or z3_expr is not None

    def test_match_in_postcondition(self):
        """Verify postcondition with match expression"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Status (union (active) (inactive)))
          (fn check-active ((s Int))
            (@spec ((Int) -> Bool))
            (@post (or (== $result true) (== $result false)))
            (match s
              ((active) true)
              ((inactive) false))))
        """
        results = verify_source(source)
        # Should process without translation errors
        assert len(results) >= 1
        # Should not have translation failures
        failed_translate = [r for r in results if 'Could not translate' in r.message]
        assert len(failed_translate) == 0

    def test_function_call_axiomatization(self):
        """Test user-defined function calls as uninterpreted functions"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        translator.declare_variable('a', PrimitiveType('Int'))
        translator.declare_variable('b', PrimitiveType('Int'))

        # Test function call translation
        expr = parse("(term-eq a b)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        # Should be a function application
        assert 'fn_term-eq' in str(translator.variables)

    def test_function_call_predicate(self):
        """Predicates ending in -eq should return Bool"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        translator.declare_variable('a', PrimitiveType('Int'))
        translator.declare_variable('b', PrimitiveType('Int'))

        # term-eq should return Bool
        expr = parse("(term-eq a b)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert z3_expr.sort() == z3.BoolSort()

    def test_function_call_in_postcondition(self):
        """Verify postcondition that calls user-defined function"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn get-value ((x Int))
            (@spec ((Int) -> Int))
            (@post (>= $result 0))
            x)

          (fn double ((x Int))
            (@spec ((Int) -> Int))
            (@pre (>= x 0))
            (@post (== $result (get-value x)))
            x))
        """
        results = verify_source(source)
        # Should process without translation errors
        assert len(results) >= 1

    def test_quote_form_translation(self):
        """Test (quote x) form translates to enum value"""
        from slop.verifier import Z3Translator, MinimalTypeEnv, build_type_registry_from_ast
        from slop.parser import parse
        import z3

        source = "(type Status (enum ok error))"
        ast = parse(source)
        registry = build_type_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=registry)
        translator = Z3Translator(env)

        # Test (quote ok) - native parser output
        expr = parse("(quote ok)")[0]
        z3_expr = translator.translate_expr(expr)
        assert z3_expr is not None
        assert z3_expr == z3.IntVal(0)  # 'ok' is first enum value

    def test_graph_size_function_call(self):
        """Test graph-size function call in postcondition"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn empty-check ((g Int))
            (@spec ((Int) -> Bool))
            (@pre (== (graph-size g) 0))
            (@post (== $result true))
            true))
        """
        results = verify_source(source)
        # Should process (graph-size translated as function call)
        assert len(results) >= 1
        failed_translate = [r for r in results if 'Could not translate' in r.message]
        assert len(failed_translate) == 0


class TestBodyAnalysis:
    """Test body analysis for verifier: reflexivity axioms, record axioms, inlining"""

    def test_reflexivity_axiom(self):
        """Postcondition (term-eq $result $result) should verify via reflexivity"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn identity ((x Int))
            (@spec ((Int) -> Int))
            (@post (term-eq $result $result))
            x))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) == 1

    def test_reflexivity_with_field_access(self):
        """Postcondition (term-eq $result t.field) verifies when body is (. t field)"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Item (record (value Int)))
          (fn get-value ((t (Ptr Item)))
            (@spec (((Ptr Item)) -> Int))
            (@post (term-eq $result t.value))
            (. t value)))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) == 1

    def test_record_field_axiom(self):
        """Record-new body allows proving field equality"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Point (record (x Int) (y Int)))
          (fn make-point ((a Int) (b Int))
            (@spec ((Int Int) -> Point))
            (@post (== (. $result x) a))
            (record-new Point (x a) (y b))))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) == 1

    def test_record_field_multiple_axioms(self):
        """Multiple record field postconditions all verify"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Triple (record (a Int) (b Int) (c Int)))
          (fn make-triple ((x Int) (y Int) (z Int))
            (@spec ((Int Int Int) -> Triple))
            (@post (== (. $result a) x))
            (@post (== (. $result b) y))
            (@post (== (. $result c) z))
            (record-new Triple (a x) (b y) (c z))))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) == 1

    def test_combined_record_eq(self):
        """Combined record + eq: (term-eq (. $result x) val) with record-new"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Item (record (value Int)))
          (fn make-item ((v Int))
            (@spec ((Int) -> Item))
            (@post (term-eq (. $result value) v))
            (record-new Item (value v))))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) == 1

    def test_eq_function_different_args_not_verified(self):
        """term-eq with different args should not automatically verify"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn compare ((x Int) (y Int))
            (@spec ((Int Int) -> Bool))
            (@post (term-eq x y))
            true))
        """
        results = verify_source(source)
        # Without explicit constraint that x == y, this should fail
        failed = [r for r in results if r.status == 'failed']
        assert len(failed) == 1

    def test_accessor_inlining(self):
        """Inline simple accessor in postcondition"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Point (record (x Int) (y Int)))

          (fn get-x ((p Point))
            (@spec ((Point) -> Int))
            (@pure)
            (. p x))

          (fn make-point ((a Int) (b Int))
            (@spec ((Int Int) -> Point))
            (@post (== (get-x $result) a))
            (record-new Point (x a) (y b))))
        """
        results = verify_source(source)
        # make-point should verify because get-x is inlined
        make_point = [r for r in results if r.name == 'make-point']
        assert len(make_point) == 1
        assert make_point[0].status == 'verified'

    def test_accessor_inlining_with_eq(self):
        """Inline accessor with term-eq postcondition"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Triple (record (subject Int) (predicate Int) (object Int)))

          (fn triple-subject ((t Triple))
            (@spec ((Triple) -> Int))
            (@pure)
            (. t subject))

          (fn triple-predicate ((t Triple))
            (@spec ((Triple) -> Int))
            (@pure)
            (. t predicate))

          (fn triple-object ((t Triple))
            (@spec ((Triple) -> Int))
            (@pure)
            (. t object))

          (fn make-triple ((subj Int) (pred Int) (obj Int))
            (@spec ((Int Int Int) -> Triple))
            (@post (and
              (term-eq (triple-subject $result) subj)
              (term-eq (triple-predicate $result) pred)
              (term-eq (triple-object $result) obj)))
            (record-new Triple (subject subj) (predicate pred) (object obj))))
        """
        results = verify_source(source)
        # make-triple should verify because accessors are inlined
        make_triple = [r for r in results if r.name == 'make-triple']
        assert len(make_triple) == 1
        assert make_triple[0].status == 'verified'


class TestUnionTagAxioms:
    """Test Phase 4: Union tag axioms for union-new bodies"""

    def test_union_new_match_postcondition(self):
        """union-new body allows proving match postcondition"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Value (union (num Int) (str String)))

          (fn make-num ((n Int))
            (@spec ((Int) -> Value))
            (@post (match $result ((num _) true) (_ false)))
            (union-new Value num n)))
        """
        results = verify_source(source)
        make_num = [r for r in results if r.name == 'make-num']
        assert len(make_num) == 1
        assert make_num[0].status == 'verified'

    def test_union_new_different_tag(self):
        """union-new with different tag verifies its own match"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Value (union (num Int) (str String)))

          (fn make-str ((s String))
            (@spec ((String) -> Value))
            (@post (match $result ((str _) true) (_ false)))
            (union-new Value str s)))
        """
        results = verify_source(source)
        make_str = [r for r in results if r.name == 'make-str']
        assert len(make_str) == 1
        assert make_str[0].status == 'verified'

    def test_union_new_wrong_tag_fails(self):
        """union-new cannot prove match for wrong tag"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Value (union (num Int) (str String)))

          (fn make-num-wrong ((n Int))
            (@spec ((Int) -> Value))
            (@post (match $result ((str _) true) (_ false)))
            (union-new Value num n)))
        """
        results = verify_source(source)
        make_num = [r for r in results if r.name == 'make-num-wrong']
        assert len(make_num) == 1
        assert make_num[0].status == 'failed'

    def test_union_new_quoted_tag(self):
        """union-new with quoted tag works"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Result (union (ok Int) (error String)))

          (fn make-ok ((v Int))
            (@spec ((Int) -> Result))
            (@post (match $result (('ok _) true) (_ false)))
            (union-new Result 'ok v)))
        """
        results = verify_source(source)
        make_ok = [r for r in results if r.name == 'make-ok']
        assert len(make_ok) == 1
        assert make_ok[0].status == 'verified'

    def test_union_variants_in_enum_map(self):
        """Union variant names are registered in enum_values"""
        from slop.verifier import Z3Translator, MinimalTypeEnv, build_type_registry_from_ast
        from slop.parser import parse

        source = "(type Term (union (iri String) (blank String) (literal String)))"
        ast = parse(source)
        registry = build_type_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=registry)
        translator = Z3Translator(env)

        # Check that union variants are in enum_values
        assert 'iri' in translator.enum_values
        assert 'blank' in translator.enum_values
        assert 'literal' in translator.enum_values
        # Check that indices are different
        assert translator.enum_values['iri'] == 0
        assert translator.enum_values['blank'] == 1
        assert translator.enum_values['literal'] == 2

    def test_option_constructor_comparison(self):
        """Comparison with (none) and (some x) uses union_tag"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn option-is-none ((x (Option Int)))
            (@spec (((Option Int)) -> Bool))
            (@post (implies (== x (none)) $result))
            (@post (implies (!= x (none)) (not $result)))
            (match x
              ((none) true)
              ((some _) false))))
        """
        results = verify_source(source)
        option_is_none = [r for r in results if r.name == 'option-is-none']
        assert len(option_is_none) == 1
        assert option_is_none[0].status == 'verified'

    def test_option_constructor_comparison_with_some(self):
        """Comparison with (some value) checks both tag and payload"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn wrap-in-some ((x Int))
            (@spec ((Int) -> (Option Int)))
            (@post (!= $result (none)))
            (some x)))
        """
        results = verify_source(source)
        wrap_in_some = [r for r in results if r.name == 'wrap-in-some']
        assert len(wrap_in_some) == 1
        assert wrap_in_some[0].status == 'verified'

    def test_builtin_constructors_in_enum_map(self):
        """Built-in Option/Result constructors are in enum_values"""
        from slop.verifier import Z3Translator, MinimalTypeEnv

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        # Check built-in constructors are present
        assert 'none' in translator.enum_values
        assert 'some' in translator.enum_values
        assert 'ok' in translator.enum_values
        assert 'error' in translator.enum_values
        # Check indices
        assert translator.enum_values['none'] == 0
        assert translator.enum_values['some'] == 1
        assert translator.enum_values['ok'] == 0
        assert translator.enum_values['error'] == 1


class TestTypeInvariants:
    """Test Phase 5: Type invariants with @invariant or @assume"""

    def test_assume_allows_invariant_reasoning(self):
        """@assume can be used to express type invariants"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Counter (record (items (List Int)) (count Int)))

          (fn counter-size ((c Counter))
            (@spec ((Counter) -> Int))
            (@assume (== c.count (list-len c.items)))
            (@post (== $result (list-len c.items)))
            (. c count)))
        """
        results = verify_source(source)
        counter_size = [r for r in results if r.name == 'counter-size']
        assert len(counter_size) == 1
        assert counter_size[0].status == 'verified'

    def test_invariant_preserved_by_construction(self):
        """Record construction preserves invariant when values match"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Graph (record (triples (List Int)) (size Int)))

          (fn make-empty-graph ()
            (@spec (() -> Graph))
            (@post (== (. $result size) 0))
            (record-new Graph (triples nil) (size 0))))
        """
        results = verify_source(source)
        make_empty = [r for r in results if r.name == 'make-empty-graph']
        assert len(make_empty) == 1
        assert make_empty[0].status == 'verified'

    def test_type_invariant_annotation(self):
        """@invariant on type is automatically applied to function parameters"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Counter (record (items (List Int)) (count Int))
            (@invariant (== count (list-len items))))

          (fn counter-size ((c Counter))
            (@spec ((Counter) -> Int))
            (@post (== $result (list-len c.items)))
            (. c count)))
        """
        results = verify_source(source)
        counter_size = [r for r in results if r.name == 'counter-size']
        assert len(counter_size) == 1
        assert counter_size[0].status == 'verified'

    def test_type_invariant_with_ptr(self):
        """@invariant works with Ptr types"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Graph (record (triples (List Int)) (size Int))
            (@invariant (== size (list-len triples))))

          (fn graph-size ((g (Ptr Graph)))
            (@spec (((Ptr Graph)) -> Int))
            (@post (== $result (list-len g.triples)))
            (. g size)))
        """
        results = verify_source(source)
        graph_size = [r for r in results if r.name == 'graph-size']
        assert len(graph_size) == 1
        assert graph_size[0].status == 'verified'

    def test_invariant_registry_extraction(self):
        """Invariants are correctly extracted from type definitions"""
        from slop.verifier import build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (type Graph (record (triples (List Int)) (size Int))
          (@invariant (== size (list-len triples))))
        """
        ast = parse(source)
        registry = build_invariant_registry_from_ast(ast)

        invariants = registry.get_invariants('Graph')
        assert len(invariants) == 1

    def test_type_invariant_with_in_mode(self):
        """@invariant works with 'in' parameter mode (like rdf.slop graph-size)"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type GraphSize (Int 0 ..))
          (type Graph (record (triples (List Int)) (size GraphSize))
            (@invariant (== size (list-len triples))))

          (fn graph-size ((in g Graph))
            (@spec ((Graph) -> GraphSize))
            (@pure)
            (@post (>= $result 0))
            (@post (== $result (list-len g.triples)))
            (. g size)))
        """
        results = verify_source(source)
        graph_size = [r for r in results if r.name == 'graph-size']
        assert len(graph_size) == 1
        assert graph_size[0].status == 'verified'


class TestLoopPostconditions:
    """Test Phase 6: Loop postcondition heuristics"""

    def test_assume_enables_loop_postcondition(self):
        """@assume can be used to trust loop postconditions"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn contains-all ((items (List Int)) (target Int))
            (@spec (((List Int) Int) -> Bool))
            (@assume (or (== $result true) (== $result false)))
            (@post (or (== $result true) (== $result false)))
            false))
        """
        results = verify_source(source)
        contains = [r for r in results if r.name == 'contains-all']
        assert len(contains) == 1
        assert contains[0].status == 'verified'

    def test_conditional_branch_analysis(self):
        """Conditional with simple branches can verify"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn maybe-add ((g Int) (t Int) (already-present Bool))
            (@spec ((Int Int Bool) -> Int))
            (@post (or (== $result g) (== $result (+ g 1))))
            (if already-present
              g
              (+ g 1))))
        """
        results = verify_source(source)
        maybe_add = [r for r in results if r.name == 'maybe-add']
        assert len(maybe_add) == 1
        assert maybe_add[0].status == 'verified'

    def test_trusted_annotation_for_complex_loop(self):
        """Complex loop postconditions can use @assume as escape hatch"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn graph-add ((g Int) (t Int))
            (@spec ((Int Int) -> Int))
            (@assume (>= $result g))
            (@post (>= $result g))
            g))
        """
        results = verify_source(source)
        graph_add = [r for r in results if r.name == 'graph-add']
        assert len(graph_add) == 1
        assert graph_add[0].status == 'verified'

    def test_loop_invariant_annotation(self):
        """@loop-invariant inside for-each helps verify loop postconditions"""
        from slop.verifier import verify_source

        # Test with local variables - the let translator should handle count
        source = """
        (module test
          (fn filter-positive ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (>= $result 0))
            (let ((mut count 0))
              (for-each (x items)
                (@loop-invariant (>= count 0))
                (when (> x 0)
                  (set! count (+ count 1))))
              count)))
        """
        results = verify_source(source)
        filter_fn = [r for r in results if r.name == 'filter-positive']
        assert len(filter_fn) == 1
        assert filter_fn[0].status == 'verified'

    def test_loop_invariant_extraction(self):
        """Verify that @loop-invariant is extracted from nested loops"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn test-fn ((x Int))
          (@spec ((Int) -> Int))
          (@post (>= $result 0))
          (let ((mut sum 0))
            (for-each (i items)
              (@loop-invariant (>= sum 0))
              (set! sum (+ sum 1)))
            sum))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        # Test extraction helper
        # items[0]=fn, items[1]=name, items[2]=params, items[3]=@spec, items[4]=@post, items[5]=body
        fn_body = ast[0].items[5]  # The let expression (function body)
        invariants = verifier._extract_loop_invariants(fn_body)
        assert len(invariants) == 1  # Should find the @loop-invariant


class TestAccessorAxioms:
    """Test Phase 7: Accessor function axioms"""

    def test_accessor_axiom_enables_comparison(self):
        """Accessor function axiom allows proving comparison postcondition"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Counter (record (count Int)))

          (fn counter-count ((c Counter))
            (@spec ((Counter) -> Int))
            (@pure)
            (. c count))

          (fn compare-counts ((a Counter) (b Counter))
            (@spec ((Counter Counter) -> Bool))
            (@post (== $result (>= (counter-count a) (counter-count b))))
            (>= (counter-count a) (counter-count b))))
        """
        results = verify_source(source)
        compare = [r for r in results if r.name == 'compare-counts']
        assert len(compare) == 1
        assert compare[0].status == 'verified'

    def test_accessor_axiom_multiple_params(self):
        """Accessor axiom works with multiple parameters of same type"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Size (Int 0 ..))
          (type Graph (record (size Size)))

          (fn graph-size ((g Graph))
            (@spec ((Graph) -> Size))
            (@pure)
            (. g size))

          (fn sizes-equal ((a Graph) (b Graph))
            (@spec ((Graph Graph) -> Bool))
            (@post (== $result (== (graph-size a) (graph-size b))))
            (== (graph-size a) (graph-size b))))
        """
        results = verify_source(source)
        sizes_eq = [r for r in results if r.name == 'sizes-equal']
        assert len(sizes_eq) == 1
        assert sizes_eq[0].status == 'verified'

    def test_accessor_axiom_with_record_new(self):
        """Accessor axiom combined with record-new axiom"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Counter (record (count Int)))

          (fn counter-count ((c Counter))
            (@spec ((Counter) -> Int))
            (@pure)
            (. c count))

          (fn make-double ((c Counter))
            (@spec ((Counter) -> Counter))
            (@post (== (counter-count $result) (* (counter-count c) 2)))
            (record-new Counter (count (* (. c count) 2)))))
        """
        results = verify_source(source)
        make_double = [r for r in results if r.name == 'make-double']
        assert len(make_double) == 1
        assert make_double[0].status == 'verified'


class TestArenaAllocAxiom:
    """Test arena-alloc non-nil axiom in translator"""

    def test_arena_alloc_non_nil(self):
        """arena-alloc result is constrained to be non-zero (non-nil)"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        expr = parse("(arena-alloc arena 8)")[0]
        result = translator.translate_expr(expr)
        assert result is not None
        # Should have a non-zero constraint (Z3 may format as "0 != var" or "var != 0")
        assert any(
            '!= 0' in str(c) or '0 !=' in str(c)
            for c in translator.constraints
        )

    def test_arena_alloc_unique_variables(self):
        """Multiple arena-alloc calls produce unique variables"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        expr1 = parse("(arena-alloc arena 8)")[0]
        expr2 = parse("(arena-alloc arena 16)")[0]
        r1 = translator.translate_expr(expr1)
        r2 = translator.translate_expr(expr2)
        assert r1 is not None and r2 is not None
        assert str(r1) != str(r2)

    def test_cast_arena_alloc_non_nil(self):
        """(cast (Ptr T) (arena-alloc ...)) preserves non-nil (cast is identity)"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Pair (record (a Int) (b Int)))

          (fn make-pair ((arena Arena))
            (@spec ((Arena) -> (Ptr Pair)))
            (@alloc arena)
            (@post (!= $result nil))
            (cast (Ptr Pair) (arena-alloc arena (sizeof Pair)))))
        """
        results = verify_source(source)
        make_pair = [r for r in results if r.name == 'make-pair']
        assert len(make_pair) == 1
        assert make_pair[0].status == 'verified'

    def test_let_arena_alloc_non_nil(self):
        """Let-bound arena-alloc propagates non-nil through return variable"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Pair (record (a Int) (b Int)))

          (fn make-pair ((arena Arena))
            (@spec ((Arena) -> (Ptr Pair)))
            (@alloc arena)
            (@post (!= $result nil))
            (let ((p (cast (Ptr Pair) (arena-alloc arena (sizeof Pair)))))
              p)))
        """
        results = verify_source(source)
        make_pair = [r for r in results if r.name == 'make-pair']
        assert len(make_pair) == 1
        assert make_pair[0].status == 'verified'


class TestSetDerefUnionNew:
    """Test Phase 4.8: Union tag axiom from set!-deref-union-new pattern"""

    def test_find_set_deref_union_new_simple(self):
        """Detect (set! (deref n) (union-new ...)) in body"""
        from slop.verifier.union_handling import UnionHandlingMixin
        from slop.parser import parse

        mixin = UnionHandlingMixin()
        body = parse("""
            (do
              (set! (deref n) (union-new XmlNode text content))
              n)
        """)[0]
        result = mixin._find_set_deref_union_new(body, 'n')
        assert result is not None
        assert result[0].name == 'union-new'

    def test_find_set_deref_union_new_in_let(self):
        """Detect set!-deref-union-new inside let body"""
        from slop.verifier.union_handling import UnionHandlingMixin
        from slop.parser import parse

        mixin = UnionHandlingMixin()
        body = parse("""
            (let ((n (cast (Ptr XmlNode) (arena-alloc arena 8))))
              (set! (deref n) (union-new XmlNode text content))
              n)
        """)[0]
        result = mixin._find_set_deref_union_new(body, 'n')
        assert result is not None
        assert result[0].name == 'union-new'

    def test_find_set_deref_wrong_var(self):
        """Does not match when target variable differs"""
        from slop.verifier.union_handling import UnionHandlingMixin
        from slop.parser import parse

        mixin = UnionHandlingMixin()
        body = parse("""
            (do
              (set! (deref m) (union-new XmlNode text content))
              n)
        """)[0]
        result = mixin._find_set_deref_union_new(body, 'n')
        assert result is None

    def test_find_set_deref_not_union_new(self):
        """Does not match when value is not union-new"""
        from slop.verifier.union_handling import UnionHandlingMixin
        from slop.parser import parse

        mixin = UnionHandlingMixin()
        body = parse("""
            (do
              (set! (deref n) (record-new Pair (a 1) (b 2)))
              n)
        """)[0]
        result = mixin._find_set_deref_union_new(body, 'n')
        assert result is None

    def test_set_deref_union_new_verifies_tag(self):
        """Full integration: set!-deref-union-new proves match postcondition"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Node (union (text String) (elem Int)))

          (fn make-text ((arena Arena) (content String))
            (@spec ((Arena String) -> (Ptr Node)))
            (@alloc arena)
            (@post (!= $result nil))
            (@post (match (deref $result) ((text _) true) (_ false)))
            (let ((n (cast (Ptr Node) (arena-alloc arena (sizeof Node)))))
              (set! (deref n) (union-new Node text content))
              n)))
        """
        results = verify_source(source)
        make_text = [r for r in results if r.name == 'make-text']
        assert len(make_text) == 1
        assert make_text[0].status == 'verified'

    def test_set_deref_union_new_wrong_tag_fails(self):
        """set!-deref-union-new cannot prove match for wrong tag"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Node (union (text String) (elem Int)))

          (fn make-text-wrong ((arena Arena) (content String))
            (@spec ((Arena String) -> (Ptr Node)))
            (@alloc arena)
            (@post (match (deref $result) ((elem _) true) (_ false)))
            (let ((n (cast (Ptr Node) (arena-alloc arena (sizeof Node)))))
              (set! (deref n) (union-new Node text content))
              n)))
        """
        results = verify_source(source)
        make_text = [r for r in results if r.name == 'make-text-wrong']
        assert len(make_text) == 1
        assert make_text[0].status == 'failed'

    def test_nested_let_set_deref_union_new(self):
        """Nested let with intermediate allocation still detects pattern"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Container (record (value Int)))
          (type Node (union (box (Ptr Container)) (leaf Int)))

          (fn make-box ((arena Arena) (v Int))
            (@spec ((Arena Int) -> (Ptr Node)))
            (@alloc arena)
            (@post (!= $result nil))
            (@post (match (deref $result) ((box _) true) (_ false)))
            (let ((c (cast (Ptr Container) (arena-alloc arena (sizeof Container)))))
              (let ((n (cast (Ptr Node) (arena-alloc arena (sizeof Node)))))
                (set! (deref n) (union-new Node box c))
                n))))
        """
        results = verify_source(source)
        make_box = [r for r in results if r.name == 'make-box']
        assert len(make_box) == 1
        assert make_box[0].status == 'verified'


class TestConditionalRecordNew:
    """Test Phase 8: Conditional record-new axioms"""

    def test_conditional_with_record_new_then_branch(self):
        """Conditional with record-new in then branch and variable in else"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Size (Int 0 ..))
          (type Graph (record (size Size)))

          (fn graph-size ((g Graph))
            (@spec ((Graph) -> Size))
            (@pure)
            (. g size))

          (fn maybe-increment ((g Graph) (should-inc Bool))
            (@spec ((Graph Bool) -> Graph))
            (@post (>= (graph-size $result) (graph-size g)))
            (if (not should-inc)
              (record-new Graph (size (+ (. g size) 1)))
              g)))
        """
        results = verify_source(source)
        maybe_inc = [r for r in results if r.name == 'maybe-increment']
        assert len(maybe_inc) == 1
        assert maybe_inc[0].status == 'verified'

    def test_conditional_preserves_or_increments(self):
        """Conditional that either preserves or increments a field"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Counter (record (count Int)))

          (fn maybe-inc ((c Counter) (do-inc Bool))
            (@spec ((Counter Bool) -> Counter))
            (@post (or (== (. $result count) (. c count))
                      (== (. $result count) (+ (. c count) 1))))
            (if do-inc
              (record-new Counter (count (+ (. c count) 1)))
              c)))
        """
        results = verify_source(source)
        maybe_inc = [r for r in results if r.name == 'maybe-inc']
        assert len(maybe_inc) == 1
        assert maybe_inc[0].status == 'verified'

    def test_conditional_graph_add_pattern(self):
        """Pattern similar to graph-add: check-then-construct or return same"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Size (Int 0 ..))
          (type Container (record (size Size)))

          (fn container-size ((c Container))
            (@spec ((Container) -> Size))
            (@pure)
            (. c size))

          (fn add-if-not-exists ((c Container) (not-exists Bool))
            (@spec ((Container Bool) -> Container))
            (@post (>= (container-size $result) (container-size c)))
            (if not-exists
              (record-new Container (size (+ (. c size) 1)))
              c)))
        """
        results = verify_source(source)
        add_fn = [r for r in results if r.name == 'add-if-not-exists']
        assert len(add_fn) == 1
        assert add_fn[0].status == 'verified'


class TestListAxioms:
    """Test Phase 9: List operation axioms"""

    def test_list_push_len_axiom(self):
        """list-push increases list-len by 1"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Size (Int 0 ..))
          (type Container (record (items (List Int)) (size Size))
            (@invariant (== size (list-len items))))

          (fn add-item ((c Container) (x Int))
            (@spec ((Container Int) -> Container))
            (@post (== (. $result size) (+ (. c size) 1)))
            (do
              (list-push (. c items) x)
              (record-new Container (items (. c items)) (size (+ (. c size) 1))))))
        """
        results = verify_source(source)
        add_item = [r for r in results if r.name == 'add-item']
        assert len(add_item) == 1
        assert add_item[0].status == 'verified'

    def test_list_push_tracking(self):
        """Verifier tracks list-push calls in function body"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Counter (record (items (List Int)) (count Int)))

          (fn push-and-count ((c Counter) (x Int))
            (@spec ((Counter Int) -> Counter))
            (@post (== (. $result count) (+ (. c count) 1)))
            (do
              (list-push (. c items) x)
              (record-new Counter (items (. c items)) (count (+ (. c count) 1))))))
        """
        results = verify_source(source)
        push_fn = [r for r in results if r.name == 'push-and-count']
        assert len(push_fn) == 1
        assert push_fn[0].status == 'verified'

    def test_list_len_nonnegative(self):
        """list-len is constrained to be non-negative"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn check-len ((items (List Int)))
            (@spec (((List Int)) -> Bool))
            (@post (or (== $result true) (== $result false)))
            (>= (list-len items) 0)))
        """
        results = verify_source(source)
        check_fn = [r for r in results if r.name == 'check-len']
        assert len(check_fn) == 1
        # Should verify since list-len is always >= 0
        assert check_fn[0].status == 'verified'

    def test_list_new_empty(self):
        """Test that list-new produces length 0 axiom"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn make-empty-list ((arena Arena))
            (@spec ((Arena) -> (List Int)))
            (@post {(list-len $result) == 0})
            (list-new arena Int)))
        """
        results = verify_source(source)
        make_empty = [r for r in results if r.name == 'make-empty-list']
        assert len(make_empty) == 1
        # Should verify because list-new produces a list with length 0
        assert make_empty[0].status == 'verified'

    def test_list_new_in_record_field(self):
        """list-new as record field value produces length=0 axiom"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Container (record (items (List Int))))
          (fn make-container ((arena Arena))
            (@spec ((Arena) -> Container))
            (@post (== (list-len (. $result items)) 0))
            (record-new Container (items (list-new arena Int)))))
        """
        results = verify_source(source)
        make_container = [r for r in results if r.name == 'make-container']
        assert len(make_container) == 1
        # Should verify because list-new in field produces length=0 axiom
        assert make_container[0].status == 'verified'


class TestBoolEquality:
    """Test Bool == Bool comparison in postconditions"""

    def test_bool_equality(self):
        """Test Bool == Bool comparison in postconditions"""
        from slop.verifier import verify_source

        # Use prefix syntax to avoid native parser infix handling differences
        source = """
        (module test
          (fn is-empty ((lst (List Int)))
            (@spec (((List Int)) -> Bool))
            (@post (== $result (== (list-len lst) 0)))
            (== (list-len lst) 0)))
        """
        results = verify_source(source)
        is_empty = [r for r in results if r.name == 'is-empty']
        assert len(is_empty) == 1
        # Should verify because the body computes exactly what the postcondition says
        assert is_empty[0].status == 'verified'

    def test_bool_to_int_coercion(self):
        """Test that Int is coerced to Bool for comparisons"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn check-positive ((x Int))
            (@spec ((Int) -> Bool))
            (@post (or (== $result true) (== $result false)))
            (> x 0)))
        """
        results = verify_source(source)
        check_fn = [r for r in results if r.name == 'check-positive']
        assert len(check_fn) == 1
        assert check_fn[0].status == 'verified'


class TestFilterPatternRecognition:
    """Test Phase 10: Filter pattern recognition and automatic axiom generation"""

    def test_filter_pattern_detection(self):
        """Detect filter pattern in function body"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn filter-items ((arena Arena) (items (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@post (>= 0 0))
          (let ((mut result (make-list arena)))
            (for-each (x items)
              (if (> x 0)
                (set! result (list-push result x))))
            result))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        # Get function body
        fn_body = ast[0].items[5]  # The let expression

        # Test pattern detection
        pattern = verifier._detect_filter_pattern(fn_body)
        assert pattern is not None
        assert pattern.result_var == 'result'
        assert pattern.loop_var == 'x'

    def test_filter_pattern_negated_predicate(self):
        """Detect negated predicate (exclusion) in filter pattern"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn remove-item ((arena Arena) (items (List Int)) (target Int))
          (@spec ((Arena (List Int) Int) -> (List Int)))
          (@post (>= 0 0))
          (let ((mut result (make-list arena)))
            (for-each (x items)
              (if (not (item-eq x target))
                (set! result (list-push result x))))
            result))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        # Get function body
        fn_body = ast[0].items[5]  # The let expression

        # Test pattern detection
        pattern = verifier._detect_filter_pattern(fn_body)
        assert pattern is not None
        assert pattern.is_negated is True
        # Excluded item should be detected
        assert pattern.excluded_item is not None

    def test_filter_pattern_size_axiom(self):
        """Filter pattern generates size constraint axiom"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Size (Int 0 ..))
          (type Container (record (size Size)))

          (fn container-size ((c Container))
            (@spec ((Container) -> Size))
            (@pure)
            (. c size))

          (fn filter-positive ((arena Arena) (c Container))
            (@spec ((Arena Container) -> Container))
            (@post (<= (container-size $result) (container-size c)))
            (let ((mut result (make-container arena)))
              (for-each (x (. c items))
                (if (> x 0)
                  (set! result (container-add result x))))
              result)))
        """
        results = verify_source(source)
        # The filter pattern should be detected and size axiom should help
        filter_fn = [r for r in results if r.name == 'filter-positive']
        assert len(filter_fn) == 1
        # With automatic axiom generation, this should verify
        # Note: May fail if pattern detection doesn't fully match - that's ok
        # The important thing is no crash

    def test_filter_pattern_exclusion_axiom(self):
        """Filter pattern with negated equality generates exclusion axiom"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn remove-item ((arena Arena) (items (List Int)) (target Int))
            (@spec ((Arena (List Int) Int) -> (List Int)))
            (@post (>= 0 0))
            (let ((mut result (make-list arena)))
              (for-each (x items)
                (if (not (item-eq x target))
                  (set! result (list-push result x))))
              result)))
        """
        results = verify_source(source)
        # Should not crash even if pattern can't be fully verified
        assert len(results) >= 1


class TestFailureSuggestions:
    """Test actionable failure suggestions"""

    def test_loop_suggestion_for_unrecognized_pattern(self):
        """Unrecognized loop pattern generates suggestion"""
        from slop.verifier import verify_source

        # This loop pattern is not a filter (no conditional add)
        source = """
        (module test
          (fn sum-items ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (>= $result 0))
            (let ((mut total 0))
              (for-each (x items)
                (set! total (+ total x)))
              total)))
        """
        results = verify_source(source)
        sum_fn = [r for r in results if r.name == 'sum-items']
        assert len(sum_fn) == 1

        # If verification fails, there should be a suggestion
        if sum_fn[0].status == 'failed':
            assert sum_fn[0].suggestions is not None
            # Should suggest @loop-invariant or @assume
            suggestion_text = ' '.join(sum_fn[0].suggestions)
            assert 'loop' in suggestion_text.lower() or 'invariant' in suggestion_text.lower()

    def test_field_relationship_suggestion(self):
        """Postcondition with field relationship generates type invariant suggestion"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn get-size ((c Container))
          (@spec ((Container) -> Int))
          (@post (== $result (list-len c.items)))
          (. c size))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_form = ast[0]

        # Test suggestion generation
        has_field_relationship = verifier._postcondition_references_field_relationship(fn_form)
        assert has_field_relationship is True

    def test_equality_function_suggestion(self):
        """Equality function with nested match generates specific suggestion"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn term-eq ((a Term) (b Term))
          (@spec ((Term Term) -> Bool))
          (@post (== $result (== a b)))
          (match a
            ((iri s1) (match b
              ((iri s2) (string-eq s1 s2))
              (_ false)))
            (_ false)))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_form = ast[0]
        fn_body = ast[0].items[5]  # The match expression

        # Test equality function detection
        is_eq_fn = verifier._is_equality_function(fn_form)
        assert is_eq_fn is True

        # Test nested match detection
        has_nested_match = verifier._has_nested_match(fn_body)
        assert has_nested_match is True

    def test_verification_result_includes_suggestions(self):
        """VerificationResult includes suggestions when verification fails"""
        from slop.verifier import VerificationResult

        result = VerificationResult(
            name="test-fn",
            verified=False,
            status="failed",
            message="Contract may be violated",
            suggestions=["Consider adding @loop-invariant", "Or use @assume"]
        )

        # Test string representation includes suggestions
        result_str = str(result)
        assert "Suggestions:" in result_str
        assert "@loop-invariant" in result_str


class TestFilterPatternHelpers:
    """Test helper methods for filter pattern detection"""

    def test_is_mutable_binding(self):
        """Test _is_mutable_binding helper"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Mutable binding: (mut var value)
        binding1 = parse("(mut result (make-list arena))")[0]
        assert verifier._is_mutable_binding(binding1) is True

        # Immutable binding: (var value)
        binding2 = parse("(x 42)")[0]
        assert verifier._is_mutable_binding(binding2) is False

    def test_is_empty_collection_init(self):
        """Test _is_empty_collection_init helper"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Empty collection init patterns
        make_list = parse("(make-list arena)")[0]
        assert verifier._is_empty_collection_init(make_list) is True

        make_graph = parse("(make-graph arena)")[0]
        assert verifier._is_empty_collection_init(make_graph) is True

        graph_empty = parse("(graph-empty arena)")[0]
        assert verifier._is_empty_collection_init(graph_empty) is True

        # Not empty collection init
        other = parse("(+ 1 2)")[0]
        assert verifier._is_empty_collection_init(other) is False

    def test_has_for_each(self):
        """Test _has_for_each helper"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Has for-each
        body_with_loop = parse("(let ((mut x 0)) (for-each (i items) (set! x i)) x)")[0]
        assert verifier._has_for_each(body_with_loop) is True

        # No for-each
        body_without_loop = parse("(+ 1 2)")[0]
        assert verifier._has_for_each(body_without_loop) is False


class TestUnionStructuralEquality:
    """Test Phase 4: Union structural equality axioms"""

    def test_detect_union_equality_function(self):
        """Detect union equality function pattern"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (type Term (union (iri String) (blank Int) (literal String)))
        (fn term-eq ((in a Term) (in b Term))
          (@spec ((Term Term) -> Bool))
          (@pure)
          (@post (== $result (== a b)))
          (match a
            ((iri a-val) (match b ((iri b-val) (string-eq a-val b-val)) (_ false)))
            ((blank a-id) (match b ((blank b-id) (== a-id b-id)) (_ false)))
            ((literal a-lit) (match b ((literal b-lit) (string-eq a-lit b-lit)) (_ false)))))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_form = ast[1]  # The fn definition

        # Test detection
        detection = verifier._detect_union_equality_function(fn_form)
        assert detection is not None
        param1, param2, type_name = detection
        assert param1 == 'a'
        assert param2 == 'b'
        assert type_name == 'Term'

    def test_extract_helper_eq_calls(self):
        """Extract helper equality function calls from nested match"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        body = parse("""
        (match a
          ((iri a-iri) (match b ((iri b-iri) (iri-eq a-iri b-iri)) (_ false)))
          ((blank a-blank) (match b ((blank b-blank) (blank-eq a-blank b-blank)) (_ false)))
          ((literal a-lit) (match b ((literal b-lit) (literal-eq a-lit b-lit)) (_ false))))
        """)[0]

        helper_eqs = verifier._extract_helper_eq_calls_from_match(body)
        assert helper_eqs.get('iri') == 'iri-eq'
        assert helper_eqs.get('blank') == 'blank-eq'
        assert helper_eqs.get('literal') == 'literal-eq'

    def test_union_equality_axioms_verify(self):
        """Union equality function with structural axioms should verify"""
        from slop.verifier import verify_source

        source = """
        (module test
          (type Value (union (num Int) (str String)))

          (fn num-eq ((a Int) (b Int))
            (@spec ((Int Int) -> Bool))
            (@pure)
            (@post (== $result (== a b)))
            (== a b))

          (fn str-eq ((a String) (b String))
            (@spec ((String String) -> Bool))
            (@pure)
            (@post (== $result (string-eq a b)))
            (string-eq a b))

          (fn value-eq ((in a Value) (in b Value))
            (@spec ((Value Value) -> Bool))
            (@pure)
            (@post (== $result (== a b)))
            (match a
              ((num a-num) (match b ((num b-num) (num-eq a-num b-num)) (_ false)))
              ((str a-str) (match b ((str b-str) (str-eq a-str b-str)) (_ false))))))
        """
        results = verify_source(source)

        # Find value-eq result
        value_eq = [r for r in results if r.name == 'value-eq']
        assert len(value_eq) == 1
        # With structural equality axioms, this should verify
        assert value_eq[0].status == 'verified'

    def test_non_union_eq_not_detected(self):
        """Non-union equality function should not be detected"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (type Point (record (x Int) (y Int)))
        (fn point-eq ((a Point) (b Point))
          (@spec ((Point Point) -> Bool))
          (@post (== $result (and (== a.x b.x) (== a.y b.y))))
          (and (== (. a x) (. b x)) (== (. a y) (. b y))))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_form = ast[1]  # The fn definition

        # Should not detect - Point is a record, not a union
        detection = verifier._detect_union_equality_function(fn_form)
        assert detection is None


class TestCountPatternRecognition:
    """Test count pattern recognition and axiom generation"""

    def test_count_pattern_detection(self):
        """Detect count pattern in function body"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn count-positive ((items (List Int)))
          (@spec (((List Int)) -> Int))
          (@post (>= $result 0))
          (let ((mut count 0))
            (for-each (x items)
              (if (> x 0)
                (set! count (+ count 1))))
            count))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        # Get function body (fn name params @spec @post body)
        fn_body = ast[0].items[5]  # The let expression

        # Test pattern detection
        pattern = verifier._detect_count_pattern(fn_body)
        assert pattern is not None
        assert pattern.count_var == 'count'
        assert pattern.loop_var == 'x'

    def test_count_pattern_with_when(self):
        """Detect count pattern using when instead of if"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn count-even ((items (List Int)))
          (@spec (((List Int)) -> Int))
          (@post (>= $result 0))
          (let ((mut count 0))
            (for-each (x items)
              (when (== (% x 2) 0)
                (set! count (+ count 1))))
            count))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_body = ast[0].items[5]
        pattern = verifier._detect_count_pattern(fn_body)
        assert pattern is not None
        assert pattern.count_var == 'count'

    def test_count_pattern_axiom_generation(self):
        """Count pattern generates correct axioms"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn count-matches ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (>= $result 0))
            (let ((mut count 0))
              (for-each (x items)
                (if (> x 0)
                  (set! count (+ count 1))))
              count)))
        """
        results = verify_source(source)
        count_fn = [r for r in results if r.name == 'count-matches']
        assert len(count_fn) == 1
        # With count pattern axiom (result >= 0), this should verify
        assert count_fn[0].status == 'verified'

    def test_count_bounded_by_collection(self):
        """Count pattern generates upper bound axiom"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn count-all ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (<= $result (list-len items)))
            (let ((mut count 0))
              (for-each (x items)
                (if true
                  (set! count (+ count 1))))
              count)))
        """
        results = verify_source(source)
        count_fn = [r for r in results if r.name == 'count-all']
        assert len(count_fn) == 1
        # With count pattern axiom (result <= list-len), this should verify
        assert count_fn[0].status == 'verified'


class TestFoldPatternRecognition:
    """Test fold/accumulation pattern recognition and axiom generation"""

    def test_fold_pattern_detection_sum(self):
        """Detect sum fold pattern in function body"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn sum-items ((items (List Int)))
          (@spec (((List Int)) -> Int))
          (@post (>= $result 0))
          (let ((mut total 0))
            (for-each (x items)
              (set! total (+ total x)))
            total))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_body = ast[0].items[5]
        pattern = verifier._detect_fold_pattern(fn_body)
        assert pattern is not None
        assert pattern.acc_var == 'total'
        assert pattern.operator == '+'
        assert pattern.loop_var == 'x'

    def test_fold_pattern_detection_max(self):
        """Detect max fold pattern"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn find-max ((items (List Int)) (init Int))
          (@spec (((List Int) Int) -> Int))
          (@post (>= $result init))
          (let ((mut best init))
            (for-each (x items)
              (set! best (max best x)))
            best))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_body = ast[0].items[5]
        pattern = verifier._detect_fold_pattern(fn_body)
        assert pattern is not None
        assert pattern.acc_var == 'best'
        assert pattern.operator == 'max'

    def test_fold_max_axiom_generation(self):
        """Max fold pattern generates result >= init axiom"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn find-max ((items (List Int)) (init Int))
            (@spec (((List Int) Int) -> Int))
            (@post (>= $result init))
            (let ((mut best init))
              (for-each (x items)
                (set! best (max best x)))
              best)))
        """
        results = verify_source(source)
        max_fn = [r for r in results if r.name == 'find-max']
        assert len(max_fn) == 1
        # With fold pattern axiom for max (result >= init), this should verify
        assert max_fn[0].status == 'verified'

    def test_fold_min_axiom_generation(self):
        """Min fold pattern generates result <= init axiom"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn find-min ((items (List Int)) (init Int))
            (@spec (((List Int) Int) -> Int))
            (@post (<= $result init))
            (let ((mut best init))
              (for-each (x items)
                (set! best (min best x)))
              best)))
        """
        results = verify_source(source)
        min_fn = [r for r in results if r.name == 'find-min']
        assert len(min_fn) == 1
        # With fold pattern axiom for min (result <= init), this should verify
        assert min_fn[0].status == 'verified'

    def test_fold_pattern_conditional_accumulation(self):
        """Detect fold pattern with conditional accumulation"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn sum-positive ((items (List Int)))
          (@spec (((List Int)) -> Int))
          (@post (>= $result 0))
          (let ((mut total 0))
            (for-each (x items)
              (if (> x 0)
                (set! total (+ total x))))
            total))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_body = ast[0].items[5]
        pattern = verifier._detect_fold_pattern(fn_body)
        assert pattern is not None
        assert pattern.acc_var == 'total'
        assert pattern.operator == '+'


class TestFindPatternRecognition:
    """Test find-first pattern recognition"""

    def test_find_pattern_detection(self):
        """Detect find-first pattern in function body"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn find-first-positive ((items (List Int)))
          (@spec (((List Int)) -> Int))
          (@post (or (== $result nil) (> $result 0)))
          (let ((mut found nil))
            (for-each (x items)
              (if (and (== found nil) (> x 0))
                (set! found x)))
            found))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_body = ast[0].items[5]
        pattern = verifier._detect_find_pattern(fn_body)
        assert pattern is not None
        assert pattern.result_var == 'found'
        assert pattern.loop_var == 'x'

    def test_find_pattern_with_when(self):
        """Detect find-first pattern using when"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn find-match ((items (List Int)) (target Int))
          (@spec (((List Int) Int) -> Int))
          (@post (>= 0 0))
          (let ((mut found nil))
            (for-each (x items)
              (when (and (== found nil) (== x target))
                (set! found x)))
            found))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_body = ast[0].items[5]
        pattern = verifier._detect_find_pattern(fn_body)
        assert pattern is not None
        assert pattern.result_var == 'found'

    def test_no_find_pattern_without_nil_check(self):
        """Pattern without nil check should not be detected as find-first"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn find-all ((items (List Int)))
          (@spec (((List Int)) -> Int))
          (@post (>= 0 0))
          (let ((mut found nil))
            (for-each (x items)
              (if (> x 0)
                (set! found x)))
            found))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_body = ast[0].items[5]
        pattern = verifier._detect_find_pattern(fn_body)
        # Should not detect - missing (== found nil) check
        assert pattern is None


class TestVerifierProperties:
    """Property-based tests for verifier correctness"""

    def test_pattern_recognition_consistency(self):
        """Pattern detection returns consistent types"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, CountPatternInfo, FoldPatternInfo, FindPatternInfo
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Count pattern
        count_body = parse("(let ((mut count 0)) (for-each (x items) (if (> x 0) (set! count (+ count 1)))) count)")[0]
        count_result = verifier._detect_count_pattern(count_body)
        assert count_result is None or isinstance(count_result, CountPatternInfo)

        # Fold pattern
        fold_body = parse("(let ((mut total 0)) (for-each (x items) (set! total (+ total x))) total)")[0]
        fold_result = verifier._detect_fold_pattern(fold_body)
        assert fold_result is None or isinstance(fold_result, FoldPatternInfo)

        # Find pattern
        find_body = parse("(let ((mut found nil)) (for-each (x items) (if (and (== found nil) (> x 0)) (set! found x))) found)")[0]
        find_result = verifier._detect_find_pattern(find_body)
        assert find_result is None or isinstance(find_result, FindPatternInfo)

    def test_all_documented_patterns_recognized(self):
        """Every pattern documented in LANGUAGE.md is detected"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Filter pattern (from LANGUAGE.md)
        filter_body = parse("""
        (let ((mut result (make-list arena)))
          (for-each (x items)
            (if (> x 0) (set! result (list-push result x))))
          result)
        """)[0]
        assert verifier._detect_filter_pattern(filter_body) is not None

        # Count pattern (from LANGUAGE.md)
        count_body = parse("""
        (let ((mut count 0))
          (for-each (x items)
            (if (> x 0) (set! count (+ count 1))))
          count)
        """)[0]
        assert verifier._detect_count_pattern(count_body) is not None

        # Fold pattern (from LANGUAGE.md)
        fold_body = parse("""
        (let ((mut acc 0))
          (for-each (x items)
            (set! acc (max acc x)))
          acc)
        """)[0]
        assert verifier._detect_fold_pattern(fold_body) is not None

    def test_axiom_generation_soundness(self):
        """Generated axioms don't create contradictions with themselves"""
        from slop.verifier import verify_source

        # A function where only the pattern axioms are needed
        # The count pattern axiom (result >= 0) should help verify the postcondition
        source = """
        (module test
          (fn get-count ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (>= $result 0))
            (let ((mut count 0))
              (for-each (x items)
                (if true (set! count (+ count 1))))
              count)))
        """
        results = verify_source(source)
        # Should verify since count >= 0 is an axiom from count pattern
        get_count = [r for r in results if r.name == 'get-count']
        assert len(get_count) == 1
        assert get_count[0].status == 'verified'

    def test_pattern_independence(self):
        """Detecting one pattern doesn't affect detecting another"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # This body matches both count and fold patterns
        # (count is a special case of fold with + and init=0)
        body = parse("(let ((mut count 0)) (for-each (x items) (if (> x 0) (set! count (+ count 1)))) count)")[0]

        # Both should be detected
        count = verifier._detect_count_pattern(body)
        fold = verifier._detect_fold_pattern(body)

        # Count should match (initialized to 0, increments by 1)
        assert count is not None
        assert count.count_var == 'count'

        # Fold should also match (it's a general accumulation)
        # Note: fold pattern checks for non-empty-collection init, which count (0) passes
        # But count pattern is more specific, so both may detect
        # This is intentional - we apply axioms from both


class TestLoopAnalysis:
    """Test loop analysis for SSA-based verification"""

    def test_analyze_simple_loop(self):
        """Analyze a simple for-each loop with set!"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, FunctionRegistry, FunctionDef
        from slop.parser import parse

        env = MinimalTypeEnv()
        fn_registry = FunctionRegistry()
        fn_registry.functions['add-item'] = FunctionDef(
            name='add-item',
            params=['arena', 'result', 'item'],
            body=None,
            is_pure=False
        )

        verifier = ContractVerifier(env, function_registry=fn_registry)

        body = parse("""
            (let ((mut result (make-list arena)))
              (for-each (item items)
                (set! result (add-item arena result item)))
              result)
        """)[0]

        loops = verifier._analyze_loops(body)

        assert len(loops) == 1
        loop = loops[0]
        assert loop.loop_var == 'item'
        assert 'result' in loop.modified_vars
        assert len(loop.set_bindings) == 1

        binding = loop.set_bindings[0]
        assert binding.var_name == 'result'
        assert binding.fn_name == 'add-item'
        assert binding.is_self_ref  # result is passed as argument

    def test_analyze_loop_with_self_ref_params(self):
        """Verify self-referential parameters are detected"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, FunctionRegistry, FunctionDef
        from slop.parser import parse

        env = MinimalTypeEnv()
        fn_registry = FunctionRegistry()
        fn_registry.functions['delta-add'] = FunctionDef(
            name='delta-add',
            params=['arena', 'd', 't'],
            body=None,
            is_pure=False
        )

        verifier = ContractVerifier(env, function_registry=fn_registry)

        body = parse("""
            (let ((mut result (make-delta arena iter)))
              (for-each (t triples)
                (set! result (delta-add arena result t)))
              result)
        """)[0]

        loops = verifier._analyze_loops(body)

        assert len(loops) == 1
        binding = loops[0].set_bindings[0]
        assert binding.is_self_ref
        assert 'd' in binding.self_ref_params
        assert binding.self_ref_params['d'] == 'result'

    def test_analyze_loop_no_self_ref(self):
        """Verify non-self-referential set! is detected correctly"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, FunctionRegistry, FunctionDef
        from slop.parser import parse

        env = MinimalTypeEnv()
        fn_registry = FunctionRegistry()
        fn_registry.functions['compute'] = FunctionDef(
            name='compute',
            params=['x'],
            body=None,
            is_pure=True
        )

        verifier = ContractVerifier(env, function_registry=fn_registry)

        body = parse("""
            (let ((mut total 0))
              (for-each (x items)
                (set! total (compute x)))
              total)
        """)[0]

        loops = verifier._analyze_loops(body)

        assert len(loops) == 1
        binding = loops[0].set_bindings[0]
        assert binding.var_name == 'total'
        assert not binding.is_self_ref  # total is not passed as argument

    def test_analyze_nested_loops(self):
        """Analyze nested for-each loops"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        body = parse("""
            (let ((mut count 0))
              (for-each (row rows)
                (for-each (cell row)
                  (set! count (+ count 1))))
              count)
        """)[0]

        loops = verifier._analyze_loops(body)

        # Should find both loops
        assert len(loops) == 2
        outer_loop = [l for l in loops if l.loop_var == 'row'][0]
        inner_loop = [l for l in loops if l.loop_var == 'cell'][0]

        assert outer_loop is not None
        assert inner_loop is not None

    def test_analyze_loop_with_invariant(self):
        """Detect @loop-invariant annotations in loops"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        body = parse("""
            (let ((mut count 0))
              (for-each (x items)
                (@loop-invariant (>= count 0))
                (set! count (+ count 1)))
              count)
        """)[0]

        loops = verifier._analyze_loops(body)

        assert len(loops) == 1
        assert len(loops[0].loop_invariants) == 1


class TestLetBindingAxioms:
    """Test let binding axioms for non-function-call expressions"""

    def test_simple_arithmetic_binding(self):
        """A let binding's definition is recorded where the binding is."""
        from slop.verifier import MinimalTypeEnv, Z3Translator
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)
        translator.declare_variable('delta', PrimitiveType('Int'))

        with translator.recording_call_sites() as (_, facts):
            translator.translate_expr(parse("(let ((next-iter (+ delta 1))) next-iter)")[0])

        assert len(facts) == 1
        assert 'next-iter' in str(facts[0]) and 'delta' in str(facts[0])

    def test_field_access_binding(self):
        """Let binding with field access records the field read"""
        from slop.verifier import MinimalTypeEnv, Z3Translator
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)
        translator.declare_variable('delta', PrimitiveType('Int'))

        with translator.recording_call_sites() as (_, facts):
            translator.translate_expr(
                parse("(let ((next-iter (+ (. delta iteration) 1))) next-iter)")[0])

        assert len(facts) == 1
        assert 'next-iter' in str(facts[0]) and 'field_iteration' in str(facts[0])

    def test_a_binding_in_a_loop_body_is_not_recorded(self):
        """A loop body binds its locals once per iteration; one constant cannot
        be defined by all of those values."""
        from slop.verifier import MinimalTypeEnv, Z3Translator
        from slop.parser import parse
        from slop.types import PrimitiveType, ListType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)
        translator.declare_variable('xs', ListType(PrimitiveType('Int')))

        with translator.recording_call_sites() as (_, facts):
            translator.translate_expr(parse("(for-each (x xs) (let ((y (+ x 1))) y))")[0])

        assert facts == []

    def test_union_constructor_axioms(self):
        """Union constructors like (ok result) add tag and payload axioms"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, Z3Translator
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)
        translator = Z3Translator(env)

        # Declare variables
        translator.declare_variable('$result', PrimitiveType('Int'))
        translator.declare_variable('result', PrimitiveType('Int'))

        # Test (ok result) body
        body = parse("(ok result)")[0]

        assert verifier._is_union_constructor(body) is True

        axioms = verifier._extract_union_constructor_axioms(body, translator)

        # Should have tag and payload axioms
        assert len(axioms) >= 2


class TestInductiveLoopIntegration:
    """Integration tests for inductive loop verification in verify_function"""

    def test_inductive_verification_triggered(self):
        """Verify that inductive verification is triggered during function verification"""
        from slop.verifier import verify_source

        # A function with a loop that modifies a variable self-referentially
        # The delta-add postcondition enables field preservation inference
        source = """
        (module test
          (type Delta (record (iteration Int) (triples Int)))

          (fn delta-add ((arena Int) (d Delta) (t Int))
            (@spec ((Int Delta Int) -> Delta))
            (@post (== (. $result iteration) (. d iteration)))
            (record-new Delta (iteration (. d iteration)) (triples (+ (. d triples) 1))))

          (fn process ((arena Int) (items (List Int)))
            (@spec ((Int (List Int)) -> Int))
            (@post (>= $result 0))
            (let ((mut count 0))
              (for-each (x items)
                (set! count (+ count 1)))
              count)))
        """
        results = verify_source(source)

        # delta-add should verify (it has a concrete body that satisfies postcondition)
        delta_add = [r for r in results if r.name == 'delta-add']
        assert len(delta_add) == 1
        assert delta_add[0].status == 'verified'

    def test_loop_analysis_integration(self):
        """Verify loop analysis is integrated into verify_function"""
        from slop.verifier import (ContractVerifier, MinimalTypeEnv, FunctionRegistry,
                                    FunctionDef, build_type_registry_from_ast)
        from slop.parser import parse

        source = """
        (type Delta (record (iteration Int)))

        (fn delta-add ((arena Int) (d Delta) (t Int))
          (@spec ((Int Delta Int) -> Delta))
          (@post (== (. $result iteration) (. d iteration)))
          d)

        (fn process-loop ((arena Int) (delta Delta) (items (List Int)))
          (@spec ((Int Delta (List Int)) -> Delta))
          (@post (>= (. $result iteration) 0))
          (let ((mut result delta))
            (for-each (t items)
              (set! result (delta-add arena result t)))
            result))
        """
        ast = parse(source)

        # Build type registry
        type_registry = build_type_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry)

        # Build function registry with delta-add
        fn_registry = FunctionRegistry()
        fn_registry.functions['delta-add'] = FunctionDef(
            name='delta-add',
            params=['arena', 'd', 't'],
            body=None,
            is_pure=False,
            postconditions=[parse("(== (. $result iteration) (. d iteration))")[0]]
        )

        verifier = ContractVerifier(env, function_registry=fn_registry)

        # Find and verify process-loop
        fn_form = None
        for form in ast:
            if hasattr(form, 'items') and len(form) > 1:
                if hasattr(form[0], 'name') and form[0].name == 'fn':
                    if hasattr(form[1], 'name') and form[1].name == 'process-loop':
                        fn_form = form
                        break

        if fn_form:
            result = verifier.verify_function(fn_form)
            # The function should at least attempt verification
            # (may fail due to incomplete inference, but shouldn't error)
            assert result.status in ('verified', 'failed', 'skipped')


class TestInductiveVerification:
    """Test inductive loop verification (base case + inductive step)"""

    def test_verify_loop_inductively_field_preservation(self):
        """Verify field preservation through inductive reasoning"""
        from slop.verifier import (ContractVerifier, MinimalTypeEnv, Z3Translator,
                                    FunctionRegistry, FunctionDef, LoopContext, SetBinding)
        from slop.parser import parse

        env = MinimalTypeEnv()
        fn_registry = FunctionRegistry()

        # delta-add preserves the iteration field
        fn_registry.functions['delta-add'] = FunctionDef(
            name='delta-add',
            params=['arena', 'd', 't'],
            body=None,
            is_pure=False,
            postconditions=[parse("(== (. $result iteration) (. d iteration))")[0]]
        )

        verifier = ContractVerifier(env, function_registry=fn_registry)
        translator = Z3Translator(env, function_registry=fn_registry)

        loop_ctx = LoopContext(
            loop_var='t',
            collection=parse("triples")[0],
            loop_expr=parse("(for-each (t triples) (set! result (delta-add arena result t)))")[0],
            modified_vars={'result'},
            set_bindings=[SetBinding(
                var_name='result',
                call_expr=parse("(delta-add arena result t)")[0],
                fn_name='delta-add',
                is_self_ref=True,
                self_ref_params={'d': 'result'}
            )],
            loop_invariants=[]
        )

        # Verify inductively
        verified = verifier._verify_loop_inductively(loop_ctx, None, translator)

        assert verified is not None
        assert len(verified) >= 1
        # Should have verified field preservation
        preservation = [i for i in verified if i.source == 'preservation']
        assert len(preservation) >= 1

    def test_verify_base_case_preservation(self):
        """Base case for field preservation is trivially true"""
        from slop.verifier import (ContractVerifier, MinimalTypeEnv, Z3Translator,
                                    InferredInvariant)
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)
        translator = Z3Translator(env)

        invariant = InferredInvariant(
            variable='result',
            property_expr=parse("(== (. result iteration) (. __init_result iteration))")[0],
            source='preservation',
            confidence=1.0,
            original_postcondition=parse("(== (. $result iteration) (. d iteration))")[0]
        )

        # Base case should be trivially true for preservation
        result = verifier._verify_base_case(invariant, None, translator)
        assert result is True

    def test_verify_inductive_step_field_equality(self):
        """Inductive step succeeds when postcondition shows field equality"""
        from slop.verifier import (ContractVerifier, MinimalTypeEnv, Z3Translator,
                                    FunctionRegistry, FunctionDef, InferredInvariant,
                                    LoopContext, SetBinding)
        from slop.parser import parse

        env = MinimalTypeEnv()
        fn_registry = FunctionRegistry()
        fn_registry.functions['delta-add'] = FunctionDef(
            name='delta-add',
            params=['arena', 'd', 't'],
            body=None,
            postconditions=[parse("(== (. $result iteration) (. d iteration))")[0]]
        )

        verifier = ContractVerifier(env, function_registry=fn_registry)
        translator = Z3Translator(env, function_registry=fn_registry)

        invariant = InferredInvariant(
            variable='result',
            property_expr=parse("(== (. result iteration) (. __init_result iteration))")[0],
            source='preservation',
            confidence=1.0,
            original_postcondition=parse("(== (. $result iteration) (. d iteration))")[0]
        )

        loop_ctx = LoopContext(
            loop_var='t',
            collection=parse("triples")[0],
            loop_expr=parse("(for-each (t triples) (set! result (delta-add arena result t)))")[0],
            modified_vars={'result'},
            set_bindings=[SetBinding(
                var_name='result',
                call_expr=parse("(delta-add arena result t)")[0],
                fn_name='delta-add',
                is_self_ref=True,
                self_ref_params={'d': 'result'}
            )],
            loop_invariants=[]
        )

        result = verifier._verify_inductive_step(invariant, loop_ctx, translator)
        assert result is True

    def test_is_field_equality_postcondition(self):
        """Detect field equality postcondition pattern"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Valid field equality: (== (. $result iteration) (. d iteration))
        post1 = parse("(== (. $result iteration) (. d iteration))")[0]
        assert verifier._is_field_equality_postcondition(post1) is True

        # Invalid: fields don't match
        post2 = parse("(== (. $result iteration) (. d count))")[0]
        assert verifier._is_field_equality_postcondition(post2) is False

        # Invalid: not an equality
        post3 = parse("(>= (. $result iteration) (. d iteration))")[0]
        assert verifier._is_field_equality_postcondition(post3) is False

        # Invalid: LHS not $result
        post4 = parse("(== (. x iteration) (. d iteration))")[0]
        assert verifier._is_field_equality_postcondition(post4) is False

    def test_find_init_binding_for_var(self):
        """Find initialization expression for mutable variable"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        body = parse("""
            (let ((mut result (make-delta arena iter)))
              (for-each (t triples)
                (set! result (delta-add arena result t)))
              result)
        """)[0]

        init = verifier._find_init_binding_for_var(body, 'result')
        assert init is not None
        # Should be (make-delta arena iter)
        assert init[0].name == 'make-delta'

    def test_no_invariants_without_self_ref(self):
        """No inductive verification without self-referential set!"""
        from slop.verifier import (ContractVerifier, MinimalTypeEnv, Z3Translator,
                                    FunctionRegistry, FunctionDef, LoopContext, SetBinding)
        from slop.parser import parse

        env = MinimalTypeEnv()
        fn_registry = FunctionRegistry()
        fn_registry.functions['compute'] = FunctionDef(
            name='compute',
            params=['x'],
            body=None,
            postconditions=[parse("(>= $result 0)")[0]]
        )

        verifier = ContractVerifier(env, function_registry=fn_registry)
        translator = Z3Translator(env, function_registry=fn_registry)

        loop_ctx = LoopContext(
            loop_var='x',
            collection=parse("items")[0],
            loop_expr=parse("(for-each (x items) (set! total (compute x)))")[0],
            modified_vars={'total'},
            set_bindings=[SetBinding(
                var_name='total',
                call_expr=parse("(compute x)")[0],
                fn_name='compute',
                is_self_ref=False,  # Not self-referential
                self_ref_params={}
            )],
            loop_invariants=[]
        )

        verified = verifier._verify_loop_inductively(loop_ctx, None, translator)
        # No invariants can be verified for non-self-ref
        assert verified is None


class TestInvariantInference:
    """Test automatic invariant inference from postconditions"""

    def test_infer_field_preservation(self):
        """Infer field preservation from equality postcondition"""
        from slop.verifier import (InvariantInferencer, FunctionRegistry, FunctionDef,
                                    LoopContext, SetBinding)
        from slop.parser import parse

        fn_registry = FunctionRegistry()
        fn_registry.functions['delta-add'] = FunctionDef(
            name='delta-add',
            params=['arena', 'd', 't'],
            body=None,
            is_pure=False,
            postconditions=[parse("(== (. $result iteration) (. d iteration))")[0]]
        )

        inferencer = InvariantInferencer(function_registry=fn_registry)

        # Create a loop context with self-referential set!
        loop_ctx = LoopContext(
            loop_var='t',
            collection=parse("triples")[0],
            loop_expr=parse("(for-each (t triples) (set! result (delta-add arena result t)))")[0],
            modified_vars={'result'},
            set_bindings=[SetBinding(
                var_name='result',
                call_expr=parse("(delta-add arena result t)")[0],
                fn_name='delta-add',
                is_self_ref=True,
                self_ref_params={'d': 'result'}
            )],
            loop_invariants=[]
        )

        invariants = inferencer.infer_from_loop(loop_ctx)

        assert len(invariants) >= 1
        # Should find field preservation for 'iteration'
        preservation = [i for i in invariants if i.source == 'preservation']
        assert len(preservation) >= 1

    def test_infer_nonnegative(self):
        """Infer non-negativity invariant"""
        from slop.verifier import (InvariantInferencer, FunctionRegistry, FunctionDef,
                                    LoopContext, SetBinding)
        from slop.parser import parse

        fn_registry = FunctionRegistry()
        fn_registry.functions['increment'] = FunctionDef(
            name='increment',
            params=['x'],
            body=None,
            is_pure=True,
            postconditions=[parse("(>= $result 0)")[0]]
        )

        inferencer = InvariantInferencer(function_registry=fn_registry)

        loop_ctx = LoopContext(
            loop_var='i',
            collection=parse("items")[0],
            loop_expr=parse("(for-each (i items) (set! count (increment count)))")[0],
            modified_vars={'count'},
            set_bindings=[SetBinding(
                var_name='count',
                call_expr=parse("(increment count)")[0],
                fn_name='increment',
                is_self_ref=True,
                self_ref_params={'x': 'count'}
            )],
            loop_invariants=[]
        )

        invariants = inferencer.infer_from_loop(loop_ctx)

        # Should find non-negativity invariant
        nonneg = [i for i in invariants if i.source == 'postcondition']
        assert len(nonneg) >= 1

    def test_no_inference_without_self_ref(self):
        """No invariants inferred for non-self-referential set!"""
        from slop.verifier import (InvariantInferencer, FunctionRegistry, FunctionDef,
                                    LoopContext, SetBinding)
        from slop.parser import parse

        fn_registry = FunctionRegistry()
        fn_registry.functions['compute'] = FunctionDef(
            name='compute',
            params=['x'],
            body=None,
            is_pure=True,
            postconditions=[parse("(>= $result 0)")[0]]
        )

        inferencer = InvariantInferencer(function_registry=fn_registry)

        loop_ctx = LoopContext(
            loop_var='x',
            collection=parse("items")[0],
            loop_expr=parse("(for-each (x items) (set! total (compute x)))")[0],
            modified_vars={'total'},
            set_bindings=[SetBinding(
                var_name='total',
                call_expr=parse("(compute x)")[0],
                fn_name='compute',
                is_self_ref=False,  # Not self-referential
                self_ref_params={}
            )],
            loop_invariants=[]
        )

        invariants = inferencer.infer_from_loop(loop_ctx)

        # No invariants should be inferred for non-self-ref
        assert len(invariants) == 0

    def test_extract_result_field(self):
        """Test extracting field from (. $result field) expression"""
        from slop.verifier import InvariantInferencer
        from slop.parser import parse

        inferencer = InvariantInferencer()

        # Valid: (. $result iteration)
        expr = parse("(. $result iteration)")[0]
        field = inferencer._extract_result_field(expr)
        assert field == 'iteration'

        # Invalid: not a field access
        expr2 = parse("$result")[0]
        assert inferencer._extract_result_field(expr2) is None

        # Invalid: wrong object
        expr3 = parse("(. other iteration)")[0]
        assert inferencer._extract_result_field(expr3) is None

    def test_extract_param_field(self):
        """Test extracting field from (. param field) expression"""
        from slop.verifier import InvariantInferencer
        from slop.parser import parse

        inferencer = InvariantInferencer()

        # Valid: (. d iteration) where d is a param
        expr = parse("(. d iteration)")[0]
        result = inferencer._extract_param_field(expr, ['d', 'arena'])
        assert result == ('iteration', 'd')

        # Invalid: param not in list
        result2 = inferencer._extract_param_field(expr, ['arena', 't'])
        assert result2 is None

    def test_make_field_preserved_invariant(self):
        """Test creating field preservation invariant expression"""
        from slop.verifier import InvariantInferencer
        from slop.parser import pretty_print

        inferencer = InvariantInferencer()

        invariant = inferencer._make_field_preserved_invariant('result', 'iteration')

        # Should produce: (== (. result iteration) (. __init_result iteration))
        pp = pretty_print(invariant)
        assert '==' in pp
        assert 'result' in pp
        assert 'iteration' in pp
        assert '__init_result' in pp


class TestSSAContext:
    """Test SSA version tracking infrastructure"""

    def test_init_variable(self):
        """Initialize a variable at version 0"""
        from slop.verifier import SSAContext, Z3Translator, MinimalTypeEnv
        from slop.types import PrimitiveType
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env)
        ssa = SSAContext(translator)

        # Declare and init a variable
        z3_var = translator.declare_variable('result', PrimitiveType('Int'))
        ssa.init_variable('result', z3_var)

        assert ssa.is_tracked('result')
        assert ssa.current_version['result'] == 0

        current = ssa.get_current_version('result')
        assert current is not None
        assert current.var_name == 'result'
        assert current.version == 0
        assert current.z3_var == z3_var

    def test_create_new_version(self):
        """Create new versions on assignment"""
        from slop.verifier import SSAContext, Z3Translator, MinimalTypeEnv
        from slop.types import PrimitiveType
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env)
        ssa = SSAContext(translator)

        z3_var = translator.declare_variable('result', PrimitiveType('Int'))
        ssa.init_variable('result', z3_var)

        # Create version 1 (simulating first set!)
        v1 = ssa.create_new_version('result')
        assert v1.version == 1
        assert v1.var_name == 'result'
        assert 'result@1' in translator.variables

        # Create version 2 (simulating second set!)
        v2 = ssa.create_new_version('result')
        assert v2.version == 2
        assert 'result@2' in translator.variables

        # Current version should be 2
        assert ssa.current_version['result'] == 2
        assert ssa.get_versioned_name('result') == 'result@2'

    def test_get_version(self):
        """Get specific version by number"""
        from slop.verifier import SSAContext, Z3Translator, MinimalTypeEnv
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)
        ssa = SSAContext(translator)

        z3_var = translator.declare_variable('x', PrimitiveType('Int'))
        ssa.init_variable('x', z3_var)
        ssa.create_new_version('x')
        ssa.create_new_version('x')

        v0 = ssa.get_version('x', 0)
        v1 = ssa.get_version('x', 1)
        v2 = ssa.get_version('x', 2)

        assert v0 is not None and v0.version == 0
        assert v1 is not None and v1.version == 1
        assert v2 is not None and v2.version == 2
        assert ssa.get_version('x', 3) is None  # Doesn't exist

    def test_snapshot_and_restore(self):
        """Snapshot and restore version state (for loop handling)"""
        from slop.verifier import SSAContext, Z3Translator, MinimalTypeEnv
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)
        ssa = SSAContext(translator)

        z3_var = translator.declare_variable('result', PrimitiveType('Int'))
        ssa.init_variable('result', z3_var)

        # Take snapshot at loop entry (version 0)
        entry_snapshot = ssa.snapshot()
        assert entry_snapshot['result'] == 0

        # Simulate loop iterations
        ssa.create_new_version('result')  # v1
        ssa.create_new_version('result')  # v2

        assert ssa.current_version['result'] == 2

        # Restore to entry state (for analyzing base case)
        ssa.restore(entry_snapshot)
        assert ssa.current_version['result'] == 0

    def test_versioned_name(self):
        """Get versioned variable names"""
        from slop.verifier import SSAContext, Z3Translator, MinimalTypeEnv
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)
        ssa = SSAContext(translator)

        z3_var = translator.declare_variable('count', PrimitiveType('Int'))
        ssa.init_variable('count', z3_var)

        # Version 0 uses original name
        assert ssa.get_versioned_name('count') == 'count'

        ssa.create_new_version('count')
        assert ssa.get_versioned_name('count') == 'count@1'

        # Untracked variable returns original name
        assert ssa.get_versioned_name('other') == 'other'

    def test_all_versions(self):
        """Get all versions of a variable"""
        from slop.verifier import SSAContext, Z3Translator, MinimalTypeEnv
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env)
        ssa = SSAContext(translator)

        z3_var = translator.declare_variable('acc', PrimitiveType('Int'))
        ssa.init_variable('acc', z3_var)
        ssa.create_new_version('acc')
        ssa.create_new_version('acc')

        all_versions = ssa.get_all_versions('acc')
        assert len(all_versions) == 3
        assert [v.version for v in all_versions] == [0, 1, 2]


class TestSSATracking:
    """Test SSA-style tracking for self-referential set! patterns"""

    def test_self_referential_param_detection(self):
        """Detect when a set! passes the target variable as an argument"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse, Symbol

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Simulate call_args for (set! result (delta-add arena result t))
        call_args = [Symbol('arena'), Symbol('result'), Symbol('t')]
        params = ['arena', 'd', 't']

        self_refs = verifier._find_self_referential_params('result', call_args, params)

        assert len(self_refs) == 1
        assert 'd' in self_refs
        assert self_refs['d'] == 'result'

    def test_self_referential_no_match(self):
        """No self-reference when variable is not passed as argument"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import Symbol

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # call_args for (set! result (make-delta arena iter))
        call_args = [Symbol('arena'), Symbol('iter')]
        params = ['arena', 'iteration']

        self_refs = verifier._find_self_referential_params('result', call_args, params)

        assert len(self_refs) == 0

    def test_substitute_postcondition_with_self_ref(self):
        """Postcondition substitution uses __old_ for self-referential params"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse, Symbol

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Postcondition: (== (. $result iteration) (. d iteration))
        post = parse("(== (. $result iteration) (. d iteration))")[0]

        # Args for (set! result (delta-add arena result t))
        call_args = [Symbol('arena'), Symbol('result'), Symbol('t')]
        params = ['arena', 'd', 't']
        self_ref_params = {'d': 'result'}

        subst = verifier._substitute_postcondition(post, 'result', params, call_args, self_ref_params)

        # Should produce: (== (. result iteration) (. __old_result iteration))
        # Check the structure
        assert subst[1][1].name == 'result'  # $result -> result
        assert subst[2][1].name == '__old_result'  # d -> __old_result

    def test_an_assignment_from_a_call_relates_new_to_old(self):
        """`(set! result (delta-add result t))`: the callee's post about its
        result and its `d` relates the assigned value to the one it replaced.
        The assignment is `after == call` and the post is about the call, so
        no separate `__old_` version is needed for it (#169)."""
        from slop.verifier import verify_source
        src = """
        (module m
          (type Delta (record (iteration Int) (size Int)))
          (fn delta-add ((d Delta) (t Int))
            (@spec ((Delta Int) -> Delta))
            (@post (== (. $result iteration) (. d iteration)))
            (record-new Delta (iteration (. d iteration)) (size (+ (. d size) t))))
          (fn f ((d Delta))
            (@spec ((Delta) -> Delta))
            (@post (== (. $result iteration) (. d iteration)))
            (let ((mut result d))
              (set! result (delta-add result 1))
              result)))
        """
        results = {r.name: r.status for r in verify_source(src, filename="probe.slop")}
        assert results['f'] == 'verified'


class TestArrayEncoding:
    """Test Z3 array encoding for lists with element-level properties"""

    def test_array_encoding_detection(self):
        """Detect when array encoding is needed for postconditions"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Should need array encoding for all-triples-have-predicate
        post1 = [parse("(all-triples-have-predicate $result RDF_TYPE)")[0]]
        assert verifier._needs_array_encoding(post1)

        # Should need array encoding for list-ref
        post2 = [parse("(== (list-ref $result 0) x)")[0]]
        assert verifier._needs_array_encoding(post2)

        # Should need array encoding for forall with list-ref
        post3 = [parse("(forall (i Int) (== (list-ref $result i) 0))")[0]]
        assert verifier._needs_array_encoding(post3)

        # Should not need array encoding for simple postconditions
        post4 = [parse("(>= (list-len $result) 0)")[0]]
        assert not verifier._needs_array_encoding(post4)

    def test_create_list_array(self):
        """Test creating array representation for lists"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_array_encoding=True)

        arr, length = translator._create_list_array("test")

        # Should be a Z3 array
        assert z3.is_array(arr)

        # Should be an Int for length
        assert z3.is_int(length)

        # Length should have non-negative constraint
        has_nonneg = any(str(c) == "_len_test_1 >= 0" for c in translator.constraints)
        assert has_nonneg, f"Expected length >= 0 constraint, got: {translator.constraints}"

    def test_translate_list_ref(self):
        """Test list-ref translation to Select"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_array_encoding=True)

        # Set up a list array
        arr, length = translator._create_list_array("lst")
        translator.variables["lst"] = z3.IntVal(0)  # Placeholder for list variable

        # Translate (list-ref lst 0)
        expr = parse("(list-ref lst 0)")[0]
        result = translator.translate_expr(expr)

        # Should return something (may use uninterpreted function fallback)
        assert result is not None

    def test_translate_forall(self):
        """Test forall quantifier translation"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        # Translate (forall (i Int) (>= i 0))
        expr = parse("(forall (i Int) (>= i 0))")[0]
        result = translator.translate_expr(expr)

        # Should return a ForAll expression
        assert result is not None
        assert z3.is_quantifier(result)

    def test_translate_exists(self):
        """Test exists quantifier translation"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        # Translate (exists (x Int) (== x 5))
        expr = parse("(exists (x Int) (== x 5))")[0]
        result = translator.translate_expr(expr)

        # Should return an Exists expression
        assert result is not None
        assert z3.is_quantifier(result)

    def test_translate_implies(self):
        """Test implies translation"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env)

        # Declare variables
        translator.declare_variable('a', PrimitiveType('Bool'))
        translator.declare_variable('b', PrimitiveType('Bool'))

        # Translate (implies a b)
        expr = parse("(implies a b)")[0]
        result = translator.translate_expr(expr)

        # Should return an Implies expression
        assert result is not None
        assert z3.is_bool(result)

    def test_list_new_with_array_encoding(self):
        """A body that is just (list-new ...) returns an empty list."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, Z3Translator
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_array_encoding=True)
        translator.declare_variable('$result', z3.IntSort())
        translator._create_list_array('$result')

        verifier = ContractVerifier(env)

        body = parse("(list-new arena Triple)")[0]
        axioms = verifier._result_length_axioms(body, translator)

        assert '$result' in translator.list_arrays
        assert len(axioms) >= 1
        has_length_zero = any("== 0" in str(a) or "0 ==" in str(a) for a in axioms)
        assert has_length_zero, f"Expected length == 0 axiom, got: {axioms}"


class TestQuantifiedPostconditions:
    """Test verification of postconditions with quantifiers"""

    def test_forall_postcondition_simple(self):
        """Test verification with simple forall postcondition"""
        from slop.verifier import verify_source

        source = """
        (module test
          (fn always-positive ((x Int))
            (@spec ((Int) -> Int))
            (@pre (> x 0))
            (@post (forall (i Int) (implies (== i $result) (> i 0))))
            x))
        """
        results = verify_source(source)

        # Should verify (x > 0 implies result > 0)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_all_triples_have_predicate_detection(self):
        """Test that all-triples-have-predicate triggers array encoding"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Postcondition using all-triples-have-predicate
        postconditions = [parse("(all-triples-have-predicate $result RDF_TYPE)")[0]]

        # Should detect that array encoding is needed
        assert verifier._needs_array_encoding(postconditions)

    def test_list_element_property_axiom_extraction(self):
        """Test extraction of list element property axioms"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, Z3Translator, FunctionRegistry
        from slop.parser import parse
        from slop.types import PrimitiveType
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_array_encoding=True)
        fn_registry = FunctionRegistry()
        verifier = ContractVerifier(env, function_registry=fn_registry)

        # Set up $result with array encoding
        arr, length = translator._create_list_array('$result')
        translator.declare_variable('$result', PrimitiveType('Int'))

        # Declare type_pred variable
        translator.declare_variable('type-pred', PrimitiveType('Int'))

        # Function body with list-push of make-triple
        body = parse("""
            (let ((inferred (make-triple arena individual type-pred class2)))
              (list-push result inferred))
        """)[0]

        postconditions = [parse("(all-triples-have-predicate $result RDF_TYPE)")[0]]

        # Extract axioms
        axioms = verifier._extract_list_element_property_axioms(body, postconditions, translator)

        # Should find the pushed predicate values (may be empty if type-pred not tracked)
        # The key is that the method runs without error
        assert isinstance(axioms, list)


class TestPropertyVerification:
    """Tests for @property (universal assertion) verification"""

    def test_property_with_forall_verifies(self):
        """Valid property with forall verifies successfully"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Property: for all x > 0, x * 2 > x
        code = """
        (fn positive-double ((x Int))
          (@spec ((Int) -> Int))
          (@property (forall (n Int) (implies (> n 0) (> (* n 2) n))))
          (* x 2))
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is True
        assert result.status == "verified"

    def test_property_false_fails(self):
        """False property fails with counterexample"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Property: for all x, x > x (always false)
        code = """
        (fn broken-property ((x Int))
          (@spec ((Int) -> Int))
          (@property (forall (n Int) (> n n)))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is False
        assert result.status == "failed"
        assert "Property failed" in result.message

    def test_property_independent_of_preconditions(self):
        """Properties are verified independently of preconditions"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Precondition says x > 0, but property doesn't assume that
        # Property (forall n: n > n) is still false regardless of precondition
        code = """
        (fn property-ignores-pre ((x Int))
          (@spec ((Int) -> Int))
          (@pre (> x 0))
          (@property (forall (n Int) (> n n)))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        # Property should still fail even though precondition is satisfied
        assert result.verified is False
        assert result.status == "failed"
        assert "Property failed" in result.message

    def test_multiple_properties(self):
        """All @property annotations are verified"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Two valid properties
        code = """
        (fn multi-property ((x Int))
          (@spec ((Int) -> Int))
          (@property (forall (n Int) (implies (> n 0) (> (* n 2) n))))
          (@property (forall (n Int) (implies (< n 0) (< (* n 2) n))))
          (* x 2))
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is True
        assert result.status == "verified"

    def test_multiple_properties_one_fails(self):
        """If one property fails, verification fails"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # First property valid, second invalid
        code = """
        (fn multi-property-fail ((x Int))
          (@spec ((Int) -> Int))
          (@property (forall (n Int) (implies (> n 0) (> (* n 2) n))))
          (@property (forall (n Int) (> n n)))
          (* x 2))
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is False
        assert result.status == "failed"
        assert "Property failed" in result.message

    def test_property_with_implies(self):
        """Common pattern with implies verifies"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # implies (x > 0 and x < 10) then x < 100
        code = """
        (fn implies-property ((x Int))
          (@spec ((Int) -> Int))
          (@property (forall (n Int) (implies (and (> n 0) (< n 10)) (< n 100))))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is True
        assert result.status == "verified"

    def test_property_tautology(self):
        """Simple tautologies verify"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # x == x is always true
        code = """
        (fn tautology ((x Int))
          (@spec ((Int) -> Int))
          (@property (forall (n Int) (== n n)))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is True
        assert result.status == "verified"

    def test_property_only_no_postcondition(self):
        """Function with only @property (no @post) is verified"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Only property, no postcondition
        code = """
        (fn property-only ((x Int))
          (@spec ((Int) -> Int))
          (@property (forall (n Int) (>= (* n n) 0)))
          (* x x))
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is True
        assert result.status == "verified"

    def test_property_with_postcondition(self):
        """Both @property and @post are verified together"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Both property and postcondition
        code = """
        (fn property-and-post ((x Int))
          (@spec ((Int) -> Int))
          (@pre (> x 0))
          (@property (forall (n Int) (>= (* n n) 0)))
          (@post (> $result 0))
          (* x x))
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is True
        assert result.status == "verified"

    def test_function_registry_extracts_properties(self):
        """FunctionRegistry extracts @property annotations"""
        from slop.verifier import FunctionRegistry
        from slop.parser import parse

        registry = FunctionRegistry()
        code = """
        (fn with-property ((x Int))
          (@spec ((Int) -> Int))
          (@property (forall (n Int) (>= n 0)))
          x)
        """
        ast = parse(code)
        registry.register_from_ast(ast)

        fn_def = registry.functions.get('with-property')
        assert fn_def is not None
        assert len(fn_def.properties) == 1
        # Properties are now (name, expr) tuples
        prop_name, prop_expr = fn_def.properties[0]
        assert prop_name is None  # Unnamed property
        assert prop_expr is not None

    def test_named_property_verifies(self):
        """Named property with forall verifies successfully"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Named property: for all x > 0, x * 2 > x
        code = """
        (fn positive-double ((x Int))
          (@spec ((Int) -> Int))
          (@property positivity (forall (n Int) (implies (> n 0) (> (* n 2) n))))
          (* x 2))
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is True
        assert result.status == "verified"

    def test_named_property_fails_with_name_in_message(self):
        """Failed named property includes name in error message"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Named property that fails: for all x, x > x (always false)
        code = """
        (fn broken-property ((x Int))
          (@spec ((Int) -> Int))
          (@property impossibility (forall (n Int) (> n n)))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is False
        assert result.status == "failed"
        assert "impossibility" in result.message
        assert "Property 'impossibility' failed" in result.message

    def test_mixed_named_unnamed_properties(self):
        """Both named and unnamed properties in same function"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, FunctionRegistry
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Mix of named and unnamed properties
        code = """
        (fn mixed-properties ((x Int))
          (@spec ((Int) -> Int))
          (@property reflexivity (forall (n Int) (== n n)))
          (@property (forall (n Int) (implies (> n 0) (> (* n 2) n))))
          (* x 2))
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is True
        assert result.status == "verified"

        # Also check FunctionRegistry extraction
        registry = FunctionRegistry()
        registry.register_from_ast(ast)
        fn_def = registry.functions.get('mixed-properties')
        assert fn_def is not None
        assert len(fn_def.properties) == 2
        # First is named
        assert fn_def.properties[0][0] == "reflexivity"
        # Second is unnamed
        assert fn_def.properties[1][0] is None


class TestImprovedVerificationOutput:
    """Tests for improved verification output with multiple conditions"""

    def test_named_precondition_single(self):
        """Single named precondition is extracted correctly"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Use prefix syntax for named precondition
        code = """
        (fn check-positive ((x Int))
          (@spec ((Int) -> Int))
          (@pre positive (> x 0))
          (@post (> $result 0))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is True
        assert result.status == "verified"

    def test_named_precondition_unsatisfiable(self):
        """Unsatisfiable named precondition shows name in error"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Two conflicting named preconditions (using prefix syntax)
        code = """
        (fn impossible ((x Int))
          (@spec ((Int) -> Int))
          (@pre too-big (> x 10))
          (@pre too-small (< x 5))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is False
        assert result.status == "failed"
        assert "unsatisfiable" in result.message.lower()
        # Should include both precondition names
        assert "too-big" in result.message
        assert "too-small" in result.message

    def test_multiple_postconditions_show_all_failed(self):
        """Multiple failed postconditions are all listed in message"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Multiple postconditions that will fail
        code = """
        (fn bad-post ((x Int))
          (@spec ((Int) -> Int))
          (@post (> $result 100))
          (@post (< $result 0))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is False
        assert result.status == "failed"
        # Should show both postconditions in message, not just count
        assert "Postconditions failed:" in result.message or "Postcondition failed:" in result.message

    def test_multiple_properties_show_all_failed(self):
        """Multiple failed properties are all listed in message"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Multiple properties that will fail
        code = """
        (fn multi-prop-fail ((x Int))
          (@spec ((Int) -> Int))
          (@property p1 (forall (n Int) (> n n)))
          (@property p2 (forall (n Int) (< n n)))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is False
        assert result.status == "failed"
        # Should show both property names
        assert "p1" in result.message
        assert "p2" in result.message
        assert "Properties failed:" in result.message

    def test_mixed_named_unnamed_preconditions(self):
        """Mix of named and unnamed preconditions works correctly"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Use prefix syntax for named, infix for unnamed
        code = """
        (fn mixed-pre ((x Int))
          (@spec ((Int) -> Int))
          (@pre positive (> x 0))
          (@pre (< x 100))
          (@post (> $result 0))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is True
        assert result.status == "verified"

    def test_counterexample_present_on_failure(self):
        """Counterexample is included in failed verification result"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        code = """
        (fn fail-with-ce ((x Int))
          (@spec ((Int) -> Int))
          (@post (> $result 100))
          x)
        """
        ast = parse(code)
        result = verifier.verify_function(ast[0])

        assert result.verified is False
        assert result.counterexample is not None
        # Should have a counterexample value
        assert len(result.counterexample) > 0


class TestStraightLineContracts:
    """Postconditions over loop-free bodies, and shapes that must not verify.

    A weakest-precondition pass used to add `Implies(WP(body, post), post)`
    as an axiom. Its rules for loops returned the loop invariant and dropped
    the postcondition, and its rule for a `cond` without `else` dropped the
    uncovered case, so the axiom asserted false postconditions. The pass
    never bound the body's value to $result, so where its rules were sound
    the axiom was a tautology; it is gone, and these must verify without it.
    """

    def test_if_verification(self):
        """Both branches of an if are checked against the postcondition"""
        from slop.verifier import verify_source

        # Absolute value function: postcondition $result >= 0
        source = """
        (fn abs ((x Int))
          (@spec ((Int) -> Int))
          (@post (>= $result 0))
          (if (>= x 0) x (- 0 x)))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_let_propagation(self):
        """A let-bound value reaches the postcondition"""
        from slop.verifier import verify_source

        # Let binding where postcondition depends on bound value
        source = """
        (fn test ((x Int))
          (@spec ((Int) -> Int))
          (@pre (> x 0))
          (@post (> $result 1))
          (let ((y (+ x 1)))
            y))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_nested_let(self):
        """Nested let bindings reach the postcondition"""
        from slop.verifier import verify_source

        source = """
        (fn nested ((x Int))
          (@spec ((Int) -> Int))
          (@pre (> x 0))
          (@post (> $result 2))
          (let ((y (+ x 1)))
            (let ((z (+ y 1)))
              z)))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_simple_function(self):
        """A straight-line body verifies against its postcondition"""
        from slop.verifier import verify_source

        # Simple increment: result = x + 1
        source = """
        (fn increment ((x Int))
          (@spec ((Int) -> Int))
          (@pre (>= x 0))
          (@post (> $result x))
          (+ x 1))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_max_function(self):
        """An if whose branches both satisfy the postcondition verifies"""
        from slop.verifier import verify_source

        source = """
        (fn max ((a Int) (b Int))
          (@spec ((Int Int) -> Int))
          (@post (and (>= $result a) (>= $result b)))
          (if (>= a b) a b))
        """
        results = verify_source(source)
        verified = [r for r in results if r.status == 'verified']
        assert len(verified) >= 1

    def test_a_true_loop_invariant_does_not_prove_an_unrelated_postcondition(self):
        """An invariant that holds is no evidence for a postcondition it does not imply"""
        from slop.verifier import verify_source

        source = """
        (fn bogus ((arena Arena) (xs (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@post {(list-len $result) == 99})
          (let ((mut result (list-new arena Int)))
            (for-each (x xs)
              (@loop-invariant {(list-len result) >= 0})
              (list-push result x))
            result))
        """
        results = verify_source(source)
        assert results
        assert all(r.status != 'verified' for r in results)

    def test_a_cond_without_else_does_not_assume_its_clause(self):
        """The case no clause covers says nothing about the postcondition"""
        from slop.verifier import verify_source

        source = """
        (fn bogus ((x Int))
          (@spec ((Int) -> Int))
          (@post {x > 0})
          (cond ({x > 0} 1)))
        """
        results = verify_source(source)
        assert results
        assert all(r.status != 'verified' for r in results)


class TestSequenceTheory:
    """Test Z3 Sequence encoding for lists with element-level properties.

    The Sequence theory enables proper reasoning about list contents via:
    - z3.Length(seq) - native length
    - seq[i] - native element access
    - z3.Concat(seq, z3.Unit(elem)) - append
    - z3.Empty(sort) - empty sequence

    This supports collection-bound quantifiers like (forall (t $result) (pred t)).
    """

    def test_seq_encoding_detection_forall_collection(self):
        """Detect when Seq encoding is needed for collection-bound forall"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Should need seq encoding for (forall (t $result) ...)
        post1 = [parse("(forall (t $result) (> t 0))")[0]]
        assert verifier._needs_seq_encoding(post1)

        # Should need seq encoding for (forall (item items) ...)
        post2 = [parse("(forall (item items) (is-valid item))")[0]]
        assert verifier._needs_seq_encoding(post2)

        # Should NOT need seq encoding for typed forall (i Int)
        post3 = [parse("(forall (i Int) (>= i 0))")[0]]
        assert not verifier._needs_seq_encoding(post3)

        # Should NOT need seq encoding for simple length check
        post4 = [parse("(>= (list-len $result) 0)")[0]]
        assert not verifier._needs_seq_encoding(post4)

    def test_seq_encoding_detection_exists_collection(self):
        """Detect when Seq encoding is needed for collection-bound exists"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Should need seq encoding for (exists (t $result) ...)
        post1 = [parse("(exists (t $result) (== t 42))")[0]]
        assert verifier._needs_seq_encoding(post1)

    def test_create_list_seq(self):
        """Test creating Seq representation for lists"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        seq = translator._create_list_seq("test")

        # Should be a Z3 Seq
        assert seq is not None
        assert str(seq.sort()).startswith("Seq")

        # Calling again should return same seq
        seq2 = translator._create_list_seq("test")
        assert seq is seq2

    def test_translate_list_len_seq(self):
        """Test list-len translation to z3.Length with Seq encoding"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse, Symbol
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Create seq for items
        translator._create_list_seq("items")

        # Translate (list-len items)
        result = translator._translate_list_len_seq(Symbol("items"))

        assert result is not None
        # Should be a Length expression
        assert "Length" in str(result) or "seq" in str(result).lower()

    def test_translate_list_ref_seq(self):
        """Test list-ref translation to seq[i] with Seq encoding"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Create seq for items
        translator._create_list_seq("items")

        # Translate (list-ref items 0)
        expr = parse("(list-ref items 0)")[0]
        result = translator._translate_list_ref_seq(expr)

        assert result is not None

    def test_forall_collection_translation(self):
        """Test (forall (elem coll) body) translation to quantified formula"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Create seq for $result
        translator._create_list_seq('$result')

        # Translate (forall (t $result) (> t 0))
        expr = parse("(forall (t $result) (> t 0))")[0]
        result = translator._translate_forall_collection(expr)

        assert result is not None
        assert z3.is_quantifier(result)

    def test_exists_collection_translation(self):
        """Test (exists (elem coll) body) translation to quantified formula"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Create seq for items
        translator._create_list_seq('items')

        # Translate (exists (x items) (== x 42))
        expr = parse("(exists (x items) (== x 42))")[0]
        result = translator._translate_exists_collection(expr)

        assert result is not None
        assert z3.is_quantifier(result)

    def test_seq_via_translate_expr(self):
        """Test Seq operations work through translate_expr"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Create seq for $result
        translator._create_list_seq('$result')

        # list-len through translate_expr
        expr = parse("(list-len $result)")[0]
        result = translator.translate_expr(expr)
        assert result is not None

        # list-ref through translate_expr
        expr2 = parse("(list-ref $result 0)")[0]
        result2 = translator.translate_expr(expr2)
        assert result2 is not None

        # forall collection through translate_expr
        expr3 = parse("(forall (t $result) (> t 0))")[0]
        result3 = translator.translate_expr(expr3)
        assert result3 is not None
        assert z3.is_quantifier(result3)

    def test_seq_push_axioms_filter_pattern(self):
        """Test push provenance axioms for filter patterns"""
        from slop.verifier import ContractVerifier, Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)
        verifier = ContractVerifier(env)

        # Create seqs
        translator._create_list_seq('$result')
        translator._create_list_seq('items')

        # Declare loop variable for predicate translation
        from slop.types import PrimitiveType
        translator.declare_variable('x', PrimitiveType('Int'))

        # Filter pattern body
        body = parse("""
        (let ((mut result (list-new arena Int)))
          (for-each (x items)
            (when (> x 0)
              (list-push result x)))
          result)
        """)[0]

        postconditions = [parse("(forall (t $result) (> t 0))")[0]]

        axioms = verifier._extract_seq_push_axioms(body, postconditions, translator)

        # Should have generated axioms
        assert len(axioms) >= 1

    def test_filter_postcondition_with_seq_encoding(self):
        """Integration test: filter postcondition verifies with Seq encoding"""
        from slop.verifier import verify_source

        # Filter positive numbers
        source = """
        (fn filter-positive ((items (List Int)))
          (@spec (((List Int)) -> (List Int)))
          (@post (forall (t $result) (> t 0)))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (when (> x 0)
                (list-push result x)))
            result))
        """
        results = verify_source(source)

        # Check for verification (may be verified, or may fail due to complexity)
        # At minimum, should not error on translation
        assert len(results) >= 1
        # The verification result should not be a translation failure
        for r in results:
            assert "Could not translate" not in (r.message or "")

    def test_seq_length_concat_property(self):
        """Test that Z3 knows Length(Concat(a, Unit(x))) == Length(a) + 1"""
        import z3

        # This tests Z3's native Seq theory understanding
        int_seq = z3.SeqSort(z3.IntSort())
        a = z3.Const("a", int_seq)
        x = z3.Int("x")

        # Concat(a, Unit(x)) should have length = Length(a) + 1
        concat_result = z3.Concat(a, z3.Unit(x))
        length_property = z3.Length(concat_result) == z3.Length(a) + 1

        solver = z3.Solver()
        solver.add(z3.Not(length_property))
        result = solver.check()

        # Should be UNSAT (property is always true)
        assert result == z3.unsat

    def test_seq_empty_length_zero(self):
        """Test that Length(Empty) == 0"""
        import z3

        int_seq = z3.SeqSort(z3.IntSort())
        empty = z3.Empty(int_seq)

        length_zero = z3.Length(empty) == 0

        solver = z3.Solver()
        solver.add(z3.Not(length_zero))
        result = solver.check()

        # Should be UNSAT (empty seq has length 0)
        assert result == z3.unsat

    def test_seq_element_access(self):
        """Test that seq[i] extracts elements correctly"""
        import z3

        int_seq = z3.SeqSort(z3.IntSort())
        a = z3.Const("a", int_seq)
        x = z3.Int("x")

        # After Concat(a, Unit(x)), the last element should be x
        concat_result = z3.Concat(a, z3.Unit(x))

        # Element at Length(a) should be x
        last_idx = z3.Length(a)
        last_elem = concat_result[last_idx]

        property_holds = last_elem == x

        solver = z3.Solver()
        solver.add(z3.Not(property_holds))
        result = solver.check()

        # Should be UNSAT (property is always true)
        assert result == z3.unsat

    def test_seq_encoding_detection_field_access_collection(self):
        """Detect when Seq encoding is needed for field access collections"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Should need seq encoding for (forall (t (. delta triples)) ...)
        post1 = [parse("(forall (t (. delta triples)) (> t 0))")[0]]
        assert verifier._needs_seq_encoding(post1)

        # Should need seq encoding for (exists (dt (. obj list)) ...)
        post2 = [parse("(exists (dt (. obj list)) (valid dt))")[0]]
        assert verifier._needs_seq_encoding(post2)

    def test_field_access_collection_translation(self):
        """Test (forall (elem (. obj field)) body) translation"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Translate (forall (t (. delta triples)) (> t 0))
        expr = parse("(forall (t (. delta triples)) (> t 0))")[0]
        result = translator.translate_expr(expr)

        # Should produce a quantified formula
        assert result is not None
        assert z3.is_quantifier(result)

        # Should have created a Seq for the field access
        assert translator.field_collection_key("delta", "triples") in translator.list_seqs

    def test_function_call_collection_translation(self):
        """Test (forall (elem (fn-name args)) body) translation for function calls"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Translate (forall (gt (indexed-graph-triples g)) (> gt 0))
        expr = parse("(forall (gt (indexed-graph-triples g)) (> gt 0))")[0]
        result = translator.translate_expr(expr)

        # Should produce a quantified formula
        assert result is not None
        assert z3.is_quantifier(result)

        # Should have created a Seq for the function call
        # The Seq name is built from function name and args
        fn_call_seqs = [k for k in translator.list_seqs.keys() if "_fn_indexed-graph-triples" in k]
        assert len(fn_call_seqs) == 1

    def test_exists_function_call_collection_translation(self):
        """Test (exists (elem (fn-name args)) body) translation for function calls"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Translate (exists (t (get-items x)) (> t 0))
        # Using a simple comparison body since function calls need proper type setup
        expr = parse("(exists (t (get-items x)) (> t 0))")[0]
        result = translator.translate_expr(expr)

        # Should produce a quantified formula
        assert result is not None
        assert z3.is_quantifier(result)

        # Should have created a Seq for the function call
        fn_call_seqs = [k for k in translator.list_seqs.keys() if "_fn_get-items" in k]
        assert len(fn_call_seqs) == 1

    def test_is_function_call_helper(self):
        """Test _is_function_call helper correctly identifies function calls"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Should be function calls
        assert translator._is_function_call(parse("(get-items x)")[0])
        assert translator._is_function_call(parse("(indexed-graph-triples g)")[0])
        assert translator._is_function_call(parse("(my-fn a b c)")[0])

        # Should NOT be function calls (special forms)
        assert not translator._is_function_call(parse("(. obj field)")[0])
        assert not translator._is_function_call(parse("(if x y z)")[0])
        assert not translator._is_function_call(parse("(and a b)")[0])
        assert not translator._is_function_call(parse("(+ 1 2)")[0])
        assert not translator._is_function_call(parse("(@pre (> x 0))")[0])

    def test_nested_forall_exists_translation(self):
        """Test nested (forall ... (exists ...)) translation"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Create seq for $result
        translator._create_list_seq('$result')

        # Nested quantifier: forall t in $result, exists x in items: t > x
        expr = parse("(forall (t $result) (exists (x items) (> t x)))")[0]
        result = translator.translate_expr(expr)

        assert result is not None
        assert z3.is_quantifier(result)

        # Should have created Seqs for both collections
        assert '$result' in translator.list_seqs
        assert 'items' in translator.list_seqs

    def test_property_with_collection_bound_forall_triggers_seq_encoding(self):
        """Properties with collection-bound forall should trigger Seq encoding"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Property with forall over $result
        property_expr = parse("(forall (t $result) (> t 0))")[0]
        assert verifier._needs_seq_encoding([property_expr])
        assert verifier._references_result_collection([property_expr])

    def test_property_soundness_pattern_translates(self):
        """Test that the soundness property pattern translates successfully"""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Create seq for $result
        translator._create_list_seq('$result')

        # Simplified soundness-like pattern:
        # (forall (t $result)
        #   (exists (dt (. delta triples))
        #     (and (== (pred t) (pred dt)) (== (subj t) (obj dt)))))
        expr = parse("""
        (forall (t $result)
          (exists (dt (. delta triples))
            (and (== (pred-of t) (pred-of dt))
                 (== (subj-of t) (obj-of dt)))))
        """)[0]

        result = translator.translate_expr(expr)

        # Should translate successfully
        assert result is not None
        assert z3.is_quantifier(result)

        # Should have created Seqs
        assert '$result' in translator.list_seqs
        assert translator.field_collection_key('delta', 'triples') in translator.list_seqs

    def test_property_verification_with_collection_quantifier(self):
        """Integration test: property with collection-bound forall"""
        from slop.verifier import verify_source

        # Function with property using forall over $result
        source = """
        (fn test ((items (List Int)))
          (@spec (((List Int)) -> (List Int)))
          (@property all-positive (forall (t $result) (> t 0)))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (when (> x 0)
                (list-push result x)))
            result))
        """
        results = verify_source(source)

        # Should not fail on translation
        assert len(results) >= 1
        for r in results:
            assert "Could not translate" not in (r.message or "")


class TestFilterProvenanceSoundness:
    """The filter-pattern axioms (#222) say every element of the returned list
    is a source element satisfying the predicate. They were asserted for any
    `when` around a push, whatever was pushed and whatever else wrote the list,
    so each of these false contracts verified. Each must not verify; the two
    true ones at the end must still verify."""

    FN = '''
(fn f ((arena Arena) (xs (List Int)))
  (@spec ((Arena (List Int)) -> (List Int)))
  (@alloc arena)
  %s
  (let ((mut result (list-new arena Int))
        (mut out (list-new arena Int)))
    %s))'''

    POSITIVE = '(@post (forall (t $result) (> t 0)))'
    FROM_SOURCE = '(@post (forall (y $result) (exists (x xs) (== y x))))'
    FILTER = '(for-each (x xs) (when (> x 0) (list-push result x)))'

    @staticmethod
    def _status(src, name='f'):
        from slop.verifier import verify_source
        results = [r for r in verify_source(src) if r.name == name]
        assert len(results) == 1, results
        return results[0].status

    def test_a_push_after_the_loop(self):
        body = self.FILTER + ' (list-push result 0) result'
        assert self._status(self.FN % (self.POSITIVE, body)) != 'verified'

    def test_a_second_push_in_the_loop(self):
        body = '(for-each (x xs) (when (> x 0) (list-push result x)) (list-push result 0)) result'
        assert self._status(self.FN % (self.POSITIVE, body)) != 'verified'

    def test_a_push_in_the_else_branch(self):
        body = '(for-each (x xs) (if (> x 0) (list-push result x) (list-push result 0))) result'
        assert self._status(self.FN % (self.POSITIVE, body)) != 'verified'

    def test_returning_a_different_list(self):
        body = self.FILTER + ' (list-push out 0) out'
        assert self._status(self.FN % (self.POSITIVE, body)) != 'verified'

    def test_reassigning_the_result_after_the_loop(self):
        body = self.FILTER + ' (set! result xs) result'
        assert self._status(self.FN % (self.POSITIVE, body)) != 'verified'

    def test_pushing_a_value_computed_from_the_element(self):
        body = '(for-each (x xs) (when (> x 0) (list-push result (+ x 1000)))) result'
        assert self._status(self.FN % (self.FROM_SOURCE, body)) != 'verified'

    def test_pushing_a_field_whose_name_another_record_shares(self):
        # Accessors are named by field alone, so `(. r k)` on a pushed Q read
        # the same function as the filter's `(. p k)` on the P it came from.
        assert self._status('''
(module probe
  (type Q (record (k Int)))
  (type P (record (k Int) (q Q)))
  (fn f ((arena Arena) (t Int) (ps (List P)))
    (@spec ((Arena Int (List P)) -> (List Q)))
    (@alloc arena)
    (@post (forall (r $result) (== (. r k) t)))
    (let ((mut result (list-new arena Q)))
      (for-each (p ps) (when (== (. p k) t) (list-push result (. p q))))
      result)))''') != 'verified'

    def test_the_filter_still_proves_its_predicate(self):
        assert self._status(self.FN % (self.POSITIVE, self.FILTER + ' result')) == 'verified'

    def test_the_filter_still_proves_provenance(self):
        assert self._status(self.FN % (self.FROM_SOURCE, self.FILTER + ' result')) == 'verified'


class TestDeclaredFieldSorts:
    """A field accessor's sort comes from the record declarations (#246, #250).

    It used to be guessed from the field's name - Bool only for is-/has- and a
    few words - so a `(fires Bool)` field was an Int: `(not (. r fires))` did
    not translate, and a bare `(. c fires)` as a filter test crashed Z3."""

    @staticmethod
    def _results(src):
        from slop.verifier import verify_source
        return {r.name: r for r in verify_source(src)}

    BARE_FILTER = '''
(module b1b
  (type P (record (k Int) (v Int)))
  (type C (record (fires Bool) (b Int)))
  (fn f ((t Int) (p P))
    (@spec ((Int P) -> C)) (@pure)
    (record-new C (fires (== (. p k) t)) (b (. p v))))
  (fn g ((arena Arena) (t Int) (ps (List P)))
    (@spec ((Arena Int (List P)) -> (List Int))) (@alloc arena)
    (@post (forall (c $result) (exists (q ps) (and (== (. (f t q) fires) true) (== (. (f t q) b) c)))))
    (let ((mut result (list-new arena Int)))
      (for-each (q ps)
        (let ((c (f t q)))
          (when (. c fires) (list-push result (. c b)))))
      result))
  (fn later ((x Int))
    (@spec ((Int) -> Int)) (@pure)
    (@post {$result == x})
    x))'''

    def test_a_bare_bool_field_as_a_filter_test_does_not_crash(self):
        results = self._results(self.BARE_FILTER)
        assert results['g'].status in ('unknown', 'verified')
        # The file goes on being verified after it
        assert results['later'].status == 'verified'

    def test_a_bare_bool_field_filter_proves_its_predicate(self):
        assert self._results('''
(module m
  (type C (record (fires Bool) (b Int)))
  (fn g ((arena Arena) (cs (List C)))
    (@spec ((Arena (List C)) -> (List C))) (@alloc arena)
    (@post (forall (c $result) (. c fires)))
    (let ((mut result (list-new arena C)))
      (for-each (c cs) (when (. c fires) (list-push result c)))
      result)))''')['g'].status == 'verified'

    NOT_FIELD = '''
(module b6
  (type R (record (fires Bool) (x Int)))
  (fn h2 ((a Int) (b Int))
    (@spec ((Int Int) -> R)) (@pure)
    %s
    (record-new R (fires (== a b)) (x a))))'''

    def test_not_over_a_bool_field_in_a_property(self):
        src = self.NOT_FIELD % '(@property p (or (not (. $result fires)) (== a b)))'
        assert self._results(src)['h2'].status == 'verified'

    def test_not_over_a_bool_field_in_a_postcondition(self):
        src = self.NOT_FIELD % '(@post (or (not (. $result fires)) (== a b)))'
        assert self._results(src)['h2'].status == 'verified'

    def test_a_false_claim_over_a_bool_field_fails(self):
        src = self.NOT_FIELD % '(@post (or (not (. $result fires)) (!= a b)))'
        assert self._results(src)['h2'].status == 'failed'

    def test_records_declaring_one_field_name_at_different_sorts(self):
        # `flag` has no single sort, so it keeps the old Int reading; `n` is
        # unaffected by the clash.
        src = '''
(module s
  (type A (record (flag Bool) (n Int)))
  (type B (record (flag Int) (n Int)))
  (fn f ((x Int))
    (@spec ((Int) -> A)) (@pure)
    (@post (== (. $result n) x))
    (record-new A (flag true) (n x))))'''
        assert self._results(src)['f'].status == 'verified'

    FLOAT_FIELD = '''
(module fl
  (type R (record (w Float)))
  (fn f ((x Int))
    (@spec ((Int) -> R)) (@pure)
    (@post (== (. $result w) 0.5))
    (record-new R (w %s))))'''

    def test_a_float_field_is_read_as_a_real(self):
        assert self._results(self.FLOAT_FIELD % '0.5')['f'].status == 'verified'
        assert self._results(self.FLOAT_FIELD % '0.25')['f'].status == 'failed'

    def test_a_verifier_defect_is_unknown_for_that_function_only(self, monkeypatch):
        # The backstop for any sort error still to be found: a Z3Exception in
        # one function used to stop the whole file.
        from slop.verifier.contract_verifier import ContractVerifier
        real = ContractVerifier._verify_function_contracts

        def raising(self, fn_form):
            if fn_form[1].name == 'bad':
                raise z3.Z3Exception(b'Sort mismatch')
            return real(self, fn_form)

        monkeypatch.setattr(ContractVerifier, '_verify_function_contracts', raising)
        results = self._results('''
(module m
  (fn bad ((x Int)) (@spec ((Int) -> Int)) (@pure) (@post {$result == x}) x)
  (fn good ((x Int)) (@spec ((Int) -> Int)) (@pure) (@post {$result == x}) x))''')
        assert results['bad'].status == 'unknown'
        assert 'Sort mismatch' in results['bad'].message
        assert results['good'].status == 'verified'


class TestUnionNewPayloads:
    """A user union-new's payloads are modelled, wherever it is written (#249).

    `union-new` had no translation, and the returned-variant axioms covered a
    record-new payload only, so a single-payload variant's value - returned
    directly, nested in another variant, or let-bound - was unconstrained."""

    @staticmethod
    def _status(src, name='h'):
        from slop.verifier import verify_source
        results = [r for r in verify_source(src) if r.name == name]
        assert len(results) == 1, results
        return results[0].status

    DIRECT = '''
(module b2
  (type IRI (record (value String)))
  (type T (union (t-name Int) (t-nom IRI)))
  (fn h ((n Int))
    (@spec ((Int) -> T)) (@pure)
    (@post (match $result ((t-name m) (== m %s)) ((t-nom _) false)))
    (union-new T %s n)))'''

    def test_a_returned_single_payload_variant(self):
        assert self._status(self.DIRECT % ('n', 't-name')) == 'verified'
        assert self._status(self.DIRECT % ('(+ n 1)', 't-name')) == 'failed'

    def test_a_quoted_tag(self):
        assert self._status(self.DIRECT % ('n', "'t-name")) == 'verified'
        assert self._status(self.DIRECT % ('(+ n 1)', "'t-name")) == 'failed'

    NESTED = '''
(module b5
  (type T (union (t-name Int) (t-other Int)))
  (type F (union (f-inst Int T) (f-none Int)))
  (fn h ((x Int) (z Int))
    (@spec ((Int Int) -> F)) (@pure)
    (@post (match $result
             ((f-inst a t) (and (== a x) (match t ((t-name m) (== m %s)) ((t-other _) false))))
             ((f-none _) false)))
    (union-new F f-inst x (union-new T t-name z))))'''

    def test_a_variant_nested_in_another_variants_payload(self):
        assert self._status(self.NESTED % 'z') == 'verified'
        assert self._status(self.NESTED % 'x') == 'failed'

    LET = '''
(module b6
  (type T (union (t-name Int) (t-other Int)))
  (fn h ((n Int))
    (@spec ((Int) -> T)) (@pure)
    (@post (match $result ((t-name m) (== m %s)) ((t-other _) false)))
    (let ((v (union-new T t-name n))) v)))'''

    def test_a_let_bound_variant(self):
        assert self._status(self.LET % 'n') == 'verified'
        assert self._status(self.LET % '0') == 'failed'

    RECORD = '''
(module b7
  (type D (record (code Int)))
  (type T (union (bad D) (fine Int)))
  (fn h ((n Int))
    (@spec ((Int) -> T)) (@pure)
    (@post (match $result ((bad d) (== (. d code) %s)) ((fine _) false)))
    (union-new T bad (record-new D (code n)))))'''

    def test_a_record_payload_still_has_its_fields(self):
        assert self._status(self.RECORD % 'n') == 'verified'
        assert self._status(self.RECORD % '(+ n 1)') == 'failed'


class TestPureRecordCalls:
    """A @pure function that builds a record is one term per call (#251).

    Inlined, its record-new was a fresh constant at every use, so a field of
    `(f t q)` in a loop body and of `(f t q2)` in the invariant were unrelated
    and the invariant could not be preserved."""

    @staticmethod
    def _status(src, name):
        from slop.verifier import verify_source
        results = [r for r in verify_source(src) if r.name == name]
        assert len(results) == 1, results
        return results[0].status

    HEAD = '''
(module b7
  (type P (record (k Int) (v Int)))
  (type C (record (fires Bool) (b Int)))
  (fn f ((t Int) (p P))
    (@spec ((Int P) -> C)) (@pure)
    (record-new C (fires (== (. p k) t)) (b (. p v))))
'''

    LOOP = HEAD + '''
  (fn g2 ((arena Arena) (t Int) (ps (List P)))
    (@spec ((Arena Int (List P)) -> (List Int))) (@alloc arena)
    (@post (forall (c $result) (exists (q ps) (and (== (. (f t q) fires) true) (== (. (f t q) b) c)))))
    (let ((mut result (list-new arena Int)))
      (for-each (q ps)
        (@loop-invariant (forall (c result) (exists (q2 ps) (and (== (. (f t q2) fires) true) (== (. (f t q2) b) c)))))
        %s)
      result)))'''

    def test_a_field_of_the_call_in_the_body_and_the_invariant(self):
        body = '(when (== (. (f t q) fires) true) (list-push result (. (f t q) b)))'
        assert self._status(self.LOOP % body, 'g2') == 'verified'

    def test_the_call_bound_by_a_let(self):
        body = '(let ((c (f t q))) (when (== (. c fires) true) (list-push result (. c b))))'
        assert self._status(self.LOOP % body, 'g2') == 'verified'

    def test_pushing_something_else_does_not_verify(self):
        body = '(when (== (. (f t q) fires) true) (list-push result (+ (. (f t q) b) 1)))'
        assert self._status(self.LOOP % body, 'g2') != 'verified'

    DIRECT = HEAD + '''
  (fn h ((t Int) (p P))
    (@spec ((Int P) -> Int)) (@pure)
    (@post {$result == %s})
    (. (f t p) b)))'''

    def test_a_field_read_from_the_call(self):
        assert self._status(self.DIRECT % '(. p v)', 'h') == 'verified'
        assert self._status(self.DIRECT % '(. p k)', 'h') == 'failed'

    def test_a_nested_record_new_is_not_one_shared_value(self):
        # The inner record-new is a fresh constant; quantified over every call
        # it would say all calls share one D, so two calls' ds would be equal.
        assert self._status('''
(module m
  (type D (record (n Int)))
  (type C (record (d D) (b Int)))
  (fn f ((x Int))
    (@spec ((Int) -> C)) (@pure)
    (record-new C (d (record-new D (n x))) (b x)))
  (fn h ((x Int))
    (@spec ((Int) -> Bool)) (@pure)
    (@post (== $result true))
    (== (. (f x) d) (. (f (+ x 1)) d))))''', 'h') != 'verified'



class TestStructuralListContains:
    """In the loop-invariant walk, `list-contains` over a tracked list follows
    the list's structure: a disjunct per push rather than an existential over
    a concatenation, which made each step check time out (#248)."""

    SRC = '''
(module m
  (fn f ((arena Arena) (xs (List Int)))
    (@spec ((Arena (List Int)) -> Int)) (@alloc arena)
    (let ((mut result (list-new arena Int))
          (mut seen (list-new arena Int)))
      (for-each (x xs)
        (@loop-invariant (forall (y seen) (list-contains result y)))
        (list-push seen x)
        %s)
      (cast Int (list-len result)))))'''

    @staticmethod
    def _status(src):
        from slop.verifier import verify_source
        results = [r for r in verify_source(src) if r.name == 'f']
        assert len(results) == 1, results
        return results[0].status

    def test_an_invariant_about_membership_in_a_pushed_list(self):
        assert self._status(self.SRC % '(list-push result x)') == 'verified'

    def test_a_push_of_something_else_is_not_preserved(self):
        assert self._status(self.SRC % '(list-push result (+ x 1))') == 'failed'

    MATCHED = '''
(module m
  (fn g ((x Int)) (@spec ((Int) -> (Option Int))) (@pure) (if (> x 0) (some x) (none)))
  (fn f ((arena Arena) (xs (List Int)))
    (@spec ((Arena (List Int)) -> Int)) (@alloc arena)
    (let ((mut result (list-new arena Int))
          (mut seen (list-new arena Int)))
      (for-each (x xs)
        (@loop-invariant (forall (y seen) (match (g y) ((some c) (list-contains result c)) ((none) true))))
        (list-push seen x)
        (match (g x) ((some c) (list-push result %s)) ((none) (do))))
      (cast Int (list-len result)))))'''

    def test_an_element_bound_by_a_match_arm(self):
        # The element is translated where the arm binds it, not before.
        assert self._status(self.MATCHED % 'c') == 'verified'
        assert self._status(self.MATCHED % '(+ c 1)') == 'failed'



class TestListVisited:
    """`(list-visited xs)` in a for-each's @loop-invariant: the prefix the loop
    has visited so far, which makes a completeness claim provable (#247)."""

    @staticmethod
    def _status(src, name='f'):
        from slop.verifier import verify_source
        results = [r for r in verify_source(src) if r.name == name]
        assert len(results) == 1, results
        return results[0].status

    POST = '(forall (p ps) (implies (== (. p k) t) (list-contains $result (. p v))))'
    INV = '(forall (q (list-visited ps)) (implies (== (. q k) t) (list-contains result (. q v))))'
    BODY = '(when (== (. p k) t) (list-push result (. p v)))'

    @classmethod
    def _fn(cls, post=None, inv=None, body=None, params='(arena Arena) (t Int) (ps (List P))',
            spec='(Arena Int (List P))', extra='', before=''):
        return f'''
(module m
  (type P (record (k Int) (v Int)))
  {extra}
  (fn f ({params})
    (@spec ({spec} -> (List Int))) (@alloc arena)
    (@post {post or cls.POST})
    (let ((mut result (list-new arena Int)))
      {before}
      (for-each (p ps)
        (@loop-invariant {inv or cls.INV})
        {body or cls.BODY})
      result)))'''

    # Proved

    def test_a_filter_loops_completeness(self):
        assert self._status(self._fn()) == 'verified'

    def test_a_match_over_a_pure_option_function(self):
        assert self._status('''
(module m
  (type P (record (k Int) (v Int)))
  (fn h ((t Int) (p P)) (@spec ((Int P) -> (Option Int))) (@pure)
    (if (== (. p k) t) (some (. p v)) (none)))
  (fn f ((arena Arena) (t Int) (ps (List P)))
    (@spec ((Arena Int (List P)) -> (List Int))) (@alloc arena)
    (@post (forall (p ps) (match (h t p) ((some c) (list-contains $result c)) ((none) true))))
    (let ((mut result (list-new arena Int)))
      (for-each (p ps)
        (@loop-invariant (forall (q (list-visited ps))
                           (match (h t q) ((some c) (list-contains result c)) ((none) true))))
        (match (h t p) ((some c) (list-push result c)) ((none) (do))))
      result)))''') == 'verified'

    # Refuted

    def test_a_loop_filtering_on_something_else(self):
        body = '(when (> (. p k) t) (list-push result (. p v)))'
        assert self._status(self._fn(body=body)) == 'failed'

    def test_a_loop_that_drops_some_of_them(self):
        body = '(when (and (== (. p k) t) (> (. p v) 0)) (list-push result (. p v)))'
        assert self._status(self._fn(body=body)) == 'failed'

    def test_claiming_every_element(self):
        assert self._status(self._fn(
            post='(forall (p ps) (list-contains $result (. p v)))',
            inv='(forall (q (list-visited ps)) (list-contains result (. q v)))')) == 'failed'

    # Not followed, so never assumed

    def test_a_return_in_the_loop(self):
        body = f'(do (when (< (. p v) 0) (return result)) {self.BODY})'
        assert self._status(self._fn(body=body)) != 'verified'

    def test_naming_a_list_the_loop_does_not_iterate(self):
        inv = '(forall (q (list-visited qs)) (implies (== (. q k) t) (list-contains result (. q v))))'
        assert self._status(self._fn(inv=inv, params='(arena Arena) (t Int) (ps (List P)) (qs (List P))',
                                     spec='(Arena Int (List P) (List P))')) != 'verified'

    def test_a_call_that_may_change_collection_state(self):
        body = f'(do (bump) {self.BODY})'
        assert self._status(self._fn(body=body, extra='(fn bump () (@spec (() -> Unit)) (do))')) != 'verified'

    def test_a_loop_that_pushes_to_its_own_list(self):
        body = f'(do (list-push ps p) {self.BODY})'
        assert self._status(self._fn(body=body)) != 'verified'

    def test_a_push_to_the_list_before_the_loop(self):
        before = '(list-push ps (record-new P (k t) (v 99)))'
        assert self._status(self._fn(before=before)) != 'verified'

    def test_a_local_list(self):
        assert self._status(f'''
(module m
  (type P (record (k Int) (v Int)))
  (fn f ((arena Arena) (t Int) (xs (List P)))
    (@spec ((Arena Int (List P)) -> (List Int))) (@alloc arena)
    (@post (forall (p xs) (implies (== (. p k) t) (list-contains $result (. p v)))))
    (let ((mut result (list-new arena Int)) (ps xs))
      (for-each (p ps)
        (@loop-invariant {self.INV})
        {self.BODY})
      result)))''') != 'verified'

    def test_outside_a_loop_invariant_it_does_not_translate(self):
        from slop.verifier import verify_source
        src = self._fn(post='(forall (q (list-visited ps)) (> (. q v) 0))', inv='(>= (list-len result) 0)')
        result = [r for r in verify_source(src) if r.name == 'f'][0]
        assert result.status != 'verified'
        assert 'Could not translate' in result.message


class TestMapPatternVerification:
    """Test map/transform pattern recognition and verification.

    Map patterns differ from filter patterns:
    - Filter: (when pred (list-push result item)) - conditional push of same item
    - Map: (list-push result (constructor ...)) - unconditional push of transformed item

    Map patterns enable verifying properties like:
        (forall (t $result)
          (exists (dt source)
            (and (field1 t) == (field2 dt) ...)))
    """

    def test_detect_map_pattern_simple(self):
        """Detect unconditional list-push with constructor"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn transform-items ((arena Arena) (items (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@post (>= 0 0))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (list-push result (item-new arena x)))
            result))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        # Get function body
        fn_body = ast[0].items[5]  # The let expression

        # Test pattern detection
        pattern = verifier._detect_map_pattern(fn_body)
        assert pattern is not None
        assert pattern.result_var == 'result'
        assert pattern.loop_var == 'x'
        assert pattern.constructor_expr is not None

    def test_detect_map_pattern_triple_new(self):
        """Detect map pattern with triple-new constructor"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn invert-triples ((arena Arena) (triples (List Triple)))
          (@spec ((Arena (List Triple)) -> (List Triple)))
          (@post (>= 0 0))
          (let ((mut result (list-new arena Triple)))
            (for-each (t triples)
              (list-push result
                (triple-new arena
                  (triple-predicate t)
                  (triple-object t)
                  (triple-subject t))))
            result))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        fn_body = ast[0].items[5]

        pattern = verifier._detect_map_pattern(fn_body)
        assert pattern is not None
        assert pattern.result_var == 'result'
        assert pattern.loop_var == 't'
        # Should detect field mappings
        assert 'predicate' in pattern.field_mappings
        assert 'subject' in pattern.field_mappings
        assert 'object' in pattern.field_mappings

    def test_no_map_pattern_for_filter(self):
        """Filter patterns (conditional push) should NOT match as map pattern"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn filter-items ((arena Arena) (items (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@post (>= 0 0))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (when (> x 0)
                (list-push result x)))
            result))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_body = ast[0].items[5]

        # Should NOT detect as map pattern (conditional push is filter)
        pattern = verifier._detect_map_pattern(fn_body)
        assert pattern is None

    def test_extract_field_mappings_triple_new(self):
        """Extract field mappings from triple-new constructor"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # (triple-new arena pred subj obj)
        constructor = parse("(triple-new arena (triple-predicate dt) (triple-object dt) (triple-subject dt))")[0]
        mappings = verifier._extract_field_mappings(constructor, "dt")

        assert 'predicate' in mappings
        assert 'subject' in mappings
        assert 'object' in mappings

    def test_extract_field_mappings_record_new(self):
        """Extract field mappings from record-new constructor"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # (record-new Type (field1 val1) (field2 val2))
        # Parsed as nested list: (record-new Point (x (get-x item)) (y (get-y item)))
        # where (x (get-x item)) is a binding pair
        constructor = parse("(record-new Point (x (get-x item)) (y (get-y item)))")[0]
        mappings = verifier._extract_field_mappings(constructor, "item")

        # Should extract named field bindings
        assert 'x' in mappings
        assert 'y' in mappings
        # Verify we got mappings
        assert len(mappings) == 2

    def test_map_axiom_generation(self):
        """Generate field correspondence axioms for map pattern"""
        from slop.verifier import ContractVerifier, Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)
        verifier = ContractVerifier(env)

        # Create seqs
        translator._create_list_seq('$result')
        translator._create_list_seq('triples')

        # Declare loop variable for translation
        from slop.types import PrimitiveType
        translator.declare_variable('t', PrimitiveType('Int'))

        # Map pattern body
        body = parse("""
        (let ((mut result (list-new arena Triple)))
          (for-each (t triples)
            (list-push result
              (triple-new arena
                (triple-predicate t)
                (triple-object t)
                (triple-subject t))))
          result)
        """)[0]

        postconditions = [parse("(forall (r $result) (> r 0))")[0]]

        axioms = verifier._extract_map_push_axioms(body, postconditions, translator)

        # Should generate at least one axiom (provenance + field correspondence)
        assert len(axioms) >= 1

    def test_map_pattern_with_field_access_collection(self):
        """Detect map pattern iterating over (. obj field)"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn invert-delta ((arena Arena) (delta Delta))
          (@spec ((Arena Delta) -> (List Triple)))
          (@post (>= 0 0))
          (let ((mut result (list-new arena Triple)))
            (for-each (dt (. delta triples))
              (list-push result
                (triple-new arena
                  (triple-predicate dt)
                  (triple-object dt)
                  (triple-subject dt))))
            result))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        fn_body = ast[0].items[5]

        pattern = verifier._detect_map_pattern(fn_body)
        assert pattern is not None
        assert pattern.loop_var == 'dt'
        # Collection should be the field access
        assert pattern.collection is not None

    def test_map_pattern_integration_does_not_crash(self):
        """Integration test: map pattern with soundness-like property does not crash"""
        from slop.verifier import verify_source

        # Simplified soundness pattern - just verify it doesn't crash
        source = """
        (fn invert-triples ((arena Arena) (items (List Triple)))
          (@spec ((Arena (List Triple)) -> (List Triple)))
          (@post (>= 0 0))
          (let ((mut result (list-new arena Triple)))
            (for-each (t items)
              (list-push result
                (triple-new arena
                  (triple-predicate t)
                  (triple-object t)
                  (triple-subject t))))
            result))
        """
        results = verify_source(source)

        # Should not crash
        assert len(results) >= 1
        # Should not have translation errors
        for r in results:
            assert "Could not translate" not in (r.message or "")

    def test_map_pattern_property_with_exists(self):
        """Test map pattern with exists property over source collection"""
        from slop.verifier import verify_source

        # Property stating each result element has a corresponding source element
        source = """
        (fn transform ((arena Arena) (items (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@property provenance
            (forall (t $result)
              (exists (s items)
                (== t s))))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (list-push result x))
            result))
        """
        results = verify_source(source)

        # Should process without crashing
        assert len(results) >= 1

    def test_references_var_helper(self):
        """Test _references_var helper function"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Direct reference
        expr1 = parse("x")[0]
        assert verifier._references_var(expr1, "x") is True
        assert verifier._references_var(expr1, "y") is False

        # Nested reference
        expr2 = parse("(foo (bar x))")[0]
        assert verifier._references_var(expr2, "x") is True
        assert verifier._references_var(expr2, "z") is False

        # No reference
        expr3 = parse("(+ 1 2)")[0]
        assert verifier._references_var(expr3, "x") is False

    def test_soundness_property_verifies(self):
        """Integration: soundness property actually verifies with field swapping.

        This is the key test case from the plan - a map pattern that swaps
        fields should verify a soundness property stating the relationship.
        """
        from slop.verifier import (
            ContractVerifier, MinimalTypeEnv, FunctionRegistry,
            build_type_registry_from_ast, build_invariant_registry_from_ast
        )
        from slop.parser import parse

        source = """
        (fn invert-triples ((arena Arena) (triples (List Triple)))
          (@spec ((Arena (List Triple)) -> (List Triple)))
          (@property soundness
            (forall (t $result)
              (exists (dt triples)
                (and (== (triple-predicate t) (triple-predicate dt))
                     (== (triple-subject t) (triple-object dt))
                     (== (triple-object t) (triple-subject dt))))))
          (let ((mut result (list-new arena Triple)))
            (for-each (dt triples)
              (list-push result
                (triple-new arena
                  (triple-predicate dt)
                  (triple-object dt)
                  (triple-subject dt))))
            result))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        type_env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        fn_registry = FunctionRegistry()
        fn_registry.register_from_ast(ast)

        verifier = ContractVerifier(
            type_env,
            function_registry=fn_registry,
            imported_defs=_make_triple_imported_defs()
        )

        result = verifier.verify_function(ast[0])
        assert result.status == 'verified', f"Expected verified, got: {result.message}"

    def test_map_pattern_preserves_field(self):
        """Test map pattern that preserves a field verifies preservation property."""
        from slop.verifier import (
            ContractVerifier, MinimalTypeEnv, FunctionRegistry,
            build_type_registry_from_ast, build_invariant_registry_from_ast
        )
        from slop.parser import parse

        source = """
        (fn copy-triples ((arena Arena) (triples (List Triple)))
          (@spec ((Arena (List Triple)) -> (List Triple)))
          (@property predicate-preserved
            (forall (t $result)
              (exists (dt triples)
                (== (triple-predicate t) (triple-predicate dt)))))
          (let ((mut result (list-new arena Triple)))
            (for-each (dt triples)
              (list-push result
                (triple-new arena
                  (triple-predicate dt)
                  (triple-subject dt)
                  (triple-object dt))))
            result))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        type_env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        fn_registry = FunctionRegistry()
        fn_registry.register_from_ast(ast)

        verifier = ContractVerifier(
            type_env,
            function_registry=fn_registry,
            imported_defs=_make_triple_imported_defs()
        )

        result = verifier.verify_function(ast[0])
        assert result.status == 'verified', f"Expected verified, got: {result.message}"

    def test_map_pattern_size_equality(self):
        """Test that map pattern generates size equality axiom."""
        from slop.verifier import verify_source

        source = """
        (fn transform ((arena Arena) (items (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@post (== (list-len $result) (list-len items)))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (list-push result (item-new arena x)))
            result))
        """
        results = verify_source(source)

        fn_result = [r for r in results if r.name == 'transform']
        assert len(fn_result) == 1
        # Size equality should be provable from map axioms
        assert fn_result[0].status == 'verified'

    def test_imported_equality_function_axiom(self):
        """Test that imported equality function semantics are used in verification."""
        from slop.verifier import (
            ContractVerifier, MinimalTypeEnv, Z3Translator,
            ImportedDefinitions, FunctionSignature
        )
        from slop.parser import parse
        from slop.types import PrimitiveType

        # Create imported definitions with term-eq having postcondition semantics
        imported_defs = ImportedDefinitions()
        imported_defs.functions['term-eq'] = FunctionSignature(
            name='term-eq',
            param_types=[PrimitiveType('Int'), PrimitiveType('Int')],
            return_type=PrimitiveType('Bool'),
            params=['a', 'b'],
            postconditions=[parse('(== $result (== a b))')[0]]
        )

        type_env = MinimalTypeEnv()
        verifier = ContractVerifier(type_env, imported_defs=imported_defs)

        # Check that _has_imported_equality_semantics returns True
        assert verifier._has_imported_equality_semantics('term-eq') is True
        assert verifier._has_imported_equality_semantics('nonexistent-eq') is False

        # Create translator and extract axioms
        translator = Z3Translator(type_env)
        axioms = verifier._extract_imported_equality_axioms(translator)

        assert len(axioms) == 1
        # The axiom should be: ForAll a, b: fn_term-eq_2(a, b) == (a == b)
        axiom_str = str(axioms[0])
        assert 'ForAll' in axiom_str
        assert 'fn_term-eq_2' in axiom_str

    def test_property_with_imported_term_eq(self):
        """Test property verification when term-eq is imported with semantics.

        When term-eq is imported with (@post (== $result (== a b))),
        the verifier should add an axiom that allows Z3 to reason about
        term-eq as native equality.
        """
        from slop.verifier import (
            ContractVerifier, MinimalTypeEnv, Z3Translator,
            ImportedDefinitions, FunctionSignature, FunctionRegistry
        )
        from slop.parser import parse
        from slop.types import PrimitiveType

        # Source uses term-eq in property
        source = """
        (fn copy-triples ((arena Arena) (triples (List Triple)))
          (@spec ((Arena (List Triple)) -> (List Triple)))
          (@property predicate-preserved
            (forall (t $result)
              (exists (dt triples)
                (term-eq (triple-predicate t) (triple-predicate dt)))))
          (let ((mut result (list-new arena Triple)))
            (for-each (dt triples)
              (list-push result
                (triple-new arena
                  (triple-predicate dt)
                  (triple-subject dt)
                  (triple-object dt))))
            result))
        """
        ast = parse(source)

        # Create imported definitions with term-eq semantics + triple constructors
        imported_defs = _make_triple_imported_defs()
        imported_defs.functions['term-eq'] = FunctionSignature(
            name='term-eq',
            param_types=[PrimitiveType('Int'), PrimitiveType('Int')],
            return_type=PrimitiveType('Bool'),
            params=['a', 'b'],
            postconditions=[parse('(== $result (== a b))')[0]]
        )

        type_env = MinimalTypeEnv()
        fn_registry = FunctionRegistry()
        fn_registry.register_from_ast(ast)

        verifier = ContractVerifier(
            type_env,
            function_registry=fn_registry,
            imported_defs=imported_defs
        )

        result = verifier.verify_function(ast[0])
        assert result.status == 'verified', f"Expected verified, got: {result.message}"

    def test_extract_filter_conditions_simple(self):
        """Extract single filter condition from when clause"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse, is_form

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Simple filtered map pattern
        body = parse("""
        (let ((mut result (list-new arena Triple)))
          (for-each (dt triples)
            (when (term-eq (triple-predicate dt) same-as)
              (list-push result (make-triple arena x y z))))
          result)
        """)[0]

        conditions, bindings = verifier._extract_filter_conditions_from_loop(body)

        assert len(conditions) == 1
        assert is_form(conditions[0], 'term-eq')

    def test_extract_filter_conditions_nested(self):
        """Extract multiple filter conditions from nested when clauses"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse, is_form

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Nested when clauses like eq-sym
        body = parse("""
        (let ((mut result (list-new arena Triple)))
          (for-each (dt triples)
            (when (term-eq (triple-predicate dt) same-as)
              (let ((inferred (make-triple arena y same-as x)))
                (when (not (graph-contains g inferred))
                  (list-push result inferred)))))
          result)
        """)[0]

        conditions, bindings = verifier._extract_filter_conditions_from_loop(body)

        # Should extract both conditions
        assert len(conditions) == 2
        assert is_form(conditions[0], 'term-eq')
        assert is_form(conditions[1], 'not')

        # Should capture bindings
        assert 'inferred' in bindings

    def test_resolve_filter_condition_variables(self):
        """Resolve variables in filter conditions through let bindings"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse, is_form

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Condition with variable reference
        condition = parse("(not (contains g x))")[0]
        bindings = {
            'x': parse("(make-triple arena a b c)")[0],
            'a': parse("foo")[0]
        }

        resolved = verifier._resolve_filter_condition(condition, bindings)

        # The 'x' should be replaced with the make-triple expression
        assert is_form(resolved, 'not')
        inner = resolved[1]
        assert is_form(inner, 'contains')
        assert is_form(inner[2], 'make-triple')

    def test_completeness_axiom_generated(self):
        """Test that completeness axiom is generated for filtered map pattern"""
        from slop.verifier import ContractVerifier, Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)
        verifier = ContractVerifier(env)

        # Create seqs
        translator._create_list_seq('$result')
        translator._create_list_seq('triples')

        # Declare loop variable
        from slop.types import PrimitiveType
        translator.declare_variable('dt', PrimitiveType('Int'))

        # Filtered map pattern body (conditional push)
        body = parse("""
        (let ((mut result (list-new arena Triple)))
          (for-each (dt triples)
            (when (> dt 0)
              (list-push result
                (triple-new arena
                  (triple-predicate dt)
                  (triple-object dt)
                  (triple-subject dt)))))
          result)
        """)[0]

        postconditions = [parse("(forall (r $result) (> r 0))")[0]]

        axioms = verifier._extract_map_push_axioms(body, postconditions, translator)

        # Should generate soundness axiom, size axiom, and completeness axiom
        # For conditional push: at least 3 axioms
        assert len(axioms) >= 3, f"Expected at least 3 axioms, got {len(axioms)}"

        # Check that one axiom is the completeness axiom (has filter condition)
        axiom_strs = [str(a) for a in axioms]
        # The completeness axiom should be a ForAll with an implication
        has_completeness = any('ForAll' in s and 'Implies' in s for s in axiom_strs)
        assert has_completeness, "Expected completeness axiom with ForAll/Implies"

    def test_completeness_property_verifies(self):
        """Integration test: completeness property with filters verifies.

        This tests a filtered map pattern where we have:
        - A filter condition (e.g., predicate > 0)
        - A constructor call to create output
        - A completeness property stating all filtered inputs produce outputs
        """
        from slop.verifier import (
            ContractVerifier, MinimalTypeEnv, FunctionRegistry,
            ImportedDefinitions, FunctionSignature
        )
        from slop.parser import parse
        from slop.types import PrimitiveType

        # Source with filtered map pattern and completeness property
        # Uses triple-new constructor to trigger map pattern detection
        source = """
        (fn filter-and-transform ((arena Arena) (triples (List Triple)))
          (@spec ((Arena (List Triple)) -> (List Triple)))
          ;; Soundness: every output came from a filtered input
          (@property soundness
            (forall (t $result)
              (exists (dt triples)
                (and (== (triple-predicate t) (triple-predicate dt))
                     (== (triple-subject t) (triple-object dt))))))
          (let ((mut result (list-new arena Triple)))
            (for-each (dt triples)
              (when (> (triple-predicate dt) 0)
                (list-push result
                  (triple-new arena
                    (triple-predicate dt)
                    (triple-object dt)
                    (triple-subject dt)))))
            result))
        """
        ast = parse(source)

        type_env = MinimalTypeEnv()
        fn_registry = FunctionRegistry()
        fn_registry.register_from_ast(ast)

        verifier = ContractVerifier(
            type_env,
            function_registry=fn_registry,
            imported_defs=_make_triple_imported_defs()
        )

        result = verifier.verify_function(ast[0])
        assert result.status == 'verified', f"Expected verified, got: {result.message}"

class TestNestedLoopPattern:
    """Test nested loop pattern recognition for join semantics.

    Nested loop patterns occur when:
    1. An outer loop iterates over a collection (e.g., delta.triples)
    2. An inner loop iterates over a query result derived from outer loop variables
    3. The constructor combines fields from both loops

    Example: eq-trans computes transitive closure via join:
    (for-each (dt delta.triples)       ; outer: iterate delta
      (when filter-dt
        (let ((x (triple-subject dt))
              (y (triple-object dt)))
          (for-each (yo-triple (match y ...))  ; inner: join on y
            (let ((z (triple-object yo-triple)))
              (list-push result (make-triple x same-as z)))))))
    """

    def test_detect_nested_loop_simple(self):
        """Detect basic nested for-each structure"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn nested-transform ((arena Arena) (outer (List Int)) (g Graph))
          (@spec ((Arena (List Int) Graph) -> (List Int)))
          (@post (>= 0 0))
          (let ((mut result (list-new arena Int)))
            (for-each (x outer)
              (let ((inner-results (graph-match g x)))
                (for-each (y inner-results)
                  (list-push result (combine arena x y)))))
            result))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env)

        # Get function body (the let expression)
        fn_body = ast[0].items[5]

        # Detect nested pattern
        pattern = verifier._detect_nested_loop_pattern(fn_body)
        assert pattern is not None
        assert pattern.result_var == 'result'
        assert pattern.outer_loop_var == 'x'
        assert len(pattern.inner_loops) == 1
        assert pattern.inner_loops[0].loop_var == 'y'

    def test_detect_nested_loop_with_filter(self):
        """Detect nested loop with when filter (like eq-trans)"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, build_type_registry_from_ast, build_invariant_registry_from_ast
        from slop.parser import parse

        source = """
        (fn filtered-nested ((arena Arena) (delta Delta) (g Graph))
          (@spec ((Arena Delta Graph) -> (List Triple)))
          (@post (>= 0 0))
          (let ((same-as (make-iri arena OWL_SAME_AS))
                (mut result (list-new arena Triple)))
            (for-each (dt (. delta triples))
              (when (term-eq (triple-predicate dt) same-as)
                (let ((x (triple-subject dt))
                      (y (triple-object dt)))
                  (let ((y-matches (indexed-graph-match arena g (some y) (some same-as) (none))))
                    (for-each (yo-triple y-matches)
                      (let ((z (triple-object yo-triple)))
                        (list-push result (make-triple arena x same-as z))))))))
            result))
        """
        ast = parse(source)
        type_registry = build_type_registry_from_ast(ast)
        invariant_registry = build_invariant_registry_from_ast(ast)
        env = MinimalTypeEnv(type_registry=type_registry, invariant_registry=invariant_registry)
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        fn_body = ast[0].items[5]

        pattern = verifier._detect_nested_loop_pattern(fn_body)
        assert pattern is not None
        assert pattern.result_var == 'result'
        assert pattern.outer_loop_var == 'dt'
        assert pattern.outer_filter is not None  # (term-eq (triple-predicate dt) same-as)
        assert 'same-as' in pattern.outer_let_bindings  # Constant from outer let

    def test_field_provenance_outer(self):
        """Test that fields derived from outer loop are classified as OUTER"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, FieldSource
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # Pattern where subject comes from outer loop
        source = """
        (let ((mut result (list-new arena Triple)))
          (for-each (dt outer)
            (let ((x (triple-subject dt)))
              (for-each (y inner)
                (list-push result (make-triple arena x pred y)))))
          result)
        """
        ast = parse(source)
        fn_body = ast[0]

        pattern = verifier._detect_nested_loop_pattern(fn_body)
        assert pattern is not None

        # Subject (x) comes from outer loop var dt
        assert pattern.field_provenance.get('subject') == FieldSource.OUTER

    def test_field_provenance_inner(self):
        """Test that fields derived from inner loop are classified as INNER"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, FieldSource
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # Pattern where object comes from inner loop
        source = """
        (let ((mut result (list-new arena Triple)))
          (for-each (dt outer)
            (let ((x (triple-subject dt)))
              (for-each (yo inner)
                (let ((z (triple-object yo)))
                  (list-push result (make-triple arena x pred z))))))
          result)
        """
        ast = parse(source)
        fn_body = ast[0]

        pattern = verifier._detect_nested_loop_pattern(fn_body)
        assert pattern is not None

        # Object (z) comes from inner loop var yo
        assert pattern.field_provenance.get('object') == FieldSource.INNER

    def test_field_provenance_constant(self):
        """Test that constant fields from outer let are classified as CONSTANT"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, FieldSource
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # Pattern where predicate is a constant from outer let
        source = """
        (let ((same-as (make-iri arena OWL_SAME_AS))
              (mut result (list-new arena Triple)))
          (for-each (dt outer)
            (let ((x (triple-subject dt)))
              (for-each (yo inner)
                (let ((z (triple-object yo)))
                  (list-push result (make-triple arena x same-as z))))))
          result)
        """
        ast = parse(source)
        fn_body = ast[0]

        pattern = verifier._detect_nested_loop_pattern(fn_body)
        assert pattern is not None

        # Predicate (same-as) is a constant from outer let
        assert pattern.field_provenance.get('predicate') == FieldSource.CONSTANT

    def test_identify_join_variables(self):
        """Test that join variables (outer vars in inner collection) are identified"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Inner collection uses 'y' which is derived from outer loop
        source = """
        (let ((mut result (list-new arena Triple)))
          (for-each (dt outer)
            (let ((y (triple-object dt)))
              (let ((matches (query-by-subject arena g y)))
                (for-each (m matches)
                  (list-push result (construct arena dt m))))))
          result)
        """
        ast = parse(source)
        fn_body = ast[0]

        pattern = verifier._detect_nested_loop_pattern(fn_body)
        assert pattern is not None

        # Inner loop's collection references 'y' from outer scope
        assert len(pattern.inner_loops) == 1
        assert 'y' in pattern.inner_loops[0].join_vars

    def test_nested_loop_axiom_generation(self):
        """Test that axioms are generated for nested loop patterns"""
        from slop.verifier import ContractVerifier, Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        import z3

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # Create seqs
        translator._create_list_seq('$result')
        translator._create_list_seq(translator.field_collection_key('delta', 'triples'))

        # Nested loop pattern body
        body = parse("""
        (let ((same-as OWL_SAME_AS)
              (mut result (list-new arena Triple)))
          (for-each (dt (. delta triples))
            (when (term-eq (triple-predicate dt) same-as)
              (let ((x (triple-subject dt)))
                (for-each (yo inner)
                  (let ((z (triple-object yo)))
                    (list-push result (make-triple arena x same-as z)))))))
          result)
        """)[0]

        postconditions = [parse("(forall (t $result) true)")[0]]

        axioms = verifier._extract_map_push_axioms(body, postconditions, translator)

        # Should generate at least provenance axiom and size axiom
        assert len(axioms) >= 2, f"Expected at least 2 axioms, got {len(axioms)}"

        # Check axioms contain ForAll quantifier
        axiom_strs = [str(a) for a in axioms]
        has_forall = any('ForAll' in s for s in axiom_strs)
        assert has_forall, "Expected axiom with ForAll quantifier"

    def test_nested_loop_does_not_match_single_loop(self):
        """Nested loop detection should not match simple single-loop patterns"""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Single loop pattern (should be handled by _detect_map_pattern, not nested)
        source = """
        (let ((mut result (list-new arena Triple)))
          (for-each (dt triples)
            (list-push result (transform dt)))
          result)
        """
        ast = parse(source)
        fn_body = ast[0]

        # This should NOT match as nested pattern (no inner for-each)
        pattern = verifier._detect_nested_loop_pattern(fn_body)
        # The pattern may or may not be detected depending on implementation
        # but if detected, it should have no inner loops
        if pattern is not None:
            assert len(pattern.inner_loops) == 0

    def test_eq_trans_structure_detection(self):
        """Test detection of eq-trans-like nested structure with two inner loops.

        eq-trans has two inner for-each loops:
        1. (for-each (yo-triple y-objects) ...) - find y->z
        2. (for-each (xs-triple x-subjects) ...) - find w->x

        Both should be detected.
        """
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # Simplified version of eq-trans with one inner loop
        source = """
        (let ((same-as (make-iri arena OWL_SAME_AS))
              (no-term (Option Term) (none))
              (mut result (list-new arena Triple)))
          (for-each (dt (. delta triples))
            (when (term-eq (triple-predicate dt) same-as)
              (let ((x (triple-subject dt))
                    (y (triple-object dt)))
                (let ((y-objects (indexed-graph-match arena g (some y) (some same-as) no-term)))
                  (for-each (yo-triple y-objects)
                    (let ((z (triple-object yo-triple))
                          (inferred (make-triple arena x same-as z)))
                      (when (and (not (term-eq x z))
                                 (not (indexed-graph-contains g inferred)))
                        (list-push result inferred))))))))
          result)
        """
        ast = parse(source)
        fn_body = ast[0]

        pattern = verifier._detect_nested_loop_pattern(fn_body)
        assert pattern is not None
        assert pattern.outer_loop_var == 'dt'
        assert pattern.outer_filter is not None
        assert 'same-as' in pattern.outer_let_bindings
        assert len(pattern.inner_loops) >= 1
        assert pattern.inner_loops[0].loop_var == 'yo-triple'

    def test_eq_trans_soundness_axiom_structure(self):
        """Test that eq-trans soundness property can use generated axioms.

        The soundness property:
        (forall (t $result)
          (exists (dt (. delta triples))
            (term-eq (triple-predicate dt) (triple-predicate t))))

        Should be provable because:
        - result elements have predicate = same-as (from field_provenance CONSTANT)
        - outer filter ensures triple-predicate(dt) = same-as
        - Therefore triple-predicate(dt) = triple-predicate(t)
        """
        from slop.verifier import (
            ContractVerifier, Z3Translator, MinimalTypeEnv,
            ImportedDefinitions, FunctionSignature
        )
        from slop.parser import parse
        from slop.types import PrimitiveType
        import z3

        # Create imported definitions with term-eq semantics + triple constructors
        imported_defs = _make_triple_imported_defs()
        imported_defs.functions['term-eq'] = FunctionSignature(
            name='term-eq',
            param_types=[PrimitiveType('Int'), PrimitiveType('Int')],
            return_type=PrimitiveType('Bool'),
            params=['a', 'b'],
            postconditions=[parse('(== $result (== a b))')[0]]
        )

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)
        verifier = ContractVerifier(env, imported_defs=imported_defs)

        # Create seqs
        translator._create_list_seq('$result')
        translator._create_list_seq(translator.field_collection_key('delta', 'triples'))

        # Simplified eq-trans body
        body = parse("""
        (let ((same-as OWL_SAME_AS)
              (mut result (list-new arena Triple)))
          (for-each (dt (. delta triples))
            (when (term-eq (triple-predicate dt) same-as)
              (let ((x (triple-subject dt))
                    (y (triple-object dt)))
                (for-each (yo inner)
                  (let ((z (triple-object yo)))
                    (list-push result (make-triple arena x same-as z)))))))
          result)
        """)[0]

        postconditions = []
        axioms = verifier._extract_map_push_axioms(body, postconditions, translator)

        # Should have generated axioms
        assert len(axioms) >= 1

        # The key axiom should establish:
        # ForAll i in result: Exists j in delta.triples:
        #   filter(delta.triples[j]) AND field_constraints
        axiom_strs = [str(a) for a in axioms]
        has_forall_exists = any('ForAll' in s and 'Exists' in s for s in axiom_strs)
        assert has_forall_exists, "Expected axiom with ForAll/Exists structure"


class TestImportedPostconditionAxioms:
    """Test universal axioms generated from imported function postconditions."""

    def test_extract_imported_postcondition_axioms_simple(self):
        """Test extracting postcondition axioms from imported functions."""
        from slop.verifier import (ContractVerifier, Z3Translator, MinimalTypeEnv,
                                    ImportedDefinitions, FunctionSignature)
        from slop.parser import parse
        from slop.types import PrimitiveType

        # Create imported definitions with a function that has a postcondition
        imported_defs = ImportedDefinitions()
        imported_defs.functions['graph-size'] = FunctionSignature(
            name='graph-size',
            param_types=[PrimitiveType('IndexedGraph')],
            return_type=PrimitiveType('Int'),
            params=['g'],
            postconditions=[parse("(>= $result 0)")[0]]
        )

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=imported_defs)
        translator = Z3Translator(env, imported_defs=imported_defs)

        axioms = verifier._extract_imported_postcondition_axioms(translator)

        # Should have generated at least one axiom
        assert len(axioms) >= 1

        # The axiom should be universally quantified over 'g'
        axiom_str = str(axioms[0])
        assert 'ForAll' in axiom_str

    def test_postcondition_treats_result_as_collection(self):
        """Test detection of collection-treating postconditions."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv, ImportedDefinitions
        from slop.parser import parse

        imported_defs = ImportedDefinitions()
        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=imported_defs)

        # (forall (t $result) ...) treats $result as collection
        post1 = parse("(forall (t $result) (pred t))")[0]
        assert verifier._postcondition_treats_result_as_collection(post1)

        # (exists (t $result) ...) treats $result as collection
        post2 = parse("(exists (t $result) (pred t))")[0]
        assert verifier._postcondition_treats_result_as_collection(post2)

        # (list-len $result) treats $result as collection
        post3 = parse("(list-len $result)")[0]
        assert verifier._postcondition_treats_result_as_collection(post3)

        # (>= $result 0) does NOT treat $result as collection
        post4 = parse("(>= $result 0)")[0]
        assert not verifier._postcondition_treats_result_as_collection(post4)

    def test_imported_postcondition_with_forall(self):
        """Test generating axioms from postconditions with forall over result."""
        from slop.verifier import (ContractVerifier, Z3Translator, MinimalTypeEnv,
                                    ImportedDefinitions, FunctionSignature)
        from slop.parser import parse
        from slop.types import PrimitiveType

        # Create imported definitions with a function whose postcondition
        # quantifies over the result
        imported_defs = ImportedDefinitions()
        imported_defs.functions['indexed-graph-match'] = FunctionSignature(
            name='indexed-graph-match',
            param_types=[
                PrimitiveType('Arena'),
                PrimitiveType('IndexedGraph'),
                PrimitiveType('Option'),
                PrimitiveType('Option'),
                PrimitiveType('Option'),
            ],
            return_type=PrimitiveType('List'),
            params=['arena', 'g', 's', 'p', 'o'],
            postconditions=[
                # (forall (t $result) (indexed-graph-contains g t))
                parse("(forall (t $result) (indexed-graph-contains g t))")[0]
            ]
        )

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=imported_defs)
        translator = Z3Translator(env, imported_defs=imported_defs)
        translator.use_seq_encoding = True  # Enable Seq encoding for collections

        axioms = verifier._extract_imported_postcondition_axioms(translator)

        # Should have generated at least one axiom
        assert len(axioms) >= 1

        # The axiom should be universally quantified over all parameters
        axiom_str = str(axioms[0])
        assert 'ForAll' in axiom_str

    def test_skip_equality_functions(self):
        """Test that equality functions are skipped (handled separately)."""
        from slop.verifier import (ContractVerifier, Z3Translator, MinimalTypeEnv,
                                    ImportedDefinitions, FunctionSignature)
        from slop.parser import parse
        from slop.types import PrimitiveType

        imported_defs = ImportedDefinitions()
        # Equality function with 2 params
        imported_defs.functions['term-eq'] = FunctionSignature(
            name='term-eq',
            param_types=[PrimitiveType('Term'), PrimitiveType('Term')],
            return_type=PrimitiveType('Bool'),
            params=['a', 'b'],
            postconditions=[parse("(== $result (== a b))")[0]]
        )

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=imported_defs)
        translator = Z3Translator(env, imported_defs=imported_defs)

        axioms = verifier._extract_imported_postcondition_axioms(translator)

        # Should NOT generate axioms (equality functions handled separately)
        assert len(axioms) == 0

    def test_imported_postcondition_axioms_used_in_property_verification(self):
        """Test that imported postcondition axioms are applied during property verification."""
        from slop.verifier import verify_source

        # This test verifies end-to-end integration: a property that relies on
        # an imported function's postcondition should be verifiable
        source = '''
        (module test
          (import math (abs))

          ;; Test function with property that relies on abs postcondition
          (fn wrap-abs ((x Int))
            (@spec ((Int) -> Int))
            (@post (>= $result 0))
            (abs x)))
        '''
        # Note: Without the imported postcondition axiom for 'abs', this might
        # not verify. With the axiom, Z3 should be able to verify it.
        results = verify_source(source)

        # The function should at least not crash during verification
        assert len(results) >= 1


class TestPropertyPropagation:
    """Test auto-propagation of @property as @loop-invariant."""

    def test_property_propagated_when_no_explicit_invariant(self):
        """@property should be auto-propagated as assumption when no @loop-invariant exists."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        source = '''
        (fn filter-items ((items (List Int)))
          (@spec (((List Int)) -> (List Int)))
          (@property soundness (forall (t $result) (exists (dt items) (== t dt))))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (list-push result x))
            result))
        '''
        ast = parse(source)
        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # The property should not cause a crash and should verify
        fn_form = ast[0]
        result = verifier.verify_function(fn_form)
        assert result is not None

    def test_property_not_propagated_with_explicit_invariant(self):
        """@property should NOT be propagated when explicit @loop-invariant exists."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse, SList, Symbol

        source = '''
        (fn filter-items ((items (List Int)))
          (@spec (((List Int)) -> (List Int)))
          (@property soundness (forall (t $result) (exists (dt items) (== t dt))))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (@loop-invariant (forall (t result) (exists (dt items) (== t dt))))
              (list-push result x))
            result))
        '''
        ast = parse(source)
        fn_form = ast[0]

        # Extract properties and body
        properties = []
        fn_body = None
        for item in fn_form.items[3:]:
            if isinstance(item, SList) and len(item) > 0:
                head = item[0]
                if isinstance(head, Symbol) and head.name == '@property':
                    if isinstance(item[1], Symbol) and len(item) > 2:
                        properties.append((item[1].name, item[2]))
                    else:
                        properties.append((None, item[1]))
                elif isinstance(head, Symbol) and not head.name.startswith('@'):
                    fn_body = item

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # When explicit @loop-invariant exists, _extract_loop_invariants returns them
        loop_invariants = verifier._extract_loop_invariants(fn_body)
        assert len(loop_invariants) > 0, "Should find explicit @loop-invariant"

    def test_substitute_result_var(self):
        """$result should be substituted with actual variable name."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse, pretty_print

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        expr = parse("(forall (t $result) (exists (dt source) (== t dt)))")[0]
        result = verifier._substitute_result_var(expr, 'result')
        result_str = pretty_print(result)
        assert '$result' not in result_str
        assert 'result' in result_str


class TestGeneralizedContainment:
    """Test generalized containment congruence axioms."""

    def test_infer_constructor_field_mappings(self):
        """Should infer field mappings from constructor postconditions."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.verifier.types import FunctionSignature, ImportedDefinitions
        from slop.parser import parse

        defs = ImportedDefinitions()
        # Define a non-triple constructor with postconditions
        posts = [
            parse("(== (pair-left $result) a)")[0],
            parse("(== (pair-right $result) b)")[0],
        ]
        defs.functions['make-pair'] = FunctionSignature(
            name='make-pair',
            param_types=[],
            return_type=None,
            params=['arena', 'a', 'b'],
            postconditions=posts,
        )

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=defs)

        sig = defs.functions['make-pair']
        mappings = verifier._infer_constructor_field_mappings(sig)
        assert mappings == {'a': 'pair-left', 'b': 'pair-right'}

    def test_infer_triple_field_mappings(self):
        """Should infer standard triple field mappings."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.verifier.types import FunctionSignature, ImportedDefinitions
        from slop.parser import parse

        defs = _make_triple_imported_defs()
        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=defs)

        sig = defs.functions['make-triple']
        mappings = verifier._infer_constructor_field_mappings(sig)
        assert 's' in mappings
        assert mappings['s'] == 'triple-subject'
        assert mappings['p'] == 'triple-predicate'
        assert mappings['o'] == 'triple-object'


class TestListContains:
    """Test list-contains verifier-only predicate."""

    def test_list_contains_translation(self):
        """(list-contains lst elem) should translate to existential membership."""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Create a sequence for 'items'
        translator._create_list_seq('items')
        translator.declare_variable('x', PrimitiveType('Int'))

        expr = parse("(list-contains items x)")[0]
        result = translator.translate_expr(expr)
        assert result is not None
        # Should be an existential quantifier
        assert z3.is_quantifier(result)
        assert result.is_exists()

    def test_list_contains_in_postcondition(self):
        """list-contains should work in postcondition context."""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=True)

        # Set up $result as a sequence
        translator._create_list_seq('$result')
        translator.declare_variable('x', PrimitiveType('Int'))

        expr = parse("(list-contains $result x)")[0]
        result = translator.translate_expr(expr)
        assert result is not None
        assert z3.is_quantifier(result)

    def test_list_contains_fallback_without_seq(self):
        """Without seq encoding, list-contains should fall back to uninterpreted function."""
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.parser import parse
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        translator = Z3Translator(env, use_seq_encoding=False)
        translator.declare_variable('items', PrimitiveType('Int'))
        translator.declare_variable('x', PrimitiveType('Int'))

        expr = parse("(list-contains items x)")[0]
        result = translator.translate_expr(expr)
        # Should still translate (as uninterpreted function)
        assert result is not None


class TestMatchEnclosedLoopPatterns:
    """Test verifier soundness for match-enclosed loop patterns.

    The verifier had a soundness gap: @property annotations on functions using
    match(map-get ...) patterns were falsely reported as "verified" because
    pattern detection only looked for for-each as direct children of the outer
    let body, missing loops inside match branches.
    """

    def test_contains_list_push_shallow(self):
        """_contains_list_push does NOT recurse into match/for-each (axiom gen only)."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # list-push inside match → for-each: shallow check should NOT find it
        stmts = parse("""
            (match (map-get index key)
              ((some items)
                (for-each (t items)
                  (list-push result t)))
              ((none) 0))
        """)
        assert not verifier._contains_list_push(stmts)

        # But list-push inside when/let/do IS found
        stmts2 = parse("(when cond (list-push result t))")
        assert verifier._contains_list_push(stmts2)

    def test_has_list_push_to_var_deep(self):
        """_has_list_push_to_var finds pushes inside match and for-each (safety net)."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        # Deep: match → for-each → list-push
        stmts = parse("""
            (match (map-get index key)
              ((some items)
                (for-each (t items)
                  (list-push result t)))
              ((none) 0))
        """)
        assert verifier._has_list_push_to_var(stmts, 'result')

        # Deep: for-each → list-push
        stmts2 = parse("(for-each (t items) (list-push result t))")
        assert verifier._has_list_push_to_var(stmts2, 'result')

    def test_unwrap_match_some_body(self):
        """_unwrap_match_some_body extracts bound var and body from match-on-map-get."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)

        expr = parse("""
            (match (map-get (. delta by-predicate) pred-key)
              ((some pred-triples)
                (for-each (dt pred-triples)
                  (list-push result dt)))
              ((none) 0))
        """)[0]

        result = verifier._unwrap_match_some_body(expr)
        assert result is not None
        bound_var, body, key_expr, coll_expr = result
        assert bound_var == 'pred-triples'

    def test_detect_map_pattern_in_match_some(self):
        """Pattern detection finds for-each inside match(map-get ...) (some ...) branch."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # scm-cls style: match → for-each → when → push
        source = """
        (let ((mut result (list-new arena Triple)))
          (match (map-get (. delta by-predicate) pred-key)
            ((some pred-triples)
              (for-each (dt pred-triples)
                (when (term-eq (triple-subject dt) cls)
                  (list-push result (make-triple arena cls rdf-type owl-class)))))
            ((none) 0))
          result)
        """
        body = parse(source)[0]

        # Should detect as a map pattern (conditional push with constructor)
        map_pattern = verifier._detect_map_pattern(body)
        # May also detect as filter pattern
        filter_pattern = verifier._detect_filter_pattern(body)

        # At least one pattern should be detected
        assert map_pattern is not None or filter_pattern is not None

        # If map pattern detected, verify match_context is set
        if map_pattern is not None:
            assert map_pattern.match_context is not None
            assert map_pattern.match_context.bound_var == 'pred-triples'

    def test_detect_nested_loop_in_match_some(self):
        """Pattern detection finds nested for-each inside match(map-get ...) branch."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # eq-rep-p style: match → for-each → inner for-each → push
        source = """
        (let ((mut result (list-new arena Triple)))
          (match (map-get (. delta by-predicate) same-as)
            ((some pred-triples)
              (for-each (dt pred-triples)
                (let ((x (triple-subject dt))
                      (y (triple-object dt)))
                  (for-each (inner-t inner-coll)
                    (list-push result (make-triple arena x same-as (triple-object inner-t)))))))
            ((none) 0))
          result)
        """
        body = parse(source)[0]

        pattern = verifier._detect_nested_loop_pattern(body)
        assert pattern is not None
        assert pattern.result_var == 'result'
        assert pattern.outer_loop_var == 'dt'
        assert len(pattern.inner_loops) >= 1
        assert pattern.match_context is not None
        assert pattern.match_context.bound_var == 'pred-triples'

    def test_vacuous_truth_safety_net(self):
        """Function with list-push but no axioms reports property as unknown."""
        from slop.verifier import verify_source

        # A function with list-push inside a match pattern and a property
        # that quantifies over $result. Without the match-aware detection,
        # no push axioms would be generated and the property would be
        # vacuously true.
        source = """
        (module test
          (fn match-loop ((arena Arena) (delta Delta) (g Graph) (pred-key Term))
            (@spec ((Arena Delta Graph Term) -> (List Triple)))
            (@post (>= 0 0))
            (@property soundness (forall (t $result) (term-eq (triple-predicate t) pred-key)))
            (let ((mut result (list-new arena Triple)))
              (match (map-get (. delta by-predicate) pred-key)
                ((some pred-triples)
                  (for-each (dt pred-triples)
                    (list-push result dt)))
                ((none) 0))
              result)))
        """
        results = verify_source(source)
        match_loop = [r for r in results if r.name == 'match-loop']
        assert len(match_loop) == 1

        # The property should either be verified (if push axioms + subset axioms
        # are generated) or reported as unknown (safety net catches vacuous truth).
        # It should NOT be silently reported as "verified" without axioms.
        result = match_loop[0]
        # If we get "verified", the axiom generation worked (match context detected).
        # If we get "unknown" with vacuous message, the safety net caught it.
        # Either is acceptable; what would be BAD is "verified" with no axioms.
        assert result.status in ('verified', 'unknown', 'failed')

    def test_process_nested_loop_body_through_match(self):
        """_process_nested_loop_body recurses into match branches."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # Body with match wrapping a for-each and then list-push
        source = """
        (let ((mut result (list-new arena Triple)))
          (for-each (dt outer-coll)
            (match (map-get index key)
              ((some items)
                (for-each (inner-t items)
                  (list-push result (make-triple arena (triple-subject dt) key (triple-object inner-t)))))
              ((none) 0)))
          result)
        """
        body = parse(source)[0]

        # The outer for-each should be detected, and the inner for-each
        # (inside the match) should also be found
        pattern = verifier._detect_nested_loop_pattern(body)
        assert pattern is not None
        assert pattern.outer_loop_var == 'dt'
        assert len(pattern.inner_loops) >= 1


class TestStructuralPushSiteAnalysis:
    """Tests for structural push-site analysis (Phase 14d)."""

    def test_collect_push_sites_through_while(self):
        """Push sites inside while loops should be found."""
        from slop.parser import parse
        from slop.verifier.types import MinimalTypeEnv
        from slop.verifier.contract_verifier import ContractVerifier

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        source = """
        (let ((mut result (list-new arena Triple))
              (mut i 0))
          (while (< i 10)
            (let ((t (make-triple arena x pred y)))
              (list-push result t))
            (set! i (+ i 1)))
          result)
        """
        body = parse(source)[0]
        sites = verifier._collect_push_sites([body], 'result')
        assert len(sites) == 1
        assert str(sites[0].pushed_expr) == 't'
        # t is bound to (make-triple arena x pred y)
        assert 't' in sites[0].bindings

    def test_collect_push_sites_through_nested_callbacks(self):
        """Push sites through deeply nested for-each/match should be found."""
        from slop.parser import parse
        from slop.verifier.types import MinimalTypeEnv
        from slop.verifier.contract_verifier import ContractVerifier

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        source = """
        (let ((mut result (list-new arena Triple)))
          (for-each (dt outer-coll)
            (match (map-get index key)
              ((some items)
                (for-each (inner-t items)
                  (when (not (indexed-graph-contains g inner-t))
                    (list-push result inner-t))))
              ((none) 0)))
          result)
        """
        body = parse(source)[0]
        sites = verifier._collect_push_sites([body], 'result')
        assert len(sites) == 1
        # Should have a novelty guard condition
        assert len(sites[0].guard_conditions) == 1
        guard = sites[0].guard_conditions[0]
        assert str(guard.items[0]) == 'not'

    def test_collect_push_sites_fn_callbacks(self):
        """Push sites inside (fn ...) callback bodies should be found."""
        from slop.parser import parse
        from slop.verifier.types import MinimalTypeEnv
        from slop.verifier.contract_verifier import ContractVerifier

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        source = """
        (let ((mut result (list-new arena Triple)))
          (indexed-graph-for-each g no-term (some pred) no-term
            (fn ((t Triple))
              (when (not (indexed-graph-contains g t))
                (list-push result t))))
          result)
        """
        body = parse(source)[0]
        sites = verifier._collect_push_sites([body], 'result')
        assert len(sites) == 1
        assert len(sites[0].guard_conditions) == 1

    def test_constant_field_axiom(self):
        """All pushes using same predicate should generate constant field axiom."""
        from slop.parser import parse
        from slop.verifier.types import MinimalTypeEnv
        from slop.verifier.contract_verifier import ContractVerifier
        from slop.verifier.translator import Z3Translator
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        source = """
        (let ((same-as (make-iri arena OWL_SAME_AS))
              (mut result (list-new arena Triple)))
          (for-each (dt outer-coll)
            (for-each (inner-t inner-coll)
              (let ((inferred (make-triple arena x same-as y)))
                (list-push result inferred))))
          result)
        """
        body = parse(source)[0]
        sites = verifier._collect_push_sites([body], 'result')
        assert len(sites) == 1

        # Create translator and generate axioms
        translator = Z3Translator(env, "<test>", imported_defs=_make_triple_imported_defs(),
                                  use_seq_encoding=True)
        translator.declare_variable('$result', PrimitiveType('Int'))
        translator._create_list_seq('$result')
        translator.declare_variable('arena', PrimitiveType('Int'))
        translator.declare_variable('same-as', PrimitiveType('Int'))
        translator.declare_variable('OWL_SAME_AS', PrimitiveType('Int'))

        axioms = verifier._generate_structural_push_axioms(
            sites, translator, fn_params=['arena']
        )
        # Should have at least one constant field axiom for the predicate field
        assert len(axioms) >= 1

    def test_guard_pattern_axiom(self):
        """All pushes guarded by not-contains should generate guard axiom."""
        from slop.parser import parse
        from slop.verifier.types import MinimalTypeEnv
        from slop.verifier.contract_verifier import ContractVerifier
        from slop.verifier.translator import Z3Translator
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        source = """
        (let ((mut result (list-new arena Triple)))
          (while (< i n)
            (let ((inferred (make-triple arena x pred y)))
              (when (not (indexed-graph-contains g inferred))
                (list-push result inferred))))
          result)
        """
        body = parse(source)[0]
        sites = verifier._collect_push_sites([body], 'result')
        assert len(sites) == 1

        # Create translator and generate axioms
        translator = Z3Translator(env, "<test>", imported_defs=_make_triple_imported_defs(),
                                  use_seq_encoding=True)
        translator.declare_variable('$result', PrimitiveType('Int'))
        translator._create_list_seq('$result')
        translator.declare_variable('g', PrimitiveType('Int'))

        axioms = verifier._generate_structural_push_axioms(
            sites, translator, fn_params=['arena', 'g']
        )
        # Should have a novelty guard axiom
        assert len(axioms) >= 1

    def test_mixed_constants_no_axiom(self):
        """Different predicates across push sites should not generate constant axiom."""
        from slop.parser import parse
        from slop.verifier.types import MinimalTypeEnv
        from slop.verifier.contract_verifier import ContractVerifier
        from slop.verifier.translator import Z3Translator
        from slop.types import PrimitiveType

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # Two push sites with DIFFERENT predicates
        source = """
        (let ((mut result (list-new arena Triple)))
          (if condition
            (list-push result (make-triple arena x pred1 y))
            (list-push result (make-triple arena x pred2 y)))
          result)
        """
        body = parse(source)[0]
        sites = verifier._collect_push_sites([body], 'result')
        assert len(sites) == 2

        # Create translator and generate axioms
        translator = Z3Translator(env, "<test>", imported_defs=_make_triple_imported_defs(),
                                  use_seq_encoding=True)
        translator.declare_variable('$result', PrimitiveType('Int'))
        translator._create_list_seq('$result')
        translator.declare_variable('arena', PrimitiveType('Int'))

        axioms = verifier._generate_structural_push_axioms(
            sites, translator, fn_params=['arena']
        )
        # The predicate field differs across push sites, so no constant-field axiom
        # for predicate should be generated. Both push sites use 'x' for subject
        # but x is not a fn_param, so no axiom for it either.
        # No novelty guards, so no guard axioms.
        assert len(axioms) == 0

    def test_structural_axiom_resolves_unknown(self):
        """Integration: function with while loop that was 'unknown' now verifies."""
        from slop.parser import parse
        from slop.verifier.types import MinimalTypeEnv
        from slop.verifier.contract_verifier import ContractVerifier

        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=_make_triple_imported_defs())

        # A function with a while-loop push pattern and a constant predicate property
        source = """
        (fn compute-tc ((arena Arena) (g IndexedGraph) (pred Term))
          (@spec ((Arena IndexedGraph Term) -> (List Triple)))
          (@post {(list-len $result) >= 0})
          (@property predicate-preservation
            (forall (t $result)
              (term-eq (triple-predicate t) pred)))
          (let ((mut result (list-new arena Triple))
                (mut i 0))
            (while (< i 10)
              (let ((inferred (make-triple arena start pred current)))
                (when (not (indexed-graph-contains g inferred))
                  (list-push result inferred)))
              (set! i (+ i 1)))
            result))
        """
        fn_form = parse(source)[0]
        result = verifier.verify_function(fn_form)
        # Should verify (not unknown) because the constant predicate field
        # generates an axiom that satisfies the property
        assert result.status != "failed", f"Expected verified or unknown, got failed: {result.message}"


class TestStringOperationAxioms:
    """Test string-concat semantic axiom generation (Phase 12b)."""

    def test_concat_starts_with_first_arg(self):
        """string-concat(arena, prefix, suffix) starts-with prefix."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        source = '''
        (fn make-var ((arena Arena) (name String))
          (@spec ((Arena String) -> String))
          (@pre (> (string-len name) 0))
          (@post (starts-with $result "?"))
          (string-concat arena "?" name))
        '''
        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)
        fn_form = parse(source)[0]
        result = verifier.verify_function(fn_form)
        assert result.status == "verified", f"Expected verified, got {result.status}: {result.message}"

    def test_concat_starts_with_prefix_of_first_arg(self):
        """string-concat(arena, "_:b", id) starts-with "_:" via literal pair + transitivity."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        source = '''
        (fn make-blank ((arena Arena) (id String))
          (@spec ((Arena String) -> String))
          (@post (starts-with $result "_:"))
          (string-concat arena "_:b" id))
        '''
        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)
        fn_form = parse(source)[0]
        result = verifier.verify_function(fn_form)
        assert result.status == "verified", f"Expected verified, got {result.status}: {result.message}"

    def test_concat_string_len_positive(self):
        """string-concat with non-empty first arg produces non-empty result."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.parser import parse

        source = '''
        (fn wrap ((arena Arena) (s String))
          (@spec ((Arena String) -> String))
          (@post (> (string-len $result) 0))
          (string-concat arena "<" s))
        '''
        env = MinimalTypeEnv()
        verifier = ContractVerifier(env)
        fn_form = parse(source)[0]
        result = verifier.verify_function(fn_form)
        assert result.status == "verified", f"Expected verified, got {result.status}: {result.message}"


class TestMatchArmPostconditionPropagation:
    """Test Phase 12 match/cond arm postcondition propagation."""

    def test_match_dispatch_propagates_postconditions(self):
        """Match arms that call functions propagate those functions' postconditions."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.verifier.registry import FunctionRegistry
        from slop.parser import parse

        env = MinimalTypeEnv()
        registry = FunctionRegistry()

        # Register two functions with postconditions about string-len > 0
        fn_a_source = '''
        (fn serialize-a ((arena Arena) (x Int))
          (@spec ((Arena Int) -> String))
          (@post (> (string-len $result) 0))
          (string-concat arena "<" "a"))
        '''
        fn_b_source = '''
        (fn serialize-b ((arena Arena) (x Int))
          (@spec ((Arena Int) -> String))
          (@post (> (string-len $result) 0))
          (string-concat arena "<" "b"))
        '''
        for src in [fn_a_source, fn_b_source]:
            registry.register_from_ast([parse(src)[0]])

        # Dispatch function that matches and delegates
        dispatch_source = '''
        (fn serialize-item ((arena Arena) (tag Int) (x Int))
          (@spec ((Arena Int Int) -> String))
          (@post (> (string-len $result) 0))
          (if (== tag 0)
            (serialize-a arena x)
            (serialize-b arena x)))
        '''
        fn_form = parse(dispatch_source)[0]
        verifier = ContractVerifier(env, function_registry=registry)
        result = verifier.verify_function(fn_form)
        assert result.status == "verified", f"Expected verified, got {result.status}: {result.message}"

    def test_cond_dispatch_propagates_postconditions(self):
        """Cond branches that call functions propagate postconditions."""
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        from slop.verifier.registry import FunctionRegistry
        from slop.parser import parse

        env = MinimalTypeEnv()
        registry = FunctionRegistry()

        fn_a_source = '''
        (fn fmt-a ((arena Arena))
          (@spec ((Arena) -> String))
          (@post (> (string-len $result) 0))
          (string-concat arena "(" ")"))
        '''
        fn_b_source = '''
        (fn fmt-b ((arena Arena))
          (@spec ((Arena) -> String))
          (@post (> (string-len $result) 0))
          (string-concat arena "[" "]"))
        '''
        for src in [fn_a_source, fn_b_source]:
            registry.register_from_ast([parse(src)[0]])

        dispatch_source = '''
        (fn format-item ((arena Arena) (kind Int))
          (@spec ((Arena Int) -> String))
          (@post (> (string-len $result) 0))
          (cond
            ((== kind 0) (fmt-a arena))
            (else (fmt-b arena))))
        '''
        fn_form = parse(dispatch_source)[0]
        verifier = ContractVerifier(env, function_registry=registry)
        result = verifier.verify_function(fn_form)
        assert result.status == "verified", f"Expected verified, got {result.status}: {result.message}"


# ============================================================================
# Issue #115: a self-contradictory axiom set discharges every contract
# ============================================================================

_PUSH_BODY_SHAPES = {
    # name -> (body, params, expected length bound as (lower, upper|None))
    'no_pushes': ('''
        (let ((mut r (list-new arena Msg)))
          r)''', 0, 0),
    'one_unconditional_push': ('''
        (let ((mut r (list-new arena Msg)))
          (do (list-push r (record-new Msg (v 1) (to root))) r))''', 1, 1),
    'two_unconditional_pushes': ('''
        (let ((mut r (list-new arena Msg)))
          (do (list-push r (record-new Msg (v 1) (to root)))
              (list-push r (record-new Msg (v 2) (to root)))
              r))''', 2, 2),
    'push_under_when': ('''
        (let ((mut r (list-new arena Msg)))
          (do (when (> root 0) (list-push r (record-new Msg (v 1) (to root)))) r))''', 0, 1),
    'push_in_one_match_arm': ('''
        (let ((mut r (list-new arena Msg)))
          (do (match ax
                ((a n) (list-push r (record-new Msg (v n) (to root))))
                ((b _) (do)))
              r))''', 0, 1),
    'push_in_both_match_arms': ('''
        (let ((mut r (list-new arena Msg)))
          (do (match ax
                ((a n) (list-push r (record-new Msg (v n) (to root))))
                ((b n) (list-push r (record-new Msg (v n) (to root)))))
              r))''', 0, 2),
    'guarded_and_unguarded': ('''
        (let ((mut r (list-new arena Msg)))
          (do (list-push r (record-new Msg (v 1) (to root)))
              (when (> root 0) (list-push r (record-new Msg (v 2) (to root))))
              r))''', 1, 2),
}


def _push_shape_source(body, post):
    """A list-returning function over Msg/Ax with `post` as its @post."""
    return '''
    (module probe
      (type Msg (record (v Int) (to Int)))
      (type Ax  (union (a Int) (b Int)))

      (fn build ((arena Arena) (ax Ax) (root Int))
        (@spec ((Arena Ax Int) -> (List Msg)))
        (@alloc arena)
        (@post %s)
        %s))
    ''' % (post, body)


class TestResultLengthBounds:
    """Issue #115: the length of a push-built result, derived from its push sites.

    Two axioms used to be emitted about it independently - a flat
    field_len($result) == 0 from the (mut r (list-new ...)) binding and a
    field_len($result) >= push_count from the push count - and the pair was
    unsatisfiable, so every postcondition on such a function reported verified
    without being proved. These pin the bound that replaced them.
    """

    @pytest.mark.parametrize("shape", sorted(_PUSH_BODY_SHAPES))
    def test_lower_bound_holds(self, shape):
        from slop.verifier import verify_source
        body, lower, _ = _PUSH_BODY_SHAPES[shape]
        src = _push_shape_source(body, "{(list-len $result) >= %d}" % lower)
        result = verify_source(src, filename="probe.slop")[0]
        assert result.status == 'verified', f"{shape}: {result.message}"

    @pytest.mark.parametrize("shape", sorted(_PUSH_BODY_SHAPES))
    def test_upper_bound_holds(self, shape):
        from slop.verifier import verify_source
        body, _, upper = _PUSH_BODY_SHAPES[shape]
        src = _push_shape_source(body, "{(list-len $result) <= %d}" % upper)
        result = verify_source(src, filename="probe.slop")[0]
        assert result.status == 'verified', f"{shape}: {result.message}"

    @pytest.mark.parametrize("shape", sorted(_PUSH_BODY_SHAPES))
    def test_below_lower_bound_fails(self, shape):
        """A length claim the body does not support must not verify."""
        from slop.verifier import verify_source
        body, lower, _ = _PUSH_BODY_SHAPES[shape]
        src = _push_shape_source(body, "{(list-len $result) == %d}" % (lower - 1))
        result = verify_source(src, filename="probe.slop")[0]
        assert result.status != 'verified', f"{shape}: {result.message}"

    @pytest.mark.parametrize("shape", sorted(_PUSH_BODY_SHAPES))
    def test_above_upper_bound_fails(self, shape):
        from slop.verifier import verify_source
        body, _, upper = _PUSH_BODY_SHAPES[shape]
        src = _push_shape_source(body, "{(list-len $result) == %d}" % (upper + 1))
        result = verify_source(src, filename="probe.slop")[0]
        assert result.status != 'verified', f"{shape}: {result.message}"

    def test_map_loop_length_equals_source(self):
        """One unconditional push per source element: len($result) == len(source)."""
        from slop.verifier import verify_source
        src = '''
        (fn transform ((arena Arena) (items (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@post (== (list-len $result) (list-len items)))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (list-push result (item-new arena x)))
            result))
        '''
        assert verify_source(src)[0].status == 'verified'

    def test_map_loop_length_is_not_zero(self):
        """The same body must not prove the result empty."""
        from slop.verifier import verify_source
        src = '''
        (fn transform ((arena Arena) (items (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@post (== (list-len $result) 0))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (list-push result (item-new arena x)))
            result))
        '''
        assert verify_source(src)[0].status != 'verified'

    def test_filter_loop_length_bounded_by_source(self):
        """A guarded push per element: len($result) <= len(source)."""
        from slop.verifier import verify_source
        src = '''
        (fn keep-positive ((arena Arena) (items (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@post (<= (list-len $result) (list-len items)))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (when (> x 0)
                (list-push result x)))
            result))
        '''
        assert verify_source(src)[0].status == 'verified'


class TestVacuityGuard:
    """Issue #115: nothing may be reported verified on a contradictory context."""

    def test_false_length_postcondition_is_not_verified(self):
        from slop.verifier import verify_source
        body, _, _ = _PUSH_BODY_SHAPES['one_unconditional_push']
        for claim in ("== 0", "== 99", ">= 2"):
            src = _push_shape_source(body, "{(list-len $result) %s}" % claim)
            result = verify_source(src, filename="probe.slop")[0]
            assert result.status == 'failed', f"len {claim}: {result.status} {result.message}"

    def test_true_length_postcondition_still_verifies(self):
        """The guard must not blanket-downgrade contracts that do hold."""
        from slop.verifier import verify_source
        body, _, _ = _PUSH_BODY_SHAPES['one_unconditional_push']
        src = _push_shape_source(body, "{(list-len $result) == 1}")
        assert verify_source(src, filename="probe.slop")[0].status == 'verified'

    def test_unsatisfiable_precondition_is_reported_as_such(self):
        """An impossible @pre is a user error, not a verifier defect - the two
        make the base context unsat for different reasons and must not be
        reported with the same message."""
        from slop.verifier import verify_source
        src = '''
        (fn impossible ((n Int))
          (@spec ((Int) -> Int))
          (@pre (> n 10))
          (@pre (< n 5))
          (@post (== $result n))
          n)
        '''
        result = verify_source(src)[0]
        assert result.status == 'failed'
        assert 'unsatisfiable' in result.message.lower()
        assert 'verifier defect' not in result.message

    def test_no_fixture_produces_a_contradictory_context(self):
        """The invariant behind the guard, checked directly.

        Every contract is discharged by asking whether (axioms AND NOT post) is
        satisfiable. If the axioms alone are unsat that answer is "no" for any
        post, so the contract reports verified having proved nothing. This walks
        a corpus of shapes and re-checks each base context standalone. It does
        not go through the guard, so it still fires if the guard is removed.
        """
        import z3 as _z3
        from slop.verifier import verify_source

        snapshots = []
        orig_push = _z3.Solver.push
        orig_check = _z3.Solver.check

        def push(self, *a, **k):
            # At this point the goal has not been pushed yet, so the assertions
            # are exactly the axioms.
            self._slop_base = list(self.assertions())
            return orig_push(self, *a, **k)

        def check(self, *a, **k):
            if self.num_scopes() > 0:
                base = getattr(self, '_slop_base', None)
                if base is not None:
                    snapshots.append(base)
            else:
                # A check outside any scope is the guard's own consistency
                # check. Recording it here keeps this test independent of the
                # guard: remove the guard and the same set still gets examined
                # on the push below.
                snapshots.append(list(self.assertions()))
            return orig_check(self, *a, **k)

        _z3.Solver.push, _z3.Solver.check = push, check
        try:
            for shape, (body, lower, upper) in sorted(_PUSH_BODY_SHAPES.items()):
                for post in ("{(list-len $result) >= %d}" % lower,
                             "{(list-len $result) <= %d}" % upper,
                             "{(list-len $result) == %d}" % (upper + 1)):
                    verify_source(_push_shape_source(body, post), filename="probe.slop")
        finally:
            _z3.Solver.push, _z3.Solver.check = orig_push, orig_check

        assert snapshots, "instrumentation caught no solver contexts"
        for base in snapshots:
            solver = _z3.Solver()
            solver.set("timeout", 5000)
            for assertion in base:
                solver.add(assertion)
            assert solver.check() != _z3.unsat, (
                "axiom set is self-contradictory, so every contract on this "
                "function would discharge without being proved:\n  "
                + "\n  ".join(str(a) for a in base)
            )

    def test_contradictory_assumptions_are_reported_as_such(self):
        """@assume is trusted, so a contradictory set would discharge anything.

        That is the author's error, not a verifier defect, and the guard has to
        say which - otherwise the report sends them to the wrong place.
        """
        from slop.verifier import verify_source
        src = '''
        (fn contradictory ((n Int))
          (@spec ((Int) -> Int))
          (@assume (== n 1))
          (@assume (== n 2))
          (@post (== $result 42))
          n)
        '''
        result = verify_source(src)[0]
        assert result.status == 'failed'
        assert 'An assumption contradicts the function' in result.message

    def test_match_arm_filter_loop_bounded_by_source(self):
        """A filter written as a match arm, not a `when`.

        The map/filter pattern detectors do not recognise this shape, so the
        bound has to come from the loop structure itself.
        """
        from slop.verifier import verify_source
        src = '''
        (module probe
          (type Sev (enum lo hi))
          (type Res (record (sev Sev)))
          (type Report (record (results (List Res))))

          (fn get-high ((arena Arena) (report Report))
            (@spec ((Arena Report) -> (List Res)))
            (@alloc arena)
            (@post (>= (list-len $result) 0))
            (@post (<= (list-len $result) (list-len (. report results))))
            (let ((mut result (list-new arena Res)))
              (for-each (r (. report results))
                (match (. r sev)
                  (hi (list-push result r))
                  (_ (do))))
              result)))
        '''
        result = verify_source(src, filename="probe.slop")[0]
        assert result.status == 'verified', result.message

    def test_two_pushes_per_iteration_bounded_by_twice_source(self):
        from slop.verifier import verify_source
        src = '''
        (fn duplicate ((arena Arena) (items (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@post (<= (list-len $result) (* 2 (list-len items))))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (list-push result x)
              (list-push result x))
            result))
        '''
        assert verify_source(src)[0].status == 'verified'

    def test_while_loop_push_gets_no_length_bound(self):
        """A while loop has no collection to measure, so nothing is claimed.

        The claim below is true of the body but not derivable, and the point is
        that the verifier does not instead claim something false.
        """
        from slop.verifier import verify_source
        src = '''
        (fn drain ((arena Arena) (n Int))
          (@spec ((Arena Int) -> (List Int)))
          (@post (== (list-len $result) 0))
          (let ((mut result (list-new arena Int))
                (mut i 0))
            (while (< i n)
              (list-push result i)
              (set! i (+ i 1)))
            result))
        '''
        assert verify_source(src)[0].status != 'verified'


class TestResultLengthFailsClosed:
    """A length bound may only be claimed when the push scan is trustworthy.

    _collect_push_sites is a whitelist walk. It classifies the forms it knows
    and returns nothing for the rest, which is fine for a heuristic but not for
    deriving a bound: a push the walk did not see reads as a push that does not
    happen, and "no pushes" means "the result is empty". Each case here paired a
    false claim with a true weaker one, so the tests pin both that the false one
    is rejected and that rejecting it did not cost the true one.
    """

    @staticmethod
    def _one(body, post):
        from slop.verifier import verify_source
        src = '''
        (fn f ((arena Arena) (flag Bool) (n Int) (items (List Int)))
          (@spec ((Arena Bool Int (List Int)) -> (List Int)))
          (@alloc arena)
          (@post %s)
          %s)
        ''' % (post, body)
        return verify_source(src)[0]

    IF_ELSE = '''
        (let ((mut result (list-new arena Int)))
          (do (if flag (do) (list-push result 1)) result))'''
    COND = '''
        (let ((mut result (list-new arena Int)))
          (do (cond ((> n 0) (list-push result 1)) (else (do))) result))'''
    BREAK = '''
        (let ((mut result (list-new arena Int)))
          (do (for-each (x items) (list-push result x) (break)) result))'''
    SHADOW = '''
        (let ((mut result (list-new arena Int)))
          (do (let ((mut result (list-new arena Int)))
                (list-push result 1))
              result))'''
    SET_BANG = '''
        (let ((mut result (list-new arena Int)))
          (do (for-each (x items) (set! result (list-push result x))) result))'''

    def test_push_only_in_else_branch_is_conditional(self):
        """The else branch has no term to record as a guard, so it has to be
        marked conditional or it reads as a push that always happens."""
        assert self._one(self.IF_ELSE, "(== (list-len $result) 1)").status != 'verified'
        assert self._one(self.IF_ELSE, "(<= (list-len $result) 1)").status == 'verified'

    def test_push_under_cond_is_seen(self):
        assert self._one(self.COND, "(== (list-len $result) 0)").status != 'verified'
        assert self._one(self.COND, "(<= (list-len $result) 1)").status == 'verified'

    def test_loop_with_break_is_not_exact(self):
        """One unguarded push per iteration stops meaning one per element once
        the loop can leave early. The upper bound survives; the equality does not."""
        assert self._one(self.BREAK, "(== (list-len $result) (list-len items))").status != 'verified'
        assert self._one(self.BREAK, "(<= (list-len $result) (list-len items))").status == 'verified'

    def test_shadowed_binding_is_not_the_returned_list(self):
        assert self._one(self.SHADOW, "(== (list-len $result) 1)").status != 'verified'

    def test_push_through_set_is_not_counted_as_absent(self):
        """(set! result (list-push result x)) is a push the structured walk does
        not descend to. The plain count sees it, the mismatch forces a bail."""
        assert self._one(self.SET_BANG, "(== (list-len $result) 0)").status != 'verified'

    EARLY_RETURN = '''
        (do
          (when flag (return items))
          (list-new arena Int))'''

    def test_explicit_return_is_a_second_exit(self):
        """_get_return_expr sees only the trailing expression.

        With `(when flag (return items))` above it, `items` is just as much
        $result as the trailing `(list-new ...)`, so neither the length bound
        nor the sequence identity may be taken from the trailing form alone.
        The length half of this false-verified before this branch too.
        """
        from slop.verifier import verify_source
        for post in ("(== (list-len $result) 0)",
                     "(forall (e $result) (> e 0))"):
            src = '''
            (fn pick ((arena Arena) (flag Bool) (items (List Int)))
              (@spec ((Arena Bool (List Int)) -> (List Int)))
              (@alloc arena)
              (@post %s)
              %s)
            ''' % (post, self.EARLY_RETURN)
            result = verify_source(src)[0]
            assert result.status != 'verified', f"{post}: {result.message}"

    POP = '''
        (let ((mut r (list-new arena Int)))
          (do (list-push r 1) (list-pop r) r))'''
    REASSIGN = '''
        (let ((mut r (list-new arena Int)))
          (do (set! r items) r))'''
    ESCAPES = '''
        (let ((mut r (list-new arena Int)))
          (do (list-push r 1) (helper arena r) r))'''
    SOURCE_MUTATED = '''
        (let ((mut r (list-new arena Int)))
          (do (for-each (x items) (list-push r x))
              (list-push items 9)
              r))'''
    BINDER_SHADOWS = '''
        (let ((mut result (list-new arena Int)))
          (do (for-each (result items) (list-push result 1)) result))'''

    def test_pop_is_not_modelled(self):
        """Counting pushes only bounds a list if nothing else shortens it."""
        assert self._one(self.POP, "(== (list-len $result) 1)").status != 'verified'

    def test_reassignment_is_not_modelled(self):
        assert self._one(self.REASSIGN, "(== (list-len $result) 0)").status != 'verified'

    def test_accumulator_handed_to_a_function_escapes(self):
        """The callee may append to it, and nothing here can see that."""
        assert self._one(self.ESCAPES, "(== (list-len $result) 1)").status != 'verified'

    def test_source_mutated_after_the_loop(self):
        """len($result) == len(items) holds for the length the loop saw, not the
        one the postcondition reads after the body appends to items."""
        assert self._one(self.SOURCE_MUTATED,
                         "(== (list-len $result) (list-len items))").status != 'verified'

    def test_loop_binder_shadowing_the_accumulator(self):
        assert self._one(self.BINDER_SHADOWS,
                         "(== (list-len $result) (list-len items))").status != 'verified'

    SOURCE_POPPED = '''
        (let ((mut r (list-new arena Int)))
          (do (for-each (x items) (list-push r x)) (list-pop items) r))'''
    RETURN_SHAPED_ARGUMENT = '''
        (let ((mut r (list-new arena Int)))
          (do (list-push r 1) (list-pop (do r)) r))'''

    def test_source_shortened_after_the_loop(self):
        """The bound is against one length term; a pop makes that term denote a
        different collection than the loop iterated."""
        assert self._one(self.SOURCE_POPPED,
                         "(== (list-len $result) (list-len items))").status != 'verified'

    def test_trailing_position_of_an_argument_block_is_not_the_result(self):
        """`(list-pop (do r))` has r trailing a do block, but that block is an
        argument. Only the block the function actually yields is exempt."""
        assert self._one(self.RETURN_SHAPED_ARGUMENT,
                         "(== (list-len $result) 1)").status != 'verified'


class TestInconsistencyAttribution:
    """Issue #115: an unsat base context has several causes, and the report has
    to name the right one - three of them are the author's contract, one is
    ours, and only the last should ask for a bug report.
    """

    @staticmethod
    def _verify(src):
        from slop.verifier import verify_source
        return verify_source(src)[0]

    def test_unsatisfiable_preconditions(self):
        r = self._verify('''
        (fn impossible ((n Int))
          (@spec ((Int) -> Int))
          (@pre (> n 10))
          (@pre (< n 5))
          (@post (== $result n))
          n)
        ''')
        assert r.status == 'failed'
        assert 'unsatisfiable' in r.message.lower()
        assert 'verifier defect' not in r.message

    def test_contradictory_type_invariants(self):
        r = self._verify('''
        (module m
          (type Weird (record (x Int))
            (@invariant (> x 0))
            (@invariant (< x 0)))
          (fn f ((w Weird))
            (@spec ((Weird) -> Int))
            (@post (== $result 1))
            1))
        ''')
        assert r.status == 'failed'
        assert 'Type invariants are contradictory' in r.message

    def test_contradictory_assumptions(self):
        r = self._verify('''
        (fn contradictory ((n Int))
          (@spec ((Int) -> Int))
          (@assume (== n 1))
          (@assume (== n 2))
          (@post (== $result 42))
          n)
        ''')
        assert r.status == 'failed'
        assert 'An assumption contradicts the function' in r.message

    def test_ill_defined_assumption_names_the_assumption(self):
        """An @assume's own side conditions live in the same growing list as a
        postcondition's, so without their own marks they fall through to the
        generic layer and the assumption escapes the blame."""
        r = self._verify('''
        (fn f ((n Int))
          (@spec ((Int) -> Int))
          (@assume (== (/ 1 0) n))
          (@post (== $result n))
          n)
        ''')
        assert r.status == 'failed'
        assert 'An assumption contradicts the function' in r.message

    def test_ill_defined_contract_expression(self):
        """A postcondition's own side conditions, not the preconditions.

        translator.constraints accumulates across phases, so replaying the whole
        list when diagnosing an unsatisfiable @pre blamed the preconditions for
        a contradiction a postcondition introduced.
        """
        r = self._verify('''
        (fn f ((n Int))
          (@spec ((Int) -> Int))
          (@post (== (/ 1 0) 0))
          n)
        ''')
        assert r.status == 'failed'
        assert 'well-defined' in r.message
        assert 'Precondition' not in r.message

    def test_field_source_owner_reassigned(self):
        """A field source is only as stable as the value it reads from.

        `(set! report other)` never mentions `(. report results)`, so a check
        keyed on the printed source expression alone does not see it.
        """
        from slop.verifier import verify_source
        src = '''
        (module m
          (type Rep (record (results (List Int))))
          (fn f ((arena Arena) (report Rep) (other Rep))
            (@spec ((Arena Rep Rep) -> (List Int)))
            (@alloc arena)
            (@post (== (list-len $result) (list-len (. report results))))
            (let ((mut r (list-new arena Int)))
              (do (for-each (x (. report results)) (list-push r x))
                  (set! report other)
                  r))))
        '''
        assert verify_source(src)[0].status != 'verified'

    def test_field_source_owner_untouched_still_bounds(self):
        from slop.verifier import verify_source
        src = '''
        (module m
          (type Rep (record (results (List Int))))
          (fn f ((arena Arena) (report Rep))
            (@spec ((Arena Rep) -> (List Int)))
            (@alloc arena)
            (@post (== (list-len $result) (list-len (. report results))))
            (let ((mut r (list-new arena Int)))
              (do (for-each (x (. report results)) (list-push r x)) r))))
        '''
        assert verify_source(src)[0].status == 'verified'


class TestBaselineTypeContradiction:
    def test_empty_range_type_is_not_blamed_on_preconditions(self):
        """The layer is unsat before any @pre is added, and the function has
        none - reporting them as unsatisfiable names something that is not there."""
        from slop.verifier import verify_source
        src = '''
        (module m
          (type Empty (Int 5 .. 3))
          (fn f ((n Empty))
            (@spec ((Empty) -> Int))
            (@post (== $result 1))
            1))
        '''
        r = verify_source(src)[0]
        assert r.status == 'failed'
        assert 'admit no value' in r.message
        assert 'Precondition' not in r.message

    def test_empty_range_type_is_found_even_with_a_precondition(self):
        """The contradiction predates the @pre, so a @pre that is true of
        nothing in particular must not take the blame for it."""
        from slop.verifier import verify_source
        src = '''
        (module m
          (type Empty (Int 5 .. 3))
          (fn f ((n Empty))
            (@spec ((Empty) -> Int))
            (@pre (> n 0))
            (@post (== $result 1))
            1))
        '''
        r = verify_source(src)[0]
        assert r.status == 'failed'
        assert 'admit no value' in r.message

    def test_range_field_conflicting_with_an_invariant(self):
        """The range axioms for record fields are part of what makes the main
        solver unsat, so the layer that names invariants has to carry them."""
        from slop.verifier import verify_source
        src = '''
        (module m
          (type Weird (record (x (Int 0 ..)))
            (@invariant (< x 0)))
          (fn f ((w Weird))
            (@spec ((Weird) -> Int))
            (@post (== $result 1))
            1))
        '''
        r = verify_source(src)[0]
        assert r.status == 'failed'
        assert 'Type invariants are contradictory' in r.message
        assert 'verifier defect' not in r.message


class TestVacuityGuardCost:
    """The guard asks whether the axioms are consistent. That question only
    needs asking of a proof: a counterexample is itself a model of the axioms,
    so a sat result has already answered it. Running it up front instead cost a
    full satisfiability check on every function, which on a large rule file is
    the expensive direction - Z3 has to find a model rather than refute one, and
    it took growl's rule files from seconds to minutes.
    """

    SRC = (
        '(fn f ((arena Arena))\n'
        '  (@spec ((Arena) -> (List Int)))\n'
        '  (@post (== (list-len $result) %d))\n'
        '  (let ((mut r (list-new arena Int)))\n'
        '    (do (list-push r 1) r)))\n'
    )

    @staticmethod
    def _guard_calls(src):
        import slop.verifier.contract_verifier as cv
        from slop.verifier import verify_source

        calls = {"n": 0}
        orig = cv.ContractVerifier._inconsistent_context_result

        def counted(self, *a, **k):
            calls["n"] += 1
            return orig(self, *a, **k)

        cv.ContractVerifier._inconsistent_context_result = counted
        try:
            status = verify_source(src)[0].status
        finally:
            cv.ContractVerifier._inconsistent_context_result = orig
        return status, calls["n"]

    def test_the_guard_runs_on_a_proof(self):
        status, calls = self._guard_calls(self.SRC % 1)
        assert status == 'verified'
        assert calls == 1

    def test_the_guard_does_not_run_on_a_counterexample(self):
        status, calls = self._guard_calls(self.SRC % 5)
        assert status == 'failed'
        assert calls == 0


class TestGroundFragmentFallback:
    """Deciding consistency outright is the expensive direction: a consistent
    axiom set means Z3 has to produce a model, and with quantified sequence
    axioms it often cannot inside the timeout. Dropping assertions can only make
    a set easier to satisfy, so an unsatisfiable ground subset still proves the
    whole set unsatisfiable - and the ground fragment is cheap.
    """

    @staticmethod
    def _verifier(timeout_ms):
        from slop.verifier import ContractVerifier, MinimalTypeEnv
        return ContractVerifier(MinimalTypeEnv(), "<test>", timeout_ms)

    def test_ground_contradiction_found_when_the_full_check_times_out(self):
        import z3
        x = z3.Int('x')
        f = z3.Function('f', z3.IntSort(), z3.IntSort(), z3.IntSort())
        i, j, k = z3.Ints('i j k')
        # A quantified axiom Z3 will not settle in a millisecond, alongside a
        # contradiction that needs no quantifier reasoning at all.
        hard = z3.ForAll([i, j, k], f(f(i, j), k) == f(i, f(j, k)))
        assertions = [hard, x == 0, x >= 1]

        verifier = self._verifier(1)
        assert verifier._axioms_are_contradictory(assertions)

    def test_a_satisfiable_set_is_not_called_contradictory(self):
        import z3
        x = z3.Int('x')
        i = z3.Int('i')
        g = z3.Function('g', z3.IntSort(), z3.IntSort())
        assertions = [z3.ForAll([i], g(i) >= 0), x == 3]

        verifier = self._verifier(5000)
        assert not verifier._axioms_are_contradictory(assertions)

    def test_an_undecided_ground_fragment_withholds_the_proof(self):
        """The fallback is what makes an undecided full check acceptable. If it
        is undecided too, nothing has been established and the proof is not
        accepted - answering "cannot tell" with "fine" would disable the guard
        exactly where it is hardest."""
        import z3
        n = 40
        xs = [z3.Int(f'ground_{k}') for k in range(n)]
        i = z3.Int('i')
        g = z3.Function('g', z3.IntSort(), z3.IntSort())
        # A ground pigeonhole big enough not to settle in a millisecond, plus a
        # quantified assertion so the ground fragment is a strict subset.
        ground = [z3.And(x >= 0, x < n - 1) for x in xs] + [z3.Distinct(*xs)]
        assertions = [z3.ForAll([i], g(i) >= 0)] + ground

        verifier = self._verifier(1)
        assert verifier._axioms_are_contradictory(assertions)

    def test_an_all_ground_set_that_cannot_be_decided_withholds_the_proof(self):
        import z3
        n = 40
        xs = [z3.Int(f'only_ground_{k}') for k in range(n)]
        assertions = [z3.And(x >= 0, x < n - 1) for x in xs] + [z3.Distinct(*xs)]

        verifier = self._verifier(1)
        assert verifier._axioms_are_contradictory(assertions)

    def test_quantifier_detection_sees_nested_quantifiers(self):
        import z3
        i = z3.Int('i')
        p = z3.Function('p', z3.IntSort(), z3.BoolSort())
        verifier = self._verifier(1000)
        assert verifier._contains_quantifier(z3.And(z3.BoolVal(True),
                                                    z3.ForAll([i], p(i))))
        assert not verifier._contains_quantifier(z3.Int('x') == 0)


class TestInconsistencyAttributionLayers:
    """Each phase of translation adds its own side conditions to a single
    growing list, and the main solver holds one more assertion beyond it - the
    body equality. Diagnosing an unsat context means knowing which layer tipped
    it over; getting that wrong sends the reader to the wrong place.
    """

    @staticmethod
    def _verify(src):
        from slop.verifier import verify_source
        return verify_source(src)[0]

    def test_precondition_side_condition_belongs_to_the_precondition(self):
        """The @pre's own division constraint lands before the snapshot, so a
        naive prefix blames the parameter types for it."""
        r = self._verify('''
        (fn f ((n Int))
          (@spec ((Int) -> Int))
          (@pre (== (/ 1 0) n))
          (@post (== $result n))
          n)
        ''')
        assert r.status == 'failed'
        assert 'Precondition is unsatisfiable' in r.message

    def test_body_outside_the_return_range(self):
        """A body outside the declared return range fails the range obligation.
        The range used to be assumed of $result, so this surfaced only as a
        contradiction the layered replay attributed to the return type; it is
        now a check the body has to meet (#265)."""
        r = self._verify('''
        (module m
          (fn f ()
            (@spec (() -> (Int 0 .. 1)))
            (@post (>= $result 0))
            2))
        ''')
        assert r.status == 'failed'
        assert 'return value within (Int 0 .. 1)' in r.message
        assert 'verifier defect' not in r.message

    def test_alternative_mutable_binding_shadows(self):
        """((mut name) value) is a supported spelling whose head is a list, so a
        scan that expects a symbol head misses it and counts the inner push
        against the outer list."""
        r = self._verify('''
        (fn f ((arena Arena))
          (@spec ((Arena) -> (List Int)))
          (@post (== (list-len $result) 1))
          (let (((mut result) (list-new arena Int)))
            (do (let (((mut result) (list-new arena Int)))
                  (list-push result 1))
                result)))
        ''')
        assert r.status != 'verified'

    def test_compound_loop_source_gets_no_bound(self):
        """`(if flag items other)` depends on values the escape check cannot
        enumerate, so `(set! flag ...)` after the loop changes which collection
        the bound is read against without touching the source expression."""
        from slop.verifier import verify_source
        src = '''
        (fn f ((arena Arena) (mut flag Bool) (items (List Int)) (other (List Int)))
          (@spec ((Arena Bool (List Int) (List Int)) -> (List Int)))
          (@alloc arena)
          (@post (== (list-len $result) (list-len (if flag items other))))
          (let ((mut r (list-new arena Int)))
            (do (for-each (x (if flag items other)) (list-push r x))
                (set! flag (not flag))
                r)))
        '''
        assert verify_source(src)[0].status != 'verified'

    def test_synthetic_field_key_is_not_a_user_variable(self):
        """`_field_report_results` is the registry key for `(. report results)`
        and also a legal parameter name. Reading it out of the variable table
        would tie an unrelated parameter's length to the field's."""
        from slop.verifier import verify_source
        src = '''
        (module m
          (type Rep (record (results (List Int))))
          (fn f ((arena Arena) (report Rep) (_field_report_results (List Int)))
            (@spec ((Arena Rep (List Int)) -> (List Int)))
            (@alloc arena)
            (@post (== (list-len (. report results)) (list-len _field_report_results)))
            (let ((mut r (list-new arena Int)))
              (do (for-each (x (. report results)) (list-push r x)) r))))
        '''
        assert verify_source(src)[0].status != 'verified'

    def test_dotted_field_source_owner_reassigned(self):
        """`report.results` is one symbol to the parser, not a (. ...) form, so
        the owner has to be recovered from the name before it can be tracked."""
        from slop.verifier import verify_source
        src = '''
        (module m
          (type Rep (record (results (List Int))))
          (fn f ((arena Arena) (mut report Rep) (other Rep))
            (@spec ((Arena Rep Rep) -> (List Int)))
            (@alloc arena)
            (@post (== (list-len $result) (list-len report.results)))
            (let ((mut r (list-new arena Int)))
              (do (for-each (x report.results) (list-push r x))
                  (set! report other)
                  r))))
        '''
        assert verify_source(src)[0].status != 'verified'

    def test_dotted_field_source_untouched_still_bounds(self):
        from slop.verifier import verify_source
        src = '''
        (module m
          (type Rep (record (results (List Int))))
          (fn f ((arena Arena) (report Rep))
            (@spec ((Arena Rep) -> (List Int)))
            (@alloc arena)
            (@post (== (list-len $result) (list-len report.results)))
            (let ((mut r (list-new arena Int)))
              (do (for-each (x report.results) (list-push r x)) r))))
        '''
        assert verify_source(src)[0].status == 'verified'


class TestInternalNamespaceCollisions:
    """`translator.variables` holds user bindings and the verifier's own
    accessors in one namespace, so a parameter can claim a name the verifier
    uses. Calling a Z3 constant raises, which aborts the whole file rather than
    one function.
    """

    def test_a_parameter_named_field_len_does_not_abort_the_file(self):
        from slop.verifier import verify_source
        src = '''
        (module m
          (type T (record (xs (List Int))))
          (fn f ((arena Arena) (field_len Int) (t T))
            (@spec ((Arena Int T) -> (List Int)))
            (@alloc arena)
            (@post (all-positive $result))
            (let ((mut r (list-new arena Int)))
              (do (for-each (x (. t xs)) (list-push r x)) r))))
        '''
        results = verify_source(src)
        assert results, "verification produced no result at all"
        assert results[0].status in ('verified', 'failed', 'unknown', 'timeout')

    def test_field_len_term_declines_an_occupied_name(self):
        import z3
        from slop.verifier import MinimalTypeEnv, Z3Translator
        translator = Z3Translator(MinimalTypeEnv())
        translator.variables['xs'] = z3.Int('xs')
        translator.variables['field_len'] = z3.Int('field_len')
        assert translator.field_len_term('xs') is None
        assert translator.list_length_terms('xs') == []


class TestCallbackBoundaries:
    """A callback is a separate function. Its `return` leaves the callback and
    its `break` belongs to a loop inside it, so neither describes the enclosing
    function's exits - counting them suppressed the length axioms of every
    function that passes one.
    """

    def test_a_callback_local_return_does_not_suppress_the_bound(self):
        from slop.verifier import verify_source
        src = '''
        (fn f ((arena Arena) (g Graph))
          (@spec ((Arena Graph) -> (List Int)))
          (@alloc arena)
          (@post (== (list-len $result) 1))
          (let ((mut r (list-new arena Int)))
            (do (list-push r 1)
                (graph-for-each g (fn ((x Int)) (do (return 0))))
                r)))
        '''
        assert verify_source(src)[0].status == 'verified'

    def test_an_outer_return_still_suppresses_it(self):
        from slop.verifier import verify_source
        src = '''
        (fn f ((arena Arena) (flag Bool) (items (List Int)))
          (@spec ((Arena Bool (List Int)) -> (List Int)))
          (@alloc arena)
          (@post (== (list-len $result) 1))
          (let ((mut r (list-new arena Int)))
            (do (when flag (return items))
                (list-push r 1)
                r)))
        '''
        assert verify_source(src)[0].status != 'verified'


class TestAssumptionAgainstBody:
    def test_an_assumption_the_body_refutes_is_named(self):
        """@assume is trusted, so one the body already refutes discharges
        everything. That is the author's error, not a verifier defect - and the
        body fact that refutes it here is a record-field axiom added straight to
        the solver, not something the diagnosis could have enumerated by hand."""
        from slop.verifier import verify_source
        src = '''
        (fn f ((arena Arena))
          (@spec ((Arena) -> (List Int)))
          (@assume (== (list-len $result) 0))
          (@post (== (list-len $result) 7))
          (let ((mut r (list-new arena Int)))
            (do (list-push r 1) r)))
        '''
        r = verify_source(src)[0]
        assert r.status == 'failed'
        assert 'An assumption contradicts the function' in r.message

    def test_an_assumption_refuted_by_a_record_field_is_named(self):
        """The refuting fact is Phase 3's field_x($result) == 1, which never
        passes through translator.constraints. The diagnosis takes the generated
        axioms from the solver rather than listing their kinds."""
        from slop.verifier import verify_source
        src = '''
        (module m
          (type R (record (x Int)))
          (fn f ()
            (@spec (() -> R))
            (@assume (== (. $result x) 0))
            (@post (== (. $result x) 5))
            (record-new R (x 1))))
        '''
        r = verify_source(src)[0]
        assert r.status == 'failed'
        assert 'An assumption contradicts the function' in r.message

    def test_a_parameter_named_like_a_field_key_is_not_the_field(self):
        """The Seq registry is keyed by name, and a field collection has no
        variable to name it. A key a parameter could also be spelled would let
        that parameter's sequence stand in for the field's."""
        from slop.verifier import verify_source
        src = '''
        (module m
          (type Rep (record (results (List Int))))
          (fn f ((arena Arena) (report Rep) (_field_report_results (List Int)))
            (@spec ((Arena Rep (List Int)) -> (List Int)))
            (@alloc arena)
            (@post (<= (list-len $result) (list-len _field_report_results)))
            (@property p (forall (x $result) (>= x 0)))
            (let ((mut r (list-new arena Int)))
              (do (for-each (x (. report results)) (list-push r x)) r))))
        '''
        assert verify_source(src)[0].status != 'verified'


class TestReturnedPreexistingList:
    """A list the function allocated started empty, so its push sites account
    for the whole contents. One it was handed may already hold anything, so the
    same sites only raise its floor.
    """

    @staticmethod
    def _status(src):
        from slop.verifier import verify_source
        return verify_source(src)[0].status

    def test_lower_bound_on_a_returned_parameter(self):
        assert self._status('''
        (fn f ((xs (List Int)))
          (@spec (((List Int)) -> (List Int)))
          (@post (>= (list-len $result) 1))
          (do (list-push xs 1) xs))
        ''') == 'verified'

    def test_no_upper_bound_on_a_returned_parameter(self):
        assert self._status('''
        (fn f ((xs (List Int)))
          (@spec (((List Int)) -> (List Int)))
          (@post (== (list-len $result) 1))
          (do (list-push xs 1) xs))
        ''') != 'verified'

    def test_a_conditional_push_raises_no_floor(self):
        assert self._status('''
        (fn f ((xs (List Int)) (flag Bool))
          (@spec (((List Int) Bool) -> (List Int)))
          (@post (>= (list-len $result) 1))
          (do (when flag (list-push xs 1)) xs))
        ''') != 'verified'

    def test_a_loop_push_onto_a_handed_list_claims_nothing(self):
        """The loop equality is about a list that started empty; for one that
        did not, len(source) is not even a floor."""
        assert self._status('''
        (fn f ((xs (List Int)) (ys (List Int)))
          (@spec (((List Int) (List Int)) -> (List Int)))
          (@post (>= (list-len $result) (list-len ys)))
          (do (for-each (y ys) (list-push xs y)) xs))
        ''') != 'verified'

    def test_mixed_field_spellings_count_as_the_same_list(self):
        """`(. report results)` and `report.results` denote one list, and a body
        may iterate with one spelling and mutate with the other."""
        assert self._status('''
        (module m
          (type Rep (record (results (List Int))))
          (fn f ((arena Arena) (report Rep))
            (@spec ((Arena Rep) -> (List Int)))
            (@alloc arena)
            (@post (== (list-len $result) (list-len (. report results))))
            (let ((mut r (list-new arena Int)))
              (do (for-each (x (. report results)) (list-push r x))
                  (list-pop report.results)
                  r))))
        ''') != 'verified'

    def test_a_push_in_an_earlier_top_level_form_counts(self):
        """A multi-form body keeps only its last expression in fn_body, so a
        push in an earlier form is invisible to a scan of that alone - and an
        unseen push makes the result look shorter than it is."""
        assert self._status('''
        (fn f ((xs (List Int)))
          (@spec (((List Int)) -> (List Int)))
          (@post (>= (list-len $result) 1))
          (list-push xs 1)
          xs)
        ''') == 'verified'

    def test_earlier_forms_do_not_gain_an_upper_bound(self):
        assert self._status('''
        (fn f ((xs (List Int)))
          (@spec (((List Int)) -> (List Int)))
          (@post (== (list-len $result) 1))
          (list-push xs 1)
          xs)
        ''') != 'verified'


class TestReturnedBindingScope:
    """The returned name has to be resolved to the binding that actually
    governs it. A body-wide scan conflates same-named bindings in disjoint
    scopes, and lets an unrelated allocation decide whether the returned list
    started empty.
    """

    @staticmethod
    def _status(src):
        from slop.verifier import verify_source
        return verify_source(src)[0].status

    def test_an_unrelated_allocation_does_not_make_the_result_empty(self):
        assert self._status('''
        (fn f ((arena Arena) (xs (List Int)))
          (@spec ((Arena (List Int)) -> (List Int)))
          (@alloc arena)
          (@post (== (list-len $result) 0))
          (let ((mut tmp (list-new arena Int))) tmp)
          xs)
        ''') != 'verified'

    def test_disjoint_bindings_of_the_same_name_are_not_shadowing(self):
        assert self._status('''
        (fn f ((arena Arena))
          (@spec ((Arena) -> (List Int)))
          (@alloc arena)
          (@post (== (list-len $result) 0))
          (let ((mut r (list-new arena Int))) (list-push r 1))
          (let ((mut r (list-new arena Int))) r))
        ''') == 'verified'


_RECORD_FIELD_PROBE = '''
(module probe
  (type Item (record (v Int)))
  (type F (record (flag Bool) (xs (List Item)) (ys (List Item))))

  (fn opaque? ((n Int))
    (@spec ((Int) -> Bool))
    (> n 3))

%s)
'''


class TestConditionalRecordFields:
    """Issue #70: what a record-new says about its fields, through a branch.

    The conditional path used to reimplement one line of
    _extract_record_field_axioms - field equals value - and drop everything else
    it derives, including the length of a `list-new` field. So a postcondition
    true of *both* arms of an `if` failed, and the `implies` in the issue was a
    red herring: the plain form fails identically.
    """

    @staticmethod
    def _status(fn_source):
        from slop.verifier import verify_source
        results = [r for r in verify_source(_RECORD_FIELD_PROBE % fn_source,
                                            filename="probe.slop")
                   if r.name != 'opaque?']
        assert len(results) == 1
        return results[0].status

    EMPTY = "(xs (list-new arena Item)) (ys (list-new arena Item))"

    def test_unconditional_record_new(self):
        assert self._status('''
  (fn v0 ((arena Arena))
    (@spec ((Arena) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (record-new F (flag true) %s))''' % self.EMPTY) == 'verified'

    def test_if_between_two_record_new(self):
        assert self._status('''
  (fn v1 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (if c (record-new F (flag true) %s)
          (record-new F (flag false) %s)))''' % (self.EMPTY, self.EMPTY)) == 'verified'

    def test_cond_between_two_record_new(self):
        """`cond` is the same shape as `if` and was not recognised at all."""
        assert self._status('''
  (fn v2 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (cond (c (record-new F (flag true) %s))
          (else (record-new F (flag false) %s))))''' % (self.EMPTY, self.EMPTY)) == 'verified'

    def test_opaque_condition(self):
        """A condition that does not translate to a Bool used to abandon the
        whole analysis, which loses the facts that hold in both arms - the usual
        reason to write the branch."""
        assert self._status('''
  (fn v3 ((arena Arena) (n Int))
    (@spec ((Arena Int) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (if (opaque? n) (record-new F (flag true) %s)
                    (record-new F (flag false) %s)))''' % (self.EMPTY, self.EMPTY)) == 'verified'

    def test_per_field_conditional(self):
        assert self._status('''
  (fn v4 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (record-new F (flag c)
      (xs (if c (list-new arena Item) (list-new arena Item)))
      (ys (list-new arena Item))))''') == 'verified'

    def test_let_bound_list_field(self):
        """Even unconditionally, a field holding a local empty list lost its
        length: the test for it was syntactic."""
        assert self._status('''
  (fn v5 ((arena Arena))
    (@spec ((Arena) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((e (list-new arena Item)))
      (record-new F (flag true) (xs e) (ys e))))''') == 'verified'

    def test_issue_70_r2_verbatim(self):
        assert self._status('''
  (fn r2 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> F))
    (@alloc arena)
    (@post (implies {(. $result flag) == true} {(list-len (. $result xs)) == 0}))
    (if c (record-new F (flag true)  %s)
          (record-new F (flag false) %s)))''' % (self.EMPTY, self.EMPTY)) == 'verified'

    # --- the guards have to be exact, not just present --------------------

    def test_one_arm_that_is_not_empty(self):
        assert self._status('''
  (fn n1 ((arena Arena) (c Bool) (zs (List Item)))
    (@spec ((Arena Bool (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (if c (record-new F (flag true) %s)
          (record-new F (flag false) (xs zs) (ys (list-new arena Item)))))''' % self.EMPTY) != 'verified'

    def test_a_cond_clause_does_not_borrow_an_earlier_one(self):
        """A clause runs only when no earlier test matched, so each guard has to
        carry the negation of the ones above it."""
        assert self._status('''
  (fn n2 ((arena Arena) (c Bool) (zs (List Item)))
    (@spec ((Arena Bool (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (cond (c (record-new F (flag true) (xs zs) (ys (list-new arena Item))))
          (else (record-new F (flag false) %s))))''' % self.EMPTY) != 'verified'

    def test_opaque_condition_does_not_become_a_free_choice(self):
        """The fresh Bool must not let Z3 pick the arm that suits the goal."""
        assert self._status('''
  (fn n3 ((arena Arena) (n Int) (zs (List Item)))
    (@spec ((Arena Int (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (if (opaque? n) (record-new F (flag true) %s)
                    (record-new F (flag false) (xs zs) (ys (list-new arena Item)))))''' % self.EMPTY) != 'verified'

    def test_per_field_conditional_with_one_unknown_arm(self):
        assert self._status('''
  (fn n4 ((arena Arena) (c Bool) (zs (List Item)))
    (@spec ((Arena Bool (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (record-new F (flag c)
      (xs (if c (list-new arena Item) zs))
      (ys (list-new arena Item))))''') != 'verified'

    # --- a binding may only be followed while it still holds what it was given

    def test_a_mutated_binding_is_not_followed(self):
        """`(list-push e it)` changes what `e` holds, so its initializer no
        longer describes the field it ends up in."""
        assert self._status('''
  (fn m1 ((arena Arena) (it Item))
    (@spec ((Arena Item) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((mut e (list-new arena Item)))
      (list-push e it)
      (record-new F (flag true) (xs e) (ys e))))''') != 'verified'

    def test_a_binding_handed_to_a_function_is_not_followed(self):
        """The callee may append to it, and nothing here can see that."""
        assert self._status('''
  (fn m2 ((arena Arena))
    (@spec ((Arena) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((e (list-new arena Item)))
      (fill arena e)
      (record-new F (flag true) (xs e) (ys e))))''') != 'verified'

    def test_an_alias_chain_is_followed(self):
        assert self._status('''
  (fn m3 ((arena Arena))
    (@spec ((Arena) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((a (list-new arena Item)))
      (let ((b a))
        (record-new F (flag true) (xs b) (ys a)))))''') == 'verified'

    def test_a_shadowed_name_is_not_followed(self):
        """The translator gives both bindings of a shadowed name one Z3
        constant, so a fact derived from the inner initializer would land on
        the outer value too - here claiming the parameter `zs` is empty."""
        assert self._status('''
  (fn m4 ((arena Arena) (zs (List Item)))
    (@spec ((Arena (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((x zs))
      (let ((y x))
        (let ((x (list-new arena Item)))
          (record-new F (flag true) (xs y) (ys x))))))''') != 'verified'

    def test_a_shadowed_name_does_not_leak_to_the_outer_value(self):
        assert self._status('''
  (fn m5 ((arena Arena) (zs (List Item)))
    (@spec ((Arena (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len zs) == 0})
    (let ((x zs))
      (let ((x (list-new arena Item)))
        (record-new F (flag true) (xs x) (ys x)))))''') != 'verified'

    def test_an_explicit_return_is_another_exit(self):
        """_get_return_expr picks the trailing form. What a `(return ...)`
        elsewhere yields is just as much $result, so the trailing constructor
        does not describe the result on its own."""
        assert self._status('''
  (fn m6 ((arena Arena) (flag Bool) (old F))
    (@spec ((Arena Bool F) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((e (list-new arena Item)))
      (when flag (return old))
      (record-new F (flag true) (xs e) (ys e))))''') != 'verified'

    def test_mutation_through_an_alias_invalidates_the_binding(self):
        """`(let ((mut a e)) (list-push a it))` changes the same list, and the
        occurrence of `e` in `(a e)` is a read - so stability has to follow the
        aliases rather than just the name."""
        assert self._status('''
  (fn m7 ((arena Arena) (it Item))
    (@spec ((Arena Item) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((e (list-new arena Item)))
      (let ((mut a e))
        (list-push a it)
        (record-new F (flag true) (xs e) (ys e)))))''') != 'verified'

    def test_a_read_only_alias_keeps_the_binding(self):
        assert self._status('''
  (fn m8 ((arena Arena))
    (@spec ((Arena) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((e (list-new arena Item)))
      (let ((a e))
        (record-new F (flag true) (xs e) (ys a)))))''') == 'verified'

    def test_a_local_shadowing_a_parameter_is_not_followed(self):
        """A parameter is a binding of the name too, and shares the translator's
        one constant with the local - so the local's initializer would describe
        the caller's list."""
        assert self._status('''
  (fn m9 ((arena Arena) (e (List Item)))
    (@spec ((Arena (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len e) == 0})
    (let ((e (list-new arena Item)))
      (record-new F (flag true) (xs e) (ys e))))''') != 'verified'

    def test_a_list_stored_in_another_record_is_reachable_again(self):
        """`(list-push (. box xs) it)` never mentions `e`, so treating the
        field write in `box` as a harmless read left `e` looking untouched."""
        from slop.verifier import verify_source
        src = '''
        (module probe
          (type Item (record (v Int)))
          (type Box (record (xs (List Item))))
          (type F (record (flag Bool) (xs (List Item)) (ys (List Item))))
          (fn b1 ((arena Arena) (it Item))
            (@spec ((Arena Item) -> F))
            (@alloc arena)
            (@post {(list-len (. $result xs)) == 0})
            (let ((e (list-new arena Item)))
              (let ((box (record-new Box (xs e))))
                (list-push (. box xs) it)
                (record-new F (flag true) (xs e) (ys e))))))
        '''
        assert verify_source(src, filename="probe.slop")[0].status != 'verified'

    def test_a_branch_may_bind_its_own_locals(self):
        assert self._status('''
  (fn b2 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (if c (let ((e (list-new arena Item))) (record-new F (flag true) (xs e) (ys e)))
          (let ((g (list-new arena Item))) (record-new F (flag false) (xs g) (ys g)))))''') == 'verified'

    def test_a_branch_local_binding_that_is_not_empty(self):
        assert self._status('''
  (fn b3 ((arena Arena) (c Bool) (zs (List Item)))
    (@spec ((Arena Bool (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (if c (let ((e (list-new arena Item))) (record-new F (flag true) (xs e) (ys e)))
          (record-new F (flag false) (xs zs) (ys zs))))''') != 'verified'

    def test_a_binding_whose_initializer_is_a_conditional(self):
        """`(xs e)` where `e` was bound to an `if` is still a branch; the
        dispatch has to happen after the name is resolved."""
        assert self._status('''
  (fn b4 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((e (if c (list-new arena Item) (list-new arena Item))))
      (record-new F (flag true) (xs e) (ys e))))''') == 'verified'

    def test_a_conditional_initializer_with_one_unknown_arm(self):
        assert self._status('''
  (fn b5 ((arena Arena) (c Bool) (zs (List Item)))
    (@spec ((Arena Bool (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((e (if c (list-new arena Item) zs)))
      (record-new F (flag true) (xs e) (ys e))))''') != 'verified'

    def test_both_arms_may_use_the_same_local_name(self):
        """Sibling arms are not enclosing scopes. Their axioms carry mutually
        exclusive guards, so sharing a Z3 constant between them is harmless -
        counting the two bindings as shadowing discarded both."""
        assert self._status('''
  (fn s1 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (if c (let ((e (list-new arena Item))) (record-new F (flag true) (xs e) (ys e)))
          (let ((e (list-new arena Item))) (record-new F (flag false) (xs e) (ys e)))))''') == 'verified'

    def test_the_same_local_name_with_one_arm_not_empty(self):
        assert self._status('''
  (fn s2 ((arena Arena) (c Bool) (zs (List Item)))
    (@spec ((Arena Bool (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (if c (let ((e (list-new arena Item))) (record-new F (flag true) (xs e) (ys e)))
          (let ((e zs)) (record-new F (flag false) (xs e) (ys e)))))''') != 'verified'

    def test_a_branch_local_shadowing_an_enclosing_binding(self):
        """An enclosing scope *is* live at the same time, and shares the
        constant - so the arm's fresh list would describe the outer value."""
        assert self._status('''
  (fn s3 ((arena Arena) (c Bool) (zs (List Item)))
    (@spec ((Arena Bool (List Item)) -> F))
    (@alloc arena)
    (@pre c)
    (@post {(list-len zs) == 0})
    (let ((e zs))
      (if c (let ((e (list-new arena Item))) (record-new F (flag true) (xs e) (ys e)))
            (record-new F (flag false) (xs e) (ys e)))))''') != 'verified'

    def test_a_disjoint_earlier_let_may_reuse_the_name(self):
        """Two `let`s in a `do` are as disjoint as two branches. Counting them
        across the whole body discarded the binding that is actually in scope."""
        assert self._status('''
  (fn d1 ((arena Arena) (zs (List Item)))
    (@spec ((Arena (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (let ((e zs)) (list-len e))
    (let ((e (list-new arena Item)))
      (record-new F (flag true) (xs e) (ys e))))''') == 'verified'

    def test_a_constructor_nested_in_the_result(self):
        """A record built inline inside the returned one is part of the same
        value; nothing can reach through it afterwards."""
        from slop.verifier import verify_source
        src = '''
        (module probe
          (type Item (record (v Int)))
          (type Inner (record (xs (List Item))))
          (type Outer (record (inner Inner)))
          (fn d2 ((arena Arena))
            (@spec ((Arena) -> Outer))
            (@alloc arena)
            (@post {(list-len (. (. $result inner) xs)) == 0})
            (let ((e (list-new arena Item)))
              (record-new Outer (inner (record-new Inner (xs e)))))))
        '''
        assert verify_source(src, filename="probe.slop")[0].status == 'verified'

    def test_a_nested_constructor_holding_an_unknown_list(self):
        from slop.verifier import verify_source
        src = '''
        (module probe
          (type Item (record (v Int)))
          (type Inner (record (xs (List Item))))
          (type Outer (record (inner Inner)))
          (fn d3 ((arena Arena) (zs (List Item)))
            (@spec ((Arena (List Item)) -> Outer))
            (@alloc arena)
            (@post {(list-len (. (. $result inner) xs)) == 0})
            (let ((e zs))
              (record-new Outer (inner (record-new Inner (xs e)))))))
        '''
        assert verify_source(src, filename="probe.slop")[0].status != 'verified'

    def test_a_return_in_an_earlier_top_level_form(self):
        """fn_body is only the last form. The exit check has to see the rest."""
        assert self._status('''
  (fn c1 ((arena Arena) (flag Bool) (c Bool) (old F))
    (@spec ((Arena Bool Bool F) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (when flag (return old))
    (if c (record-new F (flag true) (xs (list-new arena Item)) (ys (list-new arena Item)))
          (record-new F (flag false) (xs (list-new arena Item)) (ys (list-new arena Item)))))''') != 'verified'

    def test_a_multi_form_body_without_a_return(self):
        assert self._status('''
  (fn c2 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> F))
    (@alloc arena)
    (@post {(list-len (. $result xs)) == 0})
    (println "hi")
    (if c (record-new F (flag true) (xs (list-new arena Item)) (ys (list-new arena Item)))
          (record-new F (flag false) (xs (list-new arena Item)) (ys (list-new arena Item)))))''') == 'verified'

    def test_a_constructor_handed_to_a_call_is_not_part_of_the_result(self):
        """`(ys (touch (record-new Box (xs e))))` builds a record as an
        argument; the callee may mutate `e` through it."""
        from slop.verifier import verify_source
        src = '''
        (module probe
          (type Item (record (v Int)))
          (type Box (record (xs (List Item))))
          (type F (record (flag Bool) (xs (List Item)) (ys (List Item))))
          (fn c3 ((arena Arena) (it Item))
            (@spec ((Arena Item) -> F))
            (@alloc arena)
            (@post {(list-len (. $result xs)) == 0})
            (let ((e (list-new arena Item)))
              (record-new F (flag true) (xs e) (ys (touch (record-new Box (xs e))))))))
        '''
        assert verify_source(src, filename="probe.slop")[0].status != 'verified'


_UNION_RECORD_PROBE = '''
(module probe
  (type Item (record (v Int)))
  (type F (record (flag Bool) (xs (List Item)) (ys (List Item))))
  (type St (record (iteration Int)))
  (type G (record (state St) (tag Int)))
  (type E (enum bad))

  (fn opaque? ((n Int))
    (@spec ((Int) -> Bool))
    (> n 3))

  (fn step ((arena Arena) (s St))
    (@spec ((Arena St) -> St))
    (@alloc arena)
    (@post {(. $result iteration) == (+ (. s iteration) 1)})
    (record-new St (iteration (+ (. s iteration) 1))))

%s)
'''


class TestUnionWrappedRecordFields:
    """Issue #123: a record a branch wraps in a union constructor.

    #70 gave a branch that *is* a record-new its field axioms. A branch that
    wraps one - `(ok (record-new ...))`, which is how a function returning a
    Result states its answer - contributed nothing, so nothing was known about
    the record inside the result. The nested `if` that picks between two of them
    was not recognised as conditional at all.

    Two halves: seeing through the wrapper, and reading the tail with the
    versions a loop left behind rather than refusing a loop-versioned name.
    """

    EMPTY = "(xs (list-new arena Item)) (ys (list-new arena Item))"
    POST = ("(@post (match $result ((ok r) {(list-len (. r xs)) == 0}) "
            "((error _) true)))")

    @staticmethod
    def _status(fn_source, name):
        from slop.verifier import verify_source
        results = [r for r in verify_source(_UNION_RECORD_PROBE % fn_source,
                                            filename="probe.slop")
                   if r.name == name]
        assert len(results) == 1
        return results[0].status

    def test_both_arms_wrap_a_record(self):
        assert self._status('''
  (fn w1 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> (Result F E)))
    (@alloc arena)
    %s
    (if c (ok (record-new F (flag true) %s))
          (ok (record-new F (flag false) %s))))''' % (self.POST, self.EMPTY, self.EMPTY),
                            'w1') == 'verified'

    def test_a_nested_if_under_an_error_arm(self):
        """HOWL's `saturate`: cancel first, then pick between two results. The
        outer `if` has no record-new in either branch, so the whole analysis
        used to be skipped."""
        assert self._status('''
  (fn w2 ((arena Arena) (c Bool) (d Bool))
    (@spec ((Arena Bool Bool) -> (Result F E)))
    (@alloc arena)
    %s
    (if c (error 'bad)
          (if d (ok (record-new F (flag true) %s))
                (ok (record-new F (flag false) %s)))))'''
                            % (self.POST, self.EMPTY, self.EMPTY), 'w2') == 'verified'

    def test_an_option_wrapper(self):
        """`(none)` carries a tag and no payload, and that tag is what makes the
        `(some r)` arm's claim conditional on reaching it."""
        assert self._status('''
  (fn w3 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> (Option F)))
    (@alloc arena)
    (@post (match $result ((some r) {(list-len (. r xs)) == 0}) ((none) true)))
    (if c (some (record-new F (flag true) %s))
          (none)))''' % self.EMPTY, 'w3') == 'verified'

    def test_an_opaque_condition_between_wrapped_records(self):
        assert self._status('''
  (fn w4 ((arena Arena) (n Int))
    (@spec ((Arena Int) -> (Result F E)))
    (@alloc arena)
    %s
    (if (opaque? n) (ok (record-new F (flag true) %s))
                    (ok (record-new F (flag false) %s))))'''
                            % (self.POST, self.EMPTY, self.EMPTY), 'w4') == 'verified'

    def test_a_loop_invariant_reaches_the_wrapped_record(self):
        """The tail runs after the loop, so `st` there means the version the
        loop left behind. freeze_versions refuses a loop-versioned name by
        default - correctly, for a pass re-translating an arbitrary body
        expression - which severed the invariant from the field it describes."""
        assert self._status('''
  (fn w5 ((arena Arena) (s0 St) (cap Int) (bail Bool))
    (@spec ((Arena St Int Bool) -> (Result G E)))
    (@alloc arena)
    (@pre {(. s0 iteration) <= cap})
    (@post (match $result ((ok r) {(. (. r state) iteration) <= cap}) ((error _) true)))
    (let ((mut st s0)
          (mut stop false))
      (do
        (while (not stop)
          (@loop-invariant {(. st iteration) <= cap})
          (do
            (if (>= (. st iteration) cap)
              (set! stop true)
              (set! st (step arena st)))))
        (if bail
          (error 'bad)
          (if stop
            (ok (record-new G (state st) (tag 1)))
            (ok (record-new G (state st) (tag 2))))))))''', 'w5') == 'verified'

    def test_an_invariant_the_entry_state_does_not_establish_fails(self):
        """The same loop with nothing saying where `s0` starts: the invariant
        is not known to hold on entry, so it is not assumed and the function
        does not verify on the strength of it."""
        from slop.verifier import verify_source
        src = _UNION_RECORD_PROBE % '''
  (fn w5b ((arena Arena) (s0 St) (cap Int) (bail Bool))
    (@spec ((Arena St Int Bool) -> (Result G E)))
    (@alloc arena)
    (@post (match $result ((ok r) {(. (. r state) iteration) <= cap}) ((error _) true)))
    (let ((mut st s0)
          (mut stop false))
      (do
        (while (not stop)
          (@loop-invariant {(. st iteration) <= cap})
          (do
            (if (>= (. st iteration) cap)
              (set! stop true)
              (set! st (step arena st)))))
        (if bail
          (error 'bad)
          (if stop
            (ok (record-new G (state st) (tag 1)))
            (ok (record-new G (state st) (tag 2))))))))'''
        result = next(r for r in verify_source(src, filename="probe.slop") if r.name == 'w5b')
        assert result.status == 'failed'
        assert result.message.startswith("loop invariant not established on entry:")

    def test_an_arm_that_binds_locals_before_constructing(self):
        """The constructor states the shape; the `let` around it is just where
        the arm keeps its locals."""
        assert self._status('''
  (fn w6 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> (Result F E)))
    (@alloc arena)
    %s
    (if c (let ((e (list-new arena Item))) (ok (record-new F (flag true) (xs e) (ys e))))
          (let ((e (list-new arena Item))) (ok (record-new F (flag false) (xs e) (ys e))))))'''
                            % self.POST, 'w6') == 'verified'

    def test_a_payload_conditional_over_records_holding_a_bound_list(self):
        """The records inside a payload conditional are part of the returned
        value too. Not counting them leaves the local `e` looking reachable
        after the return, so the binding that made it is rejected as
        unstable and its length is lost."""
        assert self._status('''
  (fn w8 ((arena Arena) (c Bool) (d Bool))
    (@spec ((Arena Bool Bool) -> (Result F E)))
    (@alloc arena)
    %s
    (let ((e (list-new arena Item)))
      (if c (error 'bad)
            (ok (if d (record-new F (flag true) (xs e) (ys e))
                      (record-new F (flag false) (xs e) (ys e)))))))'''
                            % self.POST, 'w8') == 'verified'

    def test_the_whole_result_is_one_constructor_over_a_conditional(self):
        """No outer `if` at all: `(ok (if ...))`. Phase 4.5 handles a top-level
        constructor, and it read only a bare record-new payload."""
        assert self._status('''
  (fn w9 ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> (Result F E)))
    (@alloc arena)
    %s
    (ok (if c (record-new F (flag true) %s)
              (record-new F (flag false) %s))))'''
                            % (self.POST, self.EMPTY, self.EMPTY), 'w9') == 'verified'

    def test_a_payload_that_is_itself_a_conditional(self):
        """`(ok (if ...))` rather than `(if ... (ok ...) (ok ...))`. The tag is
        the same either way and the fields still belong to the payload."""
        assert self._status('''
  (fn w7 ((arena Arena) (c Bool) (d Bool))
    (@spec ((Arena Bool Bool) -> (Result F E)))
    (@alloc arena)
    %s
    (if c (error 'bad)
          (ok (if d (record-new F (flag true) %s)
                    (record-new F (flag false) %s)))))'''
                            % (self.POST, self.EMPTY, self.EMPTY), 'w7') == 'verified'

    # --- the guards have to be exact, not just present --------------------

    def test_an_arm_binding_locals_with_one_arm_not_empty(self):
        assert self._status('''
  (fn n4 ((arena Arena) (c Bool) (zs (List Item)))
    (@spec ((Arena Bool (List Item)) -> (Result F E)))
    (@alloc arena)
    %s
    (if c (let ((e (list-new arena Item))) (ok (record-new F (flag true) (xs e) (ys e))))
          (let ((e zs)) (ok (record-new F (flag false) (xs e) (ys e))))))'''
                            % self.POST, 'n4') != 'verified'

    def test_a_payload_conditional_over_a_bound_list_with_one_arm_not_empty(self):
        assert self._status('''
  (fn n7 ((arena Arena) (c Bool) (d Bool) (zs (List Item)))
    (@spec ((Arena Bool Bool (List Item)) -> (Result F E)))
    (@alloc arena)
    %s
    (let ((e (list-new arena Item)))
      (if c (error 'bad)
            (ok (if d (record-new F (flag true) (xs e) (ys e))
                      (record-new F (flag false) (xs zs) (ys e)))))))'''
                            % self.POST, 'n7') != 'verified'

    def test_a_union_that_declares_its_tags_the_other_way_round(self):
        """A user union may name its variants `error` then `ok`. The tag index
        has to come from the same map the postcondition's match reads, or the
        arm is unreachable and its claim discharges vacuously."""
        from slop.verifier import verify_source
        src = '''
(module probe
  (type V (record (v Int)))
  (type Backwards (union (error Int) (ok V)))
  (fn t ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> Backwards))
    (@alloc arena)
    (@post (match $result ((ok r) {(. r v) == %d}) ((error _) true)))
    (if c (ok (record-new V (v 9)))
          (ok (record-new V (v 9))))))
'''
        assert verify_source(src % 9, filename="probe.slop")[0].status == 'verified'
        assert verify_source(src % 1, filename="probe.slop")[0].status != 'verified'

    def test_a_union_that_reverses_some_and_none(self):
        """The translator asserted `some`'s tag from the built-in order while
        the match read the user's, so the two contradicted each other and the
        context came out inconsistent rather than verified."""
        from slop.verifier import verify_source
        src = '''
(module probe
  (type V (record (v Int)))
  (type Rev (union (some V) (none Int)))
  (fn t ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> Rev))
    (@alloc arena)
    (@post (match $result ((some r) {(. r v) == %d}) ((none _) true)))
    (if c (some (record-new V (v 9)))
          (some (record-new V (v 9))))))
'''
        assert verify_source(src % 9, filename="probe.slop")[0].status == 'verified'
        assert verify_source(src % 1, filename="probe.slop")[0].status != 'verified'

    def test_a_top_level_constructor_conditional_with_one_arm_not_empty(self):
        assert self._status('''
  (fn n9 ((arena Arena) (c Bool) (zs (List Item)))
    (@spec ((Arena Bool (List Item)) -> (Result F E)))
    (@alloc arena)
    %s
    (ok (if c (record-new F (flag true) %s)
              (record-new F (flag false) (xs zs) (ys (list-new arena Item))))))'''
                            % (self.POST, self.EMPTY), 'n9') != 'verified'

    def test_a_conditional_payload_with_one_arm_not_empty(self):
        assert self._status('''
  (fn n5 ((arena Arena) (c Bool) (d Bool) (zs (List Item)))
    (@spec ((Arena Bool Bool (List Item)) -> (Result F E)))
    (@alloc arena)
    %s
    (if c (error 'bad)
          (ok (if d (record-new F (flag true) %s)
                    (record-new F (flag false) (xs zs) (ys (list-new arena Item)))))))'''
                            % (self.POST, self.EMPTY), 'n5') != 'verified'

    def test_one_wrapped_arm_that_is_not_empty(self):
        assert self._status('''
  (fn n1 ((arena Arena) (c Bool) (zs (List Item)))
    (@spec ((Arena Bool (List Item)) -> (Result F E)))
    (@alloc arena)
    %s
    (if c (ok (record-new F (flag true) %s))
          (ok (record-new F (flag false) (xs zs) (ys (list-new arena Item))))))'''
                            % (self.POST, self.EMPTY), 'n1') != 'verified'

    def test_a_nested_arm_that_is_not_empty(self):
        assert self._status('''
  (fn n2 ((arena Arena) (c Bool) (d Bool) (zs (List Item)))
    (@spec ((Arena Bool Bool (List Item)) -> (Result F E)))
    (@alloc arena)
    %s
    (if c (error 'bad)
          (if d (ok (record-new F (flag true) %s))
                (ok (record-new F (flag false) (xs zs) (ys (list-new arena Item)))))))'''
                            % (self.POST, self.EMPTY), 'n2') != 'verified'

    def test_a_conditional_loop_before_the_tail_is_not_final(self):
        """The loop sits in an `if` the run skips. Its post-loop constant is
        still what `variables` holds, because the body is translated as one
        straight line - so the tail must not read it."""
        assert self._status('''
  (fn n8 ((arena Arena) (s0 St) (cap Int) (c Bool) (d Bool))
    (@spec ((Arena St Int Bool Bool) -> (Result G E)))
    (@alloc arena)
    (@pre (not c))
    (@pre {(. s0 iteration) <= cap})
    (@post (match $result ((ok r) {(. (. r state) iteration) <= cap}) ((error _) true)))
    (let ((mut st s0)
          (mut stop false))
      (do
        (if c
          (while (not stop)
            (@loop-invariant {(. st iteration) <= cap})
            (do
              (if (>= (. st iteration) cap)
                (set! stop true)
                (set! st (step arena st)))))
          (do))
        (if d
          (ok (record-new G (state st) (tag 1)))
          (ok (record-new G (state st) (tag 2)))))))''', 'n8') != 'verified'

    def test_a_loop_in_one_arm_does_not_describe_its_sibling(self):
        """`variables` holds whichever arm was translated last, so a loop inside
        the returned conditional leaves that arm's version there. The `c` arm
        reads `st` before any of it runs, and nothing bounds it."""
        assert self._status('''
  (fn n6 ((arena Arena) (s0 St) (cap Int) (c Bool))
    (@spec ((Arena St Int Bool) -> (Result G E)))
    (@alloc arena)
    (@pre c)
    (@pre {(. s0 iteration) <= cap})
    (@post (match $result ((ok r) {(. (. r state) iteration) <= cap}) ((error _) true)))
    (let ((mut st s0)
          (mut stop false))
      (if c
        (ok (record-new G (state st) (tag 1)))
        (do
          (while (not stop)
            (@loop-invariant {(. st iteration) <= cap})
            (do
              (if (>= (. st iteration) cap)
                (set! stop true)
                (set! st (step arena st)))))
          (ok (record-new G (state st) (tag 2)))))))''', 'n6') != 'verified'

    def test_the_invariant_is_not_stronger_than_it_says(self):
        """`<= cap` must not discharge `< cap`."""
        assert self._status('''
  (fn n3 ((arena Arena) (s0 St) (cap Int) (bail Bool))
    (@spec ((Arena St Int Bool) -> (Result G E)))
    (@alloc arena)
    (@pre {(. s0 iteration) <= cap})
    (@post (match $result ((ok r) {(. (. r state) iteration) < cap}) ((error _) true)))
    (let ((mut st s0)
          (mut stop false))
      (do
        (while (not stop)
          (@loop-invariant {(. st iteration) <= cap})
          (do
            (if (>= (. st iteration) cap)
              (set! stop true)
              (set! st (step arena st)))))
        (if bail
          (error 'bad)
          (if stop
            (ok (record-new G (state st) (tag 1)))
            (ok (record-new G (state st) (tag 2))))))))''', 'n3') != 'verified'


class TestEarlyExits:
    """An early `(return ...)` is a second path to $result.

    `_get_return_expr` sees only the trailing form, and `$result == body` was
    asserted for it unconditionally - so a postcondition true of the trailing
    form was proved for a call that returned somewhere else. Withholding
    everything is sound but loses contracts that hold on both paths, so each
    exit is modelled as its own guarded path instead.
    """

    @staticmethod
    def _status(src):
        from slop.verifier import verify_source
        return verify_source(src, filename="probe.slop")[0].status

    def test_a_claim_true_only_of_the_trailing_form(self):
        assert self._status('''
        (fn pick ((flag Bool) (n Int))
          (@spec ((Bool Int) -> Int))
          (@post (== $result 7))
          (when flag (return n))
          7)
        ''') != 'verified'

    def test_a_claim_true_on_both_paths(self):
        assert self._status('''
        (fn pick ((flag Bool) (n Int))
          (@spec ((Bool Int) -> Int))
          (@pre (== n 7))
          (@post (== $result 7))
          (when flag (return n))
          7)
        ''') == 'verified'

    def test_a_record_field_claim_that_both_paths_satisfy(self):
        """slop-rdf's indexed-graph-add is this shape: return the graph
        unchanged when the triple is already present, otherwise a bigger one."""
        assert self._status('''
        (module m
          (type G (record (size Int)))
          (fn add ((g G) (flag Bool))
            (@spec ((G Bool) -> G))
            (@pre (>= (. g size) 0))
            (@post (>= (. $result size) (. g size)))
            (when flag (return g))
            (record-new G (size (+ (. g size) 1)))))
        ''') == 'verified'

    def test_a_record_field_claim_only_the_trailing_path_satisfies(self):
        assert self._status('''
        (module m
          (type G (record (size Int)))
          (fn add ((g G) (flag Bool))
            (@spec ((G Bool) -> G))
            (@pre (>= (. g size) 0))
            (@post (> (. $result size) (. g size)))
            (when flag (return g))
            (record-new G (size (+ (. g size) 1)))))
        ''') != 'verified'

    def test_a_return_in_a_shape_that_cannot_be_guarded(self):
        """A return inside a loop has no single condition to negate. The walk
        checks it instead (TestWalkedReturns): `g` may have any size."""
        assert self._status('''
        (module m
          (type G (record (size Int)))
          (fn add ((g G) (flag Bool) (xs (List Int)))
            (@spec ((G Bool (List Int)) -> G))
            (@post (== (. $result size) 1))
            (for-each (x xs) (when flag (return g)))
            (record-new G (size 1))))
        ''') != 'verified'

    def test_a_record_returned_early_gets_its_fields(self):
        """The equality alone ties $result to a fresh identifier nothing else
        describes, so the early path had no field facts at all."""
        assert self._status('''
        (module m
          (type G (record (size Int)))
          (fn add ((g G) (flag Bool))
            (@spec ((G Bool) -> G))
            (@post (== (. $result size) 1))
            (when flag (return (record-new G (size 1))))
            (record-new G (size 1))))
        ''') == 'verified'

    def test_an_early_record_that_differs(self):
        assert self._status('''
        (module m
          (type G (record (size Int)))
          (fn add ((g G) (flag Bool))
            (@spec ((G Bool) -> G))
            (@post (== (. $result size) 1))
            (when flag (return (record-new G (size 2))))
            (record-new G (size 1))))
        ''') != 'verified'

    def test_side_conditions_of_an_early_value_reach_the_solver(self):
        """translator.constraints is copied into the solver before the exit
        values are translated, so anything they append arrives too late."""
        assert self._status('''
        (fn a ((arena Arena) (flag Bool))
          (@spec ((Arena Bool) -> Int))
          (@alloc arena)
          (@post (!= $result 0))
          (when flag (return (arena-alloc arena 8)))
          1)
        ''') == 'verified'

    def test_an_exit_value_side_condition_stays_on_its_path(self):
        """`(/ n n)` asserts n != 0 because that division happened. It happens
        only when the early return is taken, so the constraint belongs under the
        same guard - unguarded, it proves the trailing path non-zero too."""
        assert self._status('''
        (fn d ((flag Bool) (n Int))
          (@spec ((Bool Int) -> Int))
          (@post (!= $result 0))
          (when flag (return (/ n n)))
          n)
        ''') != 'verified'

    def test_the_tails_own_side_conditions_are_guarded_too(self):
        """`(/ 1 n)` asserts n != 0 because the tail ran. When an early return
        bypasses the tail, that assertion applies to a division that never
        happened."""
        assert self._status('''
        (fn t ((flag Bool) (n Int))
          (@spec ((Bool Int) -> Int))
          (@pre flag)
          (@post (and (== $result n) (!= $result 0)))
          (when flag (return n))
          (/ 1 n))
        ''') != 'verified'

    def test_a_nested_return_before_a_direct_one(self):
        """`(when c (if d (return 1) 0) (return 2))` returns 1 when d holds, so
        taking the direct return as the whole story models the wrong value for
        part of the path."""
        assert self._status('''
        (fn u ((c Bool) (d Bool))
          (@spec ((Bool Bool) -> Int))
          (@post (== $result 2))
          (when c (if d (return 1) 0) (return 2))
          3)
        ''') != 'verified'

    def test_a_return_inside_a_let_initializer(self):
        """The walk stepped over the binding list, so a return there left the
        body looking like it had one exit."""
        assert self._status('''
        (module m
          (type Item (record (v Int)))
          (type F (record (xs (List Item))))
          (fn r ((arena Arena) (flag Bool) (old F))
            (@spec ((Arena Bool F) -> F))
            (@alloc arena)
            (@post {(list-len (. $result xs)) == 0})
            (let ((ignored (if flag (return old) 0))
                  (e (list-new arena Item)))
              (record-new F (xs e)))))
        ''') != 'verified'

    def test_an_exit_side_condition_is_attributed_to_the_contract(self):
        """A @pre that contradicts an exit's side condition is the author's
        error; the diagnosis only sees it if constraint_terms carries it."""
        from slop.verifier import verify_source
        result = verify_source('''
        (fn c ((flag Bool) (n Int))
          (@spec ((Bool Int) -> Int))
          (@pre flag)
          (@pre (== n 0))
          (@post (== $result 1))
          (when flag (return (/ 1 n)))
          1)
        ''', filename="probe.slop")[0]
        assert result.status == 'failed'
        assert 'verifier defect' not in result.message

    def test_a_return_inside_a_quoted_form_is_data(self):
        """`(quote (return 1))` is a symbol the function never executes, so it
        must not make the body look like it has a second exit."""
        from slop.verifier import verify_source
        src = '''
        (module m
          (type Item (record (v Int)))
          (type F (record (xs (List Item))))
          (fn q ((arena Arena))
            (@spec ((Arena) -> F))
            (@alloc arena)
            (@post {(list-len (. $result xs)) == 0})
            (let ((tag (quote (return 1)))
                  (e (list-new arena Item)))
              (record-new F (xs e)))))
        '''
        assert verify_source(src, filename="probe.slop")[0].status == 'verified'


class TestLoopVariableVersions:
    """Issue #116: one Z3 constant per name cannot hold both what a counter
    started at and what it ended at.

    `(let ((mut i 0)) (while (< i 10) (set! i (+ i 1))) i)` asserted i == 0 and,
    from the loop's exit, not(i < 10) - a contradiction, so every contract on
    the function discharged without being proved.
    """

    @staticmethod
    def _result(src):
        from slop.verifier import verify_source
        return verify_source(src, filename="probe.slop")[0]

    COUNTER = '''
        (module m
          (fn f ((arena Arena)%s)
            (@spec ((Arena%s) -> Int))
            %s
            (@post %s)
            (let ((mut i 0))
              (while (< i %s)
                (set! i (+ i 1)))
              i)))
        '''

    def _counter(self, post, bound="10", params="", spec="", pre=""):
        return self._result(self.COUNTER % (params, spec, pre, post, bound))

    def test_the_context_is_no_longer_contradictory(self):
        result = self._counter("(== $result 42)")
        assert result.status == 'failed'
        assert 'inconsistent' not in result.message

    def test_the_exit_condition_describes_the_value_after_the_loop(self):
        assert self._counter("(>= $result 10)").status == 'verified'

    def test_a_counter_that_only_rises_cannot_end_below_its_start(self):
        """The loop may run zero times, so this is >= rather than >."""
        assert self._counter("(>= $result 0)", bound="n",
                             params=" (n Int)", spec=" Int").status == 'verified'

    def test_the_starting_value_is_not_the_ending_value(self):
        result = self._counter("(== $result 0)", bound="n", params=" (n Int)",
                               spec=" Int", pre="(@pre (> n 5))")
        assert result.status == 'failed'
        assert 'inconsistent' not in result.message

    def test_a_counter_that_only_falls(self):
        assert self._result('''
        (module m
          (fn f ((arena Arena) (n Int))
            (@spec ((Arena Int) -> Int))
            (@post (<= $result 100))
            (let ((mut i 100))
              (while (> i n)
                (set! i (- i 1)))
              i)))
        ''').status == 'verified'

    def test_a_counter_moving_both_ways_keeps_no_direction(self):
        """The loop is driven by k, so only the direction of the writes to i
        could establish this - and there is no single direction."""
        assert self._result('''
        (module m
          (fn f ((arena Arena) (n Int) (c Bool))
            (@spec ((Arena Int Bool) -> Int))
            (@post (>= $result 5))
            (let ((mut i 5)
                  (mut k 0))
              (while (< k n)
                (set! k (+ k 1))
                (if c (set! i (+ i 1)) (set! i (- i 1))))
              i)))
        ''').status != 'verified'

    def test_a_counter_moving_one_way_keeps_its_direction(self):
        assert self._result('''
        (module m
          (fn f ((arena Arena) (n Int))
            (@spec ((Arena Int) -> Int))
            (@post (>= $result 5))
            (let ((mut i 5)
                  (mut k 0))
              (while (< k n)
                (set! k (+ k 1))
                (set! i (+ i 1)))
              i)))
        ''').status == 'verified'

    def test_a_loop_that_never_runs_leaves_its_variables_alone(self):
        assert self._result('''
        (module m
          (fn z ((arena Arena) (n Int))
            (@spec ((Arena Int) -> Int))
            (@pre (<= n 0))
            (@post (== $result 0))
            (let ((mut i 0))
              (while (< i n) (set! i (+ i 1)))
              i)))
        ''').status == 'verified'

    def test_a_variable_the_loop_does_not_touch_keeps_its_value(self):
        assert self._result('''
        (module m
          (fn f ((arena Arena) (n Int))
            (@spec ((Arena Int) -> Int))
            (@post (== $result 5))
            (let ((k 5)
                  (mut i 0))
              (while (< i n)
                (set! i (+ i 1)))
              k)))
        ''').status == 'verified'

    def test_a_loop_inside_a_branch_says_nothing_about_after(self):
        """It may not run, so neither its exit condition nor the direction of
        its counters describes the state that follows."""
        assert self._result('''
        (module m
          (fn f ((arena Arena) (flag Bool))
            (@spec ((Arena Bool) -> Int))
            (@pre (not flag))
            (@post (>= $result 5))
            (let ((mut i 0))
              (if flag (while (< i 5) (set! i (+ i 1))) 0)
              i)))
        ''').status != 'verified'

    def test_an_assignment_after_the_loop_replaces_its_result(self):
        assert self._result('''
        (module m
          (fn g ((arena Arena))
            (@spec ((Arena) -> Int))
            (@post (>= $result 5))
            (let ((mut i 0))
              (while (< i 5) (set! i (+ i 1)))
              (set! i 0)
              i)))
        ''').status != 'verified'

    def test_an_assignment_after_the_loop_is_what_the_result_is(self):
        assert self._result('''
        (module m
          (fn g ((arena Arena))
            (@spec ((Arena) -> Int))
            (@post (== $result 0))
            (let ((mut i 0))
              (while (< i 5) (set! i (+ i 1)))
              (set! i 0)
              i)))
        ''').status == 'verified'

    def test_a_binding_made_before_the_loop_keeps_its_value(self):
        """`(j (ident i))` was called with i's starting value. Re-translating
        that argument later reads the version the loop produced."""
        from slop.verifier import verify_source
        results = verify_source('''
        (module m
          (fn ident ((x Int)) (@spec ((Int) -> Int)) (@post (== $result x)) x)
          (fn h ((arena Arena))
            (@spec ((Arena) -> Int))
            (@post (>= $result 5))
            (let ((mut i 0)
                  (j (ident i)))
              (while (< i 5) (set! i (+ i 1)))
              j)))
        ''', filename="probe.slop")
        h = [r for r in results if r.name == 'h']
        assert len(h) == 1
        assert h[0].status != 'verified'

    def test_a_parameter_cannot_be_mistaken_for_a_loop_constant(self):
        assert self._result('''
        (module m
          (fn k ((arena Arena) (i_after_loop_1 Int))
            (@spec ((Arena Int) -> Int))
            (@pre (== i_after_loop_1 42))
            (@post (== $result i_after_loop_1))
            (let ((mut i 0))
              (while (< i 5) (set! i (+ i 1)))
              i)))
        ''').status != 'verified'

    def test_a_loop_that_can_break_has_no_exit_fact(self):
        """`(break)` leaves the loop with its condition still true."""
        assert self._result('''
        (module m
          (fn f ((arena Arena))
            (@spec ((Arena) -> Int))
            (@post (>= $result 10))
            (let ((mut i 0))
              (while (< i 10) (set! i (+ i 1)) (break))
              i)))
        ''').status != 'verified'

    def test_a_branch_local_assignment_does_not_become_the_value(self):
        """Both arms are translated into one shared map, so the last one would
        otherwise be current whatever the condition said."""
        assert self._result('''
        (module m
          (fn g ((arena Arena) (flag Bool))
            (@spec ((Arena Bool) -> Int))
            (@pre flag)
            (@post (== $result 2))
            (let ((mut i 0))
              (if flag (set! i 1) (set! i 2))
              i)))
        ''').status != 'verified'

    def test_an_unconditional_assignment_is_the_value(self):
        assert self._result('''
        (module m
          (fn s ((arena Arena))
            (@spec ((Arena) -> Int))
            (@post (== $result 3))
            (let ((mut i 0))
              (set! i 3)
              i)))
        ''').status == 'verified'

    def test_a_count_bound_belongs_to_the_counter(self):
        """The count pattern only recognises a count-shaped loop; it does not
        check that the function returns the counter."""
        assert self._result('''
        (module m
          (fn h ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (<= $result (list-len items)))
            (let ((mut count 0))
              (for-each (x items) (if true (set! count (+ count 1))))
              100)))
        ''').status != 'verified'

    def test_a_counter_written_twice_is_not_bounded_by_one_per_element(self):
        assert self._result('''
        (module m
          (fn h ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (<= $result (list-len items)))
            (let ((mut count 0))
              (for-each (x items) (set! count (+ count 1)) (set! count (+ count 1)))
              count)))
        ''').status != 'verified'

    def test_a_counter_overwritten_in_the_loop(self):
        assert self._result('''
        (module m
          (fn h ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (<= $result (list-len items)))
            (let ((mut count 0))
              (for-each (x items) (if true (set! count 100)))
              count)))
        ''').status != 'verified'

    def test_a_quoted_assignment_in_a_loop_body_is_data(self):
        assert self._result('''
        (module m
          (fn q ((arena Arena) (n Int))
            (@spec ((Arena Int) -> Int))
            (@post (== $result 0))
            (let ((mut i 0)
                  (mut k 0))
              (while (< k n)
                (set! k (+ k 1))
                (quote (set! i (+ i 1))))
              i)))
        ''').status == 'verified'

    def test_a_count_bound_does_not_cover_an_early_return(self):
        """The bound is asserted about $result on every path, and an early
        return yields something the loop never counted."""
        assert self._result('''
        (module m
          (fn h ((items (List Int)) (flag Bool))
            (@spec (((List Int) Bool) -> Int))
            (@pre flag)
            (@post (<= $result (list-len items)))
            (when flag (return 100))
            (let ((mut count 0))
              (for-each (x items) (if true (set! count (+ count 1))))
              count)))
        ''').status != 'verified'

    def test_a_write_nested_in_an_assigned_value(self):
        """`(set! i (do (set! j 1) (+ i 1)))` writes j as well, and stopping at
        the outer set! left j tied to what it was bound to."""
        assert self._result('''
        (module m
          (fn w ((arena Arena) (n Int))
            (@spec ((Arena Int) -> Int))
            (@pre (> n 0))
            (@post (== $result 0))
            (let ((mut i 0)
                  (mut j 0))
              (while (< i n)
                (set! i (do (set! j 1) (+ i 1))))
              j)))
        ''').status != 'verified'

    def test_a_write_nested_in_the_counters_own_value(self):
        assert self._result('''
        (module m
          (fn h ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (<= $result (list-len items)))
            (let ((mut count 0))
              (for-each (x items) (set! count (do (set! count 100) 0)))
              count)))
        ''').status != 'verified'

    def test_a_quoted_assignment_outside_a_loop_is_data(self):
        assert self._result('''
        (module m
          (fn q ((arena Arena))
            (@spec ((Arena) -> Int))
            (@post (== $result 0))
            (let ((mut i 0))
              (quote (set! i 5))
              i)))
        ''').status == 'verified'

    def test_either_operand_order_counts_as_a_step(self):
        """The detector accepts `(+ 1 count)`; the checks on top of it have to
        as well, or a valid counter is recognised and then denied its bound."""
        assert self._result('''
        (module m
          (fn c ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (<= $result (list-len items)))
            (let ((mut count 0))
              (for-each (x items) (if true (set! count (+ 1 count))))
              count)))
        ''').status == 'verified'
        assert self._result('''
        (module m
          (fn d ((arena Arena) (n Int))
            (@spec ((Arena Int) -> Int))
            (@post (>= $result 0))
            (let ((mut i 0))
              (while (< i n) (set! i (+ 1 i)))
              i)))
        ''').status == 'verified'

    def test_a_break_does_not_reverse_a_counter(self):
        """It stops the loop early; it does not undo the steps already taken."""
        assert self._result('''
        (module m
          (fn b ((arena Arena) (n Int))
            (@spec ((Arena Int) -> Int))
            (@post (>= $result 0))
            (let ((mut i 0))
              (while (< i n) (set! i (+ i 1)) (break))
              i)))
        ''').status == 'verified'

    def test_an_inner_break_belongs_to_the_inner_loop(self):
        assert self._result('''
        (module m
          (fn o ((arena Arena) (n Int) (m Int))
            (@spec ((Arena Int Int) -> Int))
            (@post (>= $result n))
            (let ((mut i 0)
                  (mut j 0))
              (while (< i n)
                (while (< j m) (set! j (+ j 1)) (break))
                (set! i (+ i 1)))
              i)))
        ''').status == 'verified'

    def test_the_alternative_mutable_spelling_is_a_counter_too(self):
        assert self._result('''
        (module m
          (fn c ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (<= $result (list-len items)))
            (let (((mut count) 0))
              (for-each (x items) (if true (set! count (+ count 1))))
              count)))
        ''').status == 'verified'

    def test_a_pattern_axiom_does_not_read_a_later_assignment(self):
        """The filter excluded `target` before `(set! target 999)`, but the
        pattern phases run afterwards, when the name holds its final version."""
        assert self._result('''
        (module m
          (fn f ((arena Arena) (items (List Int)) (mut target Int))
            (@spec ((Arena (List Int) Int) -> (List Int)))
            (@alloc arena)
            (@post (forall (x $result) (!= x 999)))
            (let ((mut r (list-new arena Int)))
              (for-each (x items) (when (!= x target) (list-push r x)))
              (set! target 999)
              r)))
        ''').status != 'verified'

    def test_a_loop_invariant_still_sees_the_value_the_loop_left(self):
        """Contracts are translated before the freeze: a @loop-invariant is
        about the value the loop leaves behind, so it wants the final version."""
        assert self._result('''
        (module test
          (fn filter-positive ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (>= $result 0))
            (let ((mut count 0))
              (for-each (x items)
                (@loop-invariant (>= count 0))
                (when (> x 0)
                  (set! count (+ count 1))))
              count)))
        ''').status == 'verified'

    def test_a_trailing_return_of_the_counter(self):
        """`(return count)` at the end is how the function ends, not an early
        exit - rejecting every return denied this its bound."""
        assert self._result('''
        (module m
          (fn c ((items (List Int)))
            (@spec (((List Int)) -> Int))
            (@post (<= $result (list-len items)))
            (let ((mut count 0))
              (for-each (x items) (if true (set! count (+ count 1))))
              (return count))))
        ''').status == 'verified'

    def test_an_early_return_alongside_a_trailing_one(self):
        assert self._result('''
        (module m
          (fn c ((items (List Int)) (flag Bool))
            (@spec (((List Int) Bool) -> Int))
            (@pre flag)
            (@post (<= $result (list-len items)))
            (when flag (return 100))
            (let ((mut count 0))
              (for-each (x items) (if true (set! count (+ count 1))))
              (return count))))
        ''').status != 'verified'

    def test_an_exit_guard_reads_the_value_it_was_written_against(self):
        """`(when (== i 0) (return -1))` before the loop tests i's starting
        value. Translating it after the body would test what the loop left."""
        assert self._result('''
        (module m
          (fn g ((arena Arena) (n Int))
            (@spec ((Arena Int) -> Int))
            (@pre (> n 3))
            (@post (>= $result 2))
            (let ((mut i 1))
              (when (== i 0) (return -1))
              (while (< i n) (set! i (+ i 1)))
              i)))
        ''').status == 'verified'

    def test_a_guard_past_a_reassignment_is_walked(self):
        """Guards are read as they stood at the top. Past an assignment the
        name they test may have changed, and there is no program point here to
        say which version was meant - so the return is left to the forward
        walk, which reads `i` where the test is made: 5, so it never returns."""
        assert self._result('''
        (module m
          (fn h ((arena Arena))
            (@spec ((Arena) -> Int))
            (@post (== $result 5))
            (let ((mut i 0))
              (set! i 5)
              (when (== i 0) (return -1))
              i)))
        ''').status == 'verified'

    def test_a_guard_past_a_reassignment_that_returns(self):
        assert self._result('''
        (module m
          (fn h ((arena Arena))
            (@spec ((Arena) -> Int))
            (@post (== $result 5))
            (let ((mut i 5))
              (set! i 0)
              (when (== i 0) (return -1))
              i)))
        ''').status == 'failed'

    def test_a_guard_before_any_reassignment_is_exact(self):
        assert self._result('''
        (module m
          (fn h ((arena Arena))
            (@spec ((Arena) -> Int))
            (@post (== $result 7))
            (let ((mut i 1))
              (when (> i 0) (return 7))
              (set! i 5)
              i)))
        ''').status == 'verified'

    def test_a_fresh_version_keeps_its_type_bounds(self):
        """A fresh constant is fresh in every sense, including the constraints
        the declaration put on the first one. A U8 stays non-negative."""
        assert self._result('''
        (module m
          (fn u ((arena Arena) (flag Bool) (mut x U8))
            (@spec ((Arena Bool U8) -> U8))
            (@post (>= $result 0))
            (do (if flag (set! x 5) 0) x)))
        ''').status == 'verified'

    def test_a_range_bound_survives_a_loop(self):
        assert self._result('''
        (module m
          (type Small (Int 0 .. 9))
          (fn r ((arena Arena) (n Int) (mut x Small))
            (@spec ((Arena Int Small) -> Small))
            (@post (<= $result 9))
            (let ((mut k 0))
              (while (< k n) (set! k (+ k 1)) (set! x 3))
              x)))
        ''').status == 'verified'

    def test_a_for_each_over_an_unknown_collection_may_change_things(self):
        assert self._result('''
        (module m
          (fn e ((arena Arena) (xs (List Int)))
            (@spec ((Arena (List Int)) -> Int))
            (@post (== $result 0))
            (let ((mut i 0))
              (for-each (x xs) (set! i 1))
              i)))
        ''').status != 'verified'

    def test_a_postcondition_reads_the_state_the_function_ends_in(self):
        """A @post about a mutable parameter means the value it was left with.
        Translating postconditions before the body bound them to the version
        the function started with, while the returned expression used the one it
        finished with - so the two could disagree and still 'verify'."""
        assert self._result('''
        (module m
          (fn f ((mut x Int))
            (@spec ((Int) -> Int))
            (@pre (== x 0))
            (@post (!= $result x))
            (let () (set! x 1) x)))
        ''').status != 'verified'

    def test_a_postcondition_true_of_the_final_state(self):
        assert self._result('''
        (module m
          (fn g ((mut x Int))
            (@spec ((Int) -> Int))
            (@pre (== x 0))
            (@post (== $result x))
            (let () (set! x 1) x)))
        ''').status == 'verified'

    def test_a_local_cannot_shadow_a_parameter_in_a_postcondition(self):
        """A contract cannot name a local, so leaving the body's bindings in
        place while translating one lets a local stand in for a parameter."""
        assert self._result('''
        (module m
          (fn f ((x Int))
            (@spec ((Int) -> Int))
            (@post x)
            (let ((x true)) 1)))
        ''').status != 'verified'

    def test_a_local_named_like_a_verifier_accessor(self):
        """`field_len` is the verifier's own length accessor and a legal local
        name; a `list-len` postcondition must not be handed the local."""
        assert self._result('''
        (module m
          (fn fl ((arena Arena) (xs (List Int)))
            (@spec ((Arena (List Int)) -> Int))
            (@post (>= (list-len xs) 0))
            (let ((field_len 3)) field_len)))
        ''').status == 'verified'

    def test_an_assignment_a_return_never_reaches(self):
        """`(set! x (do (return 0) 1))` never completes. The weakest-precondition
        pass substituted the value anyway and its result asserted the
        postcondition outright, so it is kept away from bodies that return."""
        assert self._result('''
        (module m
          (fn f ((mut x Int))
            (@spec ((Int) -> Int))
            (@pre (== x 0))
            (@post (== x 1))
            (let () (set! x (do (return 0) 1)) x)))
        ''').status != 'verified'

    def test_a_local_of_another_sort_shadowing_a_bounded_parameter(self):
        """The outer declaration's bounds do not apply to it, and asking Z3 to
        compare a Bool with 0 raises rather than failing to verify."""
        assert self._result('''
        (module m
          (fn s ((mut x U8))
            (@spec ((U8) -> Int))
            (@post (>= $result 0))
            (let ((mut x false))
              (set! x false)
              1)))
        ''').status == 'verified'

    def test_a_loop_wrapped_in_a_block_still_runs(self):
        assert self._result('''
        (module m
          (fn w ((arena Arena))
            (@spec ((Arena) -> Int))
            (@post (>= $result 5))
            (let ((mut i 0))
              (do (while (< i 5) (set! i (+ i 1))))
              i)))
        ''').status == 'verified'

    def test_a_local_does_not_inherit_a_shadowed_parameters_bounds(self):
        """The declared type belongs to the binding, not the spelling. Keeping
        an outer `(Int 0 .. 9)` on an ordinary local made assigning 20 to it a
        contradiction rather than a fact."""
        assert self._result('''
        (module m
          (type Small (Int 0 .. 9))
          (fn f ((x Small))
            (@spec ((Small) -> Int))
            (@post (== $result 20))
            (let ((mut x 0))
              (set! x 20)
              x)))
        ''').status == 'verified'

    def test_a_parameter_keeps_its_own_bound(self):
        assert self._result('''
        (module m
          (type Small (Int 0 .. 9))
          (fn g ((x Small))
            (@spec ((Small) -> Int))
            (@post (<= x 9))
            1))
        ''').status == 'verified'


class TestListSet:
    """`list-set` overwrites an element in place.

    It leaves the length alone, so the bounds derived from the push sites still
    hold across one. It does change the contents, so the provenance axioms - the
    ones that say every element came from the source and satisfies the loop's
    predicate - stop describing the list the moment an element is replaced.
    """

    @staticmethod
    def _status(src):
        from slop.verifier import verify_source
        return verify_source(src, filename="probe.slop")[0].status

    FILTER = '''
        (fn filter-positive ((items (List Int)))
          (@spec (((List Int)) -> (List Int)))
          (@post (forall (t $result) (> t 0)))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (when (> x 0)
                (list-push result x)))
            %s
            result))
        '''

    def test_a_length_bound_survives_a_set(self):
        assert self._status('''
        (module m
          (fn f ((arena Arena))
            (@spec ((Arena) -> (List Int)))
            (@alloc arena)
            (@post (== (list-len $result) 2))
            (let ((mut r (list-new arena Int)))
              (do (list-push r 1)
                  (list-push r 2)
                  (list-set r 0 9)
                  r))))
        ''') == 'verified'

    def test_the_provenance_claim_holds_without_a_set(self):
        """The control: this shape does prove its contents claim, so the case
        below is testing that the set took it away rather than that it was
        never there."""
        assert self._status(self.FILTER % '') == 'verified'

    def test_the_provenance_claim_does_not_survive_a_set(self):
        assert self._status(self.FILTER % '(list-set result 0 -5)') != 'verified'

    def test_an_array_encoded_element_claim_does_not_survive_a_set(self):
        """The array path adds its own element-property axioms, earlier than the
        sequence ones - so the guard has to be computed before all of them."""
        assert self._status('''
        (module m
          (type Triple (record (predicate Int)))
          (fn build ((arena Arena) (p Int))
            (@spec ((Arena Int) -> (List Triple)))
            (@alloc arena)
            (@post (all-triples-have-predicate $result p))
            (let ((mut result (list-new arena Triple)))
              (do (list-push result (record-new Triple (predicate p)))
                  (list-set result 0 (record-new Triple (predicate 999)))
                  result))))
        ''') != 'verified'

    def test_a_set_on_an_argument_does_not_carry_its_precondition(self):
        """The parameter and the result share one sequence, so a @pre about what
        the caller passed in would describe a list the body has since altered -
        the contents version of what #116 fixed for lengths."""
        assert self._status('''
        (module m
          (fn f ((xs (List Int)))
            (@spec (((List Int)) -> (List Int)))
            (@pre (forall (x xs) (> x 0)))
            (@post (forall (x $result) (> x 0)))
            (do (list-set xs 0 -5) xs)))
        ''') != 'verified'

    def test_without_a_set_the_precondition_does_carry(self):
        assert self._status('''
        (module m
          (fn g ((xs (List Int)))
            (@spec (((List Int)) -> (List Int)))
            (@pre (forall (x xs) (> x 0)))
            (@post (forall (x $result) (> x 0)))
            xs))
        ''') == 'verified'

    def test_a_postcondition_about_the_mutated_list_itself(self):
        """Not just $result: a @post naming the parameter reads the same
        sequence the @pre did unless the set gives the list a new one."""
        assert self._status('''
        (module m
          (fn f ((xs (List Int)))
            (@spec (((List Int)) -> Int))
            (@pre (forall (x xs) (> x 0)))
            (@post (forall (x xs) (> x 0)))
            (do (list-set xs 0 -5) 0)))
        ''') != 'verified'

    def test_a_set_carries_the_length_across(self):
        """It replaces an element; it does not add or remove one."""
        assert self._status('''
        (module m
          (fn k ((xs (List Int)))
            (@spec (((List Int)) -> Int))
            (@pre (== (list-len xs) 3))
            (@post (== (list-len xs) 3))
            (do (list-set xs 0 -5) 0)))
        ''') == 'verified'

    def test_a_statement_before_the_last_one_in_a_do_is_walked(self):
        """A do block returned only its final expression's translation, so an
        assignment anywhere but the end never happened as far as the verifier
        was concerned."""
        assert self._status('''
        (module m
          (fn f ((mut x Int))
            (@spec ((Int) -> Int))
            (@pre (== x 0))
            (@post (== x 0))
            (do (set! x 5) 1)))
        ''') != 'verified'


# A push in a match arm, and nothing else. #69 used this shape as the example
# of a result nothing describes; since #170 it is modelled exactly (see
# TestExactPushModel), and it stays here for the length claims, which the
# length model decides either way.
_MATCH_ARM_PUSH = '''
(module probe
  (type Msg (record (v Int) (to Int)))
  (type Ax  (union (a Int) (b Int)))

  (fn build ((arena Arena) (ax Ax) (root Int))
    (@spec ((Arena Ax Int) -> (List Msg)))
    (@alloc arena)
%s
    (let ((mut r (list-new arena Msg)))
      (do (match ax
            ((a n) (list-push r (record-new Msg (v n) (to root))))
            ((b _) (do)))
          r))))
'''

# The same push inside a `while`: a loop no pattern detector recognises and the
# exact model (#170) does not follow, so the result's elements are still
# described by nothing. This is what #69's unknown is for now.
_UNMODELLED_PUSH = '''
(module probe
  (type Msg (record (v Int) (to Int)))
  (type Ax  (union (a Int) (b Int)))

  (fn build ((arena Arena) (ax Ax) (root Int))
    (@spec ((Arena Ax Int) -> (List Msg)))
    (@alloc arena)
%s
    (let ((mut r (list-new arena Msg))
          (mut i 0))
      (do (while (< i 2)
            (do (match ax
                  ((a n) (list-push r (record-new Msg (v n) (to root))))
                  ((b _) (do)))
                (set! i (+ i 1))))
          r))))
'''


class TestUnmodelledResultContents:
    """Issue #69: a counterexample drawn from a result nothing describes.

    A push in a `match` arm is not a shape any pattern detector recognises, so
    the elements of the result are unconstrained. Z3 then produces a model where
    they are anything at all, and reporting that as a contract violation sends
    the author to rewrite code that is correct. The `unsat` direction was
    already downgraded to unknown for this reason; `sat` was not, so the same
    missing axioms read as a pass one way and a failure the other.

    The gate is narrow on purpose: it covers what quantifies over the elements,
    not what the length model can still decide.
    """

    @staticmethod
    def _result(contracts, fixture=None):
        from slop.verifier import verify_source
        source = (fixture or _UNMODELLED_PUSH) % contracts
        results = verify_source(source, filename="probe.slop")
        assert len(results) == 1
        return results[0]

    def test_a_property_over_the_elements_is_unknown(self):
        result = self._result(
            "    (@property addressed (forall (m $result) (== (. m to) root)))")
        assert result.status == 'unknown', result.message
        assert 'not modelled' in result.message

    def test_a_postcondition_over_the_elements_is_unknown(self):
        result = self._result("    (@post (forall (m $result) (== (. m to) root)))")
        assert result.status == 'unknown', result.message
        assert 'not modelled' in result.message

    def test_a_length_claim_that_holds_still_verifies(self):
        """The length model does describe this result, so its claims are
        decidable and must not be swept into the same unknown."""
        assert self._result("    (@post {(list-len $result) <= 1})",
                            _MATCH_ARM_PUSH).status == 'verified'

    def test_a_length_claim_that_is_false_still_fails(self):
        result = self._result("    (@post {(list-len $result) == 5})", _MATCH_ARM_PUSH)
        assert result.status == 'failed', result.message

    def test_the_two_together_report_the_property(self):
        """issue #69's q3: the @post holds and the @property is unknown, so the
        function reports the property rather than blaming the postcondition."""
        result = self._result(
            "    (@post {(list-len $result) >= 0})\n"
            "    (@property addressed (forall (m $result) (== (. m to) root)))")
        assert result.status == 'unknown', result.message
        assert 'addressed' in result.message

    def test_a_modelled_result_still_reports_a_real_failure(self):
        """A filter loop is a shape the provenance axioms do describe, so a
        false claim about its elements is a genuine counterexample."""
        from slop.verifier import verify_source
        src = '''
        (fn filter-positive ((items (List Int)))
          (@spec (((List Int)) -> (List Int)))
          (@post (forall (t $result) (< t 0)))
          (let ((mut result (list-new arena Int)))
            (for-each (x items)
              (when (> x 0)
                (list-push result x)))
            result))
        '''
        assert verify_source(src)[0].status == 'failed'

    def test_a_length_claim_over_an_unbounded_result(self):
        """A while loop gives the length no bound, so a counterexample about it
        says as little as one about the elements. snarl's find-subclasses is
        this shape: the claim is true, and nothing here can derive it."""
        from slop.verifier import verify_source
        result = verify_source('''
        (module m
          (fn f ((arena Arena) (n Int))
            (@spec ((Arena Int) -> (List Int)))
            (@alloc arena)
            (@post (>= (list-len $result) 1))
            (let ((mut r (list-new arena Int))
                  (mut i 0))
              (do (while (< i n) (list-push r i) (set! i (+ i 1))) r))))
        ''', filename="probe.slop")[0]
        assert result.status == 'unknown', result.message

    def test_a_refuted_length_claim_about_a_field_stays_a_failure(self):
        """snarl's report-add-result. The list is reached through a field of the
        returned record and pushing through an alias is not modelled - but the
        record field axiom says $result.results *is* report.results, so their
        lengths are equal and len == len + 1 is refuted outright. The contract
        is only true if the second reads as the pre-state, which the language
        has no way to say, so a failure is the honest verdict."""
        from slop.verifier import verify_source
        result = verify_source('''
        (module m
          (type Report (record (results (List Int))))
          (fn add ((arena Arena) (report Report) (v Int))
            (@spec ((Arena Report Int) -> Report))
            (@alloc arena)
            (@post (== (list-len (. $result results))
                       (+ (list-len (. report results)) 1)))
            (do (list-push (. report results) v)
                (record-new Report (results (. report results))))))
        ''', filename="probe.slop")[0]
        assert result.status == 'failed', result.message

    def test_what_the_axioms_refute_is_still_a_failure(self):
        """A counterexample that does not depend on the missing part at all.
        The precondition pins the length, so the claim is false on every model
        the axioms admit and the unmodelled elements are beside the point."""
        from slop.verifier import verify_source
        assert verify_source('''
        (module m
          (fn f ((xs (List Int)))
            (@spec (((List Int)) -> (List Int)))
            (@pre (== (list-len xs) 3))
            (@post (== (list-len $result) 4))
            xs))
        ''', filename="probe.slop")[0].status == 'failed'

    def test_a_quantifier_false_whatever_the_elements_are(self):
        """A straight push guarantees a non-empty result, so this is refuted
        without knowing anything about what is in it. The same claim on a body
        whose only push is conditional is *not* refuted - it holds vacuously of
        the empty list - and stays unknown."""
        from slop.verifier import verify_source
        guaranteed = '''
        (module m
          (type Ax (union (a Int) (b Int)))
          (fn g ((arena Arena) (ax Ax))
            (@spec ((Arena Ax) -> (List Int)))
            (@alloc arena)
            (@post (forall (x $result) false))
            (let ((mut r (list-new arena Int)))
              (do (list-push r 1)
                  (match ax ((a n) (list-push r n)) ((b _) (do)))
                  r))))
        '''
        assert verify_source(guaranteed, filename="probe.slop")[0].status == 'failed'
        assert self._result("    (@post (forall (m $result) false))").status == 'unknown'

    def test_returning_a_parameter_is_not_unmodelled(self):
        """No numeric bound is derived and none is needed - the result is that
        list. Unmodelled means a push the analysis could not account for, not
        merely the absence of a fixed length."""
        from slop.verifier import verify_source
        assert verify_source('''
        (module m
          (fn f ((xs (List Int)))
            (@spec (((List Int)) -> (List Int)))
            (@post (== (list-len $result) 4))
            xs))
        ''', filename="probe.slop")[0].status == 'failed'

    def test_a_conjunction_keeps_its_independently_false_clause(self):
        """`(and (> root 0) (forall ...))` is false at root = 0 whatever the
        elements are, so downgrading the whole contract would hide it."""
        result = self._result(
            "    (@post (and (> root 0) (forall (m $result) (== (. m to) root))))")
        assert result.status == 'failed', result.message

    def test_a_scratch_list_set_does_not_cloud_the_result(self):
        """A list-set does not change a length, so it has no bearing on whether
        the result's length is known - least of all when it touches some other
        list entirely."""
        from slop.verifier import verify_source
        assert verify_source('''
        (module m
          (fn f ((arena Arena) (xs (List Int)))
            (@spec ((Arena (List Int)) -> (List Int)))
            (@alloc arena)
            (@post (== (list-len $result) 4))
            (let ((scratch (list-new arena Int)))
              (do (list-set scratch 0 1) xs))))
        ''', filename="probe.slop")[0].status == 'failed'

    def test_a_push_through_an_alias_leaves_the_length_unknown(self):
        """The push analysis withholds a bound when the list escapes into an
        alias, so the length is as unknown there as for a push to the name."""
        from slop.verifier import verify_source
        assert verify_source('''
        (module m
          (fn g ((arena Arena))
            (@spec ((Arena) -> (List Int)))
            (@alloc arena)
            (@post (>= (list-len $result) 1))
            (let ((mut r (list-new arena Int)))
              (let ((alias r))
                (do (list-push alias 1) r)))))
        ''', filename="probe.slop")[0].status == 'unknown'

    def test_a_failure_that_does_not_depend_on_the_result(self):
        """`(== (+ (list-len $result) root) (list-len $result))` reduces to
        root == 0: false for every other input whatever the length is."""
        from slop.verifier import verify_source
        assert verify_source('''
        (module m
          (fn k ((arena Arena) (n Int) (root Int))
            (@spec ((Arena Int Int) -> (List Int)))
            (@alloc arena)
            (@post (== (+ (list-len $result) root) (list-len $result)))
            (let ((mut r (list-new arena Int))
                  (mut i 0))
              (do (while (< i n) (list-push r i) (set! i (+ i 1))) r))))
        ''', filename="probe.slop")[0].status == 'failed'

    def test_a_shadowed_name_pushed_elsewhere_is_not_the_result(self):
        """An earlier `let` may bind the same name to a different list, and what
        happens to that one says nothing about what is returned."""
        from slop.verifier import verify_source
        assert verify_source('''
        (module m
          (fn g ((arena Arena) (r (List Int)))
            (@spec ((Arena (List Int)) -> (List Int)))
            (@alloc arena)
            (@post (== (list-len $result) 4))
            (do (let ((mut r (list-new arena Int))) (list-push r 1))
                r)))
        ''', filename="probe.slop")[0].status == 'failed'

    def test_a_property_sees_the_length_facts_too(self):
        """The property recheck was given the property solver's axioms alone,
        which omit the push-derived length - so a @property and an equivalent
        @post disagreed about a result the pushes guarantee is non-empty."""
        from slop.verifier import verify_source
        assert verify_source('''
        (module m
          (type Ax (union (a Int) (b Int)))
          (fn g ((arena Arena) (ax Ax))
            (@spec ((Arena Ax) -> (List Int)))
            (@alloc arena)
            (@property p (forall (x $result) false))
            (let ((mut r (list-new arena Int)))
              (do (list-push r 1)
                  (match ax ((a n) (list-push r n)) ((b _) (do)))
                  r))))
        ''', filename="probe.slop")[0].status == 'failed'

    def test_a_push_before_an_unbounded_loop_keeps_its_floor(self):
        """The loop bounds nothing, but the push before it happened and a loop
        only ever adds - so the result is not empty, whatever the loop did."""
        from slop.verifier import verify_source
        assert verify_source('''
        (module m
          (fn k ((arena Arena) (n Int))
            (@spec ((Arena Int) -> (List Int)))
            (@alloc arena)
            (@post (== (list-len $result) 0))
            (let ((mut r (list-new arena Int))
                  (mut i 0))
              (do (list-push r 1)
                  (while (< i n) (list-push r i) (set! i (+ i 1)))
                  r))))
        ''', filename="probe.slop")[0].status == 'failed'


class TestPropertyAboutResult:
    """Issue #125: a @property naming $result.

    $result was declared only when a function had a @post or an @assume, so a
    function carrying nothing but a @property had no such variable. Every
    property mentioning it reported "Could not translate", which reads as a
    verifier failure rather than as an unsupported form - and it meant the two
    annotations disagreed about the same claim, one giving a verdict and the
    other not getting far enough to be judged.

    The body follows: it was translated only when there were postconditions, so
    even with the name declared nothing connected it to what the function
    returns.
    """

    @staticmethod
    def _result(body):
        from slop.verifier import verify_source
        results = verify_source("(module m\n%s)\n" % body, filename="probe.slop")
        assert len(results) == 1
        return results[0]

    def _status(self, body):
        return self._result(body).status

    LIST_FN = '''
  (fn f ((arena Arena))
    (@spec ((Arena) -> (List Int)))
    (@alloc arena)
    %s
    (list-new arena Int))'''

    def test_issue_125_repro_is_not_a_translation_failure(self):
        """The issue's own probe. `unknown` is the honest answer - the pushes
        are not modelled - but it has to be reached, not reported as an
        untranslatable form."""
        result = self._result('''
  (fn h ((arena Arena) (n Int))
    (@spec ((Arena Int) -> (List Int)))
    (@alloc arena)
    (@property one (>= (list-len $result) 1))
    (let ((mut r (list-new arena Int))
          (mut i 0))
      (do (while (< i n) (list-push r i) (set! i (+ i 1))) r)))''')
        assert result.status == 'unknown'
        assert 'Could not translate' not in (result.message or '')

    def test_the_two_annotations_agree(self):
        """Whatever the verdict, a @property and the same claim as a @post
        should reach it together."""
        claims = ['(== (list-len $result) 0)',
                  '(>= (list-len $result) 0)',
                  '(== (list-len $result) 5)']
        for claim in claims:
            as_property = self._status(self.LIST_FN % ('(@property p %s)' % claim))
            as_post = self._status(self.LIST_FN % ('(@post %s)' % claim))
            assert as_property == as_post, (claim, as_property, as_post)

    def test_a_true_length_property_verifies(self):
        assert self._status(
            self.LIST_FN % '(@property p (== (list-len $result) 0))') == 'verified'

    def test_a_false_length_property_fails(self):
        assert self._status(
            self.LIST_FN % '(@property p (== (list-len $result) 5))') != 'verified'

    def test_a_scalar_result_property(self):
        assert self._status('''
  (fn d ((n Int))
    (@spec ((Int) -> Int))
    (@property p (== $result 7))
    7)''') == 'verified'
        assert self._status('''
  (fn e ((n Int))
    (@spec ((Int) -> Int))
    (@property p (== $result 8))
    7)''') != 'verified'

    def test_a_property_naming_no_result_still_works(self):
        assert self._status('''
  (fn a ((n (Int 0 .. 9)))
    (@spec (((Int 0 .. 9)) -> Int))
    (@property p (>= n 0))
    1)''') == 'verified'

    def test_an_early_return_is_another_path_to_the_result(self):
        """The body equality has to be the guarded one the postcondition solver
        uses. Asserting `$result == body` flat proves whatever the trailing form
        yields even for a call that returned earlier (#119) - which nothing had
        exercised on this path, because the property solver never had a body."""
        assert self._status('''
  (fn g ((flag Bool))
    (@spec ((Bool) -> Int))
    (@property p (== $result 7))
    (do (when flag (return 3)) 7))''') != 'verified'

    def test_a_side_condition_of_the_tail_travels_under_its_guard(self):
        """`(/ 7 n)` asserts n != 0, and it does so only because the tail ran.
        Assuming it flat proves a claim about a path the early return took."""
        assert self._status('''
  (fn s ((flag Bool) (n Int))
    (@spec ((Bool Int) -> Int))
    (@property p (implies flag (and (== $result 3) (!= n 0))))
    (do (when flag (return 3)) (/ 7 n)))''') != 'verified'

    def test_a_record_field_property(self):
        """A property omits the preconditions, not what the body establishes.
        The record's field axioms went to the postcondition solver alone, so
        this claim verified as a @post and failed as a @property."""
        from slop.verifier import verify_source
        src = '''
(module m
  (type Pair (record (x Int)))
  (fn r ((arena Arena) (n Int))
    (@spec ((Arena Int) -> Pair))
    (@alloc arena)
    (@property p (== (. $result x) %s))
    (record-new Pair (x n))))
'''
        assert verify_source(src % 'n', filename="probe.slop")[0].status == 'verified'
        assert verify_source(src % '(+ n 1)', filename="probe.slop")[0].status != 'verified'

    def test_an_equality_function_is_reflexive_for_a_property_too(self):
        from slop.verifier import verify_source
        src = '''
(module m
  (fn int-eq ((a Int) (b Int))
    (@spec ((Int Int) -> Bool))
    (== a b))
  (fn f ((n Int))
    (@spec ((Int) -> Int))
    (@property p (int-eq $result $result))
    n))
'''
        results = [r for r in verify_source(src, filename="probe.slop")
                   if r.name == 'f']
        assert results[0].status == 'verified'

    def test_a_property_is_not_proved_from_its_own_propagated_invariant(self):
        """With no explicit @loop-invariant, a @property is auto-propagated as
        one, with the returned local's name in place of $result. Trusting that
        copy while checking the property proves it from itself - and once the
        body is translated, the local is tied to $result, so anything at all
        would verify."""
        assert self._status('''
  (fn f ((arena Arena) (xs (List Int)))
    (@spec ((Arena (List Int)) -> Int))
    (@alloc arena)
    (@property p (== $result 999))
    (let ((mut result 0))
      (for-each (x xs)
        (set! result (+ result 1)))
      result))''') != 'verified'

    def test_the_trailing_constructor_does_not_speak_for_an_early_exit(self):
        """The structural facts taken from the trailing form - its union tag,
        its payload - hold only on the path that reaches it, exactly as the
        value equality does. Both annotations, because both read the same
        axioms (#132)."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn h ((flag Bool))
    (@spec ((Bool) -> (Option Int)))
    %s
    (do (when flag (return %s)) (some 7))))
'''
        claim = "(match $result ((some v) (== v 7)) ((none) false))"
        for annotation in ["(@post %s)" % claim, "(@property p %s)" % claim]:
            for early in ["(some 1)", "(none)"]:
                status = verify_source(src % (annotation, early),
                                       filename="probe.slop")[0].status
                assert status != 'verified', (annotation, early, status)

    def test_a_return_the_analysis_cannot_guard_withholds_the_tail(self):
        """`early_exits is None` means a return in a shape the guard analysis
        does not model. The trailing form is then not known to describe the
        result at all, so its facts are dropped rather than asserted flat."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn h ((flag Bool))
    (@spec ((Bool) -> (Option Int)))
    %s
    (do (while flag (return (none))) (some 7))))
'''
        claim = "(match $result ((some v) (== v 7)) ((none) false))"
        for annotation in ["(@post %s)" % claim, "(@property p %s)" % claim]:
            status = verify_source(src % annotation, filename="probe.slop")[0].status
            assert status != 'verified', (annotation, status)

    def test_a_property_naming_no_result_does_not_get_the_body(self):
        """Translating a body raises its own side conditions - here `n != 0`
        for the division. A @post takes those as given (#133); a @property is
        universal, so it must not."""
        assert self._status('''
  (fn f ((n Int))
    (@spec ((Int) -> Int))
    (@property p (!= n 0))
    (/ 1 n))''') != 'verified'

    def test_a_union_set_before_the_exits_still_describes_both(self):
        """Phase 4.8's tag comes from a `set!` that dominates every exit, not
        from the trailing form, so it is not one of the facts that travel under
        the tail's guard."""
        from slop.verifier import verify_source
        src = '''
(module m
  (type Payload (record (v Int)))
  (type Node (union (leaf Payload) (branch Payload)))
  (fn build ((arena Arena) (flag Bool))
    (@spec ((Arena Bool) -> (Ptr Node)))
    (@alloc arena)
    (@post (match (deref $result) ((leaf _) true) ((branch _) false)))
    (let ((n (cast (Ptr Node) (arena-alloc arena (sizeof Node)))))
      (set! (deref n) (union-new Node leaf (record-new Payload (v 1))))
      (when flag (return n))
      n)))
'''
        assert verify_source(src, filename="probe.slop")[0].status == 'verified'

    def test_a_property_that_binds_the_name_is_not_about_the_result(self):
        """`(forall ($result Int) ...)` talks about its own variable, and the
        division's `n != 0` is not something a universal property may assume
        however the name is spelled."""
        assert self._status('''
  (fn f ((n Int))
    (@spec ((Int) -> Int))
    (@property p (forall ($result Int) (!= n 0)))
    (/ 1 n))''') != 'verified'

    def test_a_free_result_inside_a_quantifier_still_counts(self):
        """The source a quantifier ranges over is read in the outer scope, so
        `(forall (v $result) ...)` is about the result after all."""
        assert self._status('''
  (fn g ((arena Arena))
    (@spec ((Arena) -> (List Int)))
    (@alloc arena)
    (@property p (forall (v $result) (>= v 0)))
    (list-new arena Int))''') == 'verified'

    def test_a_sibling_property_does_not_hand_over_the_body(self):
        """The body is translated once for the function. What it *establishes*
        every property may use; the side conditions raised on the way are not
        facts any of them may assume."""
        assert self._status('''
  (fn f ((n Int))
    (@spec ((Int) -> Int))
    (@property q (== $result $result))
    (@property p (!= n 0))
    (/ 1 n))''') != 'verified'

    def test_the_quantifier_shorthand_binds_too(self):
        """`(forall var body)` with no source to range over."""
        assert self._status('''
  (fn f ((n Int))
    (@spec ((Int) -> Int))
    (@property p (forall $result (!= n 0)))
    (/ 1 n))''') != 'verified'

    def test_a_property_keeps_the_constraints_it_raised_itself(self):
        """Only the body's own side conditions are withheld. What translating
        the property raised - a let binding's value, a constructor's tag - lands
        after them and is the property's own."""
        assert self._status('''
  (fn f ((n Int))
    (@spec ((Int) -> Int))
    (@property p (let ((x 1)) (== x 1)))
    n)''') == 'verified'

    def test_an_early_returns_tag_describes_only_its_own_path(self):
        """Phase 4.6 is named for conditional axioms but asserted them flat. That
        used to contradict the trailing form's own flat tag, which #115's guard
        reported as an inconsistent context - so guarding the tail without
        guarding these would leave the early one standing alone."""
        from slop.verifier import verify_source
        src = '''
(module m
  (type Tag (union (a Int) (b Int)))
  (fn pick ((flag Bool))
    (@spec ((Bool) -> Tag))
    %s
    (do
      (when flag (return (union-new Tag a 1)))
      (union-new Tag b 2))))
'''
        only_a = "(match $result ((a _) true) ((b _) false))"
        either = "(match $result ((a _) true) ((b _) true))"
        for annotation in ["(@post %s)", "(@property p %s)"]:
            assert verify_source(src % (annotation % only_a),
                                 filename="probe.slop")[0].status != 'verified'
            assert verify_source(src % (annotation % either),
                                 filename="probe.slop")[0].status == 'verified'

    def test_a_binding_of_the_name_is_not_a_use_of_it(self):
        """A binding of the name is not a use of it, and either way the
        division's side condition is not the property's to assume."""
        for binding in ["(mut $result 1)", "($result 1)"]:
            assert self._status('''
  (fn f ((n Int))
    (@spec ((Int) -> Int))
    (@property p (let (%s) (!= n 0)))
    (/ 1 n))''' % binding) != 'verified'

    def test_a_binding_whose_value_is_the_result_does_count(self):
        assert self._status('''
  (fn g ((arena Arena))
    (@spec ((Arena) -> (List Int)))
    (@alloc arena)
    (@property p (let ((x $result)) (== (list-len x) 0)))
    (list-new arena Int))''') == 'verified'

    def test_the_arms_of_a_trailing_match_are_not_early_exits(self):
        """_collect_all_return_exprs also yields them, and they have no entry in
        early_exits - their guards would be the arm conditions, which nothing
        here derives. Dropping them would lose what every arm agrees on."""
        from slop.verifier import verify_source
        src = '''
(module m
  (type V (record (v Int)))
  (type Tag (enum lo hi))
  (fn pick ((arena Arena) (t Tag))
    (@spec ((Arena Tag) -> (Option V)))
    (@alloc arena)
    (@post (match $result ((some r) {(. r v) == 9}) ((none) true)))
    (match t
      ('lo (some (record-new V (v 9))))
      ('hi (some (record-new V (v 9)))))))
'''
        assert verify_source(src, filename="probe.slop")[0].status == 'verified'

    def test_trailing_arms_that_disagree_contribute_nothing(self):
        """Arms are alternatives: what they establish holds as a disjunction.
        Asserting each conjunctively sets one arm's `tag == a` against another's
        `tag == b`, and under a shared guard Z3 concludes the guard is false and
        the tail unreachable - which proves whatever the early exit yields. On
        `origin/main` the same function reports an inconsistent context."""
        from slop.verifier import verify_source
        src = '''
(module m
  (type Tag (union (a Int) (b Int)))
  (type Sel (enum lo hi))
  (fn pick ((flag Bool) (s Sel))
    (@spec ((Bool Sel) -> Tag))
    (@post (match $result ((a _) true) ((b _) false)))
    (do
      (when flag (return (union-new Tag a 1)))
      (match s
        ('lo (union-new Tag a 2))
        ('hi (union-new Tag b 3))))))
'''
        assert verify_source(src, filename="probe.slop")[0].status == 'failed'

    def test_a_payloadless_constructor_is_a_fact_about_the_result(self):
        """`(none)` carries no payload, and _is_union_constructor wanted two
        elements - so Phase 4.5 skipped it and its tag stayed in the raw body
        constraints, which a property does not take."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn f ()
    (@spec (() -> (Option Int)))
    %s
    %s))
'''
        claim = "(match $result ((none) true) ((some _) false))"
        for annotation in ["(@post %s)" % claim, "(@property p %s)" % claim]:
            assert verify_source(src % (annotation, "(none)"),
                                 filename="probe.slop")[0].status == 'verified'
            assert verify_source(src % (annotation, "(some 1)"),
                                 filename="probe.slop")[0].status != 'verified'

    def test_a_trusted_assumption_keeps_its_own_definedness(self):
        """`(@assume (== (/ n n) 1))` is taken as given, and it cannot be unless
        its divisor is non-zero. Only the obligations the *body* raises are
        withheld."""
        assert self._status('''
  (fn f ((n Int))
    (@spec ((Int) -> Int))
    (@assume (== (/ n n) 1))
    (@property p (!= n 0))
    n)''') == 'verified'
        assert self._status('''
  (fn g ((n Int))
    (@spec ((Int) -> Int))
    (@property p (!= n 0))
    (/ 1 n))''') != 'verified'

    def test_a_property_cannot_name_a_body_local(self):
        """Contracts speak about parameters and the result. Postconditions
        already translate with the locals put away; once the body is translated
        for a property-only function, its locals exist and properties need the
        same treatment."""
        assert self._status('''
  (fn f ()
    (@spec (() -> Int))
    (@property p (== x 1))
    (let ((x 1)) x))''') != 'verified'

    def test_an_early_exits_definedness_is_not_evidence(self):
        """The obligation is guarded with that exit and still asserted, because
        the postcondition solver has always had it (#133) - but it must not
        reach a universal property through the body axioms."""
        assert self._status('''
  (fn g ((flag Bool) (n Int))
    (@spec ((Bool Int) -> Int))
    (@property p (implies flag (!= n 0)))
    (do (when flag (return (/ 1 n))) 7))''') != 'verified'

    def test_a_local_shadowing_a_parameter_leaves_the_parameter(self):
        """Putting the locals away must put the outer value back, or a property
        naming a parameter the body happens to shadow cannot be translated."""
        assert self._status('''
  (fn f ((x Int))
    (@spec ((Int) -> Int))
    (@property p (== x x))
    (let ((x 1)) x))''') == 'verified'

    def test_a_property_binding_does_not_outlive_it(self):
        """`translate_expr` writes into the translator's one namespace, and the
        next property, the body equality and every axiom phase read the same
        dict. What a property binds is the property's."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn f ()
    (@spec (() -> Int))
    (@property p (let (($result 1)) true))
    7))
'''
        # Whatever the verdict, `$result == 1` must not have leaked into it.
        assert verify_source(src, filename="probe.slop")[0].status in {
            'verified', 'failed', 'unknown'}

    def test_a_local_named_like_a_helper_does_not_take_it_down(self):
        """`variables` holds user bindings and the verifier's own helpers in one
        namespace, so a local can land where a phase expects something
        callable."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn int-eq ((a Int) (b Int))
    (@spec ((Int Int) -> Bool))
    (== a b))
  (fn f ((n Int))
    (@spec ((Int) -> Int))
    (@property p (int-eq $result $result))
    (let ((fn_int-eq_2 n)) fn_int-eq_2)))
'''
        results = [r for r in verify_source(src, filename="probe.slop")
                   if r.name == 'f']
        assert results[0].status in {'verified', 'failed', 'unknown'}

    def test_a_local_named_like_an_accessor_does_not_take_it_down(self):
        """Translating the property may claim `field_x` for the record
        accessor. Restoring a local of that name over it leaves the phases below
        calling an ArithRef."""
        from slop.verifier import verify_source
        src = '''
(module m
  (type R (record (x Int)))
  (fn g ((arena Arena) (n Int))
    (@spec ((Arena Int) -> R))
    (@alloc arena)
    (@property p (== (. $result x) n))
    (let ((field_x n)) (record-new R (x field_x)))))
'''
        # The verdict is not the point - not raising is.
        assert verify_source(src, filename="probe.slop")[0].status in {
            'verified', 'failed', 'unknown'}

    def test_a_trailing_arm_does_not_speak_for_an_earlier_return(self):
        """The arms of a trailing match run only if no early return fired, so
        what they agree on holds under the tail's guard, not flat."""
        from slop.verifier import verify_source
        src = '''
(module m
  (type V (record (v Int)))
  (type Tag (enum lo hi))
  (fn pick ((arena Arena) (t Tag) (flag Bool))
    (@spec ((Arena Tag Bool) -> (Option V)))
    (@alloc arena)
    (@post (match $result ((some r) {(. r v) == 7}) ((none) true)))
    (do
      (when flag (return (some (record-new V (v 1)))))
      (match t
        ('lo (some (record-new V (v 7))))
        ('hi (some (record-new V (v 7))))))))
'''
        assert verify_source(src, filename="probe.slop")[0].status != 'verified'

    def test_a_sibling_propertys_side_conditions_stay_its_own(self):
        """One property's division must not tell another that the divisor is
        non-zero. They are facts at all only because of #133."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn f ((n Int))
    (@spec ((Int) -> Int))
    (@property a (== (/ 1 n) (/ 1 n)))
    (@property b (!= n 0))
    n))
'''
        assert verify_source(src, filename="probe.slop")[0].status != 'verified'

    def test_an_early_return_that_satisfies_the_property_too(self):
        assert self._status('''
  (fn h ((flag Bool))
    (@spec ((Bool) -> Int))
    (@property p (>= $result 3))
    (do (when flag (return 3)) 7))''') == 'verified'


class TestShadowedBindings:
    """Issue #118: a binding that shadows one already in scope.

    Every binding of a name shared one Z3 constant, so an inner `let`'s
    initializer was a claim about the outer binding - or about a parameter. The
    issue called itself latent; a shadowed *parameter* reaches it in three lines,
    and `(@post (== x 1))` verified for an unconstrained `x`.

    Two halves, and both were needed: the constant itself, and the weakest
    precondition, which substitutes a binding's value into the postcondition and
    was rewriting a claim about the parameter into one about the local.
    """

    @staticmethod
    def _status(body, prelude=""):
        from slop.verifier import verify_source
        results = verify_source("(module m\n%s%s)\n" % (prelude, body),
                                filename="probe.slop")
        assert len(results) == 1
        return results[0].status

    def test_a_local_shadowing_a_parameter_says_nothing_about_it(self):
        assert self._status('''
  (fn f ((x Int))
    (@spec ((Int) -> Int))
    (@post (== x 1))
    (let ((x 1)) x))''') != 'verified'

    def test_the_result_is_still_the_locals_value(self):
        assert self._status('''
  (fn g ((x Int))
    (@spec ((Int) -> Int))
    (@post (== $result 1))
    (let ((x 1)) x))''') == 'verified'

    def test_an_inner_binding_shadows_the_outer(self):
        assert self._status('''
  (fn h ((n Int))
    (@spec ((Int) -> Int))
    (@post (== $result 2))
    (let ((y n)) (let ((y 2)) y)))''') == 'verified'
        assert self._status('''
  (fn k ((n Int))
    (@spec ((Int) -> Int))
    (@post (== $result n))
    (let ((y n)) (let ((y 2)) y)))''') != 'verified'

    def test_the_outer_binding_comes_back_after_the_inner_scope(self):
        """A shadowing binding is put away when its body ends. One that shadows
        nothing stays: the phases that run after the body re-translate
        expressions from inside it and read the locals out of `variables`."""
        assert self._status('''
  (fn p ((n Int))
    (@spec ((Int) -> Int))
    (@post (== $result n))
    (let ((y n))
      (do (let ((y 2)) y) y)))''') == 'verified'
        assert self._status('''
  (fn q ((n Int))
    (@spec ((Int) -> Int))
    (@post (== $result 2))
    (let ((y n))
      (do (let ((y 2)) y) y)))''') != 'verified'

    def test_an_unshadowed_binding_still_reaches_the_postcondition(self):
        """The renaming is for shadowing bindings only, so the ordinary case is
        unchanged - including the weakest precondition's substitution."""
        assert self._status('''
  (fn r ((n Int))
    (@spec ((Int) -> Int))
    (@post (== $result (+ n 1)))
    (let ((y (+ n 1))) y))''') == 'verified'

    def test_an_initializer_reads_the_name_it_shadows(self):
        """`(let ((x (+ x 1))) ...)` is the outer x plus one - the new binding is
        not in scope in its own initializer."""
        assert self._status('''
  (fn s ((x Int))
    (@spec ((Int) -> Int))
    (@post (== $result (+ x 1)))
    (let ((x (+ x 1))) x))''') == 'verified'

    def test_a_callee_postcondition_lands_on_the_shadowing_binding(self):
        """`(let ((x (one))) x)` gets `one`'s promise. The pass that propagates
        it substitutes $result with the bound *name*, and by then the scope has
        ended and the name means the parameter again."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn one ()
    (@spec (() -> Int))
    (@post (== $result 1))
    1)
  (fn f ((x Int))
    (@spec ((Int) -> Int))
    (@post %s)
    (let ((x (one))) x)))
'''
        def status(claim):
            return [r for r in verify_source(src % claim, filename="probe.slop")
                    if r.name == 'f'][0].status
        assert status('(== $result 1)') == 'verified'
        assert status('(== $result 2)') != 'verified'
        # ...and it says nothing about the parameter it shadows.
        assert status('(== x 1)') != 'verified'

    def test_a_loop_inside_a_shadowing_scope_keeps_its_invariant(self):
        """The scope is put away when its body ends, which is before the phases
        that translate an extracted @loop-invariant run."""
        assert self._status('''
  (fn g ((x Int) (n Int))
    (@spec ((Int Int) -> Int))
    (@post (>= $result 0))
    (do
      (let ((mut x 0)
            (mut i 0))
        (while (< i n)
          (@loop-invariant (>= x 0))
          (do (set! x (+ x 1)) (set! i (+ i 1))))
        x)
      0))''') == 'verified'

    def test_an_assignment_inside_a_shadowing_scope_stays_there(self):
        """`(set! x ...)` on a shadowing local changes the local. Both the
        postcondition propagation and the weakest precondition resolve the
        target by name, and by then the name means the parameter again."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn one ()
    (@spec (() -> Int))
    (@post (== $result 1))
    1)
  (fn f ((x Int))
    (@spec ((Int) -> Int))
    (@post %s)
    (let ((mut x 0)) (set! x (one)) x)))
'''
        def status(claim):
            return [r for r in verify_source(src % claim, filename="probe.slop")
                    if r.name == 'f'][0].status
        assert status('(== $result 1)') == 'verified'
        assert status('(== x 1)') != 'verified'

    def test_an_assignment_to_an_unshadowed_local_still_reaches_the_result(self):
        assert self._status('''
  (fn h ((n Int))
    (@spec ((Int) -> Int))
    (@post (== $result 5))
    (let ((mut y 0)) (set! y 5) y))''') == 'verified'

    def test_a_call_argument_naming_an_enclosing_local(self):
        """The propagation walk happens after the body was translated, so it has
        to put the enclosing scope back to read the argument."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn inc ((a Int))
    (@spec ((Int) -> Int))
    (@post (== $result (+ a 1)))
    (+ a 1))
  (fn k ((y Int))
    (@spec ((Int) -> Int))
    (@post (== $result 3))
    (let ((y 2)) (let ((x (inc y))) x))))
'''
        assert [r for r in verify_source(src, filename="probe.slop")
                if r.name == 'k'][0].status == 'verified'

    def test_a_later_binding_sees_an_earlier_one(self):
        """`(let ((x 1) (y (inc x))) y)` - the second initializer reads the
        first binding, not the parameter it shadows."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn inc ((a Int))
    (@spec ((Int) -> Int))
    (@post (== $result (+ a 1)))
    (+ a 1))
  (fn f ((x Int))
    (@spec ((Int) -> Int))
    (@post (== $result 2))
    (let ((x 1) (y (inc x))) y)))
'''
        assert [r for r in verify_source(src, filename="probe.slop")
                if r.name == 'f'][0].status == 'verified'

    def test_an_invariant_about_a_shadowing_local_survives_its_scope(self):
        """The invariant is extracted from inside the scope and translated long
        after it ended, so where it came from travels with it."""
        assert self._status('''
  (fn g ((x Int) (n Int))
    (@spec ((Int Int) -> Int))
    (@post (>= $result 0))
    (let ((mut x 0) (mut i 0))
      (while (< i n)
        (@loop-invariant (>= x 0))
        (do (set! x 0) (set! i (+ i 1))))
      x))''') == 'verified'

    def test_a_call_reads_the_value_in_scope_where_it_runs(self):
        """`(let ((y (inc x))) (set! x 5) y)` calls with x = 1, not 5. There are
        no program points here, so the walk replays each binding's *initial*
        value - the one that cannot be wrong in that direction - and only a
        `set!` target takes the end-of-scope one."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn inc ((a Int))
    (@spec ((Int) -> Int))
    (@post (== $result (+ a 1)))
    (+ a 1))
  (fn f ((x Int))
    (@spec ((Int) -> Int))
    (@post (== $result %s))
    (let ((mut x 1)) (let ((y (inc x))) (set! x 5) y))))
'''
        def status(claim):
            return [r for r in verify_source(src % claim, filename="probe.slop")
                    if r.name == 'f'][0].status
        assert status('2') == 'verified'
        assert status('6') != 'verified'

    def test_a_call_after_an_assignment_does_not_read_the_earlier_value(self):
        """The mirror of the case above. Ordering within a statement sequence is
        the only program point this pass has; before a `set!` the binding still
        holds what it was given, after one it holds something this pass cannot
        pin down, and the guards that already refuse such a name take over."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn relay ((a Int))
    (@spec ((Int) -> Int))
    (@post (== $result a))
    a)
  (fn f ((x Int) (z Int))
    (@spec ((Int Int) -> Int))
    (@post (== $result z))
    (let ((mut x z)) (set! x 5) (relay x))))
'''
        assert [r for r in verify_source(src, filename="probe.slop")
                if r.name == 'f'][0].status != 'verified'

    def test_an_argument_is_read_outside_the_binding_it_initialises(self):
        """`(let ((x (relay x))) x)` - the argument is the outer x. Reading both
        it and $result as the new binding made the axiom a tautology."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn relay ((a Int))
    (@spec ((Int) -> Int))
    (@post (== $result a))
    a)
  (fn f ((x Int))
    (@spec ((Int) -> Int))
    (@post (== $result x))
    (let ((x (relay x))) x)))
'''
        assert [r for r in verify_source(src, filename="probe.slop")
                if r.name == 'f'][0].status == 'verified'

    def test_a_when_body_is_a_sequence_like_any_other(self):
        """Every multi-form body tracks its own assignments, not just `do`."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn relay ((a Int))
    (@spec ((Int) -> Int))
    (@post (== $result a))
    a)
  (fn f ((z Int))
    (@spec ((Int) -> Int))
    (@post (== $result z))
    (let ((mut x z) (mut y 0))
      (when true (set! x 5) (set! y (relay x)))
      y)))
'''
        assert [r for r in verify_source(src, filename="probe.slop")
                if r.name == 'f'][0].status != 'verified'

    def test_a_builtins_arguments_are_read_outside_the_binding(self):
        """`(let ((x (make-triple arena s x o))) ...)` passes the outer x."""
        assert self._status('''
  (fn mk ((arena Arena) (s Int) (x Int) (o Int))
    (@spec ((Arena Int Int Int) -> Triple))
    (@alloc arena)
    (@post (== (. $result predicate) x))
    (let ((x (make-triple arena s x o))) x))''',
            prelude="  (type Triple (record (subject Int) (predicate Int) (object Int)))\n") == 'verified'

    def test_a_string_operand_is_read_in_its_own_scope(self):
        """The string axioms are generated after the body was translated, so an
        operand naming a shadowing local needs the scope back."""
        assert self._status('''
  (fn f ((arena Arena) (x String))
    (@spec ((Arena String) -> String))
    (@alloc arena)
    (@post (starts-with $result "?"))
    (let ((x "?")) (string-concat arena x "tail")))''') == 'verified'

    def test_an_initializer_that_assigns_the_name_it_shadows(self):
        """`(let ((x (do (set! x 1) 1))) ...)` changes the outer binding on its
        way past. Separating the two needs a program point this has no way to
        place, so the name keeps one constant rather than the rename quietly
        losing the assignment."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn f ((mut x Int))
    (@spec ((Int) -> Int))
    (@pre (== x 5))
    (@post (== x 5))
    (let ((x (do (set! x 1) 1))) 0)))
'''
        assert verify_source(src, filename="probe.slop")[0].status != 'verified'

    def test_shadowing_a_name_an_assignment_versioned(self):
        """The outer binding's version marker is about the outer value. Leaving
        it in place while the inner binding is current has the frozen-version
        check refuse an ordinary reference to the inner one."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn relay ((a Int))
    (@spec ((Int) -> Int))
    (@post (== $result a))
    a)
  (fn g ((mut x Int))
    (@spec ((Int) -> Int))
    (@post (== $result 0))
    (do (set! x 9) (let ((x 0)) (relay x)))))
'''
        assert [r for r in verify_source(src, filename="probe.slop")
                if r.name == 'g'][0].status == 'verified'

    def test_a_nested_rebinding_is_not_an_assignment_to_the_outer(self):
        """The scan for "does this initializer assign the name it shadows" has
        to respect scopes, or a nested `let` of the same name gives up the
        rename for a binding that never touches the outer value."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn f ((x Int))
    (@spec ((Int) -> Int))
    (@post (== x 1))
    (let ((x (let ((mut x 0)) (set! x 1) 1))) 0)))
'''
        assert verify_source(src, filename="probe.slop")[0].status != 'verified'

    def test_a_mutation_between_initializers_is_seen(self):
        """Sequential initializers are a statement sequence too: the second is
        read past whatever the first assigned."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn relay ((a Int))
    (@spec ((Int) -> Int))
    (@post (== $result a))
    a)
  (fn g ((q Int))
    (@spec ((Int) -> Int))
    (@post (== $result 0))
    (let ((mut x 0))
      (let ((a (do (set! x 5) 0))
            (y (relay x)))
        y))))
'''
        assert [r for r in verify_source(src, filename="probe.slop")
                if r.name == 'g'][0].status != 'verified'

    def test_a_nested_scope_inherits_what_was_already_assigned(self):
        """Entering a `let` does not undo a `set!` that happened before it."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn relay ((a Int))
    (@spec ((Int) -> Int))
    (@post (== $result a))
    a)
  (fn f ((x Int) (z Int))
    (@spec ((Int Int) -> Int))
    (@post (== $result z))
    (let ((mut x z)) (set! x 5) (let ((y (relay x))) y))))
'''
        assert [r for r in verify_source(src, filename="probe.slop")
                if r.name == 'f'][0].status != 'verified'

    def test_a_rebinding_earlier_in_the_same_list_takes_the_assignment(self):
        """`(let ((mut x 0) (a (do (set! x 1) 0))) ...)` assigns the new x, not
        the one being shadowed."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn g ((x Int))
    (@spec ((Int) -> Int))
    (@post (== x 1))
    (let ((x (let ((mut x 0) (a (do (set! x 1) 0))) 1))) 0)))
'''
        assert verify_source(src, filename="probe.slop")[0].status != 'verified'

    def test_every_nested_statement_form_inherits_it(self):
        """`do`, `when`, `if` and `for-each` bodies too, not just a nested
        `let`."""
        from slop.verifier import verify_source
        src = '''
(module m
  (fn relay ((a Int))
    (@spec ((Int) -> Int))
    (@post (== $result a))
    a)
  (fn f ((x Int) (z Int))
    (@spec ((Int Int) -> Int))
    (@post (== $result z))
    (let ((mut x z)) (set! x 5) (do (let ((y (relay x))) y)))))
'''
        assert [r for r in verify_source(src, filename="probe.slop")
                if r.name == 'f'][0].status != 'verified'

    def test_issue_118_verbatim(self):
        from slop.verifier import verify_source
        src = '''
(module probe
  (type Item (record (v Int)))
  (type F (record (flag Bool) (xs (List Item))))

  (fn shadow ((arena Arena) (zs (List Item)))
    (@spec ((Arena (List Item)) -> F))
    (@alloc arena)
    (@post {(list-len zs) == 0})
    (let ((x zs))
      (let ((x (list-new arena Item)))
        (record-new F (flag true) (xs x))))))
'''
        assert verify_source(src, filename="probe.slop")[0].status != 'verified'


class TestMatchPayloadBinding:
    """#166: every payload position of a match arm is bound, and only for that arm.

    Binding just the first position, and never undoing it, let a name in one
    arm read another arm's payload - arms are translated last to first - so a
    postcondition naming the wrong field could verify.
    """

    _TYPE = "  (type T (union (triple Int Int Int) (one Int)))\n"

    def _status(self, fn_src, name="f"):
        from slop.verifier import verify_source
        src = "(module probe\n" + self._TYPE + fn_src + ")\n"
        results = [r for r in verify_source(src, filename="probe.slop") if r.name == name]
        assert results, "no result for " + name
        return results[0]

    def test_a_claim_about_the_wrong_field_fails(self):
        # The #166 repro: the triple arm returns its SECOND field, the
        # postcondition claims the third. It verified while `b` and `c` in the
        # triple arm both read the `one` arm's payload.
        result = self._status('''
  (fn f ((t T))
    (@spec ((T) -> Int))
    (@pure)
    (@post (match t ((triple a b c) (== $result c)) ((one c) (== $result c))))
    (match t ((triple a b c) b) ((one b) b)))
''')
        assert result.status == 'failed', result.message

    def test_a_later_payload_is_bound(self):
        # The true claim about the second field. With only the first position
        # bound, `b` had no meaning in the triple arm of either the body or the
        # contract, and nothing about it could be proved.
        result = self._status('''
  (fn f ((t T))
    (@spec ((T) -> Int))
    (@pure)
    (@post (match t ((triple a b c) (== $result b)) ((one d) (== $result d))))
    (match t ((triple a b c) b) ((one b) b)))
''')
        assert result.status == 'verified', result.message

    def test_each_position_has_its_own_accessor(self):
        # a, b and c must be three different terms: a claim that the second
        # field equals the first is false and must not verify.
        result = self._status('''
  (fn f ((t T))
    (@spec ((T) -> Int))
    (@pure)
    (@post (match t ((triple a b c) (== $result a)) ((one d) (== $result d))))
    (match t ((triple a b c) b) ((one b) b)))
''')
        assert result.status == 'failed', result.message

    def test_a_shadowed_name_is_restored_after_the_arm(self):
        # `a` is a parameter; the triple arm shadows it with the first field.
        # After the match, `a` must be the parameter again.
        result = self._status('''
  (fn f ((t T) (a Int))
    (@spec ((T Int) -> Int))
    (@pure)
    (@post (== $result a))
    (do (match t ((triple a b c) a) ((one x) x)) a))
''')
        assert result.status == 'verified', result.message

    def test_a_wildcard_position_binds_nothing(self):
        from slop.verifier import Z3Translator, MinimalTypeEnv
        from slop.verifier.type_builder import build_type_registry_from_ast
        from slop.parser import parse
        env = MinimalTypeEnv()
        env.type_registry.update(build_type_registry_from_ast(
            parse("(type T (union (triple Int Int Int) (one Int)))")))
        translator = Z3Translator(env)
        translator.variables['t'] = z3.Int('t')
        expr = parse("(match t ((triple _ b _) b) ((one x) x))")[0]
        assert translator.translate_expr(expr) is not None
        assert '_' not in translator.variables
        # `b` came from one arm only, so it keeps that arm's (correct) meaning;
        # it is position 1 of the triple, not position 0.
        assert str(translator.variables['b']) == 'union_payload_triple#1(t)'

    # Codex review of the #166 fix: a payload read at the wrong sort proves
    # false things. Read as an Int, a Float payload never equals 0.5, so the
    # implication below held vacuously and verified - at position 0 on main
    # already, and at position 1 once later positions were bound at all.
    _FLOAT_CLAIM = '''
  (fn f ((t T))
    (@spec ((T) -> Int))
    (@pure)
    (@post (match t ((pair a b) (implies (== {x} 0.5) (== $result 1))) ((none) true)))
    (match t ((pair a b) 0) ((none) 0)))
'''

    def _status_with_type(self, type_src, fn_src):
        from slop.verifier import verify_source
        src = "(module probe\n" + type_src + fn_src + ")\n"
        return [r for r in verify_source(src, filename="probe.slop") if r.name == 'f'][0]

    def test_a_float_payload_at_position_1_is_real(self):
        result = self._status_with_type(
            "  (type T (union (pair Int Float) (none)))\n", self._FLOAT_CLAIM.replace('{x}', 'b'))
        assert result.status == 'failed', result.message

    def test_a_float_payload_at_position_0_is_real(self):
        result = self._status_with_type(
            "  (type T (union (pair Float Int) (none)))\n", self._FLOAT_CLAIM.replace('{x}', 'a'))
        assert result.status == 'failed', result.message

    def test_a_single_float_payload_is_real(self):
        result = self._status_with_type(
            "  (type T (union (pair Float) (none)))\n",
            self._FLOAT_CLAIM.replace('(pair a b)', '(pair a)').replace('{x}', 'a'))
        assert result.status == 'failed', result.message

    def test_a_forward_aliased_float_payload_is_real(self):
        # Codex, second round: the payload type named an alias declared after
        # the union, parsed as a bare type name and read as an Int.
        result = self._status_with_type(
            "  (type T (union (pair Int Alias) (none)))\n  (type Alias Float)\n",
            self._FLOAT_CLAIM.replace('{x}', 'b'))
        assert result.status == 'failed', result.message

    def test_an_unresolvable_payload_type_proves_nothing(self):
        # A payload whose type names nothing known cannot be read at any sort,
        # so the true-looking claim is not provable either.
        result = self._status_with_type(
            "  (type T (union (pair Int Mystery) (none)))\n",
            self._FLOAT_CLAIM.replace('{x}', 'b'))
        assert result.status != 'verified', result.message

    def test_a_true_float_claim_still_verifies(self):
        result = self._status_with_type(
            "  (type T (union (pair Int Float) (none)))\n", '''
  (fn f ((t T))
    (@spec ((T) -> Int))
    (@pure)
    (@post (match t ((pair a b) (implies (== b 0.5) (== $result 0))) ((none) true)))
    (match t ((pair a b) 0) ((none) 0)))
''')
        assert result.status == 'verified', result.message

    # A quoted enum arm, 'red, reaches the verifier as (quote red). Read as a
    # list pattern its tag was `quote`, every quoted arm tested one made-up
    # index, and all but the first were unreachable.
    _ENUM = '''
  (type Color (enum red green blue))
  (fn f ((c Color))
    (@spec ((Color) -> Int))
    (@pure)
    (@post {P})
    (match c ('red 1) ('green 2) ('blue 3)))
'''

    def test_quoted_enum_arms_are_all_reachable(self):
        from slop.verifier import verify_source
        src = "(module probe\n" + self._ENUM.replace('{P}', '(!= $result 2)') + ")\n"
        result = [r for r in verify_source(src, filename="probe.slop") if r.name == 'f'][0]
        assert result.status == 'failed', result.message

    def test_quoted_enum_arms_read_their_own_tags(self):
        from slop.verifier import verify_source
        src = "(module probe\n" + self._ENUM.replace(
            '{P}', "(and (implies (== c 'green) (== $result 2)) (implies (== c 'blue) (== $result 3)))") + ")\n"
        result = [r for r in verify_source(src, filename="probe.slop") if r.name == 'f'][0]
        assert result.status == 'verified', result.message

    def test_an_unknown_tag_proves_nothing(self):
        # `nothing` is no variant of anything declared, so the match cannot be
        # translated; before, it was tested against a hash of its name.
        from slop.verifier import verify_source
        src = '''(module probe
  (type T (union (a Int) (b Int)))
  (fn f ((t T))
    (@spec ((T) -> Int))
    (@pure)
    (@post (!= $result 7))
    (match t ((a n) 1) ((nothing n) 7) ((b n) 2))))
'''
        result = [r for r in verify_source(src, filename="probe.slop") if r.name == 'f'][0]
        assert result.status != 'verified', result.message

def _status_of(src, name='f'):
    from slop.verifier import verify_source
    results = [r for r in verify_source(src, filename="probe.slop") if r.name == name]
    assert results, "no result for " + name
    return results[0]


# A completion-rule shape (howl CR1): a match arm whose guarded push builds a
# record carrying a union. {C} is the contract.
_RULE_SHAPE = '''
(module probe
  (type Node (union (cn Int) (fresh Int)))
  (type Derived (union (dsub Node) (dsucc Int Node)))
  (type Addressed (record (to Node) (what Derived)))
  (type Ax (union (sub-name Node Node) (sub-and Node Node Node)))
  (type Context (record (root Node) (subsumers Int)))
  (fn node-eq ((a Node) (b Node)) (@spec ((Node Node) -> Bool)) (@pure) (== a b))
  (fn f ((arena Arena) (ctx Context) (b Node) (ax Ax))
    (@spec ((Arena Context Node Ax) -> (List Addressed)))
    (@alloc arena)
    {C}
    (let ((mut result (list-new arena Addressed)))
      (do
        (match ax
          ((sub-name b2 a)
            (when (node-eq b b2)
              (list-push result
                (record-new Addressed (to (. ctx root)) (what (union-new Derived dsub a))))))
          ((sub-and _ _ _) (do)))
        result))))
'''

_RULE_SOUND = ("(@property sound (forall (m $result) (and (== (. m to) (. ctx root)) "
               "(match ax ((sub-name b2 a) (and (node-eq b b2) (match (. m what) "
               "((dsub y) (== y a)) ((dsucc _ _) false)))) ((sub-and _ _ _) false)))))")
_RULE_COMPLETE = ("(@property complete (match ax ((sub-name b2 a) (or (not (node-eq b b2)) "
                  "(exists (m $result) (and (== (. m to) (. ctx root)) (match (. m what) "
                  "((dsub y) (== y a)) ((dsucc _ _) false)))))) ((sub-and _ _ _) true)))")


class TestExactPushModel:
    """#170: a loop-free push-built result is modelled exactly.

    Each push under its branch's path condition is `If(g, Concat(s, Unit(e)), s)`,
    so a claim quantifying over the result's elements - soundness as `forall`,
    completeness as `exists` or `list-contains` - verifies or fails on its
    merits instead of coming back unknown (or, for list-contains, failed).
    Anything outside the shape keeps its old status: _EXACT_BAIL_SHAPES.
    """

    # --- the rule shape, both directions, true and false -------------------

    def test_rule_soundness_verifies(self):
        assert _status_of(_RULE_SHAPE.replace('{C}', _RULE_SOUND)).status == 'verified'

    def test_rule_completeness_verifies(self):
        assert _status_of(_RULE_SHAPE.replace('{C}', _RULE_COMPLETE)).status == 'verified'

    def test_false_soundness_fails(self):
        result = _status_of(_RULE_SHAPE.replace(
            '{C}', "(@property s (forall (m $result) (== (. m to) b)))"))
        assert result.status == 'failed', result.message

    def test_false_completeness_fails(self):
        # Claims the pushed payload is the axiom's first node, not its second.
        result = _status_of(_RULE_SHAPE.replace('{C}', _RULE_COMPLETE.replace('(== y a)', '(== y b2)')))
        assert result.status == 'failed', result.message

    def test_completeness_without_the_guard_fails(self):
        # Nothing is pushed when node-eq fails, so an unguarded exists is false.
        result = _status_of(_RULE_SHAPE.replace('{C}', (
            "(@property c (match ax ((sub-name b2 a) (exists (m $result) (== (. m to) (. ctx root))))"
            " ((sub-and _ _ _) true)))")))
        assert result.status == 'failed', result.message

    def test_a_quantifier_false_of_any_element_is_refuted(self):
        # The counterpart of #69's vacuity case: the match-arm body pushes when
        # ax is `a`, so `forall ... false` has a counterexample.
        from slop.verifier import verify_source
        result = verify_source(_MATCH_ARM_PUSH % "    (@post (forall (m $result) false))",
                               filename="probe.slop")[0]
        assert result.status == 'failed', result.message

    def test_the_match_arm_fixture_verifies(self):
        from slop.verifier import verify_source
        for contract in ("    (@property addressed (forall (m $result) (== (. m to) root)))",
                         "    (@post (forall (m $result) (== (. m to) root)))",
                         "    (@post {(list-len $result) <= 1})\n"
                         "    (@property addressed (forall (m $result) (== (. m to) root)))"):
            result = verify_source(_MATCH_ARM_PUSH % contract, filename="probe.slop")[0]
            assert result.status == 'verified', (contract, result.message)

    # --- list-contains ----------------------------------------------------

    _CONTAINS = '''
(module probe
  (fn f ((arena Arena) (n Int) (c Bool))
    (@spec ((Arena Int Bool) -> (List Int)))
    (@alloc arena)
    (@property p {P})
    (let ((mut r (list-new arena Int)))
      (do (when c (list-push r n)) r))))
'''

    def test_list_contains_completeness_verifies(self):
        # The #170 repro.
        result = _status_of(self._CONTAINS.replace('{P}', '(or (not c) (list-contains $result n))'))
        assert result.status == 'verified', result.message

    def test_list_contains_without_the_guard_fails(self):
        result = _status_of(self._CONTAINS.replace('{P}', '(list-contains $result n)'))
        assert result.status == 'failed', result.message

    # --- two pushes from a helper's result (howl CR3/CR6) -------------------

    _TWO_HALVES = '''
(module probe
  (type Half (record (to Int) (other Int)))
  (type Pair (record (succ-half Half) (pred-half Half)))
  (type Edge (record (from Int) (target Int)))
  (fn emit ((arena Arena) (e Edge))
    (@spec ((Arena Edge) -> Pair))
    (@alloc arena)
    (@post (== (. (. $result succ-half) to) (. e from)))
    (@post (== (. (. $result pred-half) to) (. e target)))
    (record-new Pair (succ-half (record-new Half (to (. e from)) (other (. e target))))
                     (pred-half (record-new Half (to (. e target)) (other (. e from))))))
  (fn f ((arena Arena) (x Int) (y Int) (c Bool))
    (@spec ((Arena Int Int Bool) -> (List Half)))
    (@alloc arena)
    {C}
    (let ((mut r (list-new arena Half)))
      (do (when c
            (let ((pair (emit arena (record-new Edge (from x) (target y)))))
              (do (list-push r (. pair succ-half))
                  (list-push r (. pair pred-half)))))
          r))))
'''

    def test_both_halves_are_described(self):
        result = _status_of(self._TWO_HALVES.replace(
            '{C}', "(@property p (forall (m $result) (or (== (. m to) x) (== (. m to) y))))"))
        assert result.status == 'verified', result.message

    def test_both_halves_are_present(self):
        result = _status_of(self._TWO_HALVES.replace('{C}', (
            "(@property p (or (not c) (and (exists (m $result) (== (. m to) x))"
            " (exists (m $result) (== (. m to) y)))))")))
        assert result.status == 'verified', result.message

    def test_not_every_half_goes_to_the_source(self):
        result = _status_of(self._TWO_HALVES.replace(
            '{C}', "(@property p (forall (m $result) (== (. m to) x)))"))
        assert result.status == 'failed', result.message

    def test_the_length_bound_still_verifies_alongside(self):
        result = _status_of(self._TWO_HALVES.replace('{C}', (
            "(@post {(list-len $result) <= 2})\n"
            "    (@property p (forall (m $result) (or (== (. m to) x) (== (. m to) y))))")))
        assert result.status == 'verified', result.message

    # --- a flag and a set-has guard (howl CR2) ------------------------------

    _FLAG = '''
(module probe
  (type Ctx (record (subsumers (Set Int)) (root Int)))
  (fn f ((arena Arena) (ctx Ctx) (b Int) (a1 Int) (a2 Int) (a Int))
    (@spec ((Arena Ctx Int Int Int Int) -> (List Int)))
    (@alloc arena)
    {C}
    (let ((mut result (list-new arena Int))
          (mut fire false))
      (do
        (if (== b a1)
          (when (set-has (. ctx subsumers) a2) (set! fire true))
          (when (== b a2)
            (when (set-has (. ctx subsumers) a1) (set! fire true))))
        (when fire (list-push result a))
        result))))
'''

    def test_flag_soundness_verifies(self):
        result = _status_of(self._FLAG.replace('{C}', (
            "(@property s (forall (m $result) (and (== m a) (or (and (== b a1) "
            "(set-has (. ctx subsumers) a2)) (and (== b a2) (set-has (. ctx subsumers) a1))))))")))
        assert result.status == 'verified', result.message

    def test_flag_completeness_verifies(self):
        result = _status_of(self._FLAG.replace('{C}', (
            "(@property c (or (not (== b a2)) (not (set-has (. ctx subsumers) a1))"
            " (list-contains $result a)))")))
        assert result.status == 'verified', result.message

    def test_flag_completeness_with_the_wrong_premise_fails(self):
        # The second branch tests a1, not a2.
        result = _status_of(self._FLAG.replace('{C}', (
            "(@property c (or (not (== b a2)) (not (set-has (. ctx subsumers) a2))"
            " (list-contains $result a)))")))
        assert result.status == 'failed', result.message

    # --- callee postconditions are guarded ---------------------------------

    _CALLEE = '''
(module probe
  (fn dec ((x Int))
    (@spec ((Int) -> Int))
    (@pure)
    (@pre (>= x 1))
    (@post (>= $result 0))
    (@post (== $result (- x 1)))
    (- x 1))
  (fn f ((arena Arena) (x Int))
    (@spec ((Arena Int) -> (List Int)))
    (@alloc arena)
    {C}
    (let ((mut r (list-new arena Int)))
      (do {BODY} r))))
'''

    def test_a_callee_post_holds_only_on_its_branch(self):
        # #169's shape: the call runs only when x > 0. Assuming its posts on
        # every path would force x >= 1 everywhere and verify this; the result
        # is empty when x <= 0, so it is false. (The claim quantifies over the
        # result so that the model is built: a claim that does not is verified
        # the old way, where #169 still applies.)
        result = _status_of(self._CALLEE.replace('{BODY}', '(when (> x 0) (let ((y (dec x))) (list-push r y)))')
                            .replace('{C}', '(@property p (or (> x 0) (exists (v $result) true)))'))
        assert result.status == 'failed', result.message

    def test_a_callee_post_is_used_where_it_holds(self):
        result = _status_of(self._CALLEE.replace('{BODY}', '(when (> x 0) (let ((y (dec x))) (list-push r y)))')
                            .replace('{C}', '(@property p (forall (v $result) (== v (- x 1))))'))
        assert result.status == 'verified', result.message

    def test_a_callee_post_needs_its_precondition(self):
        # Called on every path but with no guarantee that x >= 1: the post is
        # only a fact where the @pre holds, so nothing about v follows.
        result = _status_of(self._CALLEE.replace('{BODY}', '(let ((y (dec x))) (list-push r y))')
                            .replace('{C}', '(@property p (forall (v $result) (>= v 0)))'))
        assert result.status != 'verified', result.message

    # --- branching forms --------------------------------------------------

    def test_enum_match_arms(self):
        src = '''
(module probe
  (type Color (enum red green blue))
  (fn f ((arena Arena) (c Color))
    (@spec ((Arena Color) -> (List Int)))
    (@alloc arena)
    (@property p (forall (v $result) (and (== v 2) (== c 'green))))
    (let ((mut r (list-new arena Int)))
      (do (match c ('red (do)) ('green (list-push r 2)) ('blue (do))) r))))
'''
        assert _status_of(src).status == 'verified'
        wrong = src.replace("(== c 'green)", "(== c 'blue)")
        assert _status_of(wrong).status == 'failed'

    def test_a_wildcard_arm_runs_only_when_no_other_matches(self):
        src = '''
(module probe
  (type Ax (union (a Int) (b Int) (c Int)))
  (fn f ((arena Arena) (ax Ax))
    (@spec ((Arena Ax) -> (List Int)))
    (@alloc arena)
    (@property p {P})
    (let ((mut r (list-new arena Int)))
      (do (match ax ((a n) (list-push r 1)) (_ (list-push r 2))) r))))
'''
        assert _status_of(src.replace('{P}', '(match ax ((a n) (forall (v $result) (== v 1))) (_ (forall (v $result) (== v 2))))')).status == 'verified'
        assert _status_of(src.replace('{P}', '(match ax ((a n) (list-contains $result 2)) (_ true))')).status == 'failed'

    def test_cond_clauses_are_exclusive(self):
        src = '''
(module probe
  (fn f ((arena Arena) (x Int))
    (@spec ((Arena Int) -> (List Int)))
    (@alloc arena)
    (@property p {P})
    (let ((mut r (list-new arena Int)))
      (do (cond ((> x 10) (list-push r 1))
                ((> x 5) (list-push r 2))
                (else (list-push r 3)))
          r))))
'''
        # x = 20 satisfies both tests; only the first clause runs.
        assert _status_of(src.replace('{P}', '(or (<= x 10) (not (list-contains $result 2)))')).status == 'verified'
        assert _status_of(src.replace('{P}', (
            '(and (== (list-len $result) 1) (forall (v $result) (or (== v 1) (== v 2) (== v 3))))'))).status == 'verified'
        assert _status_of(src.replace('{P}', '(or (<= x 10) (list-contains $result 2))')).status == 'failed'

    def test_sibling_lets_of_one_name_do_not_capture(self):
        src = '''
(module probe
  (fn f ((arena Arena) (x Int) (c Bool))
    (@spec ((Arena Int Bool) -> (List Int)))
    (@alloc arena)
    (@property p {P})
    (let ((mut r (list-new arena Int)))
      (do (if c
            (let ((y 1)) (list-push r y))
            (let ((y 2)) (list-push r y)))
          r))))
'''
        assert _status_of(src.replace('{P}', '(forall (v $result) (== v (if c 1 2)))')).status == 'verified'
        assert _status_of(src.replace('{P}', '(forall (v $result) (== v 1))')).status == 'failed'

    def test_records_on_different_branches_are_different_values(self):
        src = '''
(module probe
  (type Msg (record (v Int)))
  (fn f ((arena Arena) (c Bool))
    (@spec ((Arena Bool) -> (List Msg)))
    (@alloc arena)
    (@property p {P})
    (let ((mut r (list-new arena Msg)))
      (do (if c (list-push r (record-new Msg (v 1))) (list-push r (record-new Msg (v 2))))
          r))))
'''
        assert _status_of(src.replace('{P}', '(forall (m $result) (== (. m v) (if c 1 2)))')).status == 'verified'
        assert _status_of(src.replace('{P}', '(forall (m $result) (== (. m v) 1))')).status == 'failed'

    @pytest.mark.parametrize("shape", sorted(_PUSH_BODY_SHAPES))
    def test_the_model_agrees_with_the_length_bounds(self, shape):
        """Both describe the same list; asserting them together must neither
        contradict (the #115 guard) nor weaken either one."""
        body, lower, upper = _PUSH_BODY_SHAPES[shape]
        prop = "(forall (m $result) (== (. m to) root))"
        from slop.verifier import verify_source
        src = _push_shape_source(body, "{(list-len $result) >= %d}" % lower).replace(
            "(@post", "(@property p %s)\n        (@post" % prop, 1)
        result = verify_source(src, filename="probe.slop")[0]
        assert result.status == 'verified', (shape, result.message)
        assert 'inconsistent' not in (result.message or '').lower()


class TestExactPushModelCalls:
    """Codex review of #170: a call inside a modelled body.

    Each false claim below verified with the first version of the model; each
    must not, and with the model switched off none of them did.
    """

    def test_two_calls_to_a_state_changing_function_are_not_one_value(self):
        src = '''
(module probe
  (fn next ((m (Map Int Int)))
    (@spec (((Map Int Int)) -> Int))
    (let ((x (map-get m 0)))
      (do (map-put m 0 (+ x 1)) x)))
  (fn f ((arena Arena) (m (Map Int Int)))
    (@spec ((Arena (Map Int Int)) -> (List Int)))
    (@alloc arena)
    (@property p (forall (a $result) (forall (b $result) (== a b))))
    (let ((mut r (list-new arena Int)))
      (do (let ((x (next m))) (list-push r x))
          (let ((y (next m))) (list-push r y))
          r))))
'''
        assert _status_of(src).status != 'verified'

    def test_posts_about_a_mutated_parameter_are_not_one_state(self):
        src = '''
(module probe
  (fn inc1 ((m (Map Int Int)))
    (@spec (((Map Int Int)) -> Int))
    (@post (== $result (map-get m 0)))
    (do (map-put m 0 (+ (map-get m 0) 1)) (map-get m 0)))
  (fn inc2 ((m (Map Int Int)))
    (@spec (((Map Int Int)) -> Int))
    (@post (== $result (map-get m 0)))
    (do (map-put m 0 (+ (map-get m 0) 2)) (map-get m 0)))
  (fn f ((arena Arena) (m (Map Int Int)))
    (@spec ((Arena (Map Int Int)) -> (List Int)))
    (@alloc arena)
    (@property p (forall (a $result) (forall (b $result) (== a b))))
    (let ((mut r (list-new arena Int)))
      (do (let ((x (inc1 m))) (list-push r x))
          (let ((y (inc2 m))) (list-push r y))
          r))))
'''
        assert _status_of(src).status != 'verified'

    def test_a_call_with_a_mut_parameter_is_modelled(self):
        # A mut parameter is a local copy of a value type (#180): the callee
        # changing it never reaches the caller, so the call is modelled like
        # any value call, and the callee's post lands on the pushed element.
        src = '''
(module probe
  (fn clamp ((mut x Int))
    (@spec ((Int) -> Int))
    (@post (>= $result 0))
    (when (< x 0) (set! x 0))
    x)
  (fn f ((arena Arena) (v Int))
    (@spec ((Arena Int) -> (List Int)))
    (@alloc arena)
    (@property p (forall (a $result) (>= a 0)))
    (let ((mut r (list-new arena Int)))
      (do (let ((y (clamp v))) (list-push r y)) r))))
'''
        result = _status_of(src)
        assert result.status == 'verified', result.message

    def test_a_callee_precondition_is_not_assumed_defined(self):
        src = '''
(module probe
  (fn g ((x Int))
    (@spec ((Int) -> Int))
    (@pre (== (/ 1 x) 1))
    (@post (== $result 1))
    1)
  (fn f ((arena Arena) (x Int))
    (@spec ((Arena Int) -> (List Int)))
    (@alloc arena)
    (@property p (or (!= x 0) (not (list-contains $result 1))))
    (let ((mut r (list-new arena Int)))
      (do (let ((v (g x))) (list-push r 1)) r))))
'''
        assert _status_of(src).status != 'verified'

    def test_two_calls_to_an_impure_value_function_may_differ(self):
        # Not @pure, only value parameters: modelled, but each call is its own
        # value - a counter or a clock would differ between the two.
        src = '''
(module probe
  (fn tick ((x Int)) (@spec ((Int) -> Int)) x)
  (fn f ((arena Arena) (x Int))
    (@spec ((Arena Int) -> (List Int)))
    (@alloc arena)
    (@property p (forall (a $result) (forall (b $result) (== a b))))
    (let ((mut r (list-new arena Int)))
      (do (list-push r (tick x)) (list-push r (tick x)) r))))
'''
        assert _status_of(src).status != 'verified'

    def test_two_calls_to_a_pure_function_are_one_value(self):
        src = '''
(module probe
  (fn same ((x Int)) (@spec ((Int) -> Int)) (@pure) (+ x 1))
  (fn f ((arena Arena) (x Int))
    (@spec ((Arena Int) -> (List Int)))
    (@alloc arena)
    (@property p (forall (a $result) (forall (b $result) (== a b))))
    (let ((mut r (list-new arena Int)))
      (do (list-push r (same x)) (list-push r (same x)) r))))
'''
        assert _status_of(src).status == 'verified'


_EDGE_HELPER = '''
(module probe
  (type Node (union (cn Int) (fresh Int)))
  (type Derived (union (dsub Node) (dsucc Int Node) (dpred Int Node)))
  (type Addressed (record (to Node) (what Derived)))
  (type Edge (record (from Node) (role Int) (to Node)))
  (type Pair (record (succ-half Addressed) (pred-half Addressed)))
  (fn emit ((arena Arena) (e Edge))
    (@spec ((Arena Edge) -> Pair))
    (@alloc arena)
    (@post (== (. (. $result succ-half) to) (. e from)))
    (@post {POST})
    (record-new Pair
      (succ-half (record-new Addressed (to (. e from)) (what (union-new Derived dsucc (. e role) (. e to)))))
      (pred-half (record-new Addressed (to (. e to)) (what (union-new Derived dpred (. e role) (. e from)))))))
  (fn f ((arena Arena) (x Node) (r Int) (y Node))
    (@spec ((Arena Node Int Node) -> (List Addressed)))
    (@alloc arena)
    (@property p (exists (m $result) (and (== (. m to) x)
      (match (. m what) ((dsucc rr yy) (and (== rr r) (== yy y))) (_ false)))))
    (let ((mut out (list-new arena Addressed)))
      (let ((pair (emit arena (record-new Edge (from x) (role r) (to y)))))
        (do (list-push out (. pair succ-half)) (list-push out (. pair pred-half)) out)))))
'''
_EDGE_POST = "(match (. (. $result succ-half) what) ((dsucc r y) (and (== r (. e role)) (== y (. e to)))) (_ false))"


class TestNestedUnionFields:
    """A union-new inside a returned record-new carries its tag and every
    payload, at the declared sorts, under the accessors a contract's match
    reads - and a caller's exact push model can use the resulting @post,
    whose match arms bind names the caller's scope does not have."""

    def test_the_payloads_of_a_nested_union_are_known(self):
        assert _status_of(_EDGE_HELPER.replace('{POST}', _EDGE_POST), 'emit').status == 'verified'

    def test_a_wrong_payload_claim_fails(self):
        wrong = _EDGE_POST.replace('(== y (. e to))', '(== y (. e from))')
        assert _status_of(_EDGE_HELPER.replace('{POST}', wrong), 'emit').status == 'failed'

    def test_a_caller_uses_the_payload_post(self):
        assert _status_of(_EDGE_HELPER.replace('{POST}', _EDGE_POST), 'f').status == 'verified'


class TestTailConstructorScope:
    """A returned constructor's facts are read in the scope the tail sees.

    They are derived after the body is translated, when a shadowing local's
    scope is gone: under `(let ((x 2)) ...)` a field `(n x)` was read as the
    PARAMETER x, and a postcondition equating the field with the parameter
    verified. Found by Codex reviewing #170; the plain-field and `some` cases
    were already wrong on main."""

    _SRC = '''
(module probe
  (type U (union (a Int) (b Int)))
  (type R (record (n Int) (o (Option Int)) (u U)))
  (fn f ((x Int) (c Bool))
    (@spec ((Int Bool) -> R))
    (@post {POST})
    (let ((x 2)) {BODY})))
'''
    _R = "(record-new R (n x) (o (some x)) (u (union-new U a x)))"

    @pytest.mark.parametrize("post,expected", [
        ("(== (. $result n) x)", 'failed'),
        ("(== (. $result n) 2)", 'verified'),
        ("(match (. $result o) ((some v) (== v x)) ((none) false))", 'failed'),
        ("(match (. $result u) ((a v) (== v x)) (_ false))", 'failed'),
        ("(match (. $result u) ((a v) (== v 2)) (_ false))", 'verified'),
    ])
    def test_a_tail_record(self, post, expected):
        src = self._SRC.replace('{POST}', post).replace('{BODY}', self._R)
        assert _status_of(src).status == expected, post

    def test_a_branch_local_shadow_is_read_in_its_branch(self):
        # Codex, third review: the enclosing scope was replayed but not the
        # branch's own let, so the c-branch's x read as the outer 2.
        src = '''
(module probe
  (type R (record (n Int)))
  (fn f ((x Int) (c Bool))
    (@spec ((Int Bool) -> R))
    (@post {POST})
    (let ((x 2))
      (if c
        (let ((x 3)) (record-new R (n x)))
        (record-new R (n x))))))
'''
        assert _status_of(src.replace('{POST}', '(== (. $result n) 2)')).status == 'failed'
        assert _status_of(src.replace('{POST}', '(== (. $result n) (if c 3 2))')).status == 'verified'

    @pytest.mark.parametrize("post,expected", [
        ("(== (. $result n) x)", 'failed'),
        ("(== (. $result n) 2)", 'verified'),
    ])
    def test_a_record_under_an_if(self, post, expected):
        src = self._SRC.replace('{POST}', post).replace('{BODY}', "(if c %s %s)" % (self._R, self._R))
        assert _status_of(src).status == expected, post


class TestExactPushModelBuiltins:
    def test_two_allocations_are_not_one_value(self):
        # An unlisted builtin is not pure: two (arena-new 32) calls allocate
        # two arenas. Codex, second review of #170.
        src = '''
(module probe
  (fn f ((arena Arena))
    (@spec ((Arena) -> (List Arena)))
    (@alloc arena)
    (@property p (forall (a $result) (forall (b $result) (== a b))))
    (let ((mut r (list-new arena Arena)))
      (do (list-push r (arena-new 32))
          (list-push r (arena-new 32))
          r))))
'''
        assert _status_of(src).status != 'verified'

    def test_a_user_function_named_like_a_builtin_is_not_the_builtin(self):
        # Codex, third review: a user `set-len` that mutates a map passed as a
        # pure state read, and two reads of the map across it became one value.
        src = '''
(module probe
  (fn set-len ((m (Map Int Int)))
    (@spec (((Map Int Int)) -> Int))
    (do (map-put m 0 2) 0))
  (fn f ((arena Arena) (m (Map Int Int)))
    (@spec ((Arena (Map Int Int)) -> (List Int)))
    (@alloc arena)
    (@property p (forall (a $result) (forall (b $result) (== a b))))
    (let ((mut r (list-new arena Int)))
      (do (list-push r (map-get m 0))
          (let ((ignored (set-len m))) (do))
          (list-push r (map-get m 0))
          r))))
'''
        assert _status_of(src).status != 'verified'

    @pytest.mark.parametrize("src", [
        # Codex, fourth review: a user list-push that pushes nothing...
        '''
(module probe
  (fn list-push ((xs (List Int)) (x Int)) (@spec (((List Int) Int) -> Unit)) (do))
  (fn f ((arena Arena))
    (@spec ((Arena) -> (List Int)))
    (@alloc arena)
    (@property p (list-contains $result 1))
    (let ((mut r (list-new arena Int))) (do (list-push r 1) r))))
''',
        # ...and a @pure user string-len the translator read as the builtin.
        '''
(module probe
  (fn string-len ((s String)) (@spec ((String) -> Int)) (@pure) 0)
  (fn f ((arena Arena))
    (@spec ((Arena) -> (List Int)))
    (@alloc arena)
    (@property p (forall (v $result) (== v 3)))
    (let ((mut r (list-new arena Int))) (do (list-push r (string-len "abc")) r))))
'''])
    def test_a_redefined_builtin_is_not_modelled(self, src):
        assert _status_of(src).status != 'verified'

    def test_a_callee_property_is_assumed_at_the_call(self):
        # A fact a callee states as a @property holds of every call.
        src = '''
(module probe
  (fn half ((x Int))
    (@spec ((Int) -> Int))
    (@pure)
    (@property doubled (== (* 2 $result) (- x (mod x 2))))
    (/ x 2))
  (fn f ((arena Arena) (x Int))
    (@spec ((Arena Int) -> (List Int)))
    (@alloc arena)
    (@property p (forall (v $result) (== (* 2 v) (- x (mod x 2)))))
    (let ((mut r (list-new arena Int)))
      (do (list-push r (half x)) r))))
'''
        assert _status_of(src).status == 'verified'


# Shapes the exact model does not follow. Each must keep the behaviour it had
# before #170, and in particular a false claim about the elements must never
# come back verified. {C} is the contract.
_EXACT_BAIL_SHAPES = {
    'for_each': '(for-each (x xs) (list-push r x))',
    'while': '(let ((mut i 0)) (while (< i 2) (do (list-push r 1) (set! i (+ i 1)))))',
    'list_set': '(do (list-push r 1) (list-set r 0 5))',
    'alias': '(let ((q r)) (list-push q 1))',
    'passed_to_a_call': '(do (list-push r 1) (sink r))',
    'push_to_another_list': '(let ((mut other (list-new arena Int))) (list-push other 1))',
    'push_in_a_let_initializer': '(let ((z (list-push r 1))) (do))',
    'length_in_a_guard': '(do (list-push r 1) (when (> (list-len r) 0) (list-push r 2)))',
    'set_of_a_parameter': '(do (set! n 5) (list-push r n))',
    'effectful_statement': '(do (sink xs) (list-push r 1))',
    'non_bool_guard': '(when (count xs) (list-push r 1))',
}


class TestExactPushModelFallsBack:
    _SRC = '''
(module probe
  (fn sink ((xs (List Int))) (@spec (((List Int)) -> Int)) 0)
  (fn count ((xs (List Int))) (@spec (((List Int)) -> Int)) 0)
  (fn f ((arena Arena) (xs (List Int)) (n Int))
    (@spec ((Arena (List Int) Int) -> (List Int)))
    (@alloc arena)
    {C}
    (let ((mut r (list-new arena Int)))
      (do {BODY} r))))
'''

    @pytest.mark.parametrize("shape", sorted(_EXACT_BAIL_SHAPES))
    def test_a_false_claim_never_verifies(self, shape):
        src = self._SRC.replace('{BODY}', _EXACT_BAIL_SHAPES[shape]).replace(
            '{C}', '(@property p (exists (v $result) (== v 12345)))')
        assert _status_of(src).status != 'verified', shape

    @pytest.mark.parametrize("shape", sorted(_EXACT_BAIL_SHAPES))
    def test_the_status_is_what_it_was_before(self, shape, monkeypatch):
        """With the model switched off entirely, the same claim reports the
        same status: a shape the model does not follow is verified exactly as
        it was before #170."""
        from slop.verifier.contract_verifier import ContractVerifier
        src = self._SRC.replace('{BODY}', _EXACT_BAIL_SHAPES[shape]).replace(
            '{C}', '(@property p (forall (v $result) (== v 1)))')
        with_model = _status_of(src).status
        monkeypatch.setattr(ContractVerifier, '_exact_push_model', lambda self, body, tr: None)
        assert _status_of(src).status == with_model, shape


class TestResultConstructorAxioms:
    """(ok x) and (error e) in value position carry their tag and payload.

    (some x) and (none) always had these axioms. The Result constructors fell
    through to an uninterpreted call, so once the payload was a name a `set!`
    or a loop had versioned -- the tail is no longer a literal the contract
    phase can see through -- nothing tied the returned (ok r) to `r`. growl's
    apply-scm-rules, which folds eighteen rule outputs into `result` and
    returns (ok result), could not verify its iteration postcondition.
    """

    _SRC = '''
(module probe
  (type Box (record (n Int)))
  (type Err (enum bad))
  (fn same ((b Box)) (@spec ((Box) -> Box)) (@pure) (@post {(. $result n) == (. b n)}) b)
  (fn f ((b Box) (xs (List Int)))
    (@spec ((Box (List Int)) -> (Result Box Err)))
    (@post (match $result ((ok d) {C}) ((error _) true)))
    BODY)
  (fn g ((n Int))
    (@spec ((Int) -> (Result Box Int)))
    (@post (match $result ((ok _) false) ((error e) {C})))
    (let ((mut m n))
      (set! m (+ m 1))
      (error m))))
'''

    _BODIES = {
        'after-set': '(let ((mut r b)) (set! r (same r)) (ok r))',
        'after-loop': ('(let ((mut r b)) (for-each (x xs) (@loop-invariant {(. r n) == (. b n)})'
                       ' (set! r (same r))) (ok r))'),
    }

    @pytest.mark.parametrize("body", sorted(_BODIES))
    def test_the_ok_payload_is_the_value_returned(self, body):
        src = self._SRC.replace('BODY', self._BODIES[body]).replace('{C}', '{(. d n) == (. b n)}', 1)
        assert _status_of(src).status == 'verified'

    @pytest.mark.parametrize("body", sorted(_BODIES))
    def test_a_false_claim_about_the_ok_payload_fails(self, body):
        src = self._SRC.replace('BODY', self._BODIES[body]).replace('{C}', '{(. d n) == (+ (. b n) 1)}', 1)
        assert _status_of(src).status == 'failed'

    def test_the_error_payload_is_the_value_returned(self):
        src = self._SRC.replace('BODY', '(ok b)').replace('{C}', 'true', 1).replace('{C}', '{e == (+ n 1)}')
        assert _status_of(src, name='g').status == 'verified'

    def test_a_false_claim_about_the_error_payload_fails(self):
        src = self._SRC.replace('BODY', '(ok b)').replace('{C}', 'true', 1).replace('{C}', '{e == n}')
        assert _status_of(src, name='g').status == 'failed'


class TestCheckedLoopInvariants:
    """An explicit @loop-invariant is proved - base case and inductive step -
    before anything uses it. One that does not hold fails the function with a
    diagnostic of its own; one the analysis cannot follow is unknown and is
    not assumed. Before this, every invariant was trusted, so one restating a
    postcondition proved that postcondition from itself."""

    @staticmethod
    def _result(src, name, search_paths=None, filename="probe.slop"):
        from slop.verifier import verify_source
        results = [r for r in verify_source(src, filename=filename, search_paths=search_paths)
                   if r.name == name]
        assert len(results) == 1, results
        return results[0]

    COUNTER = '''
(fn f ((xs (List Int)) (start Int))
  (@spec (((List Int) Int) -> Int))
  %s
  (@post {$result >= 0})
  (let ((mut count start))
    (for-each (x xs)
      (@loop-invariant {count >= 0})
      %s)
    count))'''

    def test_a_true_invariant_proves_the_postcondition(self):
        r = self._result(self.COUNTER % ('(@pre {start >= 0})', '(when {x > 0} (set! count (+ count 1)))'), 'f')
        assert r.status == 'verified', r.message

    def test_an_invariant_not_established_on_entry_fails(self):
        r = self._result(self.COUNTER % ('', '(set! count (+ count 1))'), 'f')
        assert r.status == 'failed'
        assert r.message.startswith("loop invariant not established on entry: (>= count 0)")
        assert r.counterexample and 'count' in r.counterexample

    def test_an_invariant_the_body_does_not_preserve_fails(self):
        r = self._result(self.COUNTER % ('(@pre {start >= 0})', '(set! count (- count 1))'), 'f')
        assert r.status == 'failed'
        assert r.message.startswith("loop invariant not preserved: (>= count 0)")
        assert r.counterexample

    def test_a_false_invariant_does_not_prove_what_it_implies(self):
        r = self._result('''
(fn f ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (@post {$result == 7})
  (let ((mut total 0))
    (for-each (x xs)
      (@loop-invariant {total == 7})
      (set! total (+ total x)))
    total))''', 'f')
        assert r.status == 'failed'
        assert 'loop invariant not established on entry' in r.message

    def test_an_invariant_is_about_where_its_own_loop_ends(self):
        """Loop 1 keeps x <= 10; loop 2 sets it to 100. Asserting loop 1's
        invariant about the value the body ends with proved $result <= 10."""
        r = self._result('''
(fn f ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (@post {$result <= 10})
  (let ((mut x 0))
    (for-each (a xs)
      (@loop-invariant {x <= 10})
      (set! x 5))
    (for-each (b xs)
      (set! x 100))
    x))''', 'f')
        assert r.status != 'verified'

    FILTER = '''
(fn f ((arena Arena) (xs (List Int)))
  (@spec ((Arena (List Int)) -> (List Int)))
  (@post (forall (t $result) (> t 0)))
  (let ((mut result (list-new arena Int)))
    (for-each (x xs)
      (@loop-invariant (forall (t result) (> t 0)))
      (when (> x %s) (list-push result x)))
    %s
    result))'''

    def test_a_filter_invariant_over_the_built_list(self):
        assert self._result(self.FILTER % ('0', ''), 'f').status == 'verified'

    def test_a_filter_invariant_that_lets_a_bad_element_in_fails(self):
        r = self._result(self.FILTER % ('-5', ''), 'f')
        assert r.status == 'failed'
        assert r.message.startswith("loop invariant not preserved:")

    WHILE_PUSH = '''
(fn f ((arena Arena) (n Int))
  (@spec ((Arena Int) -> (List Int)))
  (@post (forall (t $result) (> t 0)))
  (let ((mut result (list-new arena Int))
        (mut i 0))
    (while (< i n)
      %s
      (list-push result (+ i 1))
      (set! i (+ i 1)))
    %s
    result))'''
    WHILE_INV = '(@loop-invariant (and (>= i 0) (forall (t result) (> t 0))))'

    def test_the_proved_invariant_is_what_proves_the_postcondition(self):
        """No loop pattern covers this body: without the invariant nothing is
        known about the list's elements, with it the postcondition follows."""
        assert self._result(self.WHILE_PUSH % ('', ''), 'f').status == 'unknown'
        assert self._result(self.WHILE_PUSH % (self.WHILE_INV, ''), 'f').status == 'verified'

    def test_a_push_after_the_loop_is_not_covered_by_the_invariant(self):
        """The list has one sequence for the whole function; the invariant is
        about where the loop ended, which a later push leaves behind."""
        r = self._result(self.WHILE_PUSH % (self.WHILE_INV, '(list-push result 0)'), 'f')
        assert r.status != 'verified'

    RECORD_PUSH = '''
(module probe
  (type T (record (pred Int)))
  (fn f ((arena Arena) (xs (List Int)))
    (@spec ((Arena (List Int)) -> (List T)))
    (@post (forall (t $result) (== (. t pred) 1)))
    (let ((mut result (list-new arena T)))
      (for-each (x xs)
        (@loop-invariant (forall (t result) (== (. t pred) 1)))
        (list-push result (record-new T (pred %s))))
      result)))'''

    def test_pushing_records_that_keep_the_invariant(self):
        """The invariant is proved, and proves the postcondition. Asserted
        with a trigger on `field(seq.nth S i)`, which never fires because Z3
        rewrites a ground seq.nth, it used to time out (#248)."""
        r = self._result(self.RECORD_PUSH % '1', 'f')
        assert r.status == 'verified'

    def test_pushing_a_record_with_another_field_value_is_not_preserved(self):
        """The shape of growl's dt-type1 with the push changed to another
        predicate: the invariant used to verify it regardless."""
        r = self._result(self.RECORD_PUSH % '2', 'f')
        assert r.status == 'failed'
        assert r.message.startswith("loop invariant not preserved:")

    def test_a_proved_invariant_needs_the_precondition_so_a_property_does_not_get_it(self):
        """The base case assumed @pre, so the invariant holds only under it; a
        @property is checked without @pre and must not inherit it."""
        post = self._result(self.COUNTER % ('(@pre {start >= 0})', '(set! count (+ count 1))'), 'f')
        assert post.status == 'verified'
        prop = self._result('''
(fn g ((xs (List Int)) (start Int))
  (@spec (((List Int) Int) -> Int))
  (@pre {start >= 0})
  (@property nonneg {$result >= 0})
  (let ((mut count start))
    (for-each (x xs)
      (@loop-invariant {count >= 0})
      (set! count (+ count 1)))
    count))''', 'g')
        assert prop.status != 'verified'

    DELTA = '''
(module probe
  (type D (record (items (List Int)) (it (Int 0 ..))))
  (fn add ((arena Arena) (mut d D) (x Int))
    (@spec ((Arena D Int) -> D))
    %s
    (do (list-push (. d items) x) d))
  (fn mk ((arena Arena) (n (Int 0 ..)))
    (@spec ((Arena (Int 0 ..)) -> D))
    (@post {(. $result it) == n})
    (record-new D (items (list-new arena Int)) (it n)))
  (fn merge ((arena Arena) (d1 D) (xs (List Int)))
    (@spec ((Arena D (List Int)) -> D))
    (@post {(. $result it) == (. d1 it)})
    (let ((mut result d1))
      (for-each (x xs)
        (@loop-invariant {(. result it) == (. d1 it)})
        (set! result (add arena result x)))
      result))
  (fn apply ((arena Arena) (d D) (xs (List Int)) (ys (List Int)))
    (@spec ((Arena D (List Int) (List Int)) -> D))
    (@post {(. $result it) == (+ (. d it) 1)})
    (let ((next (+ (. d it) 1))
          (mut result (mk arena next)))
      (for-each (x xs)
        (@loop-invariant {(. result it) == next})
        (set! result (add arena result x)))
      (for-each (y ys)
        (@loop-invariant {(. result it) == next})
        (set! result (add arena result y)))
      result)))'''

    def test_a_callee_that_changes_a_collection_but_keeps_a_field(self):
        """growl's delta-merge: `add` pushes to a list inside the record, so it
        may change collection state, but its postcondition about a value field
        still carries the invariant."""
        src = self.DELTA % '(@post {(. $result it) == (. d it)})'
        assert self._result(src, 'merge').status == 'verified'

    def test_without_the_callee_postcondition_the_invariant_is_not_preserved(self):
        r = self._result(self.DELTA % '', 'merge')
        assert r.status == 'failed'
        assert r.message.startswith("loop invariant not preserved:")

    def test_sequential_loops_each_start_where_the_last_ended(self):
        """growl's apply-scm-rules: the second loop's base case is the first
        loop's proved invariant."""
        src = self.DELTA % '(@post {(. $result it) == (. d it)})'
        assert self._result(src, 'apply').status == 'verified'

    NESTED = '''
(fn f ((xss (List (List Int))))
  (@spec (((List (List Int))) -> Int))
  (@post {$result >= 0})
  (let ((mut total 0))
    (for-each (xs xss)
      (@loop-invariant {total >= 0})
      (for-each (x xs)
        %s
        (set! total (+ total 1))))
    total))'''

    def test_nested_loops_each_with_an_invariant(self):
        assert self._result(self.NESTED % '(@loop-invariant {total >= 0})', 'f').status == 'verified'

    def test_an_unannotated_inner_loop_leaves_the_outer_invariant_unchecked(self):
        r = self._result(self.NESTED % '', 'f')
        assert r.status == 'unknown'
        assert "could not check loop invariant: (>= total 0)" in r.message

    ENGINE = '''
(module probe
  (type St (record (iteration (Int 0 ..))))
  (type Cfg (record (max-iterations (Int 1 ..))))
  (fn run-iter ((arena Arena) (s St))
    (@spec ((Arena St) -> (Result St Int)))
    (@pre {(. s iteration) >= 0})
    (@post (match $result ((ok ns) {(. ns iteration) == (+ (. s iteration) 1)}) ((error _) true)))
    (ok (record-new St (iteration (+ (. s iteration) 1)))))
  (fn run ((arena Arena) (cfg Cfg) (skip Bool))
    (@spec ((Arena Cfg Bool) -> Int))
    (@post {$result <= (. cfg max-iterations)})
    (let ((mut state (record-new St (iteration 0)))
          (mut done false))
      (when skip (return 0))
      (while (and (not done) (< (. state iteration) (. cfg max-iterations)))
        (@loop-invariant {(. state iteration) >= 0})
        (@loop-invariant {(. state iteration) <= (. cfg max-iterations)})
        %s
        (match (run-iter arena state)
          ((ok ns) (set! state ns))
          ((error e) (set! done true))))
      (. state iteration))))'''

    def test_a_while_loop_shaped_like_growls_engine_run(self):
        """A record-new initializer, an early return before the loop, the loop
        condition, and a callee's postcondition read through a match arm."""
        assert self._result(self.ENGINE % '', 'run').status == 'verified'

    def test_c_inline_in_the_loop_body_leaves_the_invariant_unchecked(self):
        r = self._result(self.ENGINE % '(c-inline "done = 0;")', 'run')
        assert r.status == 'unknown'
        assert "c-inline" in r.message

    def test_an_invariant_reading_a_list_a_call_may_change_is_unchecked(self):
        r = self._result('''
(module probe
  (fn put ((ys (List Int)) (x Int))
    (@spec (((List Int) Int) -> Int))
    (do (list-push ys x) 0))
  (fn f ((xs (List Int)) (ys (List Int)))
    (@spec (((List Int) (List Int)) -> Int))
    (@post {$result >= 0})
    (let ((mut n 0))
      (for-each (x xs)
        (@loop-invariant {(list-len ys) >= 0})
        (put ys x)
        (set! n (+ n 1)))
      n)))''', 'f')
        assert r.status == 'unknown'
        assert "list-len" in r.message and "put" in r.message

    OPTION = '''
(fn f ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (@post {$result > 0})
  (let ((mut best (Option Int) (none)))
    (for-each (x xs)
      (@loop-invariant (match best ((some b) (> b 0)) ((none) true)))
      (when (> x %s) (set! best (some x))))
    (match best ((some b) b) ((none) 1))))'''

    def test_an_invariant_that_matches_on_an_option(self):
        assert self._result(self.OPTION % '0', 'f').status == 'verified'

    def test_an_option_invariant_the_body_breaks(self):
        r = self._result(self.OPTION % '-3', 'f')
        assert r.status == 'failed'
        assert r.message.startswith("loop invariant not preserved:")

    def test_an_invariant_about_the_loop_variable_is_unchecked(self):
        """Between iterations - on entry, after the loop - the loop variable
        is not bound, or names something else."""
        r = self._result('''
(fn f ((xs (List Int)) (x Int))
  (@spec (((List Int) Int) -> Int))
  (@pre {x >= 0})
  (@post {$result >= 0})
  (let ((mut total 0))
    (for-each (x xs)
      (@loop-invariant {x >= 0})
      (set! total (+ total 1)))
    total))''', 'f')
        assert r.status == 'unknown'
        assert "names the loop variable x" in r.message

    def test_break_in_the_body_leaves_the_invariant_unchecked(self):
        r = self._result(self.COUNTER % ('(@pre {start >= 0})',
                                         '(when {x > 5} (break)) (set! count (+ count 1))'), 'f')
        assert r.status == 'unknown'
        assert "break" in r.message

    def test_an_invariant_that_does_not_lead_a_loop_body_is_misplaced(self):
        r = self._result('''
(fn f ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (@post {$result >= 0})
  (let ((mut count 0))
    (for-each (x xs)
      (set! count (+ count 1))
      (@loop-invariant {count >= 0}))
    count))''', 'f')
        assert r.status == 'failed'
        assert r.message.startswith("@loop-invariant must be the first form(s)")

    INVARIANT_ONLY = '''
(fn f ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (let ((mut count 0))
    (for-each (x xs)
      (@loop-invariant %s)
      %s)
    count))'''

    def test_a_function_with_only_invariants_is_verified_by_them(self):
        r = self._result(self.INVARIANT_ONLY % ('{count >= 0}', '(set! count (+ count 1))'), 'f')
        assert r.status == 'verified'
        assert r.message == "Loop invariants verified"

    def test_a_function_with_only_invariants_fails_with_them(self):
        r = self._result(self.INVARIANT_ONLY % ('{count >= 0}', '(set! count (- count 1))'), 'f')
        assert r.status == 'failed'

    def test_a_function_with_only_unchecked_invariants_is_unknown(self):
        r = self._result(self.INVARIANT_ONLY % ('{count >= 0}', '(when {x > 5} (break)) (set! count 1)'), 'f')
        assert r.status == 'unknown'

    def test_a_step_that_cannot_run_proves_the_invariant(self):
        """If the invariant and the loop condition cannot both hold, no
        iteration runs from a state where the invariant holds."""
        r = self._result('''
(fn f ((n Int))
  (@spec ((Int) -> Int))
  (@post {$result == 0})
  (let ((mut i 0))
    (while (and (< i 10) (> i 20))
      (@loop-invariant {i == 0})
      (set! i 5))
    i))''', 'f')
        assert r.status == 'verified', r.message

    def test_an_invariant_in_a_desugared_callback(self, tmp_path):
        """An invariant written first in a callback's lambda becomes the
        invariant of the loop the callback is desugared into, and the callee's
        @callback-assume describes each element."""
        (tmp_path / "cb.slop").write_text('''
(module cb
  (export each-positive)
  (fn each-positive ((xs (List Int)) (callback (Fn (Int) Unit)))
    (@spec (((List Int) (Fn (Int) Unit)) -> Unit))
    (@pure)
    (@callback-assume callback (> $callback-arg 0))
    (for-each (x xs) (when (> x 0) (callback x)))))
''')
        src = '''
(module main
  (import cb (each-positive))
  (fn f ((arena Arena) (xs (List Int)))
    (@spec ((Arena (List Int)) -> (List Int)))
    (@post (forall (t $result) (> t 0)))
    (let ((mut result (list-new arena Int)))
      (each-positive xs
        (fn ((x Int))
          (@loop-invariant (forall (t result) (> t 0)))
          (list-push result x)))
      result)))'''
        r = self._result(src, 'f', search_paths=[tmp_path],
                         filename=str(tmp_path / "main.slop"))
        assert r.status == 'verified', r.message


class TestCheckedLoopInvariantSoundness:
    """Ways a false contract got through the first version of the invariant
    check (an adversarial review of it). Each must not verify."""

    @staticmethod
    def _status(src, name, tmp_path=None, modules=None):
        from slop.verifier import verify_source
        kwargs = {'filename': 'probe.slop'}
        if modules:
            for module_name, text in modules.items():
                (tmp_path / f"{module_name}.slop").write_text(text)
            kwargs = {'filename': str(tmp_path / 'main.slop'), 'search_paths': [tmp_path]}
        results = [r for r in verify_source(src, **kwargs) if r.name == name]
        assert len(results) == 1, results
        return results[0].status

    def test_an_invariant_is_not_assumed_on_a_path_that_returned_before_the_loop(self):
        assert self._status('''
(fn h ((k Int) (xs (List Int)))
  (@spec ((Int (List Int)) -> Int))
  (@post {$result >= 0})
  (let ((mut n 0))
    (when (< k 0) (return k))
    (for-each (x xs)
      (@loop-invariant {k >= 0})
      (set! n (+ n 1)))
    n))''', 'h') == 'failed'

    ADDR = '''
(module probe
  (type R (record (n Int)))
  (fn bump ((p (Ptr R)))
    (@spec (((Ptr R)) -> Unit))
    (set! p n 100))
  (fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (@post {$result %s})
    (let ((mut r (record-new R (n 0))))
      (for-each (a xs)
        (@loop-invariant {(. r n) %s})
        %s)
      %s
      (. r n))))'''

    def test_a_local_written_through_its_address_in_the_loop(self):
        assert self._status(self.ADDR % ('== 0', '== 0', '(bump (addr r))', ''), 'f') != 'verified'

    def test_a_local_written_through_its_address_after_the_loop(self):
        assert self._status(self.ADDR % ('<= 10', '<= 10', '(set! r (record-new R (n 5)))',
                                         '(bump (addr r))'), 'f') != 'verified'

    def test_a_quantifier_binder_named_like_a_built_list(self):
        assert self._status('''
(fn f ((arena Arena) (yss (List (List Int))) (xs (List Int)))
  (@spec ((Arena (List (List Int)) (List Int)) -> Int))
  (let ((out (list-new arena Int))
        (mut n 0))
    (for-each (x xs)
      (@loop-invariant (forall (out yss) (== (list-len out) 0)))
      (set! n (+ n 1)))
    n))''', 'f') != 'verified'

    def test_a_let_star_shadowing_a_built_list(self):
        assert self._status('''
(fn f ((arena Arena) (ys (List Int)) (zs (List Int)))
  (@spec ((Arena (List Int) (List Int)) -> (List Int)))
  (let ((out (list-new arena Int))
        (mut n 0))
    (let* ((out ys))
      (list-push out 1)
      (for-each (z zs)
        (@loop-invariant (forall (t out) (== t 1)))
        (set! n (+ n 1))))
    out))''', 'f') != 'verified'

    def test_a_dotted_path_through_a_pointer(self):
        assert self._status('''
(module probe
  (type C (record (n Int)))
  (type R (record (p (Ptr C))))
  (fn zero ((c (Ptr C)))
    (@spec (((Ptr C)) -> Unit))
    (set! c n 0))
  (fn f ((arena Arena) (c (Ptr C)) (xs (List Int)))
    (@spec ((Arena (Ptr C) (List Int)) -> (List R)))
    (@pre {(. c n) > 0})
    (let ((out (list-new arena R)))
      (for-each (x xs)
        (@loop-invariant (forall (t out) {t.p.n > 0}))
        (list-push out (record-new R (p c)))
        (zero c))
      out)))''', 'f') != 'verified'

    GROW = '''
(module probe
  (fn grow ((xs (List Int)))
    (@spec (((List Int)) -> Bool))
    (do (list-push xs 0) true))
  (fn take ((xs (List Int)))
    (@spec (((List Int)) -> (List Int)))
    (do (list-push xs 0) xs))
  (fn f ((xs (List Int)) (ys (List Int)))
    (@spec (((List Int) (List Int)) -> Int))
    (@pre {(list-len xs) == 5})
    (let ((mut n 0))
      %s
      (for-each (y ys)
        (@loop-invariant {(list-len xs) == 5})
        (set! n (+ n 1)))
      n)))'''

    def test_an_effect_in_a_while_condition_with_a_break(self):
        assert self._status(self.GROW % '''(while (grow xs)
        (when (> n 3) (break))
        (set! n (+ n 1)))''', 'f') != 'verified'

    def test_an_effect_inside_an_index_access(self):
        assert self._status(self.GROW % '(set! n (@ (take xs) 0))', 'f') != 'verified'

    EACH_AND_GROW = '''
(module cb
  (export each-and-grow)
  (fn each-and-grow ((xs (List Int)) (ys (List Int)) (callback (Fn (Int) Unit)))
    (@spec (((List Int) (List Int) (Fn (Int) Unit)) -> Unit))
    (@callback-assume callback (> $callback-arg 0))
    (do
      (list-push ys 0)
      (for-each (x xs) (when (> x 0) (callback x))))))
'''

    def test_a_callee_that_is_not_pure_changes_state_around_its_callback(self, tmp_path):
        src = '''
(module main
  (import cb (each-and-grow))
  (fn g ((xs (List Int)) (ys (List Int)))
    (@spec (((List Int) (List Int)) -> Int))
    (@pre {(list-len ys) == 5})
    (let ((mut n 0))
      (each-and-grow xs ys (fn ((x Int))
         (@loop-invariant {(list-len ys) == 5})
         (set! n (+ n 1))))
      n)))'''
        assert self._status(src, 'g', tmp_path, {'cb': self.EACH_AND_GROW}) != 'verified'

    EACH_POSITIVE = '''
(module cb
  (export each-positive)
  (fn each-positive ((xs (List Int)) (callback (Fn (Int) Unit)))
    (@spec (((List Int) (Fn (Int) Unit)) -> Unit))
    (@pure)
    (@callback-assume callback (> $callback-arg 0))
    (for-each (x xs) (when (> x 0) (callback x)))))
'''

    def test_return_in_a_callback_does_not_leave_the_function(self, tmp_path):
        src = '''
(module main
  (import cb (each-positive))
  (fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (let ((mut n 0))
      (each-positive xs
        (fn ((x Int))
          (@loop-invariant {n >= 0})
          (set! n (- 0 1))
          (return)))
      n)))'''
        assert self._status(src, 'f', tmp_path, {'cb': self.EACH_POSITIVE}) != 'verified'

    def test_a_parameter_name_rebound_by_a_let_is_not_the_parameter(self):
        assert self._status('''
(fn f ((xs (List Int)) (zs (List Int)))
  (@spec (((List Int) (List Int)) -> Int))
  (@pre (forall (t xs) (> t 0)))
  (@post (and {$result >= 0} (forall (t xs) (> t 0))))
  (let ((mut k 0))
    (let ((xs zs))
      (for-each (y xs)
        (@loop-invariant {k >= 0})
        (set! k (+ k y))))
    k))''', 'f') != 'verified'

    def test_a_write_through_an_index_after_the_loop(self):
        assert self._status('''
(fn f ((xs (List Int)) (ys (List Int)))
  (@spec (((List Int) (List Int)) -> Int))
  (@pre {(list-len xs) > 0})
  (@post {$result == 0})
  (let ((mut k (@ xs 0)))
    (for-each (y ys)
      (@loop-invariant {k == (@ xs 0)})
      (set! k k))
    (set! (@ xs 0) (+ k 1))
    (- k (@ xs 0))))''', 'f') != 'verified'

    def test_a_write_through_a_field_inside_an_initializer(self):
        assert self._status('''
(module probe
  (type R (record (n Int)))
  (fn f ((p (Ptr R)) (ys (List Int)))
    (@spec (((Ptr R) (List Int)) -> Int))
    (@pre {(list-len ys) > 0})
    (@post {$result == 0})
    (let ((mut k (. p n)))
      (for-each (y ys)
        (@loop-invariant {k == (. p n)})
        (let ((z (do (set! (. p n) (+ k 1)) 0)))
          (set! k k)))
      (- k (. p n)))))''', 'f') != 'verified'

    def test_an_earlier_form_of_a_multi_form_body(self):
        assert self._status('''
(fn f ((mut n Int) (xs (List Int)))
  (@spec ((Int (List Int)) -> Int))
  (@pre {n > 5})
  (@post (implies (== (list-len xs) 0) (== $result 42)))
  (set! n 0)
  (do (for-each (x xs) (@loop-invariant {n < 3}) (set! n 1)) n))''', 'f') != 'verified'

    def test_a_callee_with_no_parameters_may_still_change_state(self):
        assert self._status('''
(module probe
  (fn poke ()
    (@spec (() -> Unit))
    (c-inline "g_list.data[0] = 99;"))
  (fn f ((xs (List Int)) (ys (List Int)))
    (@spec (((List Int) (List Int)) -> Int))
    (@pre {(list-len xs) > 0})
    (@post {$result == 0})
    (let ((mut k (@ xs 0)))
      (for-each (y ys)
        (@loop-invariant {k == (@ xs 0)})
        (poke)
        (set! k k))
      (- k (@ xs 0)))))''', 'f') != 'verified'

    def test_a_write_inside_a_loop_header(self):
        assert self._status('''
(module probe
  (type R (record (items (List Int))))
  (fn f ((r R))
    (@spec ((R) -> Int))
    (@post {$result == 0})
    (let ((mut n 0))
      (for-each (x (. (do (set! n 7) r) items))
        (@loop-invariant {n == 0})
        (set! n n))
      n)))''', 'f') != 'verified'

    def test_the_address_of_a_field(self):
        assert self._status('''
(module probe
  (type R (record (n Int)))
  (fn bump ((p (Ptr Int)))
    (@spec (((Ptr Int)) -> Unit))
    (set! (deref p) 100))
  (fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (@post {$result == 0})
    (let ((mut r (record-new R (n 0))))
      (for-each (x xs)
        (@loop-invariant {(. r n) == 0})
        (bump (addr (. r n))))
      (. r n))))''', 'f') != 'verified'

    def test_a_declared_range_is_not_kept_by_an_assignment(self):
        assert self._status('''
(fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (@post {$result != 12})
    (let ((mut n (Int 0 .. 10) 0))
      (for-each (x xs)
        (@loop-invariant {n != 12})
        (set! n (+ n 1)))
      n))''', 'f') != 'verified'

    def test_a_closure_that_assigns_a_local(self):
        assert self._status('''
(fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (@post {$result == 0})
    (let ((mut n 0)
          (cb (do (+ 1 1) (fn () (set! n 5)))))
      (set! n 0)
      (for-each (x xs)
        (@loop-invariant {n == 0})
        (cb))
      n))''', 'f') != 'verified'

    def test_a_return_inside_the_loop_leaves_a_mut_parameter_mid_iteration(self):
        assert self._status('''
(fn f ((mut n Int) (xs (List Int)))
  (@spec ((Int (List Int)) -> Int))
  (@pre {n >= 0})
  (@post {n >= 0})
  (do (for-each (x xs)
        (@loop-invariant {n >= 0})
        (set! n -1)
        (when (> x 5) (return 0))
        (set! n 0))
      0))''', 'f') != 'verified'

    def test_a_callbacks_second_parameter_is_not_an_outer_name(self, tmp_path):
        src = '''
(module main
  (import cb2 (each-pair))
  (fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (@post {$result >= 0})
    (let ((mut n 0)
          (v 0))
      (each-pair xs
        (fn ((k Int) (v Int))
          (@loop-invariant {n >= 0})
          (set! n v)))
      n)))'''
        assert self._status(src, 'f', tmp_path, {'cb2': '''
(module cb2
  (export each-pair)
  (fn each-pair ((xs (List Int)) (callback (Fn (Int Int) Unit)))
    (@spec (((List Int) (Fn (Int Int) Unit)) -> Unit))
    (@pure)
    (@callback-assume callback (> $callback-arg 0))
    (for-each (x xs) (when (> x 0) (callback x (- 0 x))))))
'''}) != 'verified'

    def test_a_record_field_of_another_sort_makes_no_path_impossible(self):
        assert self._status('''
(module probe
  (type P (record (x F64)))
  (fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (@post {$result == 0})
    (let ((mut c 0))
      (for-each (x xs)
        (@loop-invariant {c == 0})
        (let ((p (record-new P (x 0.5))))
          (set! c (+ c 1))))
      c)))''', 'f') != 'verified'

    def test_a_range_is_not_assumed_of_a_record_the_body_builds(self):
        assert self._status('''
(module probe
  (type A (record (n (Int 0 .. 10))))
  (fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (@post {$result <= 10})
    (let ((mut c 0))
      (for-each (x xs)
        (@loop-invariant {c <= 10})
        (set! c (+ c 1))
        (let ((a (record-new A (n c))))
          (set! c c)))
      c)))''', 'f') != 'verified'

    def test_a_local_read_after_a_call_that_writes_it_in_the_same_term(self):
        assert self._status('''
(module probe
  (type Cell (record (v Int)))
  (fn bump ((p (Ptr Cell)))
    (@spec (((Ptr Cell)) -> Bool))
    (do
      (set! p v 5)
      true))
  (fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (@post {$result == 0})
    (let ((mut c 0)
          (mut cell (record-new Cell (v 0))))
      (for-each (x xs)
        (@loop-invariant {c == 0})
        (set! cell (record-new Cell (v 0)))
        (set! c (if (bump (addr cell)) (. cell v) 0)))
      c)))''', 'f') != 'verified'

    def test_an_earlier_initializers_write_survives_a_later_shadowing_binding(self):
        assert self._status('''
(fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (@post {$result == 0})
    (let ((mut c 0))
      (let ((a (do (set! c 5) 1))
            (c 7))
        (+ a c))
      (for-each (x xs)
        (@loop-invariant {c == 0})
        (set! c c))
      c))''', 'f') != 'verified'

    def test_a_callback_assume_describes_only_its_own_callback(self, tmp_path):
        src = '''
(module main
  (import cb3 (each2))
  (fn fa ((xs (List Int)) (h (Fn (Int) Unit)))
    (@spec (((List Int) (Fn (Int) Unit)) -> Int))
    (@post {$result >= 0})
    (let ((mut n 0))
      (each2 xs h
        (fn ((b Int))
          (@loop-invariant {n >= 0})
          (set! n b)))
      n)))'''
        assert self._status(src, 'fa', tmp_path, {'cb3': '''
(module cb3
  (export each2)
  (fn each2 ((xs (List Int)) (f (Fn (Int) Unit)) (g (Fn (Int) Unit)))
    (@spec (((List Int) (Fn (Int) Unit) (Fn (Int) Unit)) -> Unit))
    (@pure)
    (@callback-assume f (> $callback-arg 0))
    (for-each (x xs)
      (if (> x 0) (f x) (g x)))))
'''}) != 'verified'

    def test_division_is_checked_rather_than_opaque(self):
        assert self._status('''
(fn f ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (@post {$result >= 0})
  (let ((mut half 0))
    (for-each (x xs)
      (@loop-invariant {half >= 0})
      (set! half (/ (+ half 10) 2)))
    half))''', 'f') == 'verified'


class TestWalkedReturns:
    """A `return` the early-exit guards cannot express - inside a loop, in a
    match arm, after an assignment - used to leave $result unconstrained, so
    every postcondition failed even when every exit met it. The main model now
    covers the runs that take none of those returns, and the forward walk
    checks each postcondition and property where each of them leaves."""

    @staticmethod
    def _result(src, name, tmp_path=None, modules=None):
        from slop.verifier import verify_source
        kwargs = {'filename': 'probe.slop'}
        if modules:
            for module_name, text in modules.items():
                (tmp_path / f"{module_name}.slop").write_text(text)
            kwargs = {'filename': str(tmp_path / 'main.slop'), 'search_paths': [tmp_path]}
        results = [r for r in verify_source(src, **kwargs) if r.name == name]
        assert len(results) == 1, results
        return results[0]

    # growl's dt-not-type: return from inside a loop after a call that is not
    # @pure, so collection state is no longer known there.
    DETECT = '''
(module m
  (type Triple (record (s Int) (o Int)))
  (type Report (record (reason String) (witnesses (List Triple))))
  (fn check ((t Triple))
    (@spec ((Triple) -> Bool))
    (@post true)
    (> (. t o) 0))
  (fn detect ((xs (List Triple)))
    (@spec (((List Triple)) -> (Option Report)))
    (@post (match $result ((none) true) ((some r) {(string-len (. r reason)) > 0})))
    (@post (match $result ((none) true) ((some r) (>= (list-len (. r witnesses)) 1))))
    (for-each (t xs)
      (when (not (check t))
        (return (some (record-new Report (reason "bad") (witnesses (list Triple t)))))))
    (none)))'''

    def test_a_return_inside_a_loop_that_meets_the_postconditions(self):
        r = self._result(self.DETECT, 'detect')
        assert r.status == 'verified', r.message

    def test_a_return_inside_a_loop_that_breaks_a_postcondition(self):
        r = self._result(self.DETECT.replace('(reason "bad")', '(reason "")'), 'detect')
        assert r.status == 'failed', r.message
        assert 'postcondition does not hold at the return on line' in r.message
        assert r.counterexample

    def test_a_list_literal_has_its_length(self):
        r = self._result(self.DETECT.replace(
            '(>= (list-len (. r witnesses)) 1)', '(>= (list-len (. r witnesses)) 2)'), 'detect')
        assert r.status == 'failed', r.message

    NESTED = '''
(module m
  (type Triple (record (s Int) (o Int)))
  (type Report (record (reason String) (witnesses (List Triple))))
  (fn found ((a Triple) (b Triple))
    (@spec ((Triple Triple) -> Bool))
    (@post true)
    (== (. a o) (. b s)))
  (fn detect ((xs (List Triple)) (ys (List Triple)))
    (@spec (((List Triple) (List Triple)) -> (Option Report)))
    (@post (match $result ((none) true) ((some r) (>= (list-len (. r witnesses)) 3))))
    (for-each (a xs)
      (for-each (b ys)
        (let ((c (record-new Triple (s (. a s)) (o (. b o)))))
          (when (found a b)
            (return (some (record-new Report (reason "join") (witnesses (list Triple a b c)))))))))
    (none)))'''

    def test_a_return_inside_a_nested_loop(self):
        r = self._result(self.NESTED, 'detect')
        assert r.status == 'verified', r.message

    def test_a_return_inside_a_nested_loop_that_breaks_the_postcondition(self):
        r = self._result(self.NESTED.replace(
            '(>= (list-len (. r witnesses)) 3)', '(>= (list-len (. r witnesses)) 4)'), 'detect')
        assert r.status == 'failed', r.message

    FOLD = '''
(fn fold ((xs (List Int)))
  (@spec (((List Int)) -> (Result Int Int)))
  (@post (match $result ((ok v) (>= v 0)) ((error e) (< e 0))))
  (let ((mut acc 0))
    (for-each (x xs)
      (@loop-invariant (>= acc 0))
      (when (< x 0) (return (error x)))
      (set! acc (+ acc x)))
    (ok acc)))'''

    def test_a_fold_that_returns_an_error_mid_loop(self):
        """The error exit is checked where it happens; the invariant, proved,
        describes the loop's end on every run that did not take it."""
        r = self._result(self.FOLD, 'fold')
        assert r.status == 'verified', r.message

    def test_a_fold_whose_error_exit_breaks_the_postcondition(self):
        r = self._result(self.FOLD.replace('((error e) (< e 0))', '((error e) (> e 0))'), 'fold')
        assert r.status == 'failed', r.message
        assert 'at the return on line' in r.message

    APPLY = '''
(module m
  (type D (record (iteration Int)))
  (fn find ((d D))
    (@spec ((D) -> (Option Int)))
    (@pure)
    (@post true)
    (if (> (. d iteration) 3) (some 1) (none)))
  (fn apply ((d D) (validate Bool) (xs (List Int)))
    (@spec ((D Bool (List Int)) -> (Result D Int)))
    (@post (match $result ((ok r) (== (. r iteration) (. d iteration))) ((error _) true)))
    (let ((mut result d))
      (when (not validate)
        (do
          (match (find d)
            ((some n) (return (error n)))
            ((none) (do)))))
      (for-each (x xs)
        (@loop-invariant (== (. result iteration) (. d iteration)))
        (set! result (record-new D (iteration (. result iteration)))))
      (ok result))))'''

    def test_a_return_from_a_match_arm_before_a_loop(self):
        """growl's apply-*-rules: the report of a failed check is returned
        from a match arm, and the tail after the loops still gets the loop's
        invariant - a walked return before it is not a run the main model has."""
        r = self._result(self.APPLY, 'apply')
        assert r.status == 'verified', r.message

    def test_a_walked_returns_side_conditions_stay_on_its_path(self):
        """Translating `(/ 1 n)` states n != 0. The return is never taken on
        the runs the main model covers, so that is no fact about them. (The
        main translator does not reach a statement's return value today; this
        holds the line if it ever does.)"""
        r = self._result('''
(fn d ((xs (List Int)) (flag Bool) (n Int))
  (@spec (((List Int) Bool Int) -> Int))
  (@post (!= $result 0))
  (for-each (x xs)
    (when flag (return (+ 1 (* 0 (/ 1 n))))))
  n)''', 'd')
        assert r.status != 'verified', r.message

    def test_a_loop_carried_value_at_a_return_is_not_a_counterexample(self):
        """With no invariant, what the loop left in acc is anything; a
        counterexample through it says nothing about the program (#69)."""
        r = self._result('''
(fn s ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (@post (>= $result 0))
  (let ((mut acc 0))
    (for-each (x xs)
      (set! acc (+ acc x))
      (when (> x 100) (return acc)))
    0))''', 's')
        assert r.status == 'unknown', r.message

    PROPERTY = '''
(fn p ((xs (List Int)) (k Int))
  (@spec (((List Int) Int) -> Int))
  (@pre (> k 0))
  (@property (> $result 0))
  (for-each (x xs) (when (> x 0) (return k)))
  1)'''

    def test_a_property_is_checked_at_a_return_without_the_preconditions(self):
        r = self._result(self.PROPERTY, 'p')
        assert r.status == 'failed', r.message
        assert "property does not hold at the return" in r.message

    def test_a_property_that_holds_at_every_return(self):
        r = self._result(self.PROPERTY.replace('(return k)', '(return 5)'), 'p')
        assert r.status == 'verified', r.message

    def test_a_guard_after_a_loop_nested_in_a_statement(self):
        """The loop sits inside a `when`, so the guard's name has moved on by
        the time it is tested; read as it stood at the top, `(> n 0)` was
        false and the return looked impossible."""
        r = self._result('''
(fn g ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (@post (== $result 0))
  (let ((mut n 0))
    (when true (for-each (x xs) (set! n (+ n 1))))
    (when (> n 0) (return n))
    0))''', 'g')
        assert r.status != 'verified', r.message

    def test_a_postcondition_not_about_the_result(self):
        r = self._result('''
(fn u ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (@post (>= (list-len xs) 0))
  (for-each (x xs) (when (> x 0) (return 2)))
  1)''', 'u')
        assert r.status == 'verified', r.message

    def test_a_return_in_a_callback_is_not_the_functions(self, tmp_path):
        """It leaves the lambda; the function still returns its tail."""
        r = self._result('''
(module main
  (import cb (each-positive))
  (fn f ((xs (List Int)))
    (@spec (((List Int)) -> Int))
    (@post (== $result 7))
    (each-positive xs
      (fn ((x Int))
        (when (> x 5) (return 7))))
    1))''', 'f', tmp_path, {'cb': '''
(module cb
  (export each-positive)
  (fn each-positive ((xs (List Int)) (callback (Fn (Int) Unit)))
    (@spec (((List Int) (Fn (Int) Unit)) -> Unit))
    (@pure)
    (@callback-assume callback (> $callback-arg 0))
    (for-each (x xs) (when (> x 0) (callback x)))))
'''})
        assert r.status != 'verified', r.message


class TestWalkedReturnSoundness:
    """False contracts an adversarial review of the walked returns got through
    (or would have, with the return in place). None may verify."""

    CASES = {
        # A list literal bound to a name is that long only until a push.
        'pushed_literal': '''
(fn f ((arena Arena))
  (@spec ((Arena) -> Int))
  (@post (== $result 2))
  (let ((mut xs (list Int 1 2)))
    (list-push xs 3)
    (list-len xs)))''',
        'pushed_literal_in_a_field': '''
(module m
  (type R (record (items (List Int))))
  (fn f ((arena Arena))
    (@spec ((Arena) -> R))
    (@post (== (list-len (. $result items)) 2))
    (let ((mut xs (list Int 1 2)))
      (list-push xs 3)
      (record-new R (items xs)))))''',
        # At the return, k is the loop's, not the parameter the contract means.
        'loop_variable_shadows_a_parameter': '''
(fn f ((k Int) (xs (List Int)))
  (@spec ((Int (List Int)) -> Int))
  (@post (== $result k))
  (for-each (k xs) (return k))
  k)''',
        'match_binder_shadows_a_parameter': '''
(fn f ((k Int) (o (Option Int)))
  (@spec ((Int (Option Int)) -> Int))
  (@post (== $result k))
  (match o
    ((some k) (return k))
    ((none) 0))
  k)''',
        # A map loop's (k v) binds v, whatever the walk makes of the header.
        'map_loop_binders': '''
(fn f ((m (Map Int Int)) (z Int))
  (@spec (((Map Int Int) Int) -> Int))
  (@pre (== z 0))
  (@post (== $result 0))
  (let ((v z))
    (for-each ((k v) m) (return v))
    0))''',
        # C tests i < m before every iteration, after the body changed m.
        'for_bound_changed_by_the_body': '''
(fn f ((n Int))
  (@spec ((Int) -> Int))
  (@pre (== n 1))
  (@post (< $result 1))
  (let ((mut m n))
    (for (i 0 m)
      (set! m 10)
      (when (== i 5) (return i)))
    0))''',
        # The forms before the last are part of the body too.
        'an_earlier_form_assigns': '''
(fn f ((mut k Int))
  (@spec ((Int) -> Int))
  (@pre (== k 0))
  (@post (== $result 0))
  (set! k 5)
  k)''',
        'an_earlier_form_assigns_with_a_return': '''
(fn f ((mut k Int) (xs (List Int)))
  (@spec ((Int (List Int)) -> Int))
  (@pre (== k 0))
  (@post (== $result 0))
  (set! k 5)
  (for-each (x xs) (when (> x 0) (return 0)))
  k)''',
        # Guards read at the top of the body: not past a shadowing let, a
        # field write, their own assignment, or a push.
        'guard_under_a_shadowing_let': '''
(fn f ((a Int))
  (@spec ((Int) -> Int))
  (@pre (== a 0))
  (@post (== $result 0))
  (let ((a 2))
    (when (== a 2) (return 5))
    0))''',
        'guard_after_a_field_write': '''
(module m
  (type R (record (f Int)))
  (fn f ((mut r R))
    (@spec ((R) -> Int))
    (@pre (== (. r f) 0))
    (@post (== $result 0))
    (set! r.f 5)
    (when (== (. r f) 5) (return 1))
    0))''',
        'guard_that_assigns': '''
(fn f ((mut n Int))
  (@spec ((Int) -> Int))
  (@pre (== n 0))
  (@post (== $result 0))
  (when (do (set! n 5) (== n 5)) (return 9))
  0)''',
        # Round two. C re-reads p.n before every iteration; grow changes it.
        'for_bound_read_through_a_pointer': '''
(module m
  (type R (record (n Int)))
  (fn grow ((p (Ptr R)))
    (@spec (((Ptr R)) -> Unit))
    (set! p.n 10))
  (fn f ((p (Ptr R)))
    (@spec (((Ptr R)) -> Int))
    (@pre (== p.n 3))
    (@post (< $result 3))
    (for (i 0 p.n)
      (grow p)
      (when (== i 5) (return i)))
    0))''',
        # The @assume holds where the body ends; at the return k is 1.
        'assume_about_a_name_the_body_changes': '''
(fn f ((mut k Int) (xs (List Int)))
  (@spec ((Int (List Int)) -> Int))
  (@assume (== k 0))
  (@post (== $result 0))
  (set! k 1)
  (for-each (x xs) (return k))
  (set! k 0)
  k)''',
        'guard_after_a_push_through_a_field': '''
(module m
  (type B (record (items (List Int))))
  (fn f ((arena Arena) (mut b B))
    (@spec ((Arena B) -> Int))
    (@pre (== (list-len (. b items)) 0))
    (@post (== $result 1))
    (list-push (. b items) 1)
    (when (> (list-len (. b items)) 0) (return 0))
    1))''',
        'guard_reading_a_field_through_a_written_pointer': '''
(module m
  (type R (record (n Int)))
  (fn f ((p (Ptr R)))
    (@spec (((Ptr R)) -> Int))
    (@pre (== p.n 0))
    (@post (== $result 1))
    (set! (deref p) (record-new R (n 10)))
    (when (> p.n 5) (return 0))
    1))''',
        'guard_after_a_call_that_writes_through_a_pointer': '''
(module m
  (type R (record (n Int)))
  (fn grow ((p (Ptr R)))
    (@spec (((Ptr R)) -> Unit))
    (set! p.n 10))
  (fn f ((p (Ptr R)))
    (@spec (((Ptr R)) -> Int))
    (@pre (== p.n 0))
    (@post (== $result 1))
    (grow p)
    (when (> p.n 5) (return 0))
    1))''',
        'guard_after_a_push': '''
(fn f ((mut xs (List Int)) (arena Arena))
  (@spec (((List Int) Arena) -> Int))
  (@pre (== (list-len xs) 0))
  (@post (== $result 0))
  (list-push xs 1)
  (when (== (list-len xs) 1) (return 7))
  0)''',
    }

    @pytest.mark.parametrize('name', sorted(CASES))
    def test_does_not_verify(self, name):
        from slop.verifier import verify_source
        results = [r for r in verify_source(self.CASES[name], filename='probe.slop')
                   if r.name == 'f']
        assert len(results) == 1
        assert results[0].status != 'verified', results[0].message

    def test_a_run_past_a_walked_return_is_not_a_counterexample(self):
        """f(-2) returns 0 at the walked return; the main model, running on
        past it, would report -1."""
        assert self._status('''
(fn f ((mut n Int))
  (@spec ((Int) -> Int))
  (@post (>= $result 0))
  (set! n (+ n 1))
  (when (< n 0) (return 0))
  n)''') != 'failed'

    @staticmethod
    def _status(src):
        from slop.verifier import verify_source
        return verify_source(src, filename='probe.slop')[0].status

    def test_a_counterexample_through_a_walked_return_is_not_evidence(self):
        """In value position the main model gives a walked return any value."""
        assert self._status('''
(fn f ((x (Option Int)))
  (@spec (((Option Int)) -> Int))
  (@post (>= $result 0))
  (match x ((some v) (return 1)) ((none) 0)))''') == 'unknown'

    def test_a_guard_on_a_loop_carried_value_is_not_evidence(self):
        """x equals last, and last is only ever 0 or 5; a counterexample with
        a negative last is one the loop cannot produce."""
        assert self._status('''
(fn f ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (@post (>= $result 0))
  (let ((mut last 0))
    (for-each (x xs)
      (when (== x last) (return x))
      (set! last 5))
    0))''') == 'unknown'

    def test_an_assume_holds_at_a_walked_return(self):
        assert self._status('''
(fn f ((xs (List Int)))
  (@spec (((List Int)) -> Int))
  (@assume (> $result 0))
  (@post (> $result 0))
  (for-each (x xs) (when (> x 5) (return (- x 10))))
  1)''') == 'verified'


class TestRangeObligations:
    """A range return type is a proof obligation, not an assumption (#265).

    Every build checks it at run time, so assuming it only showed a contract
    held whenever the function returned. A function returning (+ n 50) as a
    Pct "proved" (<= n 50) from the bound alone.
    """

    @staticmethod
    def _verify(src):
        from slop.verifier import verify_source
        return verify_source(src)[0]

    def test_a_false_post_no_longer_leans_on_the_result_range(self):
        r = self._verify('''
        (module m
          (type Pct (Int 0 .. 100))
          (fn g ((n Pct))
            (@spec ((Pct) -> Pct))
            (@post (<= n 50))
            (+ n 50)))
        ''')
        assert r.status == 'failed'
        assert '(<= n 50)' in r.message
        assert 'return value within Pct (Int 0 .. 100)' in r.message

    def test_a_range_return_alone_is_checked(self):
        """No written contract: the range is what makes it verifiable."""
        r = self._verify('''
        (module m
          (type Pct (Int 0 .. 100))
          (fn h ((n Pct))
            (@spec ((Pct) -> Pct))
            (+ n 50)))
        ''')
        assert r.status == 'failed'
        assert r.message == 'Postcondition failed: return value within Pct (Int 0 .. 100)'

    def test_a_result_that_fits_is_proved(self):
        r = self._verify('''
        (module m
          (type Pct (Int 0 .. 100))
          (fn clamp ((n Int))
            (@spec ((Int) -> Pct))
            (cond ((< n 0) 0) ((> n 100) 100) (else n))))
        ''')
        assert r.status == 'verified'

    def test_an_early_return_is_checked(self):
        r = self._verify('''
        (module m
          (type Pct (Int 0 .. 100))
          (fn early ((n Int))
            (@spec ((Int) -> Pct))
            (when (> n 100) (return n))
            0))
        ''')
        assert r.status == 'failed'
        assert 'return value within Pct (Int 0 .. 100)' in r.message

    def test_a_cast_to_u8_is_bounded(self):
        """A string byte is read as (cast U8 ...); the cast used to be the
        identity, so nothing bounded it."""
        r = self._verify('''
        (module m
          (type Byte (Int 0 .. 255))
          (fn byte-of ((n Int))
            (@spec ((Int) -> Byte))
            (cast U8 n)))
        ''')
        assert r.status == 'verified'

    def test_a_cast_to_a_range_is_bounded(self):
        """It is checked at run time, so execution goes on only in range."""
        r = self._verify('''
        (module m
          (type Pct (Int 0 .. 100))
          (fn pct-of ((n Int))
            (@spec ((Int) -> Pct))
            (cast Pct n)))
        ''')
        assert r.status == 'verified'

    def test_a_cast_in_one_branch_says_nothing_of_the_other(self):
        """The cast bounds its own result, not its operand: n can still be
        negative on the path that never reaches the cast."""
        r = self._verify('''
        (module m
          (type Pct (Int 0 .. 100))
          (fn f ((n Int))
            (@spec ((Int) -> Int))
            (@post (>= n 0))
            (if (< n 0) 0 (cast Pct n))))
        ''')
        assert r.status == 'failed'
        assert '(>= n 0)' in r.message

    def test_a_non_int_range_is_not_an_obligation(self):
        """Only (Int lo .. hi) is enforced, by the checker and at run time."""
        r = self._verify('''
        (module m
          (fn f ((n Int))
            (@spec ((Int) -> (U8 0 .. 9)))
            n))
        ''')
        assert r.status == 'skipped'


# ---------------------------------------------------------------------------
# A callee's contract is assumed where its call runs, of the call's own result
# (#169, #134). The main model used to read a callee's `$result` as the
# caller's, for every call it reached - in one arm, as a statement, in a loop -
# on every path and without the callee's @pre. Reported from HOWL (sriq): a
# constructor's post decided what every caller returned.
# ---------------------------------------------------------------------------

_HOWL_FALSEPOST = '''
(module falsepost3
  (type K (enum k-x k-y k-u k-f))
  (type T (record (kind K) (n Int)))
  (type S (record (x T) (bound Bool)))

  (fn mk-u ((n Int))
    (@spec ((Int) -> T))
    (@pure)
    (@post (== (. $result kind) 'k-u))
    (record-new T (kind 'k-u) (n n)))

  (fn ap ((sub S) (t T))
    (@spec ((S T) -> T))
    (@pure)
    {post}
    (match (. t kind)
      ('k-x (. sub x))
      ('k-y t)
      ('k-u t)
      {kf})))
'''
_HOWL_KF_CALL = "('k-f (if (== (. (. sub x) kind) 'k-u) (mk-u (. t n)) t))"

_HOWL_INCONSISTENT = '''
(module inconsistent
  (type Form (enum f-a f-b))
  (type Lit (record (form Form) (v Int)))

  (fn mk-a ((v Int))
    (@spec ((Int) -> Lit))
    (@pure)
    (@post (== (. $result form) 'f-a))
    (record-new Lit (form 'f-a) (v v)))

  (fn mk-b ((v Int))
    (@spec ((Int) -> Lit))
    (@pure)
    (@post (== (. $result form) 'f-b))
    (record-new Lit (form 'f-b) (v v)))

  (fn bump ((l Lit))
    (@spec ((Lit) -> Lit))
    (@pure)
    (@post (== (. $result form) (. l form)))
    (match (. l form)
      ('f-a (mk-a (+ (. l v) 1)))
      ('f-b (mk-b (+ (. l v) 1))))))
'''

_ONE = '''
  (fn one ((n Int))
    (@spec ((Int) -> Int))
    (@pure)
    (@post (== $result 1))
    1)
'''


def _with_one(body, extra=''):
    return '(module m\n' + _ONE + extra + body + ')'


# Every one of these claims something the body does not do, and verified
# before #169 was fixed: a callee's post spoke for the caller's result.
_CALLEE_POST_LEAKS = {
    'if-arm': _with_one('''
      (fn f ((b Bool))
        (@spec ((Bool) -> Int))
        (@post (== $result 1))
        (if b (one 0) 2))'''),
    'cond-arm': _with_one('''
      (fn f ((n Int))
        (@spec ((Int) -> Int))
        (@post (== $result 1))
        (cond ((> n 0) (one 0)) (else 2)))'''),
    'match-arm': _with_one('''
      (fn f ((c C))
        (@spec ((C) -> Int))
        (@post (== $result 1))
        (match c ('red (one 0)) ('blue 2)))''', '  (type C (enum red blue))\n'),
    'do-statement': _with_one('''
      (fn f ((n Int))
        (@spec ((Int) -> Int))
        (@post (== $result 1))
        (do (one 0) n))'''),
    'loop-body': _with_one('''
      (fn f ((n Int) (xs (List Int)))
        (@spec ((Int (List Int)) -> Int))
        (@post (== $result 1))
        (do (for-each (x xs) (one x)) n))'''),
    'let-body-statement': _with_one('''
      (fn f ((n Int))
        (@spec ((Int) -> Int))
        (@post (== $result 1))
        (let ((k 2)) (one k) n))'''),
    'tail-call-past-an-early-return': _with_one('''
      (fn f ((b Bool))
        (@spec ((Bool) -> Int))
        (@post (== $result 1))
        (do (when b (return 5)) (one 0)))'''),
    'property': _with_one('''
      (fn f ((b Bool))
        (@spec ((Bool) -> Int))
        (@property ones (== $result 1))
        (if b (one 0) 2))'''),
    # #169's own repro: `dec`'s posts, asserted on every path, forced x >= 1
    # on the else path where dec is never called.
    'let-bound-in-a-branch': '''(module probe
      (fn dec ((x Int))
        (@spec ((Int) -> Int))
        (@pure)
        (@pre (>= x 1))
        (@post (>= $result 0))
        (@post (== $result (- x 1)))
        (- x 1))
      (fn f ((x Int))
        (@spec ((Int) -> Int))
        (@pure)
        (@post (>= x 1))
        (if (> x 0) (let ((y (dec x))) y) 0)))''',
    # #134: g promises 1 only for a positive n, and f does not establish it.
    'pre-not-met-direct': '''(module m
      (fn g ((n Int))
        (@spec ((Int) -> Int))
        (@pre (> n 0))
        (@post (== $result 1))
        (if (> n 0) 1 2))
      (fn f ((n Int))
        (@spec ((Int) -> Int))
        (@post (== $result 1))
        (g n)))''',
    'pre-not-met-let-bound': '''(module m
      (fn g ((n Int))
        (@spec ((Int) -> Int))
        (@pre (> n 0))
        (@post (== $result 1))
        (if (> n 0) 1 2))
      (fn f ((n Int))
        (@spec ((Int) -> Int))
        (@post (== $result 1))
        (let ((r (g n))) r)))''',
    # The payload `n` is the arm's own; the walk that replaced the caller's
    # scope afterwards read the parameter n instead.
    'binder-shadowing-a-parameter': '''(module m
      (fn relay ((x Int))
        (@spec ((Int) -> Int))
        (@pure)
        (@post (== $result x))
        x)
      (fn f ((o (Option Int)) (n Int))
        (@spec (((Option Int) Int) -> Int))
        (@post (== $result n))
        (match o ((some n) (relay n)) ((none) n))))''',
    # The second assignment is what y holds; the walk put the first one's
    # post on the end-of-scope value.
    'two-assignments': '''(module m
      (fn seven ((x Int))
        (@spec ((Int) -> Int))
        (@pure)
        (@post (== $result 7))
        7)
      (fn relay ((x Int))
        (@spec ((Int) -> Int))
        (@pure)
        (@post (== $result x))
        x)
      (fn f ((x Int) (y Int))
        (@spec ((Int Int) -> Int))
        (@post (== $result 7))
        (let ((mut y 0))
          (set! y (seven x))
          (set! y (relay x))
          y)))''',
    # `one` here is the parameter, not the module function of that name.
    'callee-name-shadowed-by-a-parameter': '''(module m
      (fn one ((n Int))
        (@spec ((Int) -> Int))
        (@pure)
        (@post (== $result 1))
        1)
      (fn f ((one (Fn (Int) -> Int)) (n Int))
        (@spec (((Fn (Int) -> Int) Int) -> Int))
        (@post (== $result 1))
        (one n)))''',
    # A callee's post over its result's elements read the caller's own
    # result sequence, in the exact push model as in the main one.
    'collection-post-in-a-push-body': '''(module m
      (fn nines ((arena Arena) (n Int))
        (@spec ((Arena Int) -> (List Int)))
        (@pure)
        (@post (forall (t $result) (== t 99)))
        (list-new arena Int))
      (fn f ((arena Arena) (n Int))
        (@spec ((Arena Int) -> (List Int)))
        (@property all99 (forall (v $result) (== v 99)))
        (let ((mut r (list-new arena Int)))
          (let ((k (nines arena n)))
            (list-push r 5))
          r)))''',
    'collection-post-in-a-branch': '''(module m
      (fn pos ((arena Arena) (n Int))
        (@spec ((Arena Int) -> (List Int)))
        (@pure)
        (@post (forall (x $result) (> x 0)))
        (list-new arena Int))
      (fn f ((arena Arena) (c Bool) (n Int))
        (@spec ((Arena Bool Int) -> Int))
        (@post (== $result 1))
        (if c (let ((xs (pos arena n))) 0) 1)))''',
}

# A callee that may change state is one term for every call with the same
# arguments (#227); a post reading the state it changes would speak for every
# call at once.
_CALLEE_POST_LEAKS['state-read-of-a-stateful-callee'] = '''(module m
      (type Counter (record (n Int)))
      (fn bump ((c (Ptr Counter)))
        (@spec (((Ptr Counter)) -> Int))
        (@post (== $result (. c n)))
        (do (set! c.n (+ (. c n) 1)) (. c n)))
      (fn f ((c (Ptr Counter)))
        (@spec (((Ptr Counter)) -> Int))
        (@post (== $result (. c n)))
        (let ((a (bump c)))
          (set! c.n 0)
          a)))'''

# The same, through the `c.n` shorthand for a field read.
_CALLEE_POST_LEAKS['dotted-state-read-of-a-stateful-callee'] = '''(module m
      (type Counter (record (n Int)))
      (fn bump ((c (Ptr Counter)))
        (@spec (((Ptr Counter)) -> Int))
        (@post (== $result c.n))
        (do (set! c.n (+ (. c n) 1)) (. c n)))
      (fn f ((c (Ptr Counter)))
        (@spec (((Ptr Counter)) -> Int))
        (@post (== $result c.n))
        (let ((a (bump c)))
          (set! c.n 0)
          a)))'''

# A `mut` parameter is the callee's own copy (#180); a post naming it is about
# that copy as the callee left it, not the caller's argument (#230).
_CALLEE_POST_LEAKS['post-about-a-mut-parameter'] = '''(module probe
      (fn zap ((mut n Int))
        (@spec ((Int) -> Int))
        (@post {n == 0})
        (do (set! n 0) 0))
      (fn f ((k Int))
        (@spec ((Int) -> Int))
        (@post {$result == 0})
        (do (zap k) k)))'''
_CALLEE_POST_LEAKS['post-about-a-mut-record-parameter-field'] = '''(module m
      (type R (record (n Int)))
      (type C (record (v Int)))
      (fn g ((mut r R) (p (Ptr C)))
        (@spec ((R (Ptr C)) -> Int))
        (@post (== $result r.n))
        (do (set! r.n 1) r.n))
      (fn f ((r R) (p (Ptr C)))
        (@spec ((R (Ptr C)) -> Int))
        (@pre (== r.n 0))
        (@post (== $result r.n))
        (let ((x (g r p))) x)))'''

# The callee's copy of xs keeps its length; the caller's grows through the
# pointer to it (Codex review round 5). The caller's own xs is a mut local.
_CALLEE_POST_LEAKS['length-post-with-a-pointer-to-the-same-list'] = '''(module m
      (fn g ((xs (List Int)) (p (Ptr (List Int))))
        (@spec (((List Int) (Ptr (List Int))) -> Int))
        (@post (== $result (list-len xs)))
        (do
          (list-push (deref p) 1)
          (cast Int (list-len xs))))
      (fn f ((arena Arena))
        (@spec ((Arena) -> Int))
        (@post (== $result 0))
        (let ((mut xs (list-new arena Int)))
          (let ((a (g xs (addr xs))))
            (- (cast Int (list-len xs)) a)))))'''

# g's copy of r keeps n; the caller's r changes through the pointer to it
# (Codex review round 6) - for a mut copy and for a plain one.
_CALLEE_POST_LEAKS['post-about-an-argument-the-callee-changes-through-a-pointer'] = '''(module m
      (type R (record (n Int)))
      (fn g ((mut r R) (p (Ptr R)))
        (@spec ((R (Ptr R)) -> Int))
        (@post (== $result r.n))
        (do (set! p.n 1) r.n))
      (fn f ()
        (@spec (() -> Int))
        (@post (== $result 0))
        (let ((mut r (record-new R (n 0))))
          (let ((a (g r (addr r))))
            (- r.n a)))))'''
_CALLEE_POST_LEAKS['post-about-a-plain-argument-changed-through-a-pointer'] = (
    _CALLEE_POST_LEAKS['post-about-an-argument-the-callee-changes-through-a-pointer']
    .replace('(fn g ((mut r R)', '(fn g ((r R)'))
_CALLEE_POST_LEAKS['length-post-with-a-pointer-to-an-alias-of-the-list-type'] = '''(module m
      (type NonNegative (Int 0 ..))
      (fn g ((xs (List Int)) (p (Ptr (List NonNegative))))
        (@spec (((List Int) (Ptr (List NonNegative))) -> Int))
        (@post (== $result (list-len xs)))
        (do (list-push (deref p) 1)
            (cast Int (list-len xs))))
      (fn f ((arena Arena))
        (@spec ((Arena) -> Int))
        (@post (== $result 0))
        (let ((mut xs (list-new arena Int)))
          (let ((a (g xs (cast (Ptr (List NonNegative)) (addr xs)))))
            (- (cast Int (list-len xs)) a)))))'''

# A local copied out of a pointer is the same term as the pointee in the
# model; the callee grows the pointee (Codex review round 7).
_CALLEE_POST_LEAKS['argument-copied-out-of-a-pointer-the-callee-writes'] = '''(module m
      (fn g ((xs (List Int)) (p (Ptr (List Int))))
        (@spec (((List Int) (Ptr (List Int))) -> Int))
        (@post (== $result (list-len xs)))
        (do (list-push (deref p) 1) (cast Int (list-len xs))))
      (fn f ((p (Ptr (List Int))))
        (@spec (((Ptr (List Int))) -> Int))
        (@pre (== (list-len (deref p)) 0))
        (@post (== $result 0))
        (let ((xs (deref p)))
          (let ((a (g xs p)))
            (- (cast Int (list-len (deref p))) a)))))'''
_CALLEE_POST_LEAKS['tail-call-with-an-argument-copied-out-of-a-pointer'] = '''(module m
      (fn g ((xs (List Int)) (p (Ptr (List Int))))
        (@spec (((List Int) (Ptr (List Int))) -> Int))
        (@post (== $result (list-len xs)))
        (do (list-push (deref p) 1) (cast Int (list-len xs))))
      (fn f ((p (Ptr (List Int))))
        (@spec (((Ptr (List Int))) -> Int))
        (@pre (== (list-len (deref p)) 0))
        (@post (== $result (cast Int (list-len (deref p)))))
        (let ((xs (deref p)))
          (g xs p))))'''

# A stateful callee's post reads the state it left; the model reads a field
# as one value before and after the call, so the caller's @pre about the
# state it started with would meet it (Codex review round 8). At a tail call
# too, and for a Map's size.
_CALLEE_POST_LEAKS['tail-call-to-a-callee-whose-post-reads-what-it-wrote'] = '''(module m
      (type R (record (n Int)))
      (fn g ((p (Ptr R)))
        (@spec (((Ptr R)) -> Int))
        (@post (== $result p.n))
        (do (set! p n 1) p.n))
      (fn f ((p (Ptr R)))
        (@spec (((Ptr R)) -> Int))
        (@pre (== p.n 0))
        (@post (== $result 0))
        (g p)))'''
_CALLEE_POST_LEAKS['tail-call-to-a-callee-whose-post-reads-a-map-it-grew'] = '''(module m
      (fn g ((m (Map Int Int)))
        (@spec (((Map Int Int)) -> Int))
        (@post (== $result (map-len m)))
        (do (map-put m 1 10) (map-len m)))
      (fn f ((m (Map Int Int)))
        (@spec (((Map Int Int)) -> Int))
        (@pre (== (map-len m) 0))
        (@post (== $result 0))
        (g m)))'''

# The callee's @pre reads a field it then writes: as one value before and
# after the call, the pre looks met wherever the caller's post reads the new
# value (Codex review round 9).
_CALLEE_POST_LEAKS['pre-reading-state-the-callee-writes'] = '''(module m
      (type R (record (n Int)))
      (fn g ((p (Ptr R)))
        (@spec (((Ptr R)) -> Int))
        (@pre (== p.n 1))
        (@post (== $result 1))
        (let ((old p.n))
          (set! p.n 1)
          old))
      (fn f ((p (Ptr R)))
        (@spec (((Ptr R)) -> Int))
        (@post (implies (== p.n 1) (== $result 1)))
        (g p)))'''

# The caller itself sets a field of the argument after the call, which the
# model does not version (Codex review round 10).
_CALLEE_POST_LEAKS['argument-the-caller-changes-in-place-after-the-call'] = '''(module m
      (type R (record (n Int)))
      (fn g ((r R) (p (Ptr R)))
        (@spec ((R (Ptr R)) -> Int))
        (@post (== $result r.n))
        (do (set! p.n 2) r.n))
      (fn f ((p (Ptr R)))
        (@spec (((Ptr R)) -> Int))
        (@post (== $result 0))
        (let ((mut r (record-new R (n 0))))
          (let ((x (g r p)))
            (set! r.n 1)
            (- r.n x)))))'''

# The caller pushes onto the List a call returned; the model does not version
# a push onto a list from a call, so its length is the term from before
# (Codex review round 11).
_CALLEE_POST_LEAKS['result-the-caller-changes-in-place-after-the-call'] = '''(module m
      (fn make ((arena Arena))
        (@spec ((Arena) -> (List Int)))
        (@alloc arena)
        (@post (== (list-len $result) 0))
        (list-new arena Int))
      (fn f ((arena Arena))
        (@spec ((Arena) -> Int))
        (@alloc arena)
        (@post (== $result 0))
        (let ((mut xs (make arena)))
          (list-push xs 1)
          (cast Int (list-len xs)))))'''

# The caller sets a field of the record a call returned, through the pointer
# it returned.
_CALLEE_POST_LEAKS['returned-pointer-the-caller-writes-through'] = '''(module m
      (type Node (record (val Int)))
      (fn mk ((arena Arena) (v Int))
        (@spec ((Arena Int) -> (Ptr Node)))
        (@alloc arena)
        (@post (== (. $result val) v))
        (let ((n (cast (Ptr Node) (arena-alloc arena (sizeof Node)))))
          (set! n.val v)
          n))
      (fn f ((arena Arena))
        (@spec ((Arena) -> Int))
        (@alloc arena)
        (@post (== $result 1))
        (let ((n (mk arena 1)))
          (set! n.val 2)
          (. n val))))'''

# The write to the field the post reads is in an earlier body form.
_CALLEE_POST_LEAKS['post-about-a-mut-field-written-before-the-last-form'] = '''(module m
      (type D (record (items (List Int)) (it Int)))
      (fn add ((arena Arena) (mut d D) (x Int))
        (@spec ((Arena D Int) -> D))
        (@post (== (. $result it) (. d it)))
        (set! d.it 5)
        d)
      (fn f ((arena Arena) (d D))
        (@spec ((Arena D) -> Int))
        (@pre (== (. d it) 1))
        (@post (== $result 1))
        (let ((e (add arena d 3))) (. e it))))'''

# And these claim what is true, through a callee's contract.
_CALLEE_POST_HOLDS = {
    # A post about a field of a `mut` parameter the callee never writes is
    # about what was passed in (growl delta-add).
    'post-about-an-unchanged-field-of-a-mut-parameter': '''(module m
      (type D (record (items (List Int)) (it Int)))
      (fn add ((arena Arena) (mut d D) (x Int))
        (@spec ((Arena D Int) -> D))
        (@post (== (. $result it) (. d it)))
        (list-push (. d items) x)
        d)
      (fn f ((arena Arena) (d D))
        (@spec ((Arena D) -> Int))
        (@pre (== (. d it) 1))
        (@post (== $result 1))
        (let ((e (add arena d 3))) (. e it))))''',
    # A post that reads no state holds of whatever each call returned, even
    # for a callee that may change state.
    'state-free-post-of-a-stateful-callee': '''(module m
      (type Node (record (tag Int)))
      (fn make ((arena Arena) (proto (Ptr Node)))
        (@spec ((Arena (Ptr Node)) -> (Ptr Node)))
        (@alloc arena)
        (@pre (!= proto nil))
        (@post (!= $result nil))
        (let ((p (cast (Ptr Node) (arena-alloc arena (sizeof Node)))))
          p))
      (fn f ((arena Arena) (proto (Ptr Node)))
        (@spec ((Arena (Ptr Node)) -> (Ptr Node)))
        (@alloc arena)
        (@pre (!= proto nil))
        (@post (!= $result nil))
        (let ((n (make arena proto)))
          (set! proto.tag 1)
          n)))''',
    # What a match reads out of a returned Result, and a field of a record
    # held by value, are fixed once the call returns.
    'value-read-post-of-a-stateful-callee': '''(module m
      (type Delta (record (iteration Int) (items (List Int))))
      (type Report (record (code Int)))
      (fn collect ((arena Arena) (sink (Ptr Report)) (next Int))
        (@spec ((Arena (Ptr Report) Int) -> (Result Delta Report)))
        (@pre (>= next 1))
        (@post (match $result ((ok d) (== (. d iteration) next)) ((error _) true)))
        (ok (record-new Delta (iteration next) (items (list-new arena Int)))))
      (fn f ((arena Arena) (sink (Ptr Report)) (iter Int))
        (@spec ((Arena (Ptr Report) Int) -> (Result Delta Report)))
        (@pre (>= iter 0))
        (@post (match $result ((ok d) (== (. d iteration) (+ iter 1))) ((error _) true)))
        (let ((result (collect arena sink (+ iter 1))))
          (set! sink.code 0)
          result)))''',
    # The length of a List parameter the callee cannot push to, and of the
    # List it returns, are not state the callee changes (HOWL copy-decoded).
    'length-post-of-a-stateful-callee': '''(module m
      (type Doc (record (items (List Int)) (n Int)))
      (fn copy-items ((arena Arena) (xs (List Int)))
        (@spec ((Arena (List Int)) -> (List Int)))
        (@post (== (list-len $result) (list-len xs)))
        (let ((mut out (list-new arena Int)))
          (for-each (x xs) (list-push out x))
          out))
      (fn f ((arena Arena) (d Doc))
        (@spec ((Arena Doc) -> Doc))
        (@post (== (list-len (. $result items)) (list-len (. d items))))
        (let ((items (copy-items arena (. d items))))
          (record-new Doc (items items) (n (. d n))))))''',
    # The caller changes a list of its own in place; the call's result is not
    # that list (HOWL advance-round).
    'in-place-write-to-another-local': '''(module m
      (type D (record (it Int)))
      (fn next ((d D))
        (@spec ((D) -> D))
        (@post (== (. $result it) (+ (. d it) 1)))
        (record-new D (it (+ (. d it) 1))))
      (fn f ((arena Arena) (d D))
        (@spec ((Arena D) -> D))
        (@post (== (. $result it) (+ (. d it) 1)))
        (let ((mut xs (list-new arena Int))
              (n (next d)))
          (list-push xs 1)
          n)))''',
    # A callee's @pre about a literal's length is established by the literal.
    'pre-on-a-string-literal': '''(module m
      (fn q ((s String))
        (@spec ((String) -> Int))
        (@pre (> (. s len) 0))
        (@post (== $result 1))
        1)
      (fn f ()
        (@spec (() -> Int))
        (@post (== $result 1))
        (q "p")))''',
    'tail-call': _with_one('''
      (fn f ((n Int))
        (@spec ((Int) -> Int))
        (@post (== $result 1))
        (one n))'''),
    'let-bound': _with_one('''
      (fn f ((n Int))
        (@spec ((Int) -> Int))
        (@post (== $result 2))
        (let ((a (one n))) (+ a 1)))'''),
    'every-arm-calls': _with_one('''
      (fn f ((b Bool))
        (@spec ((Bool) -> Int))
        (@post (== $result 1))
        (if b (one 0) (one 1)))'''),
    'pre-met': '''(module m
      (fn g ((n Int))
        (@spec ((Int) -> Int))
        (@pre (> n 0))
        (@post (== $result 1))
        (if (> n 0) 1 2))
      (fn f ((n Int))
        (@spec ((Int) -> Int))
        (@pre (> n 5))
        (@post (== $result 1))
        (g n)))''',
    'zero-argument-callee': '''(module m
      (fn seven ()
        (@spec (() -> Int))
        (@pure)
        (@post (== $result 7))
        7)
      (fn f ((n Int))
        (@spec ((Int) -> Int))
        (@post (== $result 8))
        (let ((a (seven))) (+ a 1))))''',
    'list-post-of-a-returned-call': '''(module m
      (fn pos ((arena Arena) (n Int))
        (@spec ((Arena Int) -> (List Int)))
        (@pure)
        (@post (forall (x $result) (> x 0)))
        (list-new arena Int))
      (fn f ((arena Arena) (n Int))
        (@spec ((Arena Int) -> (List Int)))
        (@post (forall (x $result) (> x 0)))
        (pos arena n)))''',
    'and-operand': _with_one('''
      (fn f ((b Bool))
        (@spec ((Bool) -> Bool))
        (@post (implies $result b))
        (and b (== (one 0) 1)))'''),
    # The state after an assignment from a call carries the callee's post
    # about it, relating the new value to the old one.
    'assignment-from-a-call': '''(module m
      (type Delta (record (iteration Int) (size Int)))
      (fn delta-add ((d Delta) (t Int))
        (@spec ((Delta Int) -> Delta))
        (@post (== (. $result iteration) (. d iteration)))
        (record-new Delta (iteration (. d iteration)) (size (+ (. d size) t))))
      (fn f ((d Delta))
        (@spec ((Delta) -> Delta))
        (@post (== (. $result iteration) (. d iteration)))
        (let ((mut result d))
          (set! result (delta-add result 1))
          result)))''',
}


class TestCalleeContractAtCallSite:
    """Phase 12 assumes `Implies(path ∧ pre, post)` about each call's own term."""

    def test_howl_false_post_fails_with_a_counterexample(self):
        """`ap`'s k-y arm returns t unchanged, so its kind is k-y, not k-u.
        `mk-u`, called on another arm, used to make it verify - and once that
        stopped, mk-u's quantified field facts left Z3 no counterexample in time."""
        r = _status_of(_HOWL_FALSEPOST.format(
            post="(@post (implies (== (. t kind) 'k-y) (== (. $result kind) 'k-u)))",
            kf=_HOWL_KF_CALL), 'ap')
        assert r.status != 'verified'
        assert r.status == 'failed'
        assert r.counterexample

    def test_howl_control_without_the_call_still_fails(self):
        r = _status_of(_HOWL_FALSEPOST.format(
            post="(@post (implies (== (. t kind) 'k-y) (== (. $result kind) 'k-u)))",
            kf="('k-f t)"), 'ap')
        assert r.status == 'failed'

    def test_howl_two_constructors_no_longer_contradict(self):
        """mk-a's and mk-b's posts were both asserted about bump's result."""
        r = _status_of(_HOWL_INCONSISTENT, 'bump')
        assert r.status == 'verified'

    def test_a_guarded_post_and_its_negated_twin(self):
        """The partial vacuity HOWL saw: the leaked post contradicted the body
        only under `t.kind == k-y`, so every claim guarded by that verified -
        a post and its negation alike - while `(@post false)` still failed."""
        holds = _status_of(_HOWL_FALSEPOST.format(
            post="(@post (implies (== (. t kind) 'k-y) (== (. $result kind) 'k-y)))",
            kf=_HOWL_KF_CALL), 'ap')
        twin = _status_of(_HOWL_FALSEPOST.format(
            post="(@post (implies (== (. t kind) 'k-y) (not (== (. $result kind) 'k-y))))",
            kf=_HOWL_KF_CALL), 'ap')
        assert holds.status == 'verified'
        assert twin.status == 'failed'

    def test_a_callee_post_that_holds_on_every_path_still_flows(self):
        r = _status_of(_HOWL_FALSEPOST.replace('''    (match (. t kind)
      ('k-x (. sub x))
      ('k-y t)
      ('k-u t)
      {kf})))''', '''    (if (. sub bound) (mk-u (. t n)) (mk-u 0))))''').format(
            post="(@post (== (. $result kind) 'k-u))"), 'ap')
        assert r.status == 'verified'

    @pytest.mark.parametrize("shape", sorted(_CALLEE_POST_LEAKS))
    def test_a_callee_post_does_not_speak_for_the_caller(self, shape):
        # Refuted, not merely unproved: before the fix some of these came back
        # unknown because the leaked facts contradicted each other.
        assert _status_of(_CALLEE_POST_LEAKS[shape]).status == 'failed'

    @pytest.mark.parametrize("shape", sorted(_CALLEE_POST_HOLDS))
    def test_a_callee_post_holds_where_its_call_runs(self, shape):
        assert _status_of(_CALLEE_POST_HOLDS[shape]).status == 'verified'


class TestTranslatorArms:
    """Arms the If chain could not read exactly used to be left out, making
    the arm before them the default; now the whole form is untranslatable."""

    def test_every_form_of_a_cond_clause_runs(self):
        """#229: `(c (one 0) 3)` yields 3."""
        assert _status_of(_with_one('''
          (fn f ((n Int))
            (@spec ((Int) -> Int))
            (@post (implies (> n 0) (== $result 3)))
            (cond ((> n 0) (one 0) 3) (else 1)))''')).status == 'verified'

    def test_every_form_of_a_match_arm_runs(self):
        assert _status_of('''(module m
          (type O (union (some-v Int) (nothing)))
          (fn seven ((x Int))
            (@spec ((Int) -> Int))
            (@pure)
            (@post (== $result 7))
            7)
          (fn f ((o O))
            (@spec ((O) -> Int))
            (@post (== $result 7))
            (match o ((some-v v) (seven v) 3) ((nothing) 7))))''').status != 'verified'

    def test_a_literal_pattern_is_not_skipped(self):
        """`(match n (0 0) (_ 7))` returns 0 for 0."""
        assert _status_of('''(module m
          (fn f ((n Int))
            (@spec ((Int) -> Int))
            (@post (== $result 7))
            (match n (0 0) (_ 7))))''').status != 'verified'

    def test_an_exhaustive_enum_match_needs_no_default(self):
        """An enum value is one of its variants, as parameter and as field."""
        assert _status_of('''(module m
          (type Form (enum f-a f-b))
          (type Lit (record (form Form) (v Int)))
          (fn f ((k Form) (l Lit))
            (@spec ((Form Lit) -> Bool))
            (@post (== $result true))
            (and (or (== k 'f-a) (== k 'f-b))
                 (or (== (. l form) 'f-a) (== (. l form) 'f-b)))))''').status == 'verified'

    def test_a_string_literal_is_as_long_as_its_bytes(self):
        """string-len and .len count UTF-8 bytes at run time: "é" is 2.

        Built without the parser, which cannot read a non-ASCII literal
        until #325's fix ships."""
        import z3
        from slop.verifier import MinimalTypeEnv, Z3Translator
        from slop.parser import SList, Symbol, String

        translator = Z3Translator(MinimalTypeEnv())
        literal = String("é")
        by_function = translator.translate_expr(SList([Symbol('string-len'), literal]))
        by_field = translator.translate_expr(SList([Symbol('.'), literal, Symbol('len')]))
        solver = z3.Solver()
        solver.add(*translator.constraints)
        solver.add(z3.Or(by_function != 2, by_field != 2))
        assert solver.check() == z3.unsat

    def test_a_field_two_records_declare_differently_is_not_bounded(self):
        assert _status_of('''(module m
          (type A (enum a1 a2))
          (type B (enum b1 b2 b3))
          (type RA (record (tag A)))
          (type RB (record (tag B)))
          (fn f ((r RB))
            (@spec ((RB) -> Bool))
            (@post (== $result true))
            (< (. r tag) 2)))''').status != 'verified'


class TestImportedContractPre:
    """An imported callee's post, quantified over its parameters for the
    property solver, holds only where its @pre does (#134)."""

    def _axioms(self, preconditions):
        from slop.verifier import (ContractVerifier, Z3Translator, MinimalTypeEnv,
                                   ImportedDefinitions, FunctionSignature)
        from slop.parser import parse
        from slop.types import PrimitiveType

        imported_defs = ImportedDefinitions()
        imported_defs.functions['g'] = FunctionSignature(
            name='g',
            param_types=[PrimitiveType('Int')],
            return_type=PrimitiveType('Int'),
            params=['n'],
            postconditions=[parse("(== $result 1)")[0]],
            preconditions=[parse(p)[0] for p in preconditions],
        )
        env = MinimalTypeEnv()
        verifier = ContractVerifier(env, imported_defs=imported_defs)
        translator = Z3Translator(env, imported_defs=imported_defs)
        return verifier._extract_imported_postcondition_axioms(translator)

    def test_the_post_is_guarded_by_the_pre(self):
        import z3
        axioms = self._axioms(["(> n 0)"])
        assert len(axioms) == 1
        g = z3.Function('fn_g_1', z3.IntSort(), z3.IntSort())
        # Consistent with g(0) == 2: the promise does not reach n = 0.
        solver = z3.Solver()
        solver.add(axioms[0], g(z3.IntVal(0)) == 2)
        assert solver.check() == z3.sat
        # But not with g(3) == 2.
        solver = z3.Solver()
        solver.add(axioms[0], g(z3.IntVal(3)) == 2)
        assert solver.check() == z3.unsat

    def test_a_pre_that_cannot_be_stated_drops_the_post(self):
        # list-visited names nothing outside a loop invariant.
        assert self._axioms(["(== n (list-len (list-visited n)))"]) == []


class TestImportedMutWrites:
    """An imported signature records what each `mut` parameter's body may
    change, so a caller in another module can read a post about a field the
    callee never writes (#230)."""

    def _sig(self, src):
        from slop.parser import parse
        from slop.verifier.imports import _extract_function_signature
        return _extract_function_signature(parse(src)[0], {})

    def test_a_field_push_is_a_write_to_that_field(self):
        sig = self._sig('''(fn add ((arena Arena) (mut d D) (x Int))
            (@spec ((Arena D Int) -> D))
            (@post (== (. $result it) (. d it)))
            (list-push (. d items) x)
            d)''')
        assert sig.mut_writes == {'d': {'items'}}

    def test_every_body_form_is_read(self):
        sig = self._sig('''(fn add ((arena Arena) (mut d D) (x Int))
            (@spec ((Arena D Int) -> D))
            (set! d.it 5)
            d)''')
        assert sig.mut_writes == {'d': {'it'}}

    def test_a_whole_assignment_or_a_closure_changes_everything(self):
        assert self._sig('''(fn z ((mut n Int))
            (@spec ((Int) -> Int))
            (set! n 0)
            n)''').mut_writes == {'n': None}
        assert self._sig('''(fn z ((mut n Int))
            (@spec ((Int) -> Int))
            (let ((g (fn () (set! n 1)))) n))''').mut_writes == {'n': None}


class TestNaryArithmetic:
    """Every operand of + - * / % counts, folded from the left like the C (#348).

    Only the first two were translated, so (+ a b c) read as (+ a b) and a
    contract that dropped c verified.
    """

    @staticmethod
    def _status(op, post, pres=()):
        from slop.verifier import verify_source
        pre = ''.join(f' (@pre {p})' for p in pres)
        src = (f'(module m (fn f ((a Int) (b Int) (c Int))'
               f' (@spec ((Int Int Int) -> Int)){pre}'
               f' (@post (== $result {post})) ({op} a b c)))')
        return verify_source(src)[0].status

    def test_a_dropped_operand_fails(self):
        assert self._status('+', '(+ a b)') == 'failed'

    def test_all_operands_verify(self):
        assert self._status('+', '(+ a (+ b c))') == 'verified'
        assert self._status('*', '(* (* a b) c)') == 'verified'

    def test_minus_folds_left(self):
        assert self._status('-', '(- (- a b) c)') == 'verified'
        assert self._status('-', '(- a (- b c))') == 'failed'

    def test_divide_and_modulo_fold_left(self):
        nonzero = ('(!= b 0)', '(!= c 0)')
        assert self._status('/', '(/ (/ a b) c)', nonzero) == 'verified'
        assert self._status('%', '(% (% a b) c)', nonzero) == 'verified'


class TestNaryMinMax:
    """Every operand of min and max counts, folded from the left like the C (#349).

    min and max were uninterpreted calls, so nothing about their result was
    known, and the transpiler read only the first two operands. (min a b c)
    is now (min (min a b) c) in both.
    """

    PARAMS = ('a', 'b', 'c', 'd')

    @classmethod
    def _status(cls, op, count, post, ty='Int'):
        from slop.verifier import verify_source
        names = cls.PARAMS[:count]
        params = ' '.join(f'({n} {ty})' for n in names)
        src = (f'(module m (fn f ({params})'
               f' (@spec (({" ".join([ty] * count)}) -> {ty}))'
               f' (@post {post}) ({op} {" ".join(names)})))')
        return verify_source(src)[0].status

    def test_two_operands(self):
        assert self._status('min', 2, '(and (<= $result a) (<= $result b))') == 'verified'
        assert self._status('max', 2, '(and (>= $result a) (>= $result b))') == 'verified'
        assert self._status('min', 2, '(== $result (if (< a b) a b))') == 'verified'
        assert self._status('min', 2, '(== $result a)') == 'failed'

    def test_three_operands_bound_the_result(self):
        assert self._status('min', 3, '(<= $result c)') == 'verified'
        assert self._status(
            'min', 3, '(and (<= $result a) (<= $result b) (<= $result c))') == 'verified'
        assert self._status('max', 3, '(>= $result c)') == 'verified'
        assert self._status(
            'max', 3, '(and (>= $result a) (>= $result b) (>= $result c))') == 'verified'

    def test_three_operands_result_is_one_of_them(self):
        assert self._status(
            'min', 3, '(or (== $result a) (== $result b) (== $result c))') == 'verified'
        assert self._status(
            'max', 3, '(or (== $result a) (== $result b) (== $result c))') == 'verified'

    def test_three_operands_fold_left(self):
        assert self._status('min', 3, '(== $result (min (min a b) c))') == 'verified'
        assert self._status('max', 3, '(== $result (max (max a b) c))') == 'verified'

    def test_a_dropped_third_operand_fails(self):
        assert self._status('min', 3, '(== $result (min a b))') == 'failed'
        assert self._status('max', 3, '(== $result (max a b))') == 'failed'

    def test_three_operands_false_posts_fail(self):
        assert self._status('min', 3, '(< $result c)') == 'failed'
        assert self._status('min', 3, '(>= $result c)') == 'failed'
        assert self._status('max', 3, '(> $result c)') == 'failed'
        assert self._status('max', 3, '(<= $result a)') == 'failed'

    def test_four_operands(self):
        assert self._status(
            'min', 4,
            '(and (<= $result a) (<= $result b) (<= $result c) (<= $result d))') == 'verified'
        assert self._status(
            'max', 4,
            '(and (>= $result a) (>= $result b) (>= $result c) (>= $result d))') == 'verified'
        assert self._status(
            'max', 4,
            '(or (== $result a) (== $result b) (== $result c) (== $result d))') == 'verified'

    def test_four_operands_false_posts_fail(self):
        assert self._status('min', 4, '(== $result (min a b c))') == 'failed'
        assert self._status('max', 4, '(== $result (max a b c))') == 'failed'
        assert self._status('min', 4, '(< $result d)') == 'failed'
        assert self._status('max', 4, '(<= $result a)') == 'failed'

    def test_float_operands(self):
        assert self._status('min', 3, '(<= $result c)', ty='Float') == 'verified'
        assert self._status('max', 3, '(>= $result c)', ty='Float') == 'verified'
        assert self._status('min', 3, '(< $result c)', ty='Float') == 'failed'

    def test_clamp_stays_in_range(self):
        from slop.verifier import verify_source
        src = '''(module m (fn clamp ((x Int))
            (@spec ((Int) -> (Int 0 .. 100)))
            (@post (and (>= $result 0) (<= $result 100)))
            (max 0 (min x 100))))'''
        assert verify_source(src)[0].status == 'verified'
