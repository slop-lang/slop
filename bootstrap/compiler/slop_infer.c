#include "../runtime/slop_runtime.h"
#include "slop_infer.h"

uint8_t infer_string_contains_char(slop_string s, int64_t c);
int64_t infer_string_index_of(slop_string s, int64_t c);
slop_string infer_string_substring(slop_arena* arena, slop_string s, int64_t start, int64_t end);
uint8_t infer_is_qualified_threading_builtin(slop_string op);
uint8_t infer_is_bare_threading_builtin(slop_string op);
uint8_t infer_is_threading_module(slop_string mod_name);
uint8_t infer_is_send_op(slop_string op);
uint8_t infer_is_recv_op(slop_string op);
uint8_t infer_is_spawn_op(slop_string op);
uint8_t infer_is_join_op(slop_string op);
uint8_t infer_is_chan_buffered_op(slop_string op);
uint8_t infer_is_chan_op(slop_string op);
types_ResolvedType* infer_infer_threading_builtin(type_env_TypeEnv* env, slop_string op, types_SExpr* expr, slop_list_types_SExpr_ptr items, int64_t len, int64_t line, int64_t col);
uint8_t infer_has_type_params(types_FnSignature* sig);
slop_option_types_ResolvedType_ptr infer_find_binding(slop_list_string bind_names, slop_list_types_ResolvedType_ptr bind_types, slop_string name);
void infer_unify_types(slop_arena* arena, types_ResolvedType* formal, types_ResolvedType* actual, slop_list_string* bind_names, slop_list_types_ResolvedType_ptr* bind_types);
types_ResolvedType* infer_substitute_type_vars(slop_arena* arena, types_ResolvedType* t, slop_list_string bind_names, slop_list_types_ResolvedType_ptr bind_types);
types_ResolvedType* infer_infer_generic_call(type_env_TypeEnv* env, types_FnSignature* sig, types_SExpr* expr, int64_t line, int64_t col);
uint8_t infer_is_unwrappable_container(types_ResolvedType* t);
uint8_t infer_container_inners_equal(types_ResolvedType* a, types_ResolvedType* b);
uint8_t infer_is_map_like(types_ResolvedType* t);
uint8_t infer_map_types_equal(types_ResolvedType* a, types_ResolvedType* b, int64_t depth);
uint8_t infer_map_inner_equal(slop_option_types_ResolvedType_ptr a, slop_option_types_ResolvedType_ptr b, int64_t depth);
uint8_t infer_types_equal(types_ResolvedType* a, types_ResolvedType* b);
uint8_t infer_types_module_conflict(types_ResolvedType* a, types_ResolvedType* b);
uint8_t infer_inner_module_conflict(slop_option_types_ResolvedType_ptr a, slop_option_types_ResolvedType_ptr b);
uint8_t infer_pointees_module_conflict(types_ResolvedType* a, types_ResolvedType* b);
uint8_t infer_result_inners_module_conflict(types_ResolvedType* a, types_ResolvedType* b);
slop_string infer_type_display_name(slop_arena* arena, types_ResolvedType* t, types_ResolvedType* other);
uint8_t infer_types_compatible_with_range(types_ResolvedType* a, types_ResolvedType* b);
uint8_t infer_type_is_null_pointer(types_ResolvedType* t);
types_ResolvedType* infer_unify_branch_types(type_env_TypeEnv* env, types_ResolvedType* a, types_ResolvedType* b, int64_t line, int64_t col);
void infer_sexpr_set_resolved_type(types_SExpr* expr, types_ResolvedType* t);
types_ResolvedType* infer_infer_expr(type_env_TypeEnv* env, types_SExpr* expr);
types_ResolvedType* infer_infer_expr_inner(type_env_TypeEnv* env, types_SExpr* expr);
types_ResolvedType* infer_infer_list_expr(type_env_TypeEnv* env, types_SExpr* expr, types_SExprList lst);
types_ResolvedType* infer_infer_special_form(type_env_TypeEnv* env, types_SExpr* expr, types_SExprList lst, slop_string op);
void infer_check_fn_call_args(type_env_TypeEnv* env, types_FnSignature* sig, types_SExpr* expr, int64_t line, int64_t col);
void infer_check_single_arg(type_env_TypeEnv* env, types_FnSignature* sig, types_SExpr* expr, int64_t arg_idx, int64_t line, int64_t col);
slop_option_types_ResolvedType_ptr infer_env_lookup_callable(type_env_TypeEnv* env, slop_string name);
uint8_t infer_env_has_local_or_constant(type_env_TypeEnv* env, slop_string name);
uint8_t infer_types_incompatible(types_ResolvedType* expected, types_ResolvedType* actual);
uint8_t infer_is_integer_like(types_ResolvedType* t);
void infer_report_operand_mismatch(type_env_TypeEnv* env, slop_string op, slop_string what, slop_string expected, slop_string actual, int64_t line, int64_t col);
void infer_check_list_operands(type_env_TypeEnv* env, slop_string op, slop_list_types_SExpr_ptr items, uint8_t has_index, int64_t line, int64_t col);
int64_t infer_float_rank(slop_string name);
types_ResolvedType* infer_arith_base_type(types_ResolvedType* t);
infer_ArithClass infer_arith_operand_class(types_ResolvedType* t);
uint8_t infer_is_bitwise_op(slop_string op);
types_ResolvedType* infer_infer_bit_not_expr(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t line, int64_t col);
types_ResolvedType* infer_list_elem_type_arg(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t idx);
void infer_check_list_literal_type(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t line, int64_t col);
types_ResolvedType* infer_infer_arith_expr(type_env_TypeEnv* env, slop_string op, slop_list_types_SExpr_ptr items, int64_t line, int64_t col);
types_ResolvedType* infer_infer_expr_quietly(type_env_TypeEnv* env, types_SExpr* expr);
types_ResolvedType* infer_resolve_type_expr_quietly(type_env_TypeEnv* env, types_SExpr* type_expr);
types_ResolvedType* infer_join_ranges(type_env_TypeEnv* env, types_ResolvedType* a, types_ResolvedType* b);
types_ResolvedType* infer_strip_value_range(type_env_TypeEnv* env, types_ResolvedType* t);
types_ResolvedType* infer_let_bound_type(type_env_TypeEnv* env, slop_string var_name, slop_option_types_SExpr_ptr type_expr, types_ResolvedType* val_type, types_SExpr* val_expr);
types_ResolvedType* infer_resolve_type_expr(type_env_TypeEnv* env, types_SExpr* type_expr);
slop_option_types_ResolvedType_ptr infer_fn_declared_return(type_env_TypeEnv* env, slop_string fn_name);
slop_option_types_ResolvedType_ptr infer_set_target_type(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t len);
void infer_check_field_narrowing(type_env_TypeEnv* env, types_ResolvedType* rec_type, slop_string field_name, types_ResolvedType* val_type, types_SExpr* val_expr);
void infer_check_union_new_type(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t line, int64_t col);
void infer_check_union_constructor(type_env_TypeEnv* env, types_ResolvedType* the_type, types_SExpr* expr, slop_list_types_SExpr_ptr items, int64_t len);
void infer_check_constructor_args(type_env_TypeEnv* env, types_ResolvedType* the_type, slop_list_types_SExpr_ptr items, int64_t len);
void infer_check_map_put(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t len);
uint8_t infer_is_assignable_list_target(types_SExpr* expr);
void infer_check_list_target(type_env_TypeEnv* env, slop_string op, types_SExpr* expr, int64_t line, int64_t col);
infer_StepKind infer_mutation_step_kind(types_ResolvedType* t);
infer_MutPath infer_mutation_path_root(type_env_TypeEnv* env, slop_string name);
infer_MutPath infer_mutation_path_field(infer_MutPath base, slop_string field);
infer_MutPath infer_mutation_path(type_env_TypeEnv* env, types_SExpr* expr);
uint8_t infer_mutation_forbidden(type_env_VarBinding b, infer_MutPath path, types_MutationKind kind);
void infer_check_mutation(type_env_TypeEnv* env, types_SExpr* target, infer_MutPath path, types_MutationKind kind);
void infer_check_param_mode(type_env_TypeEnv* env, slop_string mode, slop_string name, types_ResolvedType* param_type, types_SExpr* at);
uint8_t infer_is_container_param_type(types_ResolvedType* t);
void infer_check_set_target(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t len);
void infer_check_set_field_name(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t len, int64_t line, int64_t col);
void infer_check_len_operand(type_env_TypeEnv* env, slop_string op, slop_string expected, slop_list_types_SExpr_ptr items, int64_t line, int64_t col);
void infer_check_builtin_args(type_env_TypeEnv* env, slop_string op, int64_t expected, int64_t actual, int64_t line, int64_t col);
types_ResolvedType* infer_resolve_alias_chain(types_ResolvedType* t);
void infer_check_option_predicate_arg(type_env_TypeEnv* env, slop_string op, slop_list_types_SExpr_ptr items, int64_t len, int64_t line, int64_t col);
void infer_check_unwrap_arg(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t line, int64_t col);
void infer_infer_builtin_args(type_env_TypeEnv* env, types_SExpr* expr);
void infer_infer_builtin_args_before(type_env_TypeEnv* env, types_SExpr* expr, int64_t end);
int64_t infer_arena_option_len(type_env_TypeEnv* env, slop_string op, slop_list_types_SExpr_ptr items, int64_t base_len, int64_t line, int64_t col);
int64_t infer_literal_arena_option_at(type_env_TypeEnv* env, slop_string op, slop_list_types_SExpr_ptr items, int64_t line, int64_t col);
void infer_infer_body_exprs(type_env_TypeEnv* env, types_SExpr* expr, int64_t start_idx);
types_ResolvedType* infer_infer_field_access(type_env_TypeEnv* env, types_SExpr* expr, types_SExprList lst, int64_t line, int64_t col);
slop_option_types_ResolvedType_ptr infer_bytes_field_type(type_env_TypeEnv* env, types_ResolvedType* obj_type, slop_string field_name);
types_ResolvedType* infer_check_field_exists(type_env_TypeEnv* env, types_ResolvedType* obj_type, slop_string field_name, int64_t line, int64_t col);
types_ResolvedType* infer_infer_cond_expr(type_env_TypeEnv* env, types_SExpr* expr, types_SExprList lst);
void infer_bind_match_pattern(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, types_SExpr* pattern);
slop_string infer_match_pattern_head(types_SExpr* pattern);
uint8_t infer_is_wildcard_head(slop_string head);
uint8_t infer_pattern_item_is_literal(types_SExpr* item);
uint8_t infer_pattern_is_constrained(types_SExpr* pattern);
infer_LiteralPatternKind infer_literal_pattern_kind(types_SExpr* item);
infer_PatternValueClass infer_pattern_value_class(types_ResolvedType* t);
uint8_t infer_literal_kind_mismatch(infer_LiteralPatternKind lit, infer_PatternValueClass target);
void infer_check_literal_pattern_item(type_env_TypeEnv* env, types_SExpr* item, types_ResolvedType* value_type, slop_string variant);
void infer_check_variant_literal_kinds(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, types_SExpr* pattern);
slop_option_types_SExpr_ptr infer_match_clause_pattern(types_SExpr* clause, int64_t min_items);
void infer_check_match_literal_kinds(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, slop_list_types_SExpr_ptr items);
uint8_t infer_string_list_contains(slop_list_string names, slop_string name);
slop_list_string infer_match_expected_variants(slop_arena* arena, types_ResolvedType* scrutinee_type);
void infer_check_match_exhaustive(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, slop_list_string covered, uint8_t has_wildcard, int64_t line, int64_t col);
void infer_check_enum_pattern_form(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, types_SExpr* pattern);
types_ResolvedType* infer_infer_match_expr(type_env_TypeEnv* env, types_SExpr* expr, types_SExprList lst);
void infer_check_return_type(type_env_TypeEnv* env, types_SExpr* fn_form, slop_string fn_name, types_ResolvedType* inferred_type, int64_t fn_line, int64_t fn_col);
void infer_check_spec_return_type(type_env_TypeEnv* env, types_SExpr* spec_form, slop_string fn_name, types_ResolvedType* inferred_type, int64_t fn_line, int64_t fn_col);
void infer_check_spec_body_return(type_env_TypeEnv* env, types_SExpr* spec_body, slop_string fn_name, types_ResolvedType* inferred_type, int64_t fn_line, int64_t fn_col);
uint8_t infer_checker_is_primitive_type(slop_string name);
uint8_t infer_is_integer_type(slop_string name);
void infer_check_return_expr(type_env_TypeEnv* env, types_SExpr* ret_expr, slop_string fn_name, types_ResolvedType* inferred_type, int64_t fn_line, int64_t fn_col);
void infer_check_binding_name(type_env_TypeEnv* env, types_SExpr* form, int64_t idx, slop_string what);
void infer_bind_param_from_form(type_env_TypeEnv* env, types_SExpr* param_form);
types_ResolvedType* infer_get_param_type_from_form(type_env_TypeEnv* env, types_SExpr* param_form);
types_ResolvedType* infer_resolve_complex_type_expr(type_env_TypeEnv* env, types_SExpr* type_expr);
types_ResolvedType* infer_resolve_option_inner_type(type_env_TypeEnv* env, types_SExpr* type_expr);
types_ResolvedType* infer_infer_for_each_entries(type_env_TypeEnv* env, types_SExpr* pattern, types_SExpr* binding_form, slop_list_types_SExpr_ptr items, int64_t len);
types_ResolvedType* infer_resolve_ptr_inner_type(type_env_TypeEnv* env, types_SExpr* type_expr);
types_ResolvedType* infer_resolve_type_arg(type_env_TypeEnv* env, types_SExpr* type_expr, int64_t pos);
types_ResolvedType* infer_resolve_type_lenient(type_env_TypeEnv* env, slop_string type_name);
uint8_t infer_report_type_not_imported(type_env_TypeEnv* env, slop_string type_name, int64_t line, int64_t col);
types_ResolvedType* infer_resolve_simple_type(type_env_TypeEnv* env, slop_string type_name);
void infer_bind_let_binding(type_env_TypeEnv* env, types_SExpr* binding_form);
types_ResolvedType* infer_infer_let_expr(type_env_TypeEnv* env, types_SExpr* expr);
types_ResolvedType* infer_infer_with_arena_expr(type_env_TypeEnv* env, types_SExpr* expr);
slop_string infer_get_fn_name(types_SExpr* fn_form);
types_ResolvedType* infer_resolve_hole_type(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t len);
slop_string infer_get_hole_prompt(slop_list_types_SExpr_ptr items, int64_t len);
int64_t infer_find_last_body_idx(slop_list_types_SExpr_ptr items);
uint8_t infer_is_c_name_related(slop_list_types_SExpr_ptr items, int64_t idx);
uint8_t infer_is_annotation_expr(types_SExpr* expr);
uint8_t infer_is_checkable_annotation(types_SExpr* expr);
types_ResolvedType* infer_infer_fn_body(type_env_TypeEnv* env, types_SExpr* fn_form);
void infer_check_match_patterns(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, slop_list_types_SExpr_ptr patterns);

uint8_t infer_string_contains_char(slop_string s, int64_t c) {
    {
        __auto_type len = ((int64_t)(s.len));
        __auto_type data = s.data;
        uint8_t found = 0;
        for (int64_t i = 0; i < len; i++) {
            if (!(found) && (((int64_t)(data[i])) == c)) {
                found = 1;
            }
        }
        return found;
    }
}

int64_t infer_string_index_of(slop_string s, int64_t c) {
    {
        __auto_type len = ((int64_t)(s.len));
        __auto_type data = s.data;
        int64_t result = -1;
        for (int64_t i = 0; i < len; i++) {
            if ((result == -1) && (((int64_t)(data[i])) == c)) {
                result = i;
            }
        }
        return result;
    }
}

slop_string infer_string_substring(slop_arena* arena, slop_string s, int64_t start, int64_t end) {
    {
        __auto_type s_len = ((int64_t)(s.len));
        __auto_type actual_end = (((end < s_len)) ? end : s_len);
        __auto_type actual_start = (((start < 0)) ? 0 : start);
        __auto_type new_len = (actual_end - actual_start);
        if (new_len <= 0) {
            return (slop_string){.len = 0, .data = ((uint8_t*)(SLOP_STR("").data))};
        } else {
            {
                __auto_type buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, (new_len + 1)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                __auto_type src = s.data;
                for (int64_t i = 0; i < new_len; i++) {
                    buf[i] = src[(actual_start + i)];
                }
                buf[new_len] = 0;
                return (slop_string){.len = new_len, .data = buf};
            }
        }
    }
}

uint8_t infer_is_qualified_threading_builtin(slop_string op) {
    if (std_strlib_ends_with(op, SLOP_STR(":send"))) {
        return 1;
    } else if (std_strlib_ends_with(op, SLOP_STR(":recv"))) {
        return 1;
    } else if (std_strlib_ends_with(op, SLOP_STR(":spawn"))) {
        return 1;
    } else if (std_strlib_ends_with(op, SLOP_STR(":join"))) {
        return 1;
    } else if (std_strlib_ends_with(op, SLOP_STR(":chan-buffered"))) {
        return 1;
    } else if (std_strlib_ends_with(op, SLOP_STR(":chan"))) {
        return 1;
    } else {
        return 0;
    }
}

uint8_t infer_is_bare_threading_builtin(slop_string op) {
    if (string_eq(op, SLOP_STR("send"))) {
        return 1;
    } else if (string_eq(op, SLOP_STR("recv"))) {
        return 1;
    } else if (string_eq(op, SLOP_STR("spawn"))) {
        return 1;
    } else if (string_eq(op, SLOP_STR("join"))) {
        return 1;
    } else if (string_eq(op, SLOP_STR("chan-buffered"))) {
        return 1;
    } else if (string_eq(op, SLOP_STR("chan"))) {
        return 1;
    } else {
        return 0;
    }
}

uint8_t infer_is_threading_module(slop_string mod_name) {
    return string_eq(mod_name, SLOP_STR("thread"));
}

uint8_t infer_is_send_op(slop_string op) {
    return (string_eq(op, SLOP_STR("send")) || std_strlib_ends_with(op, SLOP_STR(":send")));
}

uint8_t infer_is_recv_op(slop_string op) {
    return (string_eq(op, SLOP_STR("recv")) || std_strlib_ends_with(op, SLOP_STR(":recv")));
}

uint8_t infer_is_spawn_op(slop_string op) {
    return (string_eq(op, SLOP_STR("spawn")) || std_strlib_ends_with(op, SLOP_STR(":spawn")));
}

uint8_t infer_is_join_op(slop_string op) {
    return (string_eq(op, SLOP_STR("join")) || std_strlib_ends_with(op, SLOP_STR(":join")));
}

uint8_t infer_is_chan_buffered_op(slop_string op) {
    return (string_eq(op, SLOP_STR("chan-buffered")) || std_strlib_ends_with(op, SLOP_STR(":chan-buffered")));
}

uint8_t infer_is_chan_op(slop_string op) {
    return (string_eq(op, SLOP_STR("chan")) || std_strlib_ends_with(op, SLOP_STR(":chan")));
}

types_ResolvedType* infer_infer_threading_builtin(type_env_TypeEnv* env, slop_string op, types_SExpr* expr, slop_list_types_SExpr_ptr items, int64_t len, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    infer_infer_builtin_args(env, expr);
    if (infer_is_send_op(op)) {
        infer_check_builtin_args(env, SLOP_STR("send"), 2, (len - 1), line, col);
        return type_env_env_make_result_type(env);
    } else if (infer_is_recv_op(op)) {
        infer_check_builtin_args(env, SLOP_STR("recv"), 1, (len - 1), line, col);
        return type_env_env_make_result_type(env);
    } else if (infer_is_spawn_op(op)) {
        infer_check_builtin_args(env, SLOP_STR("spawn"), 2, (len - 1), line, col);
        return type_env_env_make_ptr_type(env, type_env_env_get_generic_type(env));
    } else if (infer_is_join_op(op)) {
        infer_check_builtin_args(env, SLOP_STR("join"), 1, (len - 1), line, col);
        return type_env_env_get_generic_type(env);
    } else if (infer_is_chan_buffered_op(op)) {
        infer_check_builtin_args(env, SLOP_STR("chan-buffered"), 3, (len - 1), line, col);
        {
            __auto_type arena = type_env_env_arena(env);
            __auto_type elem_type = (((len >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type type_arg = _mv.value; ({ __auto_type type_name = parser_sexpr_get_symbol_name(type_arg); ({ __auto_type _mv = type_env_env_lookup_type(env, type_name); _mv.has_value ? ({ __auto_type t = _mv.value; t; }) : (NULL); }); }); }) : (NULL); }) : NULL);
            __auto_type chan_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_chan, SLOP_STR("Chan"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_chan_int*"));
            if (elem_type != NULL) {
                types_resolved_type_set_inner(chan_type, elem_type);
            }
            return type_env_env_make_ptr_type(env, chan_type);
        }
    } else if (infer_is_chan_op(op)) {
        infer_check_builtin_args(env, SLOP_STR("chan"), 2, (len - 1), line, col);
        {
            __auto_type arena = type_env_env_arena(env);
            __auto_type elem_type = (((len >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type type_arg = _mv.value; ({ __auto_type type_name = parser_sexpr_get_symbol_name(type_arg); ({ __auto_type _mv = type_env_env_lookup_type(env, type_name); _mv.has_value ? ({ __auto_type t = _mv.value; t; }) : (NULL); }); }); }) : (NULL); }) : NULL);
            __auto_type chan_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_chan, SLOP_STR("Chan"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_chan_int*"));
            if (elem_type != NULL) {
                types_resolved_type_set_inner(chan_type, elem_type);
            }
            return type_env_env_make_ptr_type(env, chan_type);
        }
    } else {
        infer_check_builtin_args(env, SLOP_STR("chan-buffered"), 3, (len - 1), line, col);
        return type_env_env_make_ptr_type(env, type_env_env_get_generic_type(env));
    }
}

uint8_t infer_has_type_params(types_FnSignature* sig) {
    SLOP_PRE(((sig != NULL)), "(!= sig nil)");
    return (((int64_t)(((*sig).type_params).len)) > 0);
}

slop_option_types_ResolvedType_ptr infer_find_binding(slop_list_string bind_names, slop_list_types_ResolvedType_ptr bind_types, slop_string name) {
    {
        __auto_type len = ((int64_t)((bind_names).len));
        slop_option_types_ResolvedType_ptr found = (slop_option_types_ResolvedType_ptr){.has_value = false};
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_1832 = ({ __auto_type _lst = bind_names; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1832.has_value) {
                __auto_type bn = _mv_1832.value;
                if (string_eq(bn, name)) {
                    __auto_type _mv_1833 = ({ __auto_type _lst = bind_types; size_t _idx = (size_t)i; slop_option_types_ResolvedType_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_1833.has_value) {
                        __auto_type bt = _mv_1833.value;
                        found = (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = bt};
                    } else if (!_mv_1833.has_value) {
                    }
                }
            } else if (!_mv_1832.has_value) {
            }
        }
        return found;
    }
}

void infer_unify_types(slop_arena* arena, types_ResolvedType* formal, types_ResolvedType* actual, slop_list_string* bind_names, slop_list_types_ResolvedType_ptr* bind_types) {
    SLOP_PRE(((formal != NULL)), "(!= formal nil)");
    SLOP_PRE(((actual != NULL)), "(!= actual nil)");
    SLOP_PRE(((bind_names != NULL)), "(!= bind-names nil)");
    SLOP_PRE(((bind_types != NULL)), "(!= bind-types nil)");
    {
        __auto_type f_kind = (*formal).kind;
        if (f_kind == types_ResolvedTypeKind_rk_typevar) {
            {
                __auto_type tv_name = (*formal).name;
                __auto_type _mv_1834 = infer_find_binding((*bind_names), (*bind_types), tv_name);
                if (_mv_1834.has_value) {
                    __auto_type existing = _mv_1834.value;
                } else if (!_mv_1834.has_value) {
                    ({ __auto_type _lst_p = &((*bind_names)); __auto_type _item = (tv_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    ({ __auto_type _lst_p = &((*bind_types)); __auto_type _item = (actual); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                }
            }
        } else if (f_kind == types_ResolvedTypeKind_rk_ptr) {
            if ((*actual).kind == types_ResolvedTypeKind_rk_ptr) {
                __auto_type _mv_1835 = (*formal).inner_type;
                if (_mv_1835.has_value) {
                    __auto_type f_inner = _mv_1835.value;
                    __auto_type _mv_1836 = (*actual).inner_type;
                    if (_mv_1836.has_value) {
                        __auto_type a_inner = _mv_1836.value;
                        infer_unify_types(arena, f_inner, a_inner, bind_names, bind_types);
                    } else if (!_mv_1836.has_value) {
                    }
                } else if (!_mv_1835.has_value) {
                }
            }
        } else if (f_kind == types_ResolvedTypeKind_rk_chan) {
            if ((*actual).kind == types_ResolvedTypeKind_rk_chan) {
                __auto_type _mv_1837 = (*formal).inner_type;
                if (_mv_1837.has_value) {
                    __auto_type f_inner = _mv_1837.value;
                    __auto_type _mv_1838 = (*actual).inner_type;
                    if (_mv_1838.has_value) {
                        __auto_type a_inner = _mv_1838.value;
                        infer_unify_types(arena, f_inner, a_inner, bind_names, bind_types);
                    } else if (!_mv_1838.has_value) {
                    }
                } else if (!_mv_1837.has_value) {
                }
            }
        } else if (f_kind == types_ResolvedTypeKind_rk_thread) {
            if ((*actual).kind == types_ResolvedTypeKind_rk_thread) {
                __auto_type _mv_1839 = (*formal).inner_type;
                if (_mv_1839.has_value) {
                    __auto_type f_inner = _mv_1839.value;
                    __auto_type _mv_1840 = (*actual).inner_type;
                    if (_mv_1840.has_value) {
                        __auto_type a_inner = _mv_1840.value;
                        infer_unify_types(arena, f_inner, a_inner, bind_names, bind_types);
                    } else if (!_mv_1840.has_value) {
                    }
                } else if (!_mv_1839.has_value) {
                }
            }
        } else if (f_kind == types_ResolvedTypeKind_rk_list) {
            if ((*actual).kind == types_ResolvedTypeKind_rk_list) {
                __auto_type _mv_1841 = (*formal).inner_type;
                if (_mv_1841.has_value) {
                    __auto_type f_inner = _mv_1841.value;
                    __auto_type _mv_1842 = (*actual).inner_type;
                    if (_mv_1842.has_value) {
                        __auto_type a_inner = _mv_1842.value;
                        infer_unify_types(arena, f_inner, a_inner, bind_names, bind_types);
                    } else if (!_mv_1842.has_value) {
                    }
                } else if (!_mv_1841.has_value) {
                }
            }
        } else if (f_kind == types_ResolvedTypeKind_rk_option) {
            if ((*actual).kind == types_ResolvedTypeKind_rk_option) {
                __auto_type _mv_1843 = (*formal).inner_type;
                if (_mv_1843.has_value) {
                    __auto_type f_inner = _mv_1843.value;
                    __auto_type _mv_1844 = (*actual).inner_type;
                    if (_mv_1844.has_value) {
                        __auto_type a_inner = _mv_1844.value;
                        infer_unify_types(arena, f_inner, a_inner, bind_names, bind_types);
                    } else if (!_mv_1844.has_value) {
                    }
                } else if (!_mv_1843.has_value) {
                }
            }
        } else if (f_kind == types_ResolvedTypeKind_rk_result) {
            if ((*actual).kind == types_ResolvedTypeKind_rk_result) {
                __auto_type _mv_1845 = (*formal).inner_type;
                if (_mv_1845.has_value) {
                    __auto_type f_inner = _mv_1845.value;
                    __auto_type _mv_1846 = (*actual).inner_type;
                    if (_mv_1846.has_value) {
                        __auto_type a_inner = _mv_1846.value;
                        infer_unify_types(arena, f_inner, a_inner, bind_names, bind_types);
                    } else if (!_mv_1846.has_value) {
                    }
                } else if (!_mv_1845.has_value) {
                }
                __auto_type _mv_1847 = (*formal).inner_type2;
                if (_mv_1847.has_value) {
                    __auto_type f_inner2 = _mv_1847.value;
                    __auto_type _mv_1848 = (*actual).inner_type2;
                    if (_mv_1848.has_value) {
                        __auto_type a_inner2 = _mv_1848.value;
                        infer_unify_types(arena, f_inner2, a_inner2, bind_names, bind_types);
                    } else if (!_mv_1848.has_value) {
                    }
                } else if (!_mv_1847.has_value) {
                }
            }
        } else {
        }
    }
}

types_ResolvedType* infer_substitute_type_vars(slop_arena* arena, types_ResolvedType* t, slop_list_string bind_names, slop_list_types_ResolvedType_ptr bind_types) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type kind = (*t).kind;
        if (kind == types_ResolvedTypeKind_rk_typevar) {
            {
                __auto_type tv_name = (*t).name;
                __auto_type _mv_1849 = infer_find_binding(bind_names, bind_types, tv_name);
                if (_mv_1849.has_value) {
                    __auto_type bound = _mv_1849.value;
                    return bound;
                } else if (!_mv_1849.has_value) {
                    return t;
                }
                SLOP_UNREACHABLE();
            }
        } else if (kind == types_ResolvedTypeKind_rk_ptr) {
            __auto_type _mv_1850 = (*t).inner_type;
            if (_mv_1850.has_value) {
                __auto_type inner = _mv_1850.value;
                {
                    __auto_type new_inner = infer_substitute_type_vars(arena, inner, bind_names, bind_types);
                    __auto_type inner_name = (*new_inner).name;
                    __auto_type ptr_name = string_concat(arena, SLOP_STR("Ptr_"), inner_name);
                    __auto_type new_ptr = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_ptr, ptr_name, ((slop_option_string){.has_value = false}), SLOP_STR("void*"));
                    types_resolved_type_set_inner(new_ptr, new_inner);
                    return new_ptr;
                }
            } else if (!_mv_1850.has_value) {
                return t;
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_chan) {
            __auto_type _mv_1851 = (*t).inner_type;
            if (_mv_1851.has_value) {
                __auto_type inner = _mv_1851.value;
                {
                    __auto_type new_inner = infer_substitute_type_vars(arena, inner, bind_names, bind_types);
                    __auto_type new_chan = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_chan, SLOP_STR("Chan"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_chan_int*"));
                    types_resolved_type_set_inner(new_chan, new_inner);
                    return new_chan;
                }
            } else if (!_mv_1851.has_value) {
                return t;
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_thread) {
            __auto_type _mv_1852 = (*t).inner_type;
            if (_mv_1852.has_value) {
                __auto_type inner = _mv_1852.value;
                {
                    __auto_type new_inner = infer_substitute_type_vars(arena, inner, bind_names, bind_types);
                    __auto_type new_thread = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_thread, SLOP_STR("Thread"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_thread_int*"));
                    types_resolved_type_set_inner(new_thread, new_inner);
                    return new_thread;
                }
            } else if (!_mv_1852.has_value) {
                return t;
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_list) {
            __auto_type _mv_1853 = (*t).inner_type;
            if (_mv_1853.has_value) {
                __auto_type inner = _mv_1853.value;
                {
                    __auto_type new_inner = infer_substitute_type_vars(arena, inner, bind_names, bind_types);
                    __auto_type new_list = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_list, SLOP_STR("List"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_list_t*"));
                    types_resolved_type_set_inner(new_list, new_inner);
                    return new_list;
                }
            } else if (!_mv_1853.has_value) {
                return t;
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_option) {
            __auto_type _mv_1854 = (*t).inner_type;
            if (_mv_1854.has_value) {
                __auto_type inner = _mv_1854.value;
                {
                    __auto_type new_inner = infer_substitute_type_vars(arena, inner, bind_names, bind_types);
                    __auto_type inner_name = (*new_inner).name;
                    __auto_type opt_name = string_concat(arena, SLOP_STR("Option_"), inner_name);
                    __auto_type new_opt = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_option, opt_name, ((slop_option_string){.has_value = false}), SLOP_STR("slop_option"));
                    types_resolved_type_set_inner(new_opt, new_inner);
                    return new_opt;
                }
            } else if (!_mv_1854.has_value) {
                return t;
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_result) {
            {
                __auto_type new_ok = ({ __auto_type _mv = (*t).inner_type; _mv.has_value ? ({ __auto_type ok = _mv.value; infer_substitute_type_vars(arena, ok, bind_names, bind_types); }) : (NULL); });
                __auto_type new_err = ({ __auto_type _mv = (*t).inner_type2; _mv.has_value ? ({ __auto_type err = _mv.value; infer_substitute_type_vars(arena, err, bind_names, bind_types); }) : (NULL); });
                if (new_ok == NULL) {
                    return t;
                } else {
                    {
                        __auto_type ok_name = (*new_ok).name;
                        __auto_type err_name = (((new_err != NULL)) ? (*new_err).name : SLOP_STR("Error"));
                        __auto_type result_name = string_concat(arena, SLOP_STR("Result_"), string_concat(arena, ok_name, string_concat(arena, SLOP_STR("_"), err_name)));
                        __auto_type new_result = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_result, result_name, ((slop_option_string){.has_value = false}), SLOP_STR("Result"));
                        types_resolved_type_set_inner(new_result, new_ok);
                        if (new_err != NULL) {
                            types_resolved_type_set_inner2(new_result, new_err);
                        }
                        return new_result;
                    }
                }
            }
        } else {
            return t;
        }
    }
}

types_ResolvedType* infer_infer_generic_call(type_env_TypeEnv* env, types_FnSignature* sig, types_SExpr* expr, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((sig != NULL)), "(!= sig nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type params = (*sig).params;
        __auto_type num_params = ((int64_t)((params).len));
        __auto_type bind_names = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type bind_types = ((slop_list_types_ResolvedType_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        if (parser_sexpr_is_list(expr)) {
            {
                __auto_type num_args = (parser_sexpr_list_len(expr) - 1);
                if (((*sig).is_variadic) ? (num_args < num_params) : (num_args != num_params)) {
                    {
                        __auto_type msg = string_concat(arena, SLOP_STR("'"), string_concat(arena, (*sig).name, string_concat(arena, SLOP_STR("' expects "), string_concat(arena, int_to_string(arena, num_params), string_concat(arena, SLOP_STR(" argument(s), got "), int_to_string(arena, num_args))))));
                        type_env_env_add_error(env, msg, line, col);
                    }
                }
                {
                    __auto_type limit = (((num_args < num_params)) ? num_args : num_params);
                    for (int64_t i = 0; i < limit; i++) {
                        __auto_type _mv_1855 = parser_sexpr_list_get(expr, (i + 1));
                        if (_mv_1855.has_value) {
                            __auto_type arg_expr = _mv_1855.value;
                            {
                                __auto_type actual_type = infer_infer_expr(env, arg_expr);
                                __auto_type _mv_1856 = ({ __auto_type _lst = params; size_t _idx = (size_t)i; slop_option_types_ParamInfo _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1856.has_value) {
                                    __auto_type param_info = _mv_1856.value;
                                    {
                                        __auto_type formal_type = param_info.param_type;
                                        infer_unify_types(arena, formal_type, infer_strip_value_range(env, actual_type), (&bind_names), (&bind_types));
                                    }
                                } else if (!_mv_1856.has_value) {
                                }
                            }
                        } else if (!_mv_1855.has_value) {
                        }
                    }
                }
            }
        }
        {
            __auto_type ret_type = (*sig).return_type;
            return infer_substitute_type_vars(arena, ret_type, bind_names, bind_types);
        }
    }
}

uint8_t infer_is_unwrappable_container(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type kind = (*t).kind;
        return ((kind == types_ResolvedTypeKind_rk_list) || (kind == types_ResolvedTypeKind_rk_option));
    }
}

uint8_t infer_container_inners_equal(types_ResolvedType* a, types_ResolvedType* b) {
    SLOP_PRE(((a != NULL)), "(!= a nil)");
    SLOP_PRE(((b != NULL)), "(!= b nil)");
    {
        __auto_type ca = a;
        __auto_type cb = b;
        int64_t steps = 0;
        uint8_t done = 0;
        uint8_t result = 1;
        while (!(done) && (steps < 32)) {
            __auto_type _mv_1857 = (*ca).inner_type;
            if (_mv_1857.has_value) {
                __auto_type a_inner = _mv_1857.value;
                __auto_type _mv_1858 = (*cb).inner_type;
                if (_mv_1858.has_value) {
                    __auto_type b_inner = _mv_1858.value;
                    if ((infer_is_unwrappable_container(a_inner)) && (infer_is_unwrappable_container(b_inner)) && (((*a_inner).kind == (*b_inner).kind)) && ((a_inner != ca)) && ((b_inner != cb))) {
                        ca = a_inner;
                        cb = b_inner;
                        steps = (steps + 1);
                    } else {
                        result = ((((a_inner == ca) || (b_inner == cb))) ? string_eq((*ca).name, (*cb).name) : infer_types_equal(a_inner, b_inner));
                        done = 1;
                    }
                } else if (!_mv_1858.has_value) {
                    result = 1;
                    done = 1;
                }
            } else if (!_mv_1857.has_value) {
                result = 1;
                done = 1;
            }
        }
        if (done) {
            return result;
        } else {
            return string_eq((*ca).name, (*cb).name);
        }
    }
}

uint8_t infer_is_map_like(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type kind = (*t).kind;
        return (((kind == types_ResolvedTypeKind_rk_map)) || ((kind == types_ResolvedTypeKind_rk_set)) || (((kind == types_ResolvedTypeKind_rk_primitive) && string_eq((*t).c_name, SLOP_STR("slop_map*")))));
    }
}

uint8_t infer_map_types_equal(types_ResolvedType* a, types_ResolvedType* b, int64_t depth) {
    SLOP_PRE(((a != NULL)), "(!= a nil)");
    SLOP_PRE(((b != NULL)), "(!= b nil)");
    if (depth >= 32) {
        return string_eq((*a).name, (*b).name);
    } else {
        return (((((*a).kind == types_ResolvedTypeKind_rk_map) == ((*b).kind == types_ResolvedTypeKind_rk_map))) && (infer_map_inner_equal((*a).inner_type, (*b).inner_type, depth)) && (infer_map_inner_equal((*a).inner_type2, (*b).inner_type2, depth)));
    }
}

uint8_t infer_map_inner_equal(slop_option_types_ResolvedType_ptr a, slop_option_types_ResolvedType_ptr b, int64_t depth) {
    __auto_type _mv_1859 = a;
    if (_mv_1859.has_value) {
        __auto_type ai = _mv_1859.value;
        __auto_type _mv_1860 = b;
        if (_mv_1860.has_value) {
            __auto_type bi = _mv_1860.value;
            if (ai == bi) {
                return 1;
            } else if (infer_is_map_like(ai) && infer_is_map_like(bi)) {
                return infer_map_types_equal(ai, bi, (depth + 1));
            } else {
                return infer_types_equal(ai, bi);
            }
        } else if (!_mv_1860.has_value) {
            return 1;
        }
        SLOP_UNREACHABLE();
    } else if (!_mv_1859.has_value) {
        return 1;
    }
    SLOP_UNREACHABLE();
}

uint8_t infer_types_equal(types_ResolvedType* a, types_ResolvedType* b) {
    SLOP_PRE(((a != NULL)), "(!= a nil)");
    SLOP_PRE(((b != NULL)), "(!= b nil)");
    {
        __auto_type a_kind = (*a).kind;
        __auto_type b_kind = (*b).kind;
        __auto_type a_name = (*a).name;
        __auto_type b_name = (*b).name;
        if (a == b) {
            return 1;
        } else if ((a_kind == types_ResolvedTypeKind_rk_option) && (b_kind == types_ResolvedTypeKind_rk_option)) {
            return ((string_eq(a_name, SLOP_STR("Option_T"))) || (string_eq(b_name, SLOP_STR("Option_T"))) || (infer_container_inners_equal(a, b)));
        } else if ((a_kind == types_ResolvedTypeKind_rk_list) && (b_kind == types_ResolvedTypeKind_rk_list)) {
            return infer_container_inners_equal(a, b);
        } else if (string_eq(a_name, b_name) && infer_types_module_conflict(a, b)) {
            return 0;
        } else if ((string_eq(a_name, b_name)) && ((a_kind == types_ResolvedTypeKind_rk_ptr)) && ((b_kind == types_ResolvedTypeKind_rk_ptr))) {
            return !(infer_pointees_module_conflict(a, b));
        } else if ((string_eq(a_name, b_name)) && ((a_kind == types_ResolvedTypeKind_rk_result)) && ((b_kind == types_ResolvedTypeKind_rk_result))) {
            return !(infer_result_inners_module_conflict(a, b));
        } else if (string_eq(a_name, b_name)) {
            return 1;
        } else if (infer_is_map_like(a) && infer_is_map_like(b)) {
            return infer_map_types_equal(a, b, 0);
        } else if ((a_kind == types_ResolvedTypeKind_rk_typevar) || (b_kind == types_ResolvedTypeKind_rk_typevar)) {
            return 1;
        } else if (string_eq(a_name, SLOP_STR("<nil>")) && (b_kind == types_ResolvedTypeKind_rk_ptr)) {
            return 1;
        } else if (string_eq(b_name, SLOP_STR("<nil>")) && (a_kind == types_ResolvedTypeKind_rk_ptr)) {
            return 1;
        } else if (string_eq(a_name, SLOP_STR("T")) || string_eq(b_name, SLOP_STR("T"))) {
            return 1;
        } else if ((a_kind == types_ResolvedTypeKind_rk_result) && (b_kind == types_ResolvedTypeKind_rk_result)) {
            return (string_eq(a_name, SLOP_STR("Result")) || string_eq(b_name, SLOP_STR("Result")));
        } else if ((a_kind == types_ResolvedTypeKind_rk_range) || (b_kind == types_ResolvedTypeKind_rk_range)) {
            return infer_types_compatible_with_range(a, b);
        } else if ((a_kind == types_ResolvedTypeKind_rk_function) && (b_kind == types_ResolvedTypeKind_rk_function)) {
            return 1;
        } else if (string_eq(a_name, SLOP_STR("Fn")) || string_eq(b_name, SLOP_STR("Fn"))) {
            return ((a_kind == types_ResolvedTypeKind_rk_function) || (b_kind == types_ResolvedTypeKind_rk_function));
        } else {
            return 0;
        }
    }
}

uint8_t infer_types_module_conflict(types_ResolvedType* a, types_ResolvedType* b) {
    SLOP_PRE(((a != NULL)), "(!= a nil)");
    SLOP_PRE(((b != NULL)), "(!= b nil)");
    __auto_type _mv_1861 = (*a).module_name;
    if (_mv_1861.has_value) {
        __auto_type a_mod = _mv_1861.value;
        __auto_type _mv_1862 = (*b).module_name;
        if (_mv_1862.has_value) {
            __auto_type b_mod = _mv_1862.value;
            return !(string_eq(a_mod, b_mod));
        } else if (!_mv_1862.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    } else if (!_mv_1861.has_value) {
        return 0;
    }
    SLOP_UNREACHABLE();
}

uint8_t infer_inner_module_conflict(slop_option_types_ResolvedType_ptr a, slop_option_types_ResolvedType_ptr b) {
    __auto_type _mv_1863 = a;
    if (_mv_1863.has_value) {
        __auto_type a_inner = _mv_1863.value;
        __auto_type _mv_1864 = b;
        if (_mv_1864.has_value) {
            __auto_type b_inner = _mv_1864.value;
            return infer_types_module_conflict(a_inner, b_inner);
        } else if (!_mv_1864.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    } else if (!_mv_1863.has_value) {
        return 0;
    }
    SLOP_UNREACHABLE();
}

uint8_t infer_pointees_module_conflict(types_ResolvedType* a, types_ResolvedType* b) {
    SLOP_PRE(((a != NULL)), "(!= a nil)");
    SLOP_PRE(((b != NULL)), "(!= b nil)");
    {
        __auto_type ca = a;
        __auto_type cb = b;
        int64_t steps = 0;
        uint8_t done = 0;
        uint8_t result = 0;
        while (!(done) && (steps < 32)) {
            __auto_type _mv_1865 = (*ca).inner_type;
            if (_mv_1865.has_value) {
                __auto_type a_inner = _mv_1865.value;
                __auto_type _mv_1866 = (*cb).inner_type;
                if (_mv_1866.has_value) {
                    __auto_type b_inner = _mv_1866.value;
                    if (((*a_inner).kind == types_ResolvedTypeKind_rk_ptr) && ((*b_inner).kind == types_ResolvedTypeKind_rk_ptr)) {
                        ca = a_inner;
                        cb = b_inner;
                    } else {
                        result = infer_types_module_conflict(a_inner, b_inner);
                        done = 1;
                    }
                } else if (!_mv_1866.has_value) {
                    done = 1;
                }
            } else if (!_mv_1865.has_value) {
                done = 1;
            }
            steps = (steps + 1);
        }
        return result;
    }
}

uint8_t infer_result_inners_module_conflict(types_ResolvedType* a, types_ResolvedType* b) {
    SLOP_PRE(((a != NULL)), "(!= a nil)");
    SLOP_PRE(((b != NULL)), "(!= b nil)");
    return (infer_inner_module_conflict((*a).inner_type, (*b).inner_type) || infer_inner_module_conflict((*a).inner_type2, (*b).inner_type2));
}

slop_string infer_type_display_name(slop_arena* arena, types_ResolvedType* t, types_ResolvedType* other) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    SLOP_PRE(((other != NULL)), "(!= other nil)");
    {
        __auto_type name = (*t).name;
        if (string_eq(name, (*other).name) && infer_types_module_conflict(t, other)) {
            __auto_type _mv_1867 = (*t).module_name;
            if (_mv_1867.has_value) {
                __auto_type mod = _mv_1867.value;
                return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = mod; _ll.data[1] = SLOP_STR(":"); _ll.data[2] = name; _ll; }));
            } else if (!_mv_1867.has_value) {
                return name;
            }
            SLOP_UNREACHABLE();
        } else {
            return name;
        }
    }
}

uint8_t infer_types_compatible_with_range(types_ResolvedType* a, types_ResolvedType* b) {
    SLOP_PRE(((a != NULL)), "(!= a nil)");
    SLOP_PRE(((b != NULL)), "(!= b nil)");
    {
        __auto_type a_kind = (*a).kind;
        __auto_type b_kind = (*b).kind;
        if (a_kind == types_ResolvedTypeKind_rk_range) {
            __auto_type _mv_1868 = (*a).inner_type;
            if (_mv_1868.has_value) {
                __auto_type base = _mv_1868.value;
                return string_eq((*base).name, (*b).name);
            } else if (!_mv_1868.has_value) {
                return 0;
            }
            SLOP_UNREACHABLE();
        } else if (b_kind == types_ResolvedTypeKind_rk_range) {
            __auto_type _mv_1869 = (*b).inner_type;
            if (_mv_1869.has_value) {
                __auto_type base = _mv_1869.value;
                return string_eq((*a).name, (*base).name);
            } else if (!_mv_1869.has_value) {
                return 0;
            }
            SLOP_UNREACHABLE();
        } else {
            return 0;
        }
    }
}

uint8_t infer_type_is_null_pointer(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    return string_eq((*t).name, SLOP_STR("<nil>"));
}

types_ResolvedType* infer_unify_branch_types(type_env_TypeEnv* env, types_ResolvedType* a, types_ResolvedType* b, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((a != NULL)), "(!= a nil)");
    SLOP_PRE(((b != NULL)), "(!= b nil)");
    if ((*a).kind == types_ResolvedTypeKind_rk_never) {
        return b;
    } else {
        if ((*b).kind == types_ResolvedTypeKind_rk_never) {
            return a;
        } else {
            if (infer_type_is_null_pointer(a) && ((*b).kind == types_ResolvedTypeKind_rk_ptr)) {
                return b;
            } else {
                if (infer_type_is_null_pointer(b) && ((*a).kind == types_ResolvedTypeKind_rk_ptr)) {
                    return a;
                } else {
                    if (infer_types_equal(a, b)) {
                        return infer_join_ranges(env, a, b);
                    } else {
                        {
                            __auto_type arena = type_env_env_arena(env);
                            __auto_type msg = string_concat(arena, SLOP_STR("Branch types differ: "), string_concat(arena, (*a).name, string_concat(arena, SLOP_STR(" vs "), (*b).name)));
                            type_env_env_add_warning(env, msg, line, col);
                            return a;
                        }
                    }
                }
            }
        }
    }
}

void infer_sexpr_set_resolved_type(types_SExpr* expr, types_ResolvedType* t) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_1870 = (*expr);
    switch (_mv_1870.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_1870.data.sym;
            (*expr) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){sym.name, sym.line, sym.col, (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = t}} });
            break;
        }
        case types_SExpr_str:
        {
            __auto_type str = _mv_1870.data.str;
            (*expr) = ((types_SExpr){ .tag = types_SExpr_str, .data.str = (types_SExprString){str.value, str.line, str.col, (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = t}} });
            break;
        }
        case types_SExpr_num:
        {
            __auto_type num = _mv_1870.data.num;
            (*expr) = ((types_SExpr){ .tag = types_SExpr_num, .data.num = (types_SExprNumber){num.int_value, num.float_value, num.is_float, num.raw, num.line, num.col, (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = t}} });
            break;
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_1870.data.lst;
            (*expr) = ((types_SExpr){ .tag = types_SExpr_lst, .data.lst = (types_SExprList){lst.items, lst.line, lst.col, (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = t}} });
            break;
        }
    }
}

types_ResolvedType* infer_infer_expr(type_env_TypeEnv* env, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type result = infer_infer_expr_inner(env, expr);
        if (result != NULL) {
            infer_sexpr_set_resolved_type(expr, result);
        }
        return result;
    }
}

types_ResolvedType* infer_infer_expr_inner(type_env_TypeEnv* env, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type line = parser_sexpr_line(expr);
        __auto_type col = parser_sexpr_col(expr);
        __auto_type _mv_1871 = (*expr);
        switch (_mv_1871.tag) {
            case types_SExpr_sym:
            {
                __auto_type sym = _mv_1871.data.sym;
                {
                    __auto_type name = sym.name;
                    if (string_eq(name, SLOP_STR("true")) || string_eq(name, SLOP_STR("false"))) {
                        return type_env_env_get_bool_type(env);
                    } else if (string_eq(name, SLOP_STR("nil"))) {
                        return type_env_env_get_null_type(env);
                    } else if (string_eq(name, SLOP_STR("unit"))) {
                        return type_env_env_get_unit_type(env);
                    } else if (string_eq(name, SLOP_STR("none"))) {
                        return type_env_env_make_option_type(env, NULL);
                    } else {
                        __auto_type _mv_1872 = type_env_env_lookup_var(env, name);
                        if (_mv_1872.has_value) {
                            __auto_type t = _mv_1872.value;
                            return t;
                        } else if (!_mv_1872.has_value) {
                            __auto_type _mv_1873 = type_env_env_lookup_constant(env, name);
                            if (_mv_1873.has_value) {
                                __auto_type t = _mv_1873.value;
                                return t;
                            } else if (!_mv_1873.has_value) {
                                __auto_type _mv_1874 = type_env_env_lookup_function(env, name);
                                if (_mv_1874.has_value) {
                                    __auto_type sig = _mv_1874.value;
                                    return type_env_env_make_fn_type(env, sig);
                                } else if (!_mv_1874.has_value) {
                                    if (infer_string_contains_char(name, 46)) {
                                        {
                                            __auto_type dot_pos = infer_string_index_of(name, 46);
                                            __auto_type arena = type_env_env_arena(env);
                                            __auto_type base_name = infer_string_substring(arena, name, 0, dot_pos);
                                            __auto_type field_name = infer_string_substring(arena, name, (dot_pos + 1), ((int64_t)(name.len)));
                                            __auto_type _mv_1875 = type_env_env_lookup_var(env, base_name);
                                            if (_mv_1875.has_value) {
                                                __auto_type obj_type = _mv_1875.value;
                                                return infer_check_field_exists(env, obj_type, field_name, line, col);
                                            } else if (!_mv_1875.has_value) {
                                                __auto_type _mv_1876 = type_env_env_lookup_type(env, base_name);
                                                if (_mv_1876.has_value) {
                                                    __auto_type type_info = _mv_1876.value;
                                                    return type_info;
                                                } else if (!_mv_1876.has_value) {
                                                    {
                                                        __auto_type msg = string_concat(arena, SLOP_STR("Undefined variable: "), name);
                                                        type_env_env_add_error(env, msg, line, col);
                                                        return type_env_env_get_int_type(env);
                                                    }
                                                }
                                                SLOP_UNREACHABLE();
                                            }
                                            SLOP_UNREACHABLE();
                                        }
                                    } else {
                                        __auto_type _mv_1877 = type_env_env_lookup_type(env, name);
                                        if (_mv_1877.has_value) {
                                            __auto_type type_info = _mv_1877.value;
                                            return type_info;
                                        } else if (!_mv_1877.has_value) {
                                            __auto_type _mv_1878 = type_env_env_lookup_variant(env, name, line, col);
                                            if (_mv_1878.has_value) {
                                                __auto_type enum_type = _mv_1878.value;
                                                return enum_type;
                                            } else if (!_mv_1878.has_value) {
                                                {
                                                    __auto_type arena = type_env_env_arena(env);
                                                    __auto_type msg = string_concat(arena, SLOP_STR("Undefined variable: "), name);
                                                    type_env_env_add_error(env, msg, line, col);
                                                    return type_env_env_get_int_type(env);
                                                }
                                            }
                                            SLOP_UNREACHABLE();
                                        }
                                        SLOP_UNREACHABLE();
                                    }
                                }
                                SLOP_UNREACHABLE();
                            }
                            SLOP_UNREACHABLE();
                        }
                        SLOP_UNREACHABLE();
                    }
                }
            }
            case types_SExpr_num:
            {
                __auto_type num = _mv_1871.data.num;
                if (num.is_float) {
                    return type_env_env_get_float_type(env);
                } else {
                    return types_resolved_type_with_range(type_env_env_arena(env), type_env_env_get_int_type(env), (slop_option_types_RangeBounds){.has_value = 1, .value = types_range_bounds_new(1, num.int_value, 1, num.int_value)});
                }
            }
            case types_SExpr_str:
            {
                __auto_type str = _mv_1871.data.str;
                return type_env_env_get_string_type(env);
            }
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_1871.data.lst;
                return infer_infer_list_expr(env, expr, lst);
            }
        }
        SLOP_UNREACHABLE();
    }
}

types_ResolvedType* infer_infer_list_expr(type_env_TypeEnv* env, types_SExpr* expr, types_SExprList lst) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type items = lst.items;
        __auto_type len = ((int64_t)((items).len));
        if (len == 0) {
            return type_env_env_get_unit_type(env);
        } else {
            __auto_type _mv_1879 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (!_mv_1879.has_value) {
                return type_env_env_get_unit_type(env);
            } else if (_mv_1879.has_value) {
                __auto_type head = _mv_1879.value;
                __auto_type _mv_1880 = (*head);
                switch (_mv_1880.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type sym = _mv_1880.data.sym;
                        {
                            __auto_type op = sym.name;
                            return infer_infer_special_form(env, expr, lst, op);
                        }
                    }
                    default: {
                        return type_env_env_get_unit_type(env);
                    }
                }
            }
            SLOP_UNREACHABLE();
        }
    }
}

types_ResolvedType* infer_infer_special_form(type_env_TypeEnv* env, types_SExpr* expr, types_SExprList lst, slop_string op) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type items = lst.items;
        __auto_type len = ((int64_t)((items).len));
        __auto_type line = parser_sexpr_line(expr);
        __auto_type col = parser_sexpr_col(expr);
        if (string_eq(op, SLOP_STR("if"))) {
            if (len > 4) {
                __auto_type _mv_1881 = ({ __auto_type _lst = items; size_t _idx = (size_t)4; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1881.has_value) {
                    __auto_type extra = _mv_1881.value;
                    type_env_env_add_error(env, types_if_operand_count_message(type_env_env_arena(env), (len - 1)), parser_sexpr_line(extra), parser_sexpr_col(extra));
                } else if (!_mv_1881.has_value) {
                }
            }
            if (len >= 4) {
                __auto_type _mv_1882 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1882.has_value) {
                    __auto_type cond_expr = _mv_1882.value;
                    {
                        __auto_type _ = infer_infer_expr(env, cond_expr);
                    }
                } else if (!_mv_1882.has_value) {
                }
                __auto_type _mv_1883 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1883.has_value) {
                    __auto_type then_expr = _mv_1883.value;
                    {
                        __auto_type then_type = infer_infer_expr(env, then_expr);
                        __auto_type _mv_1884 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_1884.has_value) {
                            __auto_type else_expr = _mv_1884.value;
                            {
                                __auto_type else_type = infer_infer_expr(env, else_expr);
                                return infer_unify_branch_types(env, then_type, else_type, line, col);
                            }
                        } else if (!_mv_1884.has_value) {
                            return then_type;
                        }
                        SLOP_UNREACHABLE();
                    }
                } else if (!_mv_1883.has_value) {
                    return type_env_env_get_unit_type(env);
                }
                SLOP_UNREACHABLE();
            } else {
                __auto_type _mv_1885 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1885.has_value) {
                    __auto_type cond_expr = _mv_1885.value;
                    {
                        __auto_type _ = infer_infer_expr(env, cond_expr);
                    }
                } else if (!_mv_1885.has_value) {
                }
                __auto_type _mv_1886 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1886.has_value) {
                    __auto_type then_expr = _mv_1886.value;
                    {
                        __auto_type _ = infer_infer_expr(env, then_expr);
                    }
                } else if (!_mv_1886.has_value) {
                }
                return type_env_env_get_unit_type(env);
            }
        } else if (string_eq(op, SLOP_STR("cond"))) {
            return infer_infer_cond_expr(env, expr, lst);
        } else if (string_eq(op, SLOP_STR("match"))) {
            return infer_infer_match_expr(env, expr, lst);
        } else if (string_eq(op, SLOP_STR("do"))) {
            infer_infer_body_exprs(env, expr, 1);
            if (len > 1) {
                __auto_type _mv_1887 = ({ __auto_type _lst = items; size_t _idx = (size_t)(len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1887.has_value) {
                    __auto_type last = _mv_1887.value;
                    return infer_infer_expr(env, last);
                } else if (!_mv_1887.has_value) {
                    return type_env_env_get_unit_type(env);
                }
                SLOP_UNREACHABLE();
            } else {
                return type_env_env_get_unit_type(env);
            }
        } else if (string_eq(op, SLOP_STR("let")) || string_eq(op, SLOP_STR("let*"))) {
            return infer_infer_let_expr(env, expr);
        } else if (string_eq(op, SLOP_STR("when"))) {
            infer_infer_body_exprs(env, expr, 1);
            return type_env_env_get_unit_type(env);
        } else if (string_eq(op, SLOP_STR("for"))) {
            if (len >= 2) {
                __auto_type _mv_1888 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1888.has_value) {
                    __auto_type binding_form = _mv_1888.value;
                    if (parser_sexpr_is_list(binding_form)) {
                        {
                            __auto_type bind_len = parser_sexpr_list_len(binding_form);
                            if (bind_len >= 3) {
                                __auto_type _mv_1889 = parser_sexpr_list_get(binding_form, 0);
                                if (_mv_1889.has_value) {
                                    __auto_type var_expr = _mv_1889.value;
                                    {
                                        __auto_type var_name = parser_sexpr_get_symbol_name(var_expr);
                                        if (!(string_eq(var_name, SLOP_STR("")))) {
                                            infer_check_binding_name(env, binding_form, 0, SLOP_STR("variable"));
                                            type_env_env_push_scope(env);
                                            type_env_env_bind_var(env, var_name, type_env_env_get_int_type(env));
                                            __auto_type _mv_1890 = parser_sexpr_list_get(binding_form, 1);
                                            if (_mv_1890.has_value) {
                                                __auto_type start_expr = _mv_1890.value;
                                                {
                                                    __auto_type _ = infer_infer_expr(env, start_expr);
                                                }
                                            } else if (!_mv_1890.has_value) {
                                            }
                                            __auto_type _mv_1891 = parser_sexpr_list_get(binding_form, 2);
                                            if (_mv_1891.has_value) {
                                                __auto_type end_expr = _mv_1891.value;
                                                {
                                                    __auto_type _ = infer_infer_expr(env, end_expr);
                                                }
                                            } else if (!_mv_1891.has_value) {
                                            }
                                            for (int64_t body_idx = 2; body_idx < len; body_idx++) {
                                                __auto_type _mv_1892 = ({ __auto_type _lst = items; size_t _idx = (size_t)body_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_1892.has_value) {
                                                    __auto_type body_expr = _mv_1892.value;
                                                    {
                                                        __auto_type _ = infer_infer_expr(env, body_expr);
                                                    }
                                                } else if (!_mv_1892.has_value) {
                                                }
                                            }
                                            type_env_env_pop_scope(env);
                                        }
                                    }
                                } else if (!_mv_1889.has_value) {
                                }
                            }
                        }
                    }
                } else if (!_mv_1888.has_value) {
                }
                return type_env_env_get_unit_type(env);
            } else {
                return type_env_env_get_unit_type(env);
            }
        } else if (string_eq(op, SLOP_STR("for-each"))) {
            if (len >= 3) {
                __auto_type _mv_1893 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1893.has_value) {
                    __auto_type binding_form = _mv_1893.value;
                    if (parser_sexpr_is_list(binding_form)) {
                        {
                            __auto_type bind_len = parser_sexpr_list_len(binding_form);
                            if (bind_len >= 2) {
                                __auto_type _mv_1894 = parser_sexpr_list_get(binding_form, 0);
                                if (_mv_1894.has_value) {
                                    __auto_type var_expr = _mv_1894.value;
                                    {
                                        __auto_type var_name = parser_sexpr_get_symbol_name(var_expr);
                                        if (string_eq(var_name, SLOP_STR(""))) {
                                            if (parser_sexpr_is_list(var_expr)) {
                                                return infer_infer_for_each_entries(env, var_expr, binding_form, items, len);
                                            } else {
                                                return type_env_env_get_unit_type(env);
                                            }
                                        } else {
                                            __auto_type _mv_1895 = parser_sexpr_list_get(binding_form, 1);
                                            if (_mv_1895.has_value) {
                                                __auto_type coll_expr = _mv_1895.value;
                                                {
                                                    __auto_type coll_type = infer_infer_expr(env, coll_expr);
                                                    __auto_type coll_line = parser_sexpr_line(coll_expr);
                                                    __auto_type coll_col = parser_sexpr_col(coll_expr);
                                                    {
                                                        __auto_type elem_type = ({ __auto_type _mv = (*coll_type).inner_type; _mv.has_value ? ({ __auto_type inner = _mv.value; inner; }) : (({ __auto_type arena = type_env_env_arena(env); __auto_type coll_name = (*coll_type).name; __auto_type msg = string_concat(arena, SLOP_STR("for-each: cannot determine element type of '"), string_concat(arena, coll_name, SLOP_STR("' - collection has no inner type"))); type_env_env_add_warning(env, msg, coll_line, coll_col); type_env_env_get_unknown_type(env); })); });
                                                        infer_check_binding_name(env, binding_form, 0, SLOP_STR("variable"));
                                                        type_env_env_push_scope(env);
                                                        type_env_env_bind_var(env, var_name, elem_type);
                                                        for (int64_t body_idx = 2; body_idx < len; body_idx++) {
                                                            __auto_type _mv_1896 = ({ __auto_type _lst = items; size_t _idx = (size_t)body_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                            if (_mv_1896.has_value) {
                                                                __auto_type body_expr = _mv_1896.value;
                                                                {
                                                                    __auto_type _ = infer_infer_expr(env, body_expr);
                                                                }
                                                            } else if (!_mv_1896.has_value) {
                                                            }
                                                        }
                                                        type_env_env_pop_scope(env);
                                                        return type_env_env_get_unit_type(env);
                                                    }
                                                }
                                            } else if (!_mv_1895.has_value) {
                                                return type_env_env_get_unit_type(env);
                                            }
                                            SLOP_UNREACHABLE();
                                        }
                                    }
                                } else if (!_mv_1894.has_value) {
                                    return type_env_env_get_unit_type(env);
                                }
                                SLOP_UNREACHABLE();
                            } else {
                                return type_env_env_get_unit_type(env);
                            }
                        }
                    } else {
                        return type_env_env_get_unit_type(env);
                    }
                } else if (!_mv_1893.has_value) {
                    return type_env_env_get_unit_type(env);
                }
                SLOP_UNREACHABLE();
            } else {
                return type_env_env_get_unit_type(env);
            }
        } else if (string_eq(op, SLOP_STR("while"))) {
            infer_infer_body_exprs(env, expr, 1);
            return type_env_env_get_unit_type(env);
        } else if (string_eq(op, SLOP_STR("@loop-invariant"))) {
            infer_infer_body_exprs(env, expr, 1);
            return type_env_env_get_unit_type(env);
        } else if (string_eq(op, SLOP_STR("fn"))) {
            {
                __auto_type saved_return = type_env_env_get_current_return(env);
                type_env_env_set_current_return(env, ((slop_option_types_ResolvedType_ptr){.has_value = false}));
                type_env_env_push_scope(env);
                if (len >= 2) {
                    __auto_type _mv_1897 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_1897.has_value) {
                        __auto_type params_expr = _mv_1897.value;
                        if (parser_sexpr_is_list(params_expr)) {
                            {
                                __auto_type num_params = parser_sexpr_list_len(params_expr);
                                for (int64_t k = 0; k < num_params; k++) {
                                    __auto_type _mv_1898 = parser_sexpr_list_get(params_expr, k);
                                    if (_mv_1898.has_value) {
                                        __auto_type param_form = _mv_1898.value;
                                        infer_bind_param_from_form(env, param_form);
                                    } else if (!_mv_1898.has_value) {
                                    }
                                }
                            }
                        }
                    } else if (!_mv_1897.has_value) {
                    }
                }
                {
                    __auto_type body_type = (((len > 2)) ? ({ ({ for (int64_t bi = 2; bi < (len - 1); bi++) { ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)bi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); if (_mv.has_value) { __auto_type body_expr = _mv.value; ((!(infer_is_annotation_expr(body_expr))) ? ({ ({ __auto_type _ = infer_infer_expr(env, body_expr); ({ (void)0; }); }); 0; }) : ({ (void)0; })); } else { ({ (void)0; }); } (void)0; }); } (void)0; }); ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)(len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type last_expr = _mv.value; ((infer_is_annotation_expr(last_expr)) ? type_env_env_get_unit_type(env) : infer_infer_expr(env, last_expr)); }) : (type_env_env_get_unit_type(env)); }); }) : type_env_env_get_unit_type(env));
                    type_env_env_pop_scope(env);
                    type_env_env_set_current_return(env, saved_return);
                    {
                        __auto_type arena = type_env_env_arena(env);
                        return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_function, SLOP_STR("Fn"), ((slop_option_string){.has_value = false}), SLOP_STR("void*"));
                    }
                }
            }
        } else if (string_eq(op, SLOP_STR("with-arena"))) {
            return infer_infer_with_arena_expr(env, expr);
        } else if (string_eq(op, SLOP_STR("set!"))) {
            infer_check_set_field_name(env, items, len, line, col);
            infer_check_set_target(env, items, len);
            if (len >= 3) {
                __auto_type _mv_1899 = ({ __auto_type _lst = items; size_t _idx = (size_t)(len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1899.has_value) {
                    __auto_type val_expr = _mv_1899.value;
                    {
                        __auto_type val_type = infer_infer_expr(env, val_expr);
                        __auto_type _mv_1900 = infer_set_target_type(env, items, len);
                        if (_mv_1900.has_value) {
                            __auto_type target_type = _mv_1900.value;
                            type_env_env_check_range_narrowing(env, SLOP_STR("assignment"), target_type, val_type, parser_sexpr_line(val_expr), parser_sexpr_col(val_expr));
                        } else if (!_mv_1900.has_value) {
                        }
                    }
                } else if (!_mv_1899.has_value) {
                }
            }
            return type_env_env_get_unit_type(env);
        } else if (string_eq(op, SLOP_STR("return"))) {
            if (len >= 2) {
                __auto_type _mv_1901 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1901.has_value) {
                    __auto_type ret_expr = _mv_1901.value;
                    {
                        __auto_type ret_type = infer_infer_expr(env, ret_expr);
                        __auto_type _mv_1902 = type_env_env_get_current_return(env);
                        if (_mv_1902.has_value) {
                            __auto_type declared = _mv_1902.value;
                            type_env_env_check_range_narrowing(env, SLOP_STR("return value"), declared, ret_type, parser_sexpr_line(ret_expr), parser_sexpr_col(ret_expr));
                        } else if (!_mv_1902.has_value) {
                        }
                    }
                } else if (!_mv_1901.has_value) {
                }
            }
            return type_env_env_get_never_type(env);
        } else if (string_eq(op, SLOP_STR("break")) || string_eq(op, SLOP_STR("continue"))) {
            return type_env_env_get_never_type(env);
        } else if ((string_eq(op, SLOP_STR("=="))) || (string_eq(op, SLOP_STR("!="))) || (string_eq(op, SLOP_STR("<"))) || (string_eq(op, SLOP_STR("<="))) || (string_eq(op, SLOP_STR(">"))) || (string_eq(op, SLOP_STR(">=")))) {
            if (len > 3) {
                __auto_type _mv_1903 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1903.has_value) {
                    __auto_type extra = _mv_1903.value;
                    type_env_env_add_error(env, types_comparison_operand_count_message(type_env_env_arena(env), op, (len - 1)), parser_sexpr_line(extra), parser_sexpr_col(extra));
                } else if (!_mv_1903.has_value) {
                }
            }
            infer_infer_body_exprs(env, expr, 1);
            return type_env_env_get_bool_type(env);
        } else if ((string_eq(op, SLOP_STR("and"))) || (string_eq(op, SLOP_STR("or"))) || (string_eq(op, SLOP_STR("not")))) {
            infer_infer_body_exprs(env, expr, 1);
            return type_env_env_get_bool_type(env);
        } else if ((string_eq(op, SLOP_STR("+"))) || (string_eq(op, SLOP_STR("-"))) || (string_eq(op, SLOP_STR("*"))) || (string_eq(op, SLOP_STR("/"))) || (string_eq(op, SLOP_STR("%")))) {
            return infer_infer_arith_expr(env, op, items, line, col);
        } else if (infer_is_bitwise_op(op)) {
            return infer_infer_arith_expr(env, op, items, line, col);
        } else if (string_eq(op, SLOP_STR("min")) || string_eq(op, SLOP_STR("max"))) {
            {
                __auto_type a_type = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type a_expr = _mv.value; infer_infer_expr(env, a_expr); }) : (type_env_env_get_unknown_type(env)); });
                __auto_type b_type = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type b_expr = _mv.value; infer_infer_expr(env, b_expr); }) : (a_type); });
                __auto_type result = infer_join_ranges(env, a_type, b_type);
                for (int64_t i = 3; i < len; i++) {
                    __auto_type _mv_1904 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_1904.has_value) {
                        __auto_type operand = _mv_1904.value;
                        result = infer_join_ranges(env, result, infer_infer_expr(env, operand));
                    } else if (!_mv_1904.has_value) {
                    }
                }
                return result;
            }
        } else if (string_eq(op, SLOP_STR("deref"))) {
            if (len >= 2) {
                __auto_type _mv_1905 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1905.has_value) {
                    __auto_type ptr_expr = _mv_1905.value;
                    {
                        __auto_type ptr_type = infer_infer_expr(env, ptr_expr);
                        if (types_resolved_type_is_pointer(ptr_type)) {
                            __auto_type _mv_1906 = (*ptr_type).inner_type;
                            if (_mv_1906.has_value) {
                                __auto_type inner = _mv_1906.value;
                                return inner;
                            } else if (!_mv_1906.has_value) {
                                return type_env_env_get_unit_type(env);
                            }
                            SLOP_UNREACHABLE();
                        } else {
                            return ptr_type;
                        }
                    }
                } else if (!_mv_1905.has_value) {
                    return type_env_env_get_unit_type(env);
                }
                SLOP_UNREACHABLE();
            } else {
                return type_env_env_get_unit_type(env);
            }
        } else if (string_eq(op, SLOP_STR("addr"))) {
            if (len >= 2) {
                __auto_type _mv_1907 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1907.has_value) {
                    __auto_type inner_expr = _mv_1907.value;
                    {
                        __auto_type inner_type = infer_infer_expr(env, inner_expr);
                        return type_env_env_make_ptr_type(env, infer_strip_value_range(env, inner_type));
                    }
                } else if (!_mv_1907.has_value) {
                    return type_env_env_get_unit_type(env);
                }
                SLOP_UNREACHABLE();
            } else {
                return type_env_env_get_unit_type(env);
            }
        } else if (string_eq(op, SLOP_STR("cast"))) {
            {
                __auto_type target_type = (((len >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type type_expr = _mv.value; ({ __auto_type type_name = parser_sexpr_get_symbol_name(type_expr); ((string_eq(type_name, SLOP_STR(""))) ? ((parser_sexpr_is_list(type_expr)) ? ({ __auto_type _mv = parser_sexpr_list_get(type_expr, 0); _mv.has_value ? ({ __auto_type head_expr = _mv.value; ({ __auto_type head_name = parser_sexpr_get_symbol_name(head_expr); (string_eq(head_name, SLOP_STR("Int")) ? types_resolved_type_with_range(type_env_env_arena(env), type_env_env_get_int_type(env), types_int_range_expr_bounds(type_expr)) : (string_eq(head_name, SLOP_STR("Ptr")) ? ({ __auto_type inner_type = infer_resolve_ptr_inner_type(env, type_expr); type_env_env_make_ptr_type(env, inner_type); }) : (string_eq(head_name, SLOP_STR("U8")) ? type_env_env_get_int_type(env) : (string_eq(head_name, SLOP_STR("U16")) ? type_env_env_get_int_type(env) : (string_eq(head_name, SLOP_STR("U32")) ? type_env_env_get_int_type(env) : (string_eq(head_name, SLOP_STR("U64")) ? type_env_env_get_int_type(env) : (string_eq(head_name, SLOP_STR("I8")) ? type_env_env_get_int_type(env) : (string_eq(head_name, SLOP_STR("I16")) ? type_env_env_get_int_type(env) : (string_eq(head_name, SLOP_STR("I32")) ? type_env_env_get_int_type(env) : (string_eq(head_name, SLOP_STR("I64")) ? type_env_env_get_int_type(env) : type_env_env_get_unknown_type(env))))))))))); }); }) : (type_env_env_get_unknown_type(env)); }) : type_env_env_get_unknown_type(env)) : ({ __auto_type _mv = type_env_env_lookup_type(env, type_name); _mv.has_value ? ({ __auto_type t = _mv.value; t; }) : ((string_eq(type_name, SLOP_STR("Int")) ? type_env_env_get_int_type(env) : (string_eq(type_name, SLOP_STR("Bool")) ? type_env_env_get_bool_type(env) : (string_eq(type_name, SLOP_STR("String")) ? type_env_env_get_string_type(env) : (string_eq(type_name, SLOP_STR("Unit")) ? type_env_env_get_unit_type(env) : type_env_env_get_unknown_type(env)))))); })); }); }) : (type_env_env_get_unknown_type(env)); }) : type_env_env_get_unknown_type(env));
                if (len >= 3) {
                    __auto_type _mv_1908 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_1908.has_value) {
                        __auto_type val_expr = _mv_1908.value;
                        {
                            __auto_type val_type = infer_infer_expr_quietly(env, val_expr);
                            type_env_env_check_range_narrowing(env, SLOP_STR("cast"), target_type, val_type, parser_sexpr_line(val_expr), parser_sexpr_col(val_expr));
                        }
                    } else if (!_mv_1908.has_value) {
                    }
                }
                return target_type;
            }
        } else if (string_eq(op, SLOP_STR("quote"))) {
            if (len >= 2) {
                __auto_type _mv_1909 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1909.has_value) {
                    __auto_type variant_expr = _mv_1909.value;
                    {
                        __auto_type variant_name = parser_sexpr_get_symbol_name(variant_expr);
                        if (string_eq(variant_name, SLOP_STR(""))) {
                            return type_env_env_get_unknown_type(env);
                        } else {
                            __auto_type _mv_1910 = type_env_env_lookup_variant(env, variant_name, line, col);
                            if (_mv_1910.has_value) {
                                __auto_type enum_type = _mv_1910.value;
                                return enum_type;
                            } else if (!_mv_1910.has_value) {
                                return type_env_env_get_unknown_type(env);
                            }
                            SLOP_UNREACHABLE();
                        }
                    }
                } else if (!_mv_1909.has_value) {
                    return type_env_env_get_unknown_type(env);
                }
                SLOP_UNREACHABLE();
            } else {
                return type_env_env_get_unknown_type(env);
            }
        } else if (string_eq(op, SLOP_STR("."))) {
            return infer_infer_field_access(env, expr, lst, line, col);
        } else if (string_eq(op, SLOP_STR("some"))) {
            if (len >= 2) {
                __auto_type _mv_1911 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1911.has_value) {
                    __auto_type inner_expr = _mv_1911.value;
                    {
                        __auto_type inner_type = infer_infer_expr(env, inner_expr);
                        return type_env_env_make_option_type(env, infer_strip_value_range(env, inner_type));
                    }
                } else if (!_mv_1911.has_value) {
                    return type_env_env_make_option_type(env, NULL);
                }
                SLOP_UNREACHABLE();
            } else {
                return type_env_env_make_option_type(env, NULL);
            }
        } else if (string_eq(op, SLOP_STR("none"))) {
            return type_env_env_make_option_type(env, NULL);
        } else if (string_eq(op, SLOP_STR("record-new"))) {
            {
                __auto_type rec_type = (((len >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type type_expr = _mv.value; ({ __auto_type type_name = parser_sexpr_get_symbol_name(type_expr); ((string_eq(type_name, SLOP_STR(""))) ? type_env_env_get_unit_type(env) : ({ __auto_type _mv = type_env_env_lookup_type(env, type_name); _mv.has_value ? ({ __auto_type t = _mv.value; t; }) : (({ infer_report_type_not_imported(env, type_name, line, col); type_env_env_get_unit_type(env); })); })); }); }) : (type_env_env_get_unit_type(env)); }) : type_env_env_get_unit_type(env));
                for (int64_t fi = 2; fi < len; fi++) {
                    __auto_type _mv_1912 = ({ __auto_type _lst = items; size_t _idx = (size_t)fi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_1912.has_value) {
                        __auto_type field_pair = _mv_1912.value;
                        if (parser_sexpr_is_list(field_pair) && (parser_sexpr_list_len(field_pair) >= 2)) {
                            __auto_type _mv_1913 = parser_sexpr_list_get(field_pair, 1);
                            if (_mv_1913.has_value) {
                                __auto_type val_expr = _mv_1913.value;
                                {
                                    __auto_type val_type = infer_infer_expr(env, val_expr);
                                    __auto_type _mv_1914 = parser_sexpr_list_get(field_pair, 0);
                                    if (_mv_1914.has_value) {
                                        __auto_type name_expr = _mv_1914.value;
                                        infer_check_field_narrowing(env, rec_type, parser_sexpr_get_symbol_name(name_expr), val_type, val_expr);
                                    } else if (!_mv_1914.has_value) {
                                    }
                                }
                            } else if (!_mv_1913.has_value) {
                            }
                        }
                    } else if (!_mv_1912.has_value) {
                    }
                }
                return rec_type;
            }
        } else if (string_eq(op, SLOP_STR("union-new"))) {
            infer_check_union_new_type(env, items, line, col);
            if (len >= 4) {
                __auto_type _mv_1915 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1915.has_value) {
                    __auto_type val_expr = _mv_1915.value;
                    {
                        __auto_type _ = infer_infer_expr(env, val_expr);
                    }
                } else if (!_mv_1915.has_value) {
                }
            }
            if (len >= 2) {
                __auto_type _mv_1916 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1916.has_value) {
                    __auto_type type_expr = _mv_1916.value;
                    {
                        __auto_type type_name = parser_sexpr_get_symbol_name(type_expr);
                        if (string_eq(type_name, SLOP_STR(""))) {
                            return type_env_env_get_unit_type(env);
                        } else {
                            __auto_type _mv_1917 = type_env_env_lookup_type(env, type_name);
                            if (_mv_1917.has_value) {
                                __auto_type t = _mv_1917.value;
                                return t;
                            } else if (!_mv_1917.has_value) {
                                infer_report_type_not_imported(env, type_name, line, col);
                                return type_env_env_get_unit_type(env);
                            }
                            SLOP_UNREACHABLE();
                        }
                    }
                } else if (!_mv_1916.has_value) {
                    return type_env_env_get_unit_type(env);
                }
                SLOP_UNREACHABLE();
            } else {
                return type_env_env_get_unit_type(env);
            }
        } else if (string_eq(op, SLOP_STR("hole"))) {
            {
                __auto_type hole_type = infer_resolve_hole_type(env, items, len);
                __auto_type raw_prompt = infer_get_hole_prompt(items, len);
                __auto_type arena = type_env_env_arena(env);
                __auto_type hole_msg = string_concat(arena, SLOP_STR("Unfilled hole: "), raw_prompt);
                type_env_env_add_error(env, hole_msg, line, col);
                return hole_type;
            }
        } else if (infer_is_chan_buffered_op(op) || infer_is_chan_op(op)) {
            return infer_infer_threading_builtin(env, op, expr, items, len, line, col);
        } else {
            __auto_type _mv_1918 = type_env_env_lookup_function(env, op);
            if (_mv_1918.has_value) {
                __auto_type sig = _mv_1918.value;
                if (infer_has_type_params(sig)) {
                    return infer_infer_generic_call(env, sig, expr, line, col);
                } else {
                    infer_check_fn_call_args(env, sig, expr, line, col);
                    return (*sig).return_type;
                }
            } else if (!_mv_1918.has_value) {
                __auto_type _mv_1919 = type_env_env_lookup_type(env, op);
                if (_mv_1919.has_value) {
                    __auto_type the_type = _mv_1919.value;
                    if (types_resolved_type_is_union(the_type)) {
                        infer_check_union_constructor(env, the_type, expr, items, len);
                    } else {
                        infer_check_constructor_args(env, the_type, items, len);
                    }
                    return the_type;
                } else if (!_mv_1919.has_value) {
                    if (string_eq(op, SLOP_STR("list-get"))) {
                        infer_check_builtin_args(env, SLOP_STR("list-get"), 2, (len - 1), line, col);
                        infer_infer_builtin_args(env, expr);
                        {
                            types_ResolvedType* elem_type = NULL;
                            if (len >= 2) {
                                __auto_type _mv_1920 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1920.has_value) {
                                    __auto_type list_arg = _mv_1920.value;
                                    {
                                        __auto_type list_type = infer_infer_expr(env, list_arg);
                                        if ((*list_type).kind == types_ResolvedTypeKind_rk_list) {
                                            __auto_type _mv_1921 = (*list_type).inner_type;
                                            if (_mv_1921.has_value) {
                                                __auto_type inner = _mv_1921.value;
                                                elem_type = inner;
                                            } else if (!_mv_1921.has_value) {
                                            }
                                        }
                                    }
                                } else if (!_mv_1920.has_value) {
                                }
                            }
                            return type_env_env_make_option_type(env, elem_type);
                        }
                    } else if (string_eq(op, SLOP_STR("list-len"))) {
                        infer_check_builtin_args(env, SLOP_STR("list-len"), 1, (len - 1), line, col);
                        return type_env_env_get_int_type(env);
                    } else if ((string_eq(op, SLOP_STR("is-none")) || string_eq(op, SLOP_STR("is-some"))) && ({ __auto_type _mv = type_env_env_lookup_var(env, op); _mv.has_value ? ({ __auto_type v = _mv.value; 0; }) : (1); })) {
                        infer_check_builtin_args(env, op, 1, (len - 1), line, col);
                        infer_check_option_predicate_arg(env, op, items, len, line, col);
                        return type_env_env_get_bool_type(env);
                    } else if (string_eq(op, SLOP_STR("unwrap")) && ({ __auto_type _mv = infer_env_lookup_callable(env, op); _mv.has_value ? ({ __auto_type v = _mv.value; 0; }) : (1); })) {
                        infer_check_unwrap_arg(env, items, line, col);
                        infer_infer_body_exprs(env, expr, 2);
                        return type_env_env_get_unknown_type(env);
                    } else if (string_eq(op, SLOP_STR("arena-alloc"))) {
                        if (len < 3) {
                            type_env_env_add_error(env, SLOP_STR("arena-alloc requires arena and type/size arguments"), line, col);
                            return type_env_env_get_int_type(env);
                        } else {
                            __auto_type _mv_1922 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_1922.has_value) {
                                __auto_type type_expr = _mv_1922.value;
                                {
                                    __auto_type type_name = parser_sexpr_get_symbol_name(type_expr);
                                    if (string_eq(type_name, SLOP_STR(""))) {
                                        if (parser_sexpr_is_list(type_expr)) {
                                            __auto_type _mv_1923 = parser_sexpr_list_get(type_expr, 0);
                                            if (_mv_1923.has_value) {
                                                __auto_type head_expr = _mv_1923.value;
                                                if (string_eq(parser_sexpr_get_symbol_name(head_expr), SLOP_STR("sizeof"))) {
                                                    __auto_type _mv_1924 = parser_sexpr_list_get(type_expr, 1);
                                                    if (_mv_1924.has_value) {
                                                        __auto_type sizeof_type_expr = _mv_1924.value;
                                                        {
                                                            __auto_type sizeof_type_name = parser_sexpr_get_symbol_name(sizeof_type_expr);
                                                            if (string_eq(sizeof_type_name, SLOP_STR(""))) {
                                                                return type_env_env_get_int_type(env);
                                                            } else {
                                                                __auto_type _mv_1925 = type_env_env_lookup_type(env, sizeof_type_name);
                                                                if (_mv_1925.has_value) {
                                                                    __auto_type resolved = _mv_1925.value;
                                                                    return type_env_env_make_ptr_type(env, resolved);
                                                                } else if (!_mv_1925.has_value) {
                                                                    return type_env_env_get_int_type(env);
                                                                }
                                                                SLOP_UNREACHABLE();
                                                            }
                                                        }
                                                    } else if (!_mv_1924.has_value) {
                                                        return type_env_env_get_int_type(env);
                                                    }
                                                    SLOP_UNREACHABLE();
                                                } else {
                                                    return type_env_env_get_int_type(env);
                                                }
                                            } else if (!_mv_1923.has_value) {
                                                return type_env_env_get_int_type(env);
                                            }
                                            SLOP_UNREACHABLE();
                                        } else {
                                            return type_env_env_get_int_type(env);
                                        }
                                    } else {
                                        __auto_type _mv_1926 = type_env_env_lookup_type(env, type_name);
                                        if (_mv_1926.has_value) {
                                            __auto_type resolved = _mv_1926.value;
                                            return type_env_env_make_ptr_type(env, resolved);
                                        } else if (!_mv_1926.has_value) {
                                            {
                                                __auto_type arena = type_env_env_arena(env);
                                                type_env_env_add_warning(env, string_concat(arena, SLOP_STR("arena-alloc: unknown type: "), type_name), line, col);
                                            }
                                            return type_env_env_get_int_type(env);
                                        }
                                        SLOP_UNREACHABLE();
                                    }
                                }
                            } else if (!_mv_1922.has_value) {
                                return type_env_env_get_int_type(env);
                            }
                            SLOP_UNREACHABLE();
                        }
                    } else if (string_eq(op, SLOP_STR("arena-new"))) {
                        infer_check_builtin_args(env, SLOP_STR("arena-new"), 1, (len - 1), line, col);
                        return type_env_env_get_arena_type(env);
                    } else if (string_eq(op, SLOP_STR("arena-free"))) {
                        infer_check_builtin_args(env, SLOP_STR("arena-free"), 1, (len - 1), line, col);
                        return type_env_env_get_unit_type(env);
                    } else if (string_eq(op, SLOP_STR("cast"))) {
                        return type_env_env_get_int_type(env);
                    } else if (string_eq(op, SLOP_STR("list-push"))) {
                        {
                            __auto_type n = infer_arena_option_len(env, SLOP_STR("list-push"), items, 3, line, col);
                            infer_check_builtin_args(env, SLOP_STR("list-push"), 2, (n - 1), line, col);
                            infer_infer_builtin_args_before(env, expr, n);
                            __auto_type _mv_1927 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_1927.has_value) {
                                __auto_type list_arg = _mv_1927.value;
                                infer_check_list_target(env, SLOP_STR("list-push"), list_arg, line, col);
                                infer_check_mutation(env, list_arg, infer_mutation_path(env, list_arg), types_MutationKind_mut_push);
                            } else if (!_mv_1927.has_value) {
                            }
                            infer_check_list_operands(env, SLOP_STR("list-push"), items, 0, line, col);
                            return type_env_env_get_unit_type(env);
                        }
                    } else if (string_eq(op, SLOP_STR("list-set")) && ({ __auto_type _mv = infer_env_lookup_callable(env, op); _mv.has_value ? ({ __auto_type v = _mv.value; 0; }) : (1); })) {
                        infer_check_builtin_args(env, SLOP_STR("list-set"), 3, (len - 1), line, col);
                        infer_infer_builtin_args(env, expr);
                        __auto_type _mv_1928 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_1928.has_value) {
                            __auto_type list_arg = _mv_1928.value;
                            infer_check_list_target(env, SLOP_STR("list-set"), list_arg, line, col);
                        } else if (!_mv_1928.has_value) {
                        }
                        infer_check_list_operands(env, SLOP_STR("list-set"), items, 1, line, col);
                        return type_env_env_get_bool_type(env);
                    } else if (string_eq(op, SLOP_STR("list-pop"))) {
                        infer_check_builtin_args(env, SLOP_STR("list-pop"), 1, (len - 1), line, col);
                        __auto_type _mv_1929 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_1929.has_value) {
                            __auto_type list_arg = _mv_1929.value;
                            infer_check_list_target(env, SLOP_STR("list-pop"), list_arg, line, col);
                            infer_check_mutation(env, list_arg, infer_mutation_path(env, list_arg), types_MutationKind_mut_pop);
                        } else if (!_mv_1929.has_value) {
                        }
                        return type_env_env_make_option_type(env, NULL);
                    } else if (string_eq(op, SLOP_STR("list-new"))) {
                        infer_check_builtin_args(env, SLOP_STR("list-new"), 2, (len - 1), line, col);
                        {
                            __auto_type arena = type_env_env_arena(env);
                            __auto_type list_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_list, SLOP_STR("List"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_list_t*"));
                            __auto_type elem_type = infer_list_elem_type_arg(env, items, 2);
                            if (elem_type != NULL) {
                                types_resolved_type_set_inner(list_type, elem_type);
                            }
                            return list_type;
                        }
                    } else if (string_eq(op, SLOP_STR("sexpr-is-list"))) {
                        return type_env_env_get_bool_type(env);
                    } else if (string_eq(op, SLOP_STR("sexpr-is-symbol"))) {
                        return type_env_env_get_bool_type(env);
                    } else if (string_eq(op, SLOP_STR("sexpr-list-len"))) {
                        return type_env_env_get_int_type(env);
                    } else if (string_eq(op, SLOP_STR("sexpr-list-get"))) {
                        return type_env_env_make_option_type(env, NULL);
                    } else if (string_eq(op, SLOP_STR("sexpr-get-symbol-name"))) {
                        return type_env_env_get_string_type(env);
                    } else if (string_eq(op, SLOP_STR("sexpr-line"))) {
                        return type_env_env_get_int_type(env);
                    } else if (string_eq(op, SLOP_STR("sexpr-col"))) {
                        return type_env_env_get_int_type(env);
                    } else if (string_eq(op, SLOP_STR("print")) || string_eq(op, SLOP_STR("println"))) {
                        for (int64_t pi = 1; pi < len; pi++) {
                            __auto_type _mv_1930 = ({ __auto_type _lst = items; size_t _idx = (size_t)pi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_1930.has_value) {
                                __auto_type arg = _mv_1930.value;
                                {
                                    __auto_type _ = infer_infer_expr(env, arg);
                                }
                            } else if (!_mv_1930.has_value) {
                            }
                        }
                        return type_env_env_get_unit_type(env);
                    } else if (string_eq(op, SLOP_STR("ok"))) {
                        {
                            __auto_type arena = type_env_env_arena(env);
                            __auto_type result_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_result, SLOP_STR("Result"), ((slop_option_string){.has_value = false}), SLOP_STR("Result"));
                            if (len >= 2) {
                                __auto_type _mv_1931 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1931.has_value) {
                                    __auto_type val_expr = _mv_1931.value;
                                    {
                                        __auto_type val_type = infer_infer_expr(env, val_expr);
                                        types_resolved_type_set_inner(result_type, infer_strip_value_range(env, val_type));
                                    }
                                } else if (!_mv_1931.has_value) {
                                }
                            }
                            return result_type;
                        }
                    } else if (string_eq(op, SLOP_STR("error"))) {
                        {
                            __auto_type arena = type_env_env_arena(env);
                            __auto_type result_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_result, SLOP_STR("Result"), ((slop_option_string){.has_value = false}), SLOP_STR("Result"));
                            if (len >= 2) {
                                __auto_type _mv_1932 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1932.has_value) {
                                    __auto_type val_expr = _mv_1932.value;
                                    {
                                        __auto_type val_type = infer_infer_expr(env, val_expr);
                                        types_resolved_type_set_inner2(result_type, infer_strip_value_range(env, val_type));
                                    }
                                } else if (!_mv_1932.has_value) {
                                }
                            }
                            return result_type;
                        }
                    } else if (string_eq(op, SLOP_STR("@"))) {
                        if (len >= 2) {
                            __auto_type _mv_1933 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_1933.has_value) {
                                __auto_type ptr_expr = _mv_1933.value;
                                {
                                    __auto_type ptr_type = infer_infer_expr(env, ptr_expr);
                                    if (types_resolved_type_is_pointer(ptr_type)) {
                                        __auto_type _mv_1934 = (*ptr_type).inner_type;
                                        if (_mv_1934.has_value) {
                                            __auto_type inner = _mv_1934.value;
                                            return inner;
                                        } else if (!_mv_1934.has_value) {
                                            return type_env_env_get_int_type(env);
                                        }
                                        SLOP_UNREACHABLE();
                                    } else {
                                        return type_env_env_get_int_type(env);
                                    }
                                }
                            } else if (!_mv_1933.has_value) {
                                return type_env_env_get_int_type(env);
                            }
                            SLOP_UNREACHABLE();
                        } else {
                            return type_env_env_get_int_type(env);
                        }
                    } else if (string_eq(op, SLOP_STR("some"))) {
                        return type_env_env_make_option_type(env, NULL);
                    } else if (string_eq(op, SLOP_STR("c-inline"))) {
                        return type_env_env_get_generic_type(env);
                    } else if (string_eq(op, SLOP_STR("map-new"))) {
                        infer_check_builtin_args(env, SLOP_STR("map-new"), 3, (len - 1), line, col);
                        {
                            __auto_type arena = type_env_env_arena(env);
                            types_ResolvedType* key_type = NULL;
                            types_ResolvedType* val_type = NULL;
                            if (len >= 3) {
                                __auto_type _mv_1935 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1935.has_value) {
                                    __auto_type type_expr = _mv_1935.value;
                                    {
                                        __auto_type type_name = parser_sexpr_get_symbol_name(type_expr);
                                        if (!(string_eq(type_name, SLOP_STR("")))) {
                                            __auto_type _mv_1936 = type_env_env_lookup_type(env, type_name);
                                            if (_mv_1936.has_value) {
                                                __auto_type t = _mv_1936.value;
                                                key_type = t;
                                            } else if (!_mv_1936.has_value) {
                                            }
                                        }
                                    }
                                } else if (!_mv_1935.has_value) {
                                }
                            }
                            if (len >= 4) {
                                __auto_type _mv_1937 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1937.has_value) {
                                    __auto_type type_expr = _mv_1937.value;
                                    {
                                        __auto_type type_name = parser_sexpr_get_symbol_name(type_expr);
                                        if (!(string_eq(type_name, SLOP_STR("")))) {
                                            __auto_type _mv_1938 = type_env_env_lookup_type(env, type_name);
                                            if (_mv_1938.has_value) {
                                                __auto_type t = _mv_1938.value;
                                                val_type = t;
                                            } else if (!_mv_1938.has_value) {
                                            }
                                        }
                                    }
                                } else if (!_mv_1937.has_value) {
                                }
                            }
                            {
                                __auto_type map_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_map, SLOP_STR("Map"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_map*"));
                                if (key_type != NULL) {
                                    types_resolved_type_set_inner(map_type, key_type);
                                }
                                if (val_type != NULL) {
                                    types_resolved_type_set_inner2(map_type, val_type);
                                }
                                return map_type;
                            }
                        }
                    } else if (string_eq(op, SLOP_STR("map-get"))) {
                        infer_check_builtin_args(env, SLOP_STR("map-get"), 2, (len - 1), line, col);
                        {
                            types_ResolvedType* val_type = NULL;
                            if (len >= 2) {
                                __auto_type _mv_1939 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1939.has_value) {
                                    __auto_type map_expr = _mv_1939.value;
                                    {
                                        __auto_type map_type = infer_infer_expr(env, map_expr);
                                        __auto_type _mv_1940 = (*map_type).inner_type2;
                                        if (_mv_1940.has_value) {
                                            __auto_type inner = _mv_1940.value;
                                            val_type = inner;
                                        } else if (!_mv_1940.has_value) {
                                        }
                                    }
                                } else if (!_mv_1939.has_value) {
                                }
                            }
                            return type_env_env_make_option_type(env, val_type);
                        }
                    } else if (string_eq(op, SLOP_STR("map-put"))) {
                        {
                            __auto_type n = infer_arena_option_len(env, SLOP_STR("map-put"), items, 4, line, col);
                            infer_check_builtin_args(env, SLOP_STR("map-put"), 3, (n - 1), line, col);
                            infer_check_map_put(env, items, n);
                            return type_env_env_get_unit_type(env);
                        }
                    } else if (string_eq(op, SLOP_STR("map-has"))) {
                        infer_check_builtin_args(env, SLOP_STR("map-has"), 2, (len - 1), line, col);
                        if (len >= 2) {
                            __auto_type _mv_1941 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_1941.has_value) {
                                __auto_type map_expr = _mv_1941.value;
                                {
                                    __auto_type map_type = infer_infer_expr(env, map_expr);
                                    __auto_type type_name = (*map_type).name;
                                    __auto_type arena = type_env_env_arena(env);
                                    if (std_strlib_starts_with(type_name, SLOP_STR("Option"))) {
                                        {
                                            __auto_type msg = string_concat(arena, SLOP_STR("map-has: expected Map, got "), string_concat(arena, type_name, SLOP_STR(" - use match to unwrap Option first")));
                                            type_env_env_add_error(env, msg, line, col);
                                        }
                                    }
                                }
                            } else if (!_mv_1941.has_value) {
                            }
                        }
                        return type_env_env_get_bool_type(env);
                    } else if (string_eq(op, SLOP_STR("map-len"))) {
                        infer_check_builtin_args(env, SLOP_STR("map-len"), 1, (len - 1), line, col);
                        infer_check_len_operand(env, SLOP_STR("map-len"), SLOP_STR("Map"), items, line, col);
                        return type_env_env_get_int_type(env);
                    } else if (string_eq(op, SLOP_STR("map-keys"))) {
                        infer_check_builtin_args(env, SLOP_STR("map-keys"), 1, (infer_arena_option_len(env, SLOP_STR("map-keys"), items, 2, line, col) - 1), line, col);
                        {
                            __auto_type arena = type_env_env_arena(env);
                            types_ResolvedType* key_type = NULL;
                            if (len >= 2) {
                                __auto_type _mv_1942 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1942.has_value) {
                                    __auto_type map_expr = _mv_1942.value;
                                    {
                                        __auto_type map_type = infer_infer_expr(env, map_expr);
                                        __auto_type _mv_1943 = (*map_type).inner_type;
                                        if (_mv_1943.has_value) {
                                            __auto_type inner = _mv_1943.value;
                                            key_type = inner;
                                        } else if (!_mv_1943.has_value) {
                                        }
                                    }
                                } else if (!_mv_1942.has_value) {
                                }
                            }
                            {
                                __auto_type list_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_list, SLOP_STR("List"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_list_t*"));
                                if (key_type != NULL) {
                                    types_resolved_type_set_inner(list_type, key_type);
                                }
                                return list_type;
                            }
                        }
                    } else if (string_eq(op, SLOP_STR("map-remove"))) {
                        infer_check_builtin_args(env, SLOP_STR("map-remove"), 2, (len - 1), line, col);
                        return type_env_env_get_unit_type(env);
                    } else if (string_eq(op, SLOP_STR("list"))) {
                        infer_infer_builtin_args_before(env, expr, infer_literal_arena_option_at(env, op, items, line, col));
                        infer_check_list_literal_type(env, items, line, col);
                        {
                            __auto_type arena = type_env_env_arena(env);
                            __auto_type list_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_list, SLOP_STR("List"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_list_t*"));
                            __auto_type elem_type = infer_list_elem_type_arg(env, items, 1);
                            if (elem_type != NULL) {
                                types_resolved_type_set_inner(list_type, elem_type);
                            }
                            return list_type;
                        }
                    } else if (string_eq(op, SLOP_STR("set"))) {
                        {
                            __auto_type arena = type_env_env_arena(env);
                            infer_literal_arena_option_at(env, op, items, line, col);
                            return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("Set"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_map*"));
                        }
                    } else if (string_eq(op, SLOP_STR("set-new"))) {
                        infer_check_builtin_args(env, SLOP_STR("set-new"), 2, (len - 1), line, col);
                        {
                            __auto_type arena = type_env_env_arena(env);
                            types_ResolvedType* elem_type = NULL;
                            if (len >= 3) {
                                __auto_type _mv_1944 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1944.has_value) {
                                    __auto_type type_expr = _mv_1944.value;
                                    {
                                        __auto_type type_name = parser_sexpr_get_symbol_name(type_expr);
                                        if (!(string_eq(type_name, SLOP_STR("")))) {
                                            __auto_type _mv_1945 = type_env_env_lookup_type(env, type_name);
                                            if (_mv_1945.has_value) {
                                                __auto_type t = _mv_1945.value;
                                                elem_type = t;
                                            } else if (!_mv_1945.has_value) {
                                            }
                                        }
                                    }
                                } else if (!_mv_1944.has_value) {
                                }
                            }
                            {
                                __auto_type set_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("Set"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_map*"));
                                if (elem_type != NULL) {
                                    types_resolved_type_set_inner(set_type, elem_type);
                                }
                                return set_type;
                            }
                        }
                    } else if (string_eq(op, SLOP_STR("set-put"))) {
                        {
                            __auto_type n = infer_arena_option_len(env, SLOP_STR("set-put"), items, 3, line, col);
                            infer_check_builtin_args(env, SLOP_STR("set-put"), 2, (n - 1), line, col);
                            return type_env_env_get_unit_type(env);
                        }
                    } else if (string_eq(op, SLOP_STR("set-has"))) {
                        infer_check_builtin_args(env, SLOP_STR("set-has"), 2, (len - 1), line, col);
                        return type_env_env_get_bool_type(env);
                    } else if (string_eq(op, SLOP_STR("set-remove"))) {
                        infer_check_builtin_args(env, SLOP_STR("set-remove"), 2, (len - 1), line, col);
                        return type_env_env_get_unit_type(env);
                    } else if (string_eq(op, SLOP_STR("set-len"))) {
                        infer_check_builtin_args(env, SLOP_STR("set-len"), 1, (len - 1), line, col);
                        infer_check_len_operand(env, SLOP_STR("set-len"), SLOP_STR("Set"), items, line, col);
                        return type_env_env_get_int_type(env);
                    } else if (string_eq(op, SLOP_STR("set-elements"))) {
                        infer_check_builtin_args(env, SLOP_STR("set-elements"), 1, (infer_arena_option_len(env, SLOP_STR("set-elements"), items, 2, line, col) - 1), line, col);
                        {
                            __auto_type arena = type_env_env_arena(env);
                            types_ResolvedType* elem_type = NULL;
                            if (len >= 2) {
                                __auto_type _mv_1946 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1946.has_value) {
                                    __auto_type set_expr = _mv_1946.value;
                                    {
                                        __auto_type set_type = infer_infer_expr(env, set_expr);
                                        __auto_type _mv_1947 = (*set_type).inner_type;
                                        if (_mv_1947.has_value) {
                                            __auto_type inner = _mv_1947.value;
                                            elem_type = inner;
                                        } else if (!_mv_1947.has_value) {
                                        }
                                    }
                                } else if (!_mv_1946.has_value) {
                                }
                            }
                            {
                                __auto_type list_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_list, SLOP_STR("List"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_list_t*"));
                                if (elem_type != NULL) {
                                    types_resolved_type_set_inner(list_type, elem_type);
                                }
                                return list_type;
                            }
                        }
                    } else if (string_eq(op, SLOP_STR("exists")) || (string_eq(op, SLOP_STR("forall")) || string_eq(op, SLOP_STR("implies")))) {
                        return type_env_env_get_unit_type(env);
                    } else {
                        {
                            __auto_type arena = type_env_env_arena(env);
                            __auto_type _mv_1948 = type_env_env_lookup_variant(env, op, line, col);
                            if (_mv_1948.has_value) {
                                __auto_type parent_type = _mv_1948.value;
                                {
                                    __auto_type tn = (*parent_type).name;
                                    __auto_type msg = ((types_resolved_type_is_union(parent_type)) ? std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 13 * sizeof(slop_string)), .len = 13, .cap = 13, .arena = arena }; _ll.data[0] = SLOP_STR("'"); _ll.data[1] = op; _ll.data[2] = SLOP_STR("' is a variant of '"); _ll.data[3] = tn; _ll.data[4] = SLOP_STR("'; build it with ("); _ll.data[5] = tn; _ll.data[6] = SLOP_STR(" ("); _ll.data[7] = op; _ll.data[8] = SLOP_STR(" ...)) or (union-new "); _ll.data[9] = tn; _ll.data[10] = SLOP_STR(" "); _ll.data[11] = op; _ll.data[12] = SLOP_STR(" ...)"); _ll; })) : std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 6 * sizeof(slop_string)), .len = 6, .cap = 6, .arena = arena }; _ll.data[0] = SLOP_STR("'"); _ll.data[1] = op; _ll.data[2] = SLOP_STR("' is a value of enum '"); _ll.data[3] = tn; _ll.data[4] = SLOP_STR("'; write it quoted, '"); _ll.data[5] = op; _ll; })));
                                    type_env_env_add_error(env, msg, line, col);
                                    return type_env_env_get_unknown_type(env);
                                }
                            } else if (!_mv_1948.has_value) {
                                __auto_type _mv_1949 = infer_env_lookup_callable(env, op);
                                if (_mv_1949.has_value) {
                                    __auto_type _ = _mv_1949.value;
                                    infer_infer_builtin_args(env, expr);
                                    return type_env_env_get_unknown_type(env);
                                } else if (!_mv_1949.has_value) {
                                    if (string_eq(op, SLOP_STR("bit-not")) && !(infer_env_has_local_or_constant(env, op))) {
                                        return infer_infer_bit_not_expr(env, items, line, col);
                                    } else {
                                        if (std_strlib_starts_with(op, SLOP_STR("set-")) || (std_strlib_starts_with(op, SLOP_STR("map-")) || (std_strlib_starts_with(op, SLOP_STR("list-")) || std_strlib_starts_with(op, SLOP_STR("arena-"))))) {
                                            {
                                                __auto_type msg = string_concat(arena, SLOP_STR("Unknown builtin: '"), string_concat(arena, op, SLOP_STR("'")));
                                                type_env_env_add_error(env, msg, line, col);
                                                return type_env_env_get_unknown_type(env);
                                            }
                                        } else {
                                            if (infer_string_contains_char(op, 45)) {
                                                {
                                                    __auto_type msg = string_concat(arena, SLOP_STR("Unknown function: '"), string_concat(arena, op, SLOP_STR("' - did you forget to import it?")));
                                                    type_env_env_add_error(env, msg, line, col);
                                                }
                                                infer_infer_builtin_args(env, expr);
                                                return type_env_env_get_unknown_type(env);
                                            } else {
                                                if (infer_report_type_not_imported(env, op, line, col)) {
                                                } else {
                                                    __auto_type _mv_1950 = type_env_env_lookup_function_direct(env, op);
                                                    if (_mv_1950.has_value) {
                                                        __auto_type sig = _mv_1950.value;
                                                        __auto_type _mv_1951 = (*sig).module_name;
                                                        if (_mv_1951.has_value) {
                                                            __auto_type def_mod = _mv_1951.value;
                                                            type_env_env_add_error(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("function '"); _ll.data[1] = op; _ll.data[2] = SLOP_STR("' is defined in module '"); _ll.data[3] = def_mod; _ll.data[4] = SLOP_STR("' but not imported"); _ll; })), line, col);
                                                        } else if (!_mv_1951.has_value) {
                                                        }
                                                    } else if (!_mv_1950.has_value) {
                                                    }
                                                }
                                                infer_infer_builtin_args(env, expr);
                                                return type_env_env_get_unknown_type(env);
                                            }
                                        }
                                    }
                                }
                                SLOP_UNREACHABLE();
                            }
                            SLOP_UNREACHABLE();
                        }
                    }
                }
                SLOP_UNREACHABLE();
            }
            SLOP_UNREACHABLE();
        }
    }
}

void infer_check_fn_call_args(type_env_TypeEnv* env, types_FnSignature* sig, types_SExpr* expr, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((sig != NULL)), "(!= sig nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type fn_name = (*sig).name;
        __auto_type params = (*sig).params;
        __auto_type num_params = ((int64_t)((params).len));
        __auto_type arena = type_env_env_arena(env);
        if (parser_sexpr_is_list(expr)) {
            {
                __auto_type num_args = (parser_sexpr_list_len(expr) - 1);
                if (num_args < num_params) {
                    {
                        __auto_type msg = string_concat(arena, SLOP_STR("'"), string_concat(arena, fn_name, string_concat(arena, SLOP_STR("' expects "), string_concat(arena, int_to_string(arena, num_params), string_concat(arena, SLOP_STR(" argument(s), got "), int_to_string(arena, num_args))))));
                        type_env_env_add_error(env, msg, line, col);
                    }
                } else if ((num_args > num_params) && !((*sig).is_variadic)) {
                    {
                        __auto_type msg = string_concat(arena, SLOP_STR("'"), string_concat(arena, fn_name, string_concat(arena, SLOP_STR("' expects "), string_concat(arena, int_to_string(arena, num_params), string_concat(arena, SLOP_STR(" argument(s), got "), int_to_string(arena, num_args))))));
                        type_env_env_add_error(env, msg, line, col);
                    }
                } else {
                    for (int64_t i = 0; i < num_params; i++) {
                        infer_check_single_arg(env, sig, expr, i, line, col);
                    }
                }
            }
        }
    }
}

void infer_check_single_arg(type_env_TypeEnv* env, types_FnSignature* sig, types_SExpr* expr, int64_t arg_idx, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((sig != NULL)), "(!= sig nil)");
    {
        __auto_type params = (*sig).params;
        __auto_type fn_name = (*sig).name;
        __auto_type arena = type_env_env_arena(env);
        __auto_type _mv_1952 = ({ __auto_type _lst = params; size_t _idx = (size_t)arg_idx; slop_option_types_ParamInfo _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_1952.has_value) {
            __auto_type param_info = _mv_1952.value;
            {
                __auto_type expected_type = param_info.param_type;
                __auto_type _mv_1953 = parser_sexpr_list_get(expr, (arg_idx + 1));
                if (_mv_1953.has_value) {
                    __auto_type arg_expr = _mv_1953.value;
                    {
                        __auto_type actual_type = infer_infer_expr(env, arg_expr);
                        __auto_type expected_name = (*expected_type).name;
                        __auto_type actual_name = (*actual_type).name;
                        if (((string_eq(actual_name, SLOP_STR("Option_T")) || std_strlib_starts_with(actual_name, SLOP_STR("Option_")))) && (!(std_strlib_starts_with(expected_name, SLOP_STR("Option_")))) && (((*expected_type).kind != types_ResolvedTypeKind_rk_option))) {
                            {
                                __auto_type parts = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                                ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("argument ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                ({ __auto_type _lst_p = &(parts); __auto_type _item = (int_to_string(arena, (arg_idx + 1))); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(" to '")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                ({ __auto_type _lst_p = &(parts); __auto_type _item = (fn_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("': expected ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                ({ __auto_type _lst_p = &(parts); __auto_type _item = (expected_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(", got ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                ({ __auto_type _lst_p = &(parts); __auto_type _item = (actual_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(" - use match to unwrap")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                type_env_env_add_error(env, std_strlib_string_build(arena, parts), line, col);
                            }
                        }
                        if (infer_types_incompatible(expected_type, actual_type)) {
                            {
                                __auto_type msg = std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 8 * sizeof(slop_string)), .len = 8, .cap = 8, .arena = arena }; _ll.data[0] = SLOP_STR("argument "); _ll.data[1] = int_to_string(arena, (arg_idx + 1)); _ll.data[2] = SLOP_STR(" to '"); _ll.data[3] = fn_name; _ll.data[4] = SLOP_STR("': expected "); _ll.data[5] = infer_type_display_name(arena, expected_type, actual_type); _ll.data[6] = SLOP_STR(", got "); _ll.data[7] = infer_type_display_name(arena, actual_type, expected_type); _ll; }));
                                type_env_env_add_error(env, msg, line, col);
                            }
                        }
                        type_env_env_check_range_narrowing(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("argument "); _ll.data[1] = int_to_string(arena, (arg_idx + 1)); _ll.data[2] = SLOP_STR(" to '"); _ll.data[3] = fn_name; _ll.data[4] = SLOP_STR("'"); _ll; })), expected_type, actual_type, parser_sexpr_line(arg_expr), parser_sexpr_col(arg_expr));
                    }
                } else if (!_mv_1953.has_value) {
                }
            }
        } else if (!_mv_1952.has_value) {
        }
    }
}

slop_option_types_ResolvedType_ptr infer_env_lookup_callable(type_env_TypeEnv* env, slop_string name) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1954 = type_env_env_lookup_var(env, name);
    if (_mv_1954.has_value) {
        __auto_type var_type = _mv_1954.value;
        if (((*var_type).kind == types_ResolvedTypeKind_rk_function) || string_eq((*var_type).name, SLOP_STR("Unknown"))) {
            return (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = var_type};
        } else {
            return (slop_option_types_ResolvedType_ptr){.has_value = false};
        }
    } else if (!_mv_1954.has_value) {
        return (slop_option_types_ResolvedType_ptr){.has_value = false};
    }
    SLOP_UNREACHABLE();
}

uint8_t infer_env_has_local_or_constant(type_env_TypeEnv* env, slop_string name) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1955 = type_env_env_lookup_var(env, name);
    if (_mv_1955.has_value) {
        __auto_type _ = _mv_1955.value;
        return 1;
    } else if (!_mv_1955.has_value) {
        __auto_type _mv_1956 = type_env_env_lookup_constant(env, name);
        if (_mv_1956.has_value) {
            __auto_type _ = _mv_1956.value;
            return 1;
        } else if (!_mv_1956.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    }
    SLOP_UNREACHABLE();
}

uint8_t infer_types_incompatible(types_ResolvedType* expected, types_ResolvedType* actual) {
    {
        __auto_type expected_name = (*expected).name;
        __auto_type actual_name = (*actual).name;
        return ((!(infer_types_equal(expected, actual))) && (!(string_eq(actual_name, SLOP_STR("Unknown")))) && (!(string_eq(actual_name, SLOP_STR("T")))) && (!(string_eq(expected_name, SLOP_STR("Unknown")))) && (!(string_eq(expected_name, SLOP_STR("T")))) && (!((string_eq(actual_name, SLOP_STR("Option_T")) && std_strlib_starts_with(expected_name, SLOP_STR("Option_"))))) && (!(string_eq(actual_name, SLOP_STR("Ptr_T")))) && (!(std_strlib_starts_with(actual_name, SLOP_STR("Ptr_Ptr_")))) && (!((string_eq(actual_name, SLOP_STR("Unit")) && std_strlib_starts_with(expected_name, SLOP_STR("Ptr_"))))) && (!((std_strlib_starts_with(actual_name, SLOP_STR("Ptr_")) && string_eq(expected_name, SLOP_STR("Ptr_Void"))))) && (!((infer_is_integer_like(actual) && infer_is_integer_like(expected)))));
    }
}

uint8_t infer_is_integer_like(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type r = infer_resolve_alias_chain(t);
        return ((infer_is_integer_type((*t).name)) || (infer_is_integer_type((*r).name)) || ((((*r).kind == types_ResolvedTypeKind_rk_range) && ({ __auto_type _mv = (*r).inner_type; _mv.has_value ? ({ __auto_type base = _mv.value; infer_is_integer_type((*base).name); }) : (0); }))));
    }
}

void infer_report_operand_mismatch(type_env_TypeEnv* env, slop_string op, slop_string what, slop_string expected, slop_string actual, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type parts = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("'")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (op); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("' ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (what); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(": expected ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (expected); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(", got ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (actual); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        type_env_env_add_error(env, std_strlib_string_build(arena, parts), line, col);
    }
}

void infer_check_list_operands(type_env_TypeEnv* env, slop_string op, slop_list_types_SExpr_ptr items, uint8_t has_index, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1957 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_1957.has_value) {
        __auto_type list_arg = _mv_1957.value;
        {
            __auto_type list_type = infer_infer_expr(env, list_arg);
            __auto_type list_name = (*list_type).name;
            if ((((*list_type).kind != types_ResolvedTypeKind_rk_list)) && (!(string_eq(list_name, SLOP_STR("Unknown")))) && (!(string_eq(list_name, SLOP_STR("T"))))) {
                infer_report_operand_mismatch(env, op, SLOP_STR("needs a list"), SLOP_STR("List"), list_name, line, col);
            } else {
                {
                    __auto_type elem_index = ((has_index) ? 3 : 2);
                    if (has_index) {
                        __auto_type _mv_1958 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_1958.has_value) {
                            __auto_type idx_arg = _mv_1958.value;
                            {
                                __auto_type idx_type = infer_infer_expr(env, idx_arg);
                                __auto_type idx_name = (*idx_type).name;
                                if ((!(infer_is_integer_type(idx_name))) && (!(string_eq(idx_name, SLOP_STR("Unknown")))) && (!(string_eq(idx_name, SLOP_STR("T"))))) {
                                    infer_report_operand_mismatch(env, op, SLOP_STR("needs an integer index"), SLOP_STR("Int"), idx_name, line, col);
                                }
                            }
                        } else if (!_mv_1958.has_value) {
                        }
                    }
                    __auto_type _mv_1959 = (*list_type).inner_type;
                    if (_mv_1959.has_value) {
                        __auto_type elem_type = _mv_1959.value;
                        __auto_type _mv_1960 = ({ __auto_type _lst = items; size_t _idx = (size_t)elem_index; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_1960.has_value) {
                            __auto_type value_arg = _mv_1960.value;
                            {
                                __auto_type value_type = infer_infer_expr(env, value_arg);
                                if (infer_types_incompatible(elem_type, value_type)) {
                                    infer_report_operand_mismatch(env, op, SLOP_STR("element type"), (*elem_type).name, (*value_type).name, line, col);
                                }
                                {
                                    __auto_type arena = type_env_env_arena(env);
                                    type_env_env_check_range_narrowing(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("'"); _ll.data[1] = op; _ll.data[2] = SLOP_STR("' element"); _ll; })), elem_type, value_type, parser_sexpr_line(value_arg), parser_sexpr_col(value_arg));
                                }
                            }
                        } else if (!_mv_1960.has_value) {
                        }
                    } else if (!_mv_1959.has_value) {
                    }
                }
            }
        }
    } else if (!_mv_1957.has_value) {
    }
}

int64_t infer_float_rank(slop_string name) {
    if (string_eq(name, SLOP_STR("F64"))) {
        return 3;
    } else if (string_eq(name, SLOP_STR("F32"))) {
        return 2;
    } else if (string_eq(name, SLOP_STR("Float"))) {
        return 1;
    } else {
        return 0;
    }
}

types_ResolvedType* infer_arith_base_type(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    if ((*t).kind == types_ResolvedTypeKind_rk_range) {
        __auto_type _mv_1961 = (*t).inner_type;
        if (_mv_1961.has_value) {
            __auto_type base = _mv_1961.value;
            return infer_resolve_alias_chain(base);
        } else if (!_mv_1961.has_value) {
            return t;
        }
        SLOP_UNREACHABLE();
    } else {
        return t;
    }
}

infer_ArithClass infer_arith_operand_class(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type base = infer_arith_base_type(t);
        __auto_type kind = (*base).kind;
        __auto_type name = (*base).name;
        if ((string_eq(name, SLOP_STR("Unknown"))) || (string_eq(name, SLOP_STR("T"))) || ((kind == types_ResolvedTypeKind_rk_typevar)) || ((kind == types_ResolvedTypeKind_rk_never))) {
            return infer_ArithClass_arith_permissive;
        } else if (infer_is_integer_type(name)) {
            return infer_ArithClass_arith_integer;
        } else if (infer_float_rank(name) > 0) {
            return infer_ArithClass_arith_floating;
        } else if ((kind == types_ResolvedTypeKind_rk_ptr) && !(string_eq(name, SLOP_STR("<nil>")))) {
            return infer_ArithClass_arith_pointer;
        } else if (((kind == types_ResolvedTypeKind_rk_primitive)) && (!(infer_checker_is_primitive_type(name))) && (!(string_eq(name, SLOP_STR("Char")))) && (!(string_eq(name, SLOP_STR("Void"))))) {
            return infer_ArithClass_arith_permissive;
        } else {
            return infer_ArithClass_arith_other;
        }
    }
}

uint8_t infer_is_bitwise_op(slop_string op) {
    return ((string_eq(op, SLOP_STR("<<"))) || (string_eq(op, SLOP_STR(">>"))) || (string_eq(op, SLOP_STR("&"))) || (string_eq(op, SLOP_STR("|"))) || (string_eq(op, SLOP_STR("^"))) || (string_eq(op, SLOP_STR("bit-and"))) || (string_eq(op, SLOP_STR("bit-or"))) || (string_eq(op, SLOP_STR("bit-xor"))));
}

types_ResolvedType* infer_infer_bit_not_expr(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    infer_check_builtin_args(env, SLOP_STR("bit-not"), 1, (((int64_t)((items).len)) - 1), line, col);
    return infer_infer_arith_expr(env, SLOP_STR("bit-not"), items, line, col);
}

types_ResolvedType* infer_list_elem_type_arg(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t idx) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1962 = ({ __auto_type _lst = items; size_t _idx = (size_t)idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_1962.has_value) {
        __auto_type type_expr = _mv_1962.value;
        if (parser_sexpr_is_list(type_expr)) {
            return infer_resolve_complex_type_expr(env, type_expr);
        } else {
            {
                __auto_type tname = parser_sexpr_get_symbol_name(type_expr);
                if (string_eq(tname, SLOP_STR(""))) {
                    return NULL;
                } else {
                    return infer_resolve_simple_type(env, tname);
                }
            }
        }
    } else if (!_mv_1962.has_value) {
        return NULL;
    }
    SLOP_UNREACHABLE();
}

void infer_check_list_literal_type(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1963 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_1963.has_value) {
        __auto_type first = _mv_1963.value;
        if (parser_sexpr_is_number(first) || parser_sexpr_is_string(first)) {
            {
                __auto_type has_pos = (parser_sexpr_line(first) > 0);
                type_env_env_add_error(env, SLOP_STR("a list literal needs its element type before its elements, as in (list Int 1 2 3)"), ((has_pos) ? parser_sexpr_line(first) : line), ((has_pos) ? parser_sexpr_col(first) : col));
            }
        }
    } else if (!_mv_1963.has_value) {
    }
}

types_ResolvedType* infer_infer_arith_expr(type_env_TypeEnv* env, slop_string op, slop_list_types_SExpr_ptr items, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type int_only = ((string_eq(op, SLOP_STR("%"))) || (string_eq(op, SLOP_STR("bit-not"))) || (infer_is_bitwise_op(op)));
        __auto_type len = ((int64_t)((items).len));
        __auto_type result = type_env_env_get_int_type(env);
        __auto_type acc = types_range_bounds_unbounded();
        uint8_t seen_operand = 0;
        for (int64_t i = 1; i < len; i++) {
            __auto_type _mv_1964 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1964.has_value) {
                __auto_type operand = _mv_1964.value;
                {
                    __auto_type raw_type = infer_infer_expr(env, operand);
                    __auto_type op_type = infer_resolve_alias_chain(raw_type);
                    __auto_type cls = infer_arith_operand_class(op_type);
                    __auto_type shown = (*raw_type).name;
                    __auto_type has_pos = (parser_sexpr_line(operand) > 0);
                    __auto_type op_line = ((has_pos) ? parser_sexpr_line(operand) : line);
                    __auto_type op_col = ((has_pos) ? parser_sexpr_col(operand) : col);
                    __auto_type bounds = ({ __auto_type _mv = type_env_env_type_range(raw_type); _mv.has_value ? ({ __auto_type b = _mv.value; b; }) : (types_range_bounds_unbounded()); });
                    if (!(seen_operand)) {
                        acc = bounds;
                    } else if (string_eq(op, SLOP_STR("+"))) {
                        acc = types_range_add(acc, bounds);
                    } else if (string_eq(op, SLOP_STR("-"))) {
                        acc = types_range_sub(acc, bounds);
                    } else if (string_eq(op, SLOP_STR("*"))) {
                        acc = types_range_mul(acc, bounds);
                    } else {
                        acc = types_range_bounds_unbounded();
                    }
                    seen_operand = 1;
                    if ((cls == infer_ArithClass_arith_floating) && int_only) {
                        infer_report_operand_mismatch(env, op, SLOP_STR("needs an integer operand"), SLOP_STR("Int"), shown, op_line, op_col);
                    } else if (cls == infer_ArithClass_arith_floating) {
                        {
                            __auto_type base = infer_arith_base_type(op_type);
                            if (infer_float_rank((*base).name) > infer_float_rank((*result).name)) {
                                result = base;
                            }
                        }
                    } else if (cls == infer_ArithClass_arith_pointer) {
                        type_env_env_add_error(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("'"); _ll.data[1] = op; _ll.data[2] = SLOP_STR("' does not do pointer arithmetic: got "); _ll.data[3] = shown; _ll.data[4] = SLOP_STR("; cast the pointer to Int first"); _ll; })), op_line, op_col);
                    } else if (cls == infer_ArithClass_arith_other) {
                        infer_report_operand_mismatch(env, op, ((int_only) ? SLOP_STR("needs an integer operand") : SLOP_STR("needs a numeric operand")), ((int_only) ? SLOP_STR("Int") : SLOP_STR("Int or Float")), shown, op_line, op_col);
                    } else {
                    }
                }
            } else if (!_mv_1964.has_value) {
            }
        }
        if ((string_eq((*result).name, SLOP_STR("Int"))) && (((string_eq(op, SLOP_STR("+"))) || (string_eq(op, SLOP_STR("-"))) || (string_eq(op, SLOP_STR("*"))))) && ((acc.has_min || acc.has_max))) {
            return types_resolved_type_with_range(arena, result, (slop_option_types_RangeBounds){.has_value = 1, .value = acc});
        } else {
            return result;
        }
    }
}

types_ResolvedType* infer_infer_expr_quietly(type_env_TypeEnv* env, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type saved_diags = type_env_env_get_diagnostics(env);
        __auto_type t = infer_infer_expr(env, expr);
        (*env).diagnostics = saved_diags;
        return t;
    }
}

types_ResolvedType* infer_resolve_type_expr_quietly(type_env_TypeEnv* env, types_SExpr* type_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type saved_diags = type_env_env_get_diagnostics(env);
        __auto_type t = infer_resolve_type_expr(env, type_expr);
        (*env).diagnostics = saved_diags;
        return t;
    }
}

types_ResolvedType* infer_join_ranges(type_env_TypeEnv* env, types_ResolvedType* a, types_ResolvedType* b) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((a != NULL)), "(!= a nil)");
    SLOP_PRE(((b != NULL)), "(!= b nil)");
    __auto_type _mv_1965 = type_env_env_type_range(a);
    if (_mv_1965.has_value) {
        __auto_type ra = _mv_1965.value;
        __auto_type _mv_1966 = type_env_env_type_range(b);
        if (_mv_1966.has_value) {
            __auto_type rb = _mv_1966.value;
            return types_resolved_type_with_range(type_env_env_arena(env), a, (slop_option_types_RangeBounds){.has_value = 1, .value = types_range_union(ra, rb)});
        } else if (!_mv_1966.has_value) {
            return types_resolved_type_with_range(type_env_env_arena(env), a, (slop_option_types_RangeBounds){.has_value = 1, .value = types_range_bounds_unbounded()});
        }
        SLOP_UNREACHABLE();
    } else if (!_mv_1965.has_value) {
        return a;
    }
    SLOP_UNREACHABLE();
}

types_ResolvedType* infer_strip_value_range(type_env_TypeEnv* env, types_ResolvedType* t) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    __auto_type _mv_1967 = (*t).range;
    if (_mv_1967.has_value) {
        __auto_type _ = _mv_1967.value;
        if ((*t).kind == types_ResolvedTypeKind_rk_range) {
            return t;
        } else {
            return types_resolved_type_with_range(type_env_env_arena(env), t, ((slop_option_types_RangeBounds){.has_value = false}));
        }
    } else if (!_mv_1967.has_value) {
        return t;
    }
    SLOP_UNREACHABLE();
}

types_ResolvedType* infer_let_bound_type(type_env_TypeEnv* env, slop_string var_name, slop_option_types_SExpr_ptr type_expr, types_ResolvedType* val_type, types_SExpr* val_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((val_type != NULL)), "(!= val-type nil)");
    __auto_type _mv_1968 = type_expr;
    if (_mv_1968.has_value) {
        __auto_type te = _mv_1968.value;
        {
            __auto_type declared = infer_resolve_type_expr_quietly(env, te);
            __auto_type _mv_1969 = type_env_env_type_range(declared);
            if (_mv_1969.has_value) {
                __auto_type _ = _mv_1969.value;
                {
                    __auto_type arena = type_env_env_arena(env);
                    type_env_env_check_range_narrowing(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("'"); _ll.data[1] = var_name; _ll.data[2] = SLOP_STR("'"); _ll; })), declared, val_type, parser_sexpr_line(val_expr), parser_sexpr_col(val_expr));
                    return declared;
                }
            } else if (!_mv_1969.has_value) {
                return infer_strip_value_range(env, val_type);
            }
            SLOP_UNREACHABLE();
        }
    } else if (!_mv_1968.has_value) {
        return infer_strip_value_range(env, val_type);
    }
    SLOP_UNREACHABLE();
}

types_ResolvedType* infer_resolve_type_expr(type_env_TypeEnv* env, types_SExpr* type_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type type_name = parser_sexpr_get_symbol_name(type_expr);
        if (!(string_eq(type_name, SLOP_STR("")))) {
            return infer_resolve_simple_type(env, type_name);
        } else if (parser_sexpr_is_list(type_expr)) {
            return infer_resolve_complex_type_expr(env, type_expr);
        } else {
            return type_env_env_get_unknown_type(env);
        }
    }
}

slop_option_types_ResolvedType_ptr infer_fn_declared_return(type_env_TypeEnv* env, slop_string fn_name) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1970 = type_env_env_lookup_function(env, fn_name);
    if (_mv_1970.has_value) {
        __auto_type sig = _mv_1970.value;
        return (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = (*sig).return_type};
    } else if (!_mv_1970.has_value) {
        return (slop_option_types_ResolvedType_ptr){.has_value = false};
    }
    SLOP_UNREACHABLE();
}

slop_option_types_ResolvedType_ptr infer_set_target_type(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1971 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_1971.has_value) {
        __auto_type target = _mv_1971.value;
        if (len >= 4) {
            __auto_type _mv_1972 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1972.has_value) {
                __auto_type f = _mv_1972.value;
                {
                    __auto_type obj_type = infer_infer_expr_quietly(env, target);
                    __auto_type rec_type = ((types_resolved_type_is_pointer(obj_type)) ? ({ __auto_type _mv = (*obj_type).inner_type; _mv.has_value ? ({ __auto_type inner = _mv.value; inner; }) : (obj_type); }) : obj_type);
                    return types_resolved_type_get_field_type(rec_type, parser_sexpr_get_symbol_name(f));
                }
            } else if (!_mv_1972.has_value) {
                return (slop_option_types_ResolvedType_ptr){.has_value = false};
            }
            SLOP_UNREACHABLE();
        } else {
            {
                __auto_type name = parser_sexpr_get_symbol_name(target);
                if (parser_sexpr_is_list(target)) {
                    return (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = infer_infer_expr_quietly(env, target)};
                } else if (string_eq(name, SLOP_STR(""))) {
                    return (slop_option_types_ResolvedType_ptr){.has_value = false};
                } else if (infer_string_contains_char(name, 46)) {
                    return (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = infer_infer_expr_quietly(env, target)};
                } else {
                    return type_env_env_lookup_var(env, name);
                }
            }
        }
    } else if (!_mv_1971.has_value) {
        return (slop_option_types_ResolvedType_ptr){.has_value = false};
    }
    SLOP_UNREACHABLE();
}

void infer_check_field_narrowing(type_env_TypeEnv* env, types_ResolvedType* rec_type, slop_string field_name, types_ResolvedType* val_type, types_SExpr* val_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((rec_type != NULL)), "(!= rec-type nil)");
    __auto_type _mv_1973 = types_resolved_type_get_field_type(rec_type, field_name);
    if (_mv_1973.has_value) {
        __auto_type field_type = _mv_1973.value;
        {
            __auto_type arena = type_env_env_arena(env);
            type_env_env_check_range_narrowing(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 4 * sizeof(slop_string)), .len = 4, .cap = 4, .arena = arena }; _ll.data[0] = SLOP_STR("field '"); _ll.data[1] = field_name; _ll.data[2] = SLOP_STR("' of "); _ll.data[3] = (*rec_type).name; _ll; })), field_type, val_type, parser_sexpr_line(val_expr), parser_sexpr_col(val_expr));
        }
    } else if (!_mv_1973.has_value) {
    }
}

void infer_check_union_new_type(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1974 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_1974.has_value) {
        __auto_type type_expr = _mv_1974.value;
        {
            __auto_type name = parser_sexpr_get_symbol_name(type_expr);
            __auto_type has_pos = (parser_sexpr_line(type_expr) > 0);
            if ((string_eq(name, SLOP_STR("Result")) || string_eq(name, SLOP_STR("Option"))) && ({ __auto_type _mv = type_env_env_lookup_type(env, name); _mv.has_value ? ({ __auto_type t = _mv.value; !(types_resolved_type_is_union(t)); }) : (1); })) {
                type_env_env_add_error(env, ((string_eq(name, SLOP_STR("Result"))) ? SLOP_STR("union-new does not build a Result; write (ok v) or (error e)") : SLOP_STR("union-new does not build an Option; write (some v) or (none)")), ((has_pos) ? parser_sexpr_line(type_expr) : line), ((has_pos) ? parser_sexpr_col(type_expr) : col));
            }
        }
    } else if (!_mv_1974.has_value) {
    }
}

void infer_check_union_constructor(type_env_TypeEnv* env, types_ResolvedType* the_type, types_SExpr* expr, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((the_type != NULL)), "(!= the-type nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type type_name = (*the_type).name;
        if (len != 2) {
            {
                __auto_type at = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type a = _mv.value; a; }) : (expr); });
                type_env_env_add_error(env, types_union_type_constructor_message(arena, type_name), parser_sexpr_line(at), parser_sexpr_col(at));
            }
        } else {
            __auto_type _mv_1975 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1975.has_value) {
                __auto_type tag_expr = _mv_1975.value;
                {
                    __auto_type tag = SLOP_STR("");
                    __auto_type args = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                    __auto_type _mv_1976 = (*tag_expr);
                    switch (_mv_1976.tag) {
                        case types_SExpr_sym:
                        {
                            __auto_type sym = _mv_1976.data.sym;
                            tag = sym.name;
                            break;
                        }
                        case types_SExpr_lst:
                        {
                            __auto_type tag_list = _mv_1976.data.lst;
                            {
                                __auto_type tag_items = tag_list.items;
                                __auto_type _mv_1977 = ({ __auto_type _lst = tag_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1977.has_value) {
                                    __auto_type head = _mv_1977.value;
                                    __auto_type _mv_1978 = (*head);
                                    switch (_mv_1978.tag) {
                                        case types_SExpr_sym:
                                        {
                                            __auto_type head_sym = _mv_1978.data.sym;
                                            tag = head_sym.name;
                                            for (int64_t ai = 1; ai < ((int64_t)((tag_items).len)); ai++) {
                                                __auto_type _mv_1979 = ({ __auto_type _lst = tag_items; size_t _idx = (size_t)ai; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_1979.has_value) {
                                                    __auto_type a = _mv_1979.value;
                                                    ({ __auto_type _lst_p = &(args); __auto_type _item = (a); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                } else if (!_mv_1979.has_value) {
                                                }
                                            }
                                            break;
                                        }
                                        default: {
                                            break;
                                        }
                                    }
                                } else if (!_mv_1977.has_value) {
                                }
                            }
                            break;
                        }
                        default: {
                            break;
                        }
                    }
                    if (string_eq(tag, SLOP_STR(""))) {
                        type_env_env_add_error(env, types_union_type_constructor_message(arena, type_name), parser_sexpr_line(tag_expr), parser_sexpr_col(tag_expr));
                    } else if (({ __auto_type _mv = types_resolved_type_get_variant_index(the_type, tag); _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
                        type_env_env_add_error(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("'"); _ll.data[1] = tag; _ll.data[2] = SLOP_STR("' is not a variant of '"); _ll.data[3] = type_name; _ll.data[4] = SLOP_STR("'"); _ll; })), parser_sexpr_line(tag_expr), parser_sexpr_col(tag_expr));
                    } else {
                        {
                            __auto_type want = ((int64_t)((types_resolved_type_get_variant_payloads(arena, the_type, tag)).len));
                            if (want != ((int64_t)((args).len))) {
                                type_env_env_add_error(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 8 * sizeof(slop_string)), .len = 8, .cap = 8, .arena = arena }; _ll.data[0] = SLOP_STR("variant '"); _ll.data[1] = tag; _ll.data[2] = SLOP_STR("' of '"); _ll.data[3] = type_name; _ll.data[4] = SLOP_STR("' takes "); _ll.data[5] = int_to_string(arena, want); _ll.data[6] = SLOP_STR(" payload(s), got "); _ll.data[7] = int_to_string(arena, ((int64_t)((args).len))); _ll; })), parser_sexpr_line(tag_expr), parser_sexpr_col(tag_expr));
                            } else {
                                {
                                    __auto_type _coll = args;
                                    for (size_t _i = 0; _i < _coll.len; _i++) {
                                        __auto_type a = _coll.data[_i];
                                        {
                                            __auto_type _ = infer_infer_expr_quietly(env, a);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            } else if (!_mv_1975.has_value) {
            }
        }
    }
}

void infer_check_constructor_args(type_env_TypeEnv* env, types_ResolvedType* the_type, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((the_type != NULL)), "(!= the-type nil)");
    {
        __auto_type fields = (*the_type).fields;
        __auto_type is_range = ({ __auto_type _mv = type_env_env_type_range(the_type); _mv.has_value ? ({ __auto_type _ = _mv.value; 1; }) : (0); });
        for (int64_t i = 1; i < len; i++) {
            __auto_type _mv_1980 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1980.has_value) {
                __auto_type arg = _mv_1980.value;
                {
                    __auto_type arg_type = infer_infer_expr_quietly(env, arg);
                    if (is_range) {
                        if (i == 1) {
                            type_env_env_check_range_narrowing(env, SLOP_STR("constructor"), the_type, arg_type, parser_sexpr_line(arg), parser_sexpr_col(arg));
                        }
                    } else {
                        __auto_type _mv_1981 = ({ __auto_type _lst = fields; size_t _idx = (size_t)(i - 1); slop_option_types_ResolvedField _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_1981.has_value) {
                            __auto_type field = _mv_1981.value;
                            infer_check_field_narrowing(env, the_type, field.name, arg_type, arg);
                        } else if (!_mv_1981.has_value) {
                        }
                    }
                }
            } else if (!_mv_1980.has_value) {
            }
        }
    }
}

void infer_check_map_put(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    if (len >= 4) {
        __auto_type _mv_1982 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_1982.has_value) {
            __auto_type map_expr = _mv_1982.value;
            {
                __auto_type map_type = infer_infer_expr_quietly(env, map_expr);
                __auto_type coll_type = ((types_resolved_type_is_pointer(map_type)) ? ({ __auto_type _mv = (*map_type).inner_type; _mv.has_value ? ({ __auto_type inner = _mv.value; inner; }) : (map_type); }) : map_type);
                __auto_type _mv_1983 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1983.has_value) {
                    __auto_type key_expr = _mv_1983.value;
                    {
                        __auto_type _ = infer_infer_expr_quietly(env, key_expr);
                    }
                } else if (!_mv_1983.has_value) {
                }
                __auto_type _mv_1984 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1984.has_value) {
                    __auto_type val_expr = _mv_1984.value;
                    {
                        __auto_type val_type = infer_infer_expr_quietly(env, val_expr);
                        __auto_type _mv_1985 = (*coll_type).inner_type2;
                        if (_mv_1985.has_value) {
                            __auto_type value_type = _mv_1985.value;
                            type_env_env_check_range_narrowing(env, SLOP_STR("'map-put' value"), value_type, val_type, parser_sexpr_line(val_expr), parser_sexpr_col(val_expr));
                        } else if (!_mv_1985.has_value) {
                        }
                    }
                } else if (!_mv_1984.has_value) {
                }
            }
        } else if (!_mv_1982.has_value) {
        }
    }
}

uint8_t infer_is_assignable_list_target(types_SExpr* expr) {
    if (!(parser_sexpr_is_list(expr))) {
        return 1;
    } else {
        {
            __auto_type head = parser_sexpr_list_get(expr, 0);
            __auto_type _mv_1986 = head;
            if (_mv_1986.has_value) {
                __auto_type h = _mv_1986.value;
                {
                    __auto_type name = parser_sexpr_get_symbol_name(h);
                    if (string_eq(name, SLOP_STR("deref"))) {
                        return 1;
                    } else if (string_eq(name, SLOP_STR("."))) {
                        __auto_type _mv_1987 = parser_sexpr_list_get(expr, 1);
                        if (_mv_1987.has_value) {
                            __auto_type base = _mv_1987.value;
                            return infer_is_assignable_list_target(base);
                        } else if (!_mv_1987.has_value) {
                            return 0;
                        }
                        SLOP_UNREACHABLE();
                    } else {
                        return 0;
                    }
                }
            } else if (!_mv_1986.has_value) {
                return 0;
            }
            SLOP_UNREACHABLE();
        }
    }
}

void infer_check_list_target(type_env_TypeEnv* env, slop_string op, types_SExpr* expr, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    if (!(infer_is_assignable_list_target(expr))) {
        {
            __auto_type arena = type_env_env_arena(env);
            __auto_type msg = string_concat(arena, SLOP_STR("'"), string_concat(arena, op, SLOP_STR("' needs a list it can write through: a variable, a field, or a dereferenced pointer - not the result of a call")));
            type_env_env_add_error(env, msg, line, col);
        }
    }
}

infer_StepKind infer_mutation_step_kind(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type r = infer_resolve_alias_chain(t);
        __auto_type kind = (*r).kind;
        __auto_type name = (*r).name;
        if (((kind == types_ResolvedTypeKind_rk_ptr)) || ((kind == types_ResolvedTypeKind_rk_map)) || ((kind == types_ResolvedTypeKind_rk_set)) || ((kind == types_ResolvedTypeKind_rk_chan)) || ((kind == types_ResolvedTypeKind_rk_thread)) || (string_eq((*r).c_name, SLOP_STR("slop_map*"))) || (string_eq(name, SLOP_STR("Arena")))) {
            return infer_StepKind_step_pointer;
        } else if (((kind == types_ResolvedTypeKind_rk_record)) || ((kind == types_ResolvedTypeKind_rk_union)) || ((kind == types_ResolvedTypeKind_rk_list)) || ((kind == types_ResolvedTypeKind_rk_option)) || ((kind == types_ResolvedTypeKind_rk_result)) || ((kind == types_ResolvedTypeKind_rk_range)) || ((kind == types_ResolvedTypeKind_rk_enum)) || ((kind == types_ResolvedTypeKind_rk_array)) || ((kind == types_ResolvedTypeKind_rk_function))) {
            return infer_StepKind_step_value;
        } else if ((kind == types_ResolvedTypeKind_rk_primitive) && ctype_is_builtin_type(name)) {
            return infer_StepKind_step_value;
        } else {
            return infer_StepKind_step_unknown;
        }
    }
}

infer_MutPath infer_mutation_path_root(type_env_TypeEnv* env, slop_string name) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1988 = type_env_env_lookup_binding(env, name);
    if (_mv_1988.has_value) {
        __auto_type b = _mv_1988.value;
        return (infer_MutPath){name, 1, 0, 0, 1, (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = b.var_type}};
    } else if (!_mv_1988.has_value) {
        return (infer_MutPath){name, 1, 0, 0, 1, ((slop_option_types_ResolvedType_ptr){.has_value = false})};
    }
    SLOP_UNREACHABLE();
}

infer_MutPath infer_mutation_path_field(infer_MutPath base, slop_string field) {
    __auto_type _mv_1989 = base.cur_type;
    if (_mv_1989.has_value) {
        __auto_type t = _mv_1989.value;
        {
            __auto_type r = infer_resolve_alias_chain(t);
            __auto_type _mv_1990 = infer_mutation_step_kind(t);
            if (_mv_1990 == infer_StepKind_step_pointer) {
                {
                    __auto_type pointee = ({ __auto_type _mv = (*r).inner_type; _mv.has_value ? ({ __auto_type inner = _mv.value; inner; }) : (r); });
                    return (infer_MutPath){base.root, base.has_root, (base.depth + 1), 1, base.known, types_resolved_type_get_field_type(pointee, field)};
                }
            } else if (_mv_1990 == infer_StepKind_step_value) {
                if (((*r).kind == types_ResolvedTypeKind_rk_record) || ((*r).kind == types_ResolvedTypeKind_rk_union)) {
                    return (infer_MutPath){base.root, base.has_root, (base.depth + 1), base.through, base.known, types_resolved_type_get_field_type(r, field)};
                } else {
                    return (infer_MutPath){base.root, base.has_root, (base.depth + 1), base.through, 0, ((slop_option_types_ResolvedType_ptr){.has_value = false})};
                }
            } else if (_mv_1990 == infer_StepKind_step_unknown) {
                return (infer_MutPath){base.root, base.has_root, (base.depth + 1), base.through, 0, ((slop_option_types_ResolvedType_ptr){.has_value = false})};
            }
            SLOP_UNREACHABLE();
        }
    } else if (!_mv_1989.has_value) {
        return (infer_MutPath){base.root, base.has_root, (base.depth + 1), base.through, 0, ((slop_option_types_ResolvedType_ptr){.has_value = false})};
    }
    SLOP_UNREACHABLE();
}

infer_MutPath infer_mutation_path(type_env_TypeEnv* env, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type no_root = (infer_MutPath){SLOP_STR(""), 0, 0, 0, 0, ((slop_option_types_ResolvedType_ptr){.has_value = false})};
        if (parser_sexpr_is_list(expr)) {
            {
                __auto_type head = ({ __auto_type _mv = parser_sexpr_list_get(expr, 0); _mv.has_value ? ({ __auto_type h = _mv.value; parser_sexpr_get_symbol_name(h); }) : (SLOP_STR("")); });
                __auto_type len = parser_sexpr_list_len(expr);
                if (string_eq(head, SLOP_STR(".")) && (len >= 3)) {
                    __auto_type _mv_1991 = parser_sexpr_list_get(expr, 1);
                    if (_mv_1991.has_value) {
                        __auto_type base = _mv_1991.value;
                        __auto_type _mv_1992 = parser_sexpr_list_get(expr, 2);
                        if (_mv_1992.has_value) {
                            __auto_type f = _mv_1992.value;
                            return infer_mutation_path_field(infer_mutation_path(env, base), parser_sexpr_get_symbol_name(f));
                        } else if (!_mv_1992.has_value) {
                            return no_root;
                        }
                        SLOP_UNREACHABLE();
                    } else if (!_mv_1991.has_value) {
                        return no_root;
                    }
                    SLOP_UNREACHABLE();
                } else if ((string_eq(head, SLOP_STR("deref")) || string_eq(head, SLOP_STR("@"))) && (len >= 2)) {
                    __auto_type _mv_1993 = parser_sexpr_list_get(expr, 1);
                    if (_mv_1993.has_value) {
                        __auto_type base = _mv_1993.value;
                        {
                            __auto_type inner = infer_mutation_path(env, base);
                            return (infer_MutPath){inner.root, inner.has_root, (inner.depth + 1), 1, inner.known, ((slop_option_types_ResolvedType_ptr){.has_value = false})};
                        }
                    } else if (!_mv_1993.has_value) {
                        return no_root;
                    }
                    SLOP_UNREACHABLE();
                } else {
                    return no_root;
                }
            }
        } else {
            {
                __auto_type name = parser_sexpr_get_symbol_name(expr);
                if (string_eq(name, SLOP_STR(""))) {
                    return no_root;
                } else if (({ __auto_type _mv = type_env_env_lookup_binding(env, name); _mv.has_value ? ({ __auto_type _ = _mv.value; 1; }) : (0); })) {
                    return infer_mutation_path_root(env, name);
                } else {
                    __auto_type _mv_1994 = std_strlib_index_of(name, SLOP_STR("."));
                    if (_mv_1994.has_value) {
                        __auto_type idx = _mv_1994.value;
                        if (idx > 0) {
                            {
                                __auto_type arena = type_env_env_arena(env);
                                __auto_type prefix = std_strlib_substring(arena, name, 0, idx);
                                __auto_type field = std_strlib_substring(arena, name, (idx + 1), SLOP_RANGE(int64_t, (string_len(name) - (idx + 1)), 1, 0, 0, 0, "(Int 0 ..) at infer.slop:2735:66"));
                                return infer_mutation_path_field(infer_mutation_path_root(env, prefix), field);
                            }
                        } else {
                            return no_root;
                        }
                    } else if (!_mv_1994.has_value) {
                        return infer_mutation_path_root(env, name);
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
    }
}

uint8_t infer_mutation_forbidden(type_env_VarBinding b, infer_MutPath path, types_MutationKind kind) {
    return ((!(b.mutable)) && (!(path.through)) && ((((b.origin == types_BindingOrigin_origin_param)) ? ((kind == types_MutationKind_mut_assign) ? 1 : ((kind == types_MutationKind_mut_field) ? path.known : ((path.depth == 0) ? (infer_mutation_step_kind(b.var_type) == infer_StepKind_step_value) : path.known))) : ((kind == types_MutationKind_mut_assign) ? 1 : ((kind == types_MutationKind_mut_field) ? path.known : ((b.origin == types_BindingOrigin_origin_bound) ? (((path.depth == 0)) ? (infer_mutation_step_kind(b.var_type) == infer_StepKind_step_value) : path.known) : 0))))));
}

void infer_check_mutation(type_env_TypeEnv* env, types_SExpr* target, infer_MutPath path, types_MutationKind kind) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((target != NULL)), "(!= target nil)");
    if (path.has_root) {
        __auto_type _mv_1995 = type_env_env_lookup_binding(env, path.root);
        if (_mv_1995.has_value) {
            __auto_type b = _mv_1995.value;
            if (infer_mutation_forbidden(b, path, kind)) {
                type_env_env_add_error(env, types_mutation_error_message(type_env_env_arena(env), kind, b.origin, path.root, (path.depth > 0)), parser_sexpr_line(target), parser_sexpr_col(target));
            }
        } else if (!_mv_1995.has_value) {
            __auto_type _mv_1996 = type_env_env_lookup_constant(env, path.root);
            if (_mv_1996.has_value) {
                __auto_type _ = _mv_1996.value;
                if (!(path.through) && ((kind == types_MutationKind_mut_assign) || (kind == types_MutationKind_mut_field))) {
                    type_env_env_add_error(env, types_mutation_error_message(type_env_env_arena(env), kind, types_BindingOrigin_origin_const, path.root, (path.depth > 0)), parser_sexpr_line(target), parser_sexpr_col(target));
                }
            } else if (!_mv_1996.has_value) {
            }
        }
    }
}

void infer_check_param_mode(type_env_TypeEnv* env, slop_string mode, slop_string name, types_ResolvedType* param_type, types_SExpr* at) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((param_type != NULL)), "(!= param-type nil)");
    SLOP_PRE(((at != NULL)), "(!= at nil)");
    if (!((string_eq(mode, SLOP_STR("in")) || (string_eq(mode, SLOP_STR("mut")) && !(infer_is_container_param_type(param_type)))))) {
        type_env_env_add_error(env, types_param_mode_error_message(type_env_env_arena(env), mode, name), parser_sexpr_line(at), parser_sexpr_col(at));
    }
}

uint8_t infer_is_container_param_type(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type r = infer_resolve_alias_chain(t);
        __auto_type kind = (*r).kind;
        return (((kind == types_ResolvedTypeKind_rk_list)) || ((kind == types_ResolvedTypeKind_rk_map)) || ((kind == types_ResolvedTypeKind_rk_set)) || (string_eq((*r).c_name, SLOP_STR("slop_map*"))));
    }
}

void infer_check_set_target(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1997 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_1997.has_value) {
        __auto_type target = _mv_1997.value;
        if (len >= 4) {
            __auto_type _mv_1998 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1998.has_value) {
                __auto_type f = _mv_1998.value;
                infer_check_mutation(env, target, infer_mutation_path_field(infer_mutation_path(env, target), parser_sexpr_get_symbol_name(f)), types_MutationKind_mut_field);
            } else if (!_mv_1998.has_value) {
            }
        } else {
            {
                __auto_type path = infer_mutation_path(env, target);
                infer_check_mutation(env, target, path, (((path.depth == 0)) ? types_MutationKind_mut_assign : types_MutationKind_mut_field));
            }
        }
    } else if (!_mv_1997.has_value) {
    }
}

void infer_check_set_field_name(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t len, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    if (len >= 4) {
        __auto_type _mv_1999 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_1999.has_value) {
            __auto_type f = _mv_1999.value;
            if (string_eq(parser_sexpr_get_symbol_name(f), SLOP_STR(""))) {
                {
                    __auto_type has_pos = (parser_sexpr_line(f) > 0);
                    type_env_env_add_error(env, SLOP_STR("set!: the field of (set! target field value) must be a field name; assign a variable with (set! x value), without a type"), ((has_pos) ? parser_sexpr_line(f) : line), ((has_pos) ? parser_sexpr_col(f) : col));
                }
            }
        } else if (!_mv_1999.has_value) {
        }
    }
}

void infer_check_len_operand(type_env_TypeEnv* env, slop_string op, slop_string expected, slop_list_types_SExpr_ptr items, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    if (((int64_t)((items).len)) >= 2) {
        __auto_type _mv_2000 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_2000.has_value) {
            __auto_type coll_expr = _mv_2000.value;
            {
                __auto_type arena = type_env_env_arena(env);
                __auto_type operand_type = infer_infer_expr(env, coll_expr);
                __auto_type coll_type = ((((*operand_type).kind == types_ResolvedTypeKind_rk_ptr)) ? ({ __auto_type _mv = (*operand_type).inner_type; _mv.has_value ? ({ __auto_type inner = _mv.value; inner; }) : (operand_type); }) : operand_type);
                __auto_type type_name = (*coll_type).name;
                if (!(((string_eq(type_name, expected)) || (string_eq(type_name, SLOP_STR("Unknown"))) || (((*coll_type).kind == types_ResolvedTypeKind_rk_typevar))))) {
                    type_env_env_add_error(env, string_concat(arena, op, string_concat(arena, SLOP_STR(": expected "), string_concat(arena, expected, string_concat(arena, SLOP_STR(", got "), type_name)))), line, col);
                }
            }
        } else if (!_mv_2000.has_value) {
        }
    }
}

void infer_check_builtin_args(type_env_TypeEnv* env, slop_string op, int64_t expected, int64_t actual, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    if (actual != expected) {
        {
            __auto_type arena = type_env_env_arena(env);
            __auto_type msg = string_concat(arena, SLOP_STR("'"), string_concat(arena, op, string_concat(arena, SLOP_STR("' expects "), string_concat(arena, int_to_string(arena, expected), string_concat(arena, SLOP_STR(" argument(s), got "), int_to_string(arena, actual))))));
            type_env_env_add_error(env, msg, line, col);
        }
    }
}

types_ResolvedType* infer_resolve_alias_chain(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type cur = t;
        int64_t steps = 0;
        uint8_t done = 0;
        while (!(done) && (steps < 64)) {
            if (((*cur).kind == types_ResolvedTypeKind_rk_primitive) && !(std_strlib_ends_with((*cur).c_name, SLOP_STR("*")))) {
                __auto_type _mv_2001 = (*cur).inner_type;
                if (_mv_2001.has_value) {
                    __auto_type next = _mv_2001.value;
                    cur = next;
                    steps = (steps + 1);
                } else if (!_mv_2001.has_value) {
                    done = 1;
                }
            } else {
                done = 1;
            }
        }
        return cur;
    }
}

void infer_check_option_predicate_arg(type_env_TypeEnv* env, slop_string op, slop_list_types_SExpr_ptr items, int64_t len, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    if (len >= 2) {
        __auto_type _mv_2002 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_2002.has_value) {
            __auto_type arg = _mv_2002.value;
            {
                __auto_type raw_type = infer_infer_expr(env, arg);
                __auto_type arg_type = infer_resolve_alias_chain(raw_type);
                __auto_type kind = (*arg_type).kind;
                __auto_type reported_name = (*raw_type).name;
                __auto_type resolved_name = (*arg_type).name;
                __auto_type resolved_c_name = (*arg_type).c_name;
                __auto_type arena = type_env_env_arena(env);
                if (kind == types_ResolvedTypeKind_rk_option) {
                } else if (kind == types_ResolvedTypeKind_rk_typevar) {
                    type_env_env_add_error(env, string_concat(arena, SLOP_STR("'"), string_concat(arena, op, string_concat(arena, SLOP_STR("' expects an (Option T), got type parameter "), string_concat(arena, reported_name, SLOP_STR(" - declare the parameter as (Option T)"))))), line, col);
                } else if (string_eq(resolved_name, SLOP_STR("Unknown"))) {
                } else if (((kind == types_ResolvedTypeKind_rk_primitive)) && (!(ctype_is_builtin_type(resolved_name))) && (!(std_strlib_ends_with(resolved_c_name, SLOP_STR("*"))))) {
                } else {
                    type_env_env_add_error(env, string_concat(arena, SLOP_STR("'"), string_concat(arena, op, string_concat(arena, SLOP_STR("' expects an (Option T), got "), reported_name))), line, col);
                }
            }
        } else if (!_mv_2002.has_value) {
        }
    }
}

void infer_check_unwrap_arg(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_2003 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_2003.has_value) {
        __auto_type arg = _mv_2003.value;
        {
            __auto_type arg_type = infer_resolve_alias_chain(infer_infer_expr(env, arg));
            if ((*arg_type).kind == types_ResolvedTypeKind_rk_result) {
                type_env_env_add_error(env, SLOP_STR("'unwrap' takes an (Option T), got a Result - take the value with (match r ((ok v) ...) ((error e) ...))"), line, col);
            }
        }
    } else if (!_mv_2003.has_value) {
    }
}

void infer_infer_builtin_args(type_env_TypeEnv* env, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    if (parser_sexpr_is_list(expr)) {
        infer_infer_builtin_args_before(env, expr, parser_sexpr_list_len(expr));
    }
}

void infer_infer_builtin_args_before(type_env_TypeEnv* env, types_SExpr* expr, int64_t end) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    if (parser_sexpr_is_list(expr)) {
        for (int64_t i = 1; i < ({ __auto_type _mm_2004 = (end); __auto_type _mm_2005 = (parser_sexpr_list_len(expr)); (_mm_2004 < _mm_2005 ? _mm_2004 : _mm_2005); }); i++) {
            __auto_type _mv_2006 = parser_sexpr_list_get(expr, i);
            if (_mv_2006.has_value) {
                __auto_type arg_expr = _mv_2006.value;
                {
                    __auto_type _ = infer_infer_expr(env, arg_expr);
                }
            } else if (!_mv_2006.has_value) {
            }
        }
    }
}

int64_t infer_arena_option_len(type_env_TypeEnv* env, slop_string op, slop_list_types_SExpr_ptr items, int64_t base_len, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        __auto_type kw = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)base_len; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; parser_sexpr_get_symbol_name(e); }) : (SLOP_STR("")); });
        if (len <= base_len) {
            return len;
        } else if (string_eq(kw, SLOP_STR(":arena"))) {
            if (len == (base_len + 2)) {
                __auto_type _mv_2007 = ({ __auto_type _lst = items; size_t _idx = (size_t)(base_len + 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_2007.has_value) {
                    __auto_type arena_expr = _mv_2007.value;
                    {
                        __auto_type arena_type = infer_infer_expr(env, arena_expr);
                        __auto_type arena_name = (*arena_type).name;
                        if ((!(string_eq(arena_name, SLOP_STR("Arena")))) && (!(string_eq(arena_name, SLOP_STR("Unknown")))) && (!(string_eq(arena_name, SLOP_STR("T"))))) {
                            infer_report_operand_mismatch(env, op, SLOP_STR(":arena"), SLOP_STR("Arena"), arena_name, parser_sexpr_line(arena_expr), parser_sexpr_col(arena_expr));
                        }
                        return base_len;
                    }
                } else if (!_mv_2007.has_value) {
                    return base_len;
                }
                SLOP_UNREACHABLE();
            } else {
                type_env_env_add_error(env, string_concat(type_env_env_arena(env), SLOP_STR("'"), string_concat(type_env_env_arena(env), op, SLOP_STR("' :arena needs exactly one arena after it"))), line, col);
                return base_len;
            }
        } else if (std_strlib_starts_with(kw, SLOP_STR(":"))) {
            type_env_env_add_error(env, string_concat(type_env_env_arena(env), SLOP_STR("'"), string_concat(type_env_env_arena(env), op, string_concat(type_env_env_arena(env), SLOP_STR("' has no option "), string_concat(type_env_env_arena(env), kw, SLOP_STR("; the only one is :arena"))))), line, col);
            return base_len;
        } else {
            return len;
        }
    }
}

int64_t infer_literal_arena_option_at(type_env_TypeEnv* env, slop_string op, slop_list_types_SExpr_ptr items, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if ((len >= 2) && ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)(len - 2); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; string_eq(parser_sexpr_get_symbol_name(e), SLOP_STR(":arena")); }) : (0); })) {
            return infer_arena_option_len(env, op, items, (len - 2), line, col);
        } else {
            return len;
        }
    }
}

void infer_infer_body_exprs(type_env_TypeEnv* env, types_SExpr* expr, int64_t start_idx) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    if (parser_sexpr_is_list(expr)) {
        {
            __auto_type len = parser_sexpr_list_len(expr);
            for (int64_t i = start_idx; i < len; i++) {
                __auto_type _mv_2008 = parser_sexpr_list_get(expr, i);
                if (_mv_2008.has_value) {
                    __auto_type body_expr = _mv_2008.value;
                    {
                        __auto_type _ = infer_infer_expr(env, body_expr);
                    }
                } else if (!_mv_2008.has_value) {
                }
            }
        }
    }
}

types_ResolvedType* infer_infer_field_access(type_env_TypeEnv* env, types_SExpr* expr, types_SExprList lst, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type items = lst.items;
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            return type_env_env_get_unit_type(env);
        } else {
            __auto_type _mv_2009 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (!_mv_2009.has_value) {
                return type_env_env_get_unit_type(env);
            } else if (_mv_2009.has_value) {
                __auto_type obj_expr = _mv_2009.value;
                {
                    __auto_type obj_type = infer_infer_expr(env, obj_expr);
                    __auto_type _mv_2010 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (!_mv_2010.has_value) {
                        return type_env_env_get_unit_type(env);
                    } else if (_mv_2010.has_value) {
                        __auto_type field_expr = _mv_2010.value;
                        __auto_type _mv_2011 = (*field_expr);
                        switch (_mv_2011.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type field_sym = _mv_2011.data.sym;
                                {
                                    __auto_type field_name = field_sym.name;
                                    return infer_check_field_exists(env, obj_type, field_name, line, col);
                                }
                            }
                            default: {
                                return type_env_env_get_unit_type(env);
                            }
                        }
                    }
                    SLOP_UNREACHABLE();
                }
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_option_types_ResolvedType_ptr infer_bytes_field_type(type_env_TypeEnv* env, types_ResolvedType* obj_type, slop_string field_name) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((obj_type != NULL)), "(!= obj-type nil)");
    if ((string_eq((*obj_type).name, SLOP_STR("Bytes"))) && (((*obj_type).kind == types_ResolvedTypeKind_rk_primitive)) && (({ __auto_type _mv = (*obj_type).module_name; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); }))) {
        if (string_eq(field_name, SLOP_STR("len")) || string_eq(field_name, SLOP_STR("cap"))) {
            return (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = type_env_env_get_int_type(env)};
        } else if (string_eq(field_name, SLOP_STR("data"))) {
            return (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = type_env_env_make_ptr_type(env, infer_resolve_simple_type(env, SLOP_STR("U8")))};
        } else {
            return (slop_option_types_ResolvedType_ptr){.has_value = false};
        }
    } else {
        return (slop_option_types_ResolvedType_ptr){.has_value = false};
    }
}

types_ResolvedType* infer_check_field_exists(type_env_TypeEnv* env, types_ResolvedType* obj_type, slop_string field_name, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((obj_type != NULL)), "(!= obj-type nil)");
    {
        __auto_type type_name = (*obj_type).name;
        __auto_type arena = type_env_env_arena(env);
        if (infer_type_is_null_pointer(obj_type)) {
            {
                __auto_type msg = string_concat(arena, SLOP_STR("cannot access field '"), string_concat(arena, field_name, SLOP_STR("' on nil")));
                type_env_env_add_error(env, msg, line, col);
                return type_env_env_get_unknown_type(env);
            }
        } else {
            if (types_resolved_type_is_record(obj_type)) {
                __auto_type _mv_2012 = types_resolved_type_get_field_type(obj_type, field_name);
                if (_mv_2012.has_value) {
                    __auto_type field_type = _mv_2012.value;
                    return field_type;
                } else if (!_mv_2012.has_value) {
                    {
                        __auto_type msg = string_concat(arena, SLOP_STR("Record '"), string_concat(arena, type_name, string_concat(arena, SLOP_STR("' has no field '"), string_concat(arena, field_name, SLOP_STR("'")))));
                        type_env_env_add_error(env, msg, line, col);
                        return type_env_env_get_unit_type(env);
                    }
                }
                SLOP_UNREACHABLE();
            } else {
                if (string_eq(type_name, SLOP_STR("T"))) {
                    return type_env_env_get_generic_type(env);
                } else {
                    if (string_eq(type_name, SLOP_STR("String"))) {
                        if (string_eq(field_name, SLOP_STR("data"))) {
                            return type_env_env_get_int_type(env);
                        } else if (string_eq(field_name, SLOP_STR("len"))) {
                            return type_env_env_get_int_type(env);
                        } else {
                            return type_env_env_get_unknown_type(env);
                        }
                    } else {
                        __auto_type _mv_2013 = infer_bytes_field_type(env, obj_type, field_name);
                        if (_mv_2013.has_value) {
                            __auto_type bytes_field = _mv_2013.value;
                            return bytes_field;
                        } else if (!_mv_2013.has_value) {
                            if (string_eq(type_name, SLOP_STR("Unknown"))) {
                                return type_env_env_get_unknown_type(env);
                            } else {
                                if (types_resolved_type_is_pointer(obj_type)) {
                                    __auto_type _mv_2014 = (*obj_type).inner_type;
                                    if (_mv_2014.has_value) {
                                        __auto_type inner_type = _mv_2014.value;
                                        return infer_check_field_exists(env, inner_type, field_name, line, col);
                                    } else if (!_mv_2014.has_value) {
                                        return type_env_env_get_unknown_type(env);
                                    }
                                    SLOP_UNREACHABLE();
                                } else {
                                    if (string_eq(type_name, SLOP_STR("Chan")) || string_eq(type_name, SLOP_STR("Thread"))) {
                                        return type_env_env_get_unknown_type(env);
                                    } else {
                                        {
                                            __auto_type msg = string_concat(arena, SLOP_STR("Cannot access field '"), string_concat(arena, field_name, string_concat(arena, SLOP_STR("' on non-record type '"), string_concat(arena, type_name, SLOP_STR("'")))));
                                            type_env_env_add_error(env, msg, line, col);
                                            return type_env_env_get_unknown_type(env);
                                        }
                                    }
                                }
                            }
                        }
                        SLOP_UNREACHABLE();
                    }
                }
            }
        }
    }
}

types_ResolvedType* infer_infer_cond_expr(type_env_TypeEnv* env, types_SExpr* expr, types_SExprList lst) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type items = lst.items;
        __auto_type len = ((int64_t)((items).len));
        __auto_type line = parser_sexpr_line(expr);
        __auto_type col = parser_sexpr_col(expr);
        uint8_t has_result = 0;
        types_ResolvedType* result_type = type_env_env_get_unit_type(env);
        int64_t i = 1;
        while (i < len) {
            __auto_type _mv_2015 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_2015.has_value) {
                __auto_type clause = _mv_2015.value;
                __auto_type _mv_2016 = (*clause);
                switch (_mv_2016.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type clause_lst = _mv_2016.data.lst;
                        {
                            __auto_type clause_items = clause_lst.items;
                            __auto_type clause_len = ((int64_t)((clause_items).len));
                            if (clause_len > 1) {
                                for (int64_t ci = 0; ci < (clause_len - 1); ci++) {
                                    __auto_type _mv_2017 = ({ __auto_type _lst = clause_items; size_t _idx = (size_t)ci; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_2017.has_value) {
                                        __auto_type clause_elem = _mv_2017.value;
                                        {
                                            __auto_type elem_name = parser_sexpr_get_symbol_name(clause_elem);
                                            if (!(string_eq(elem_name, SLOP_STR("else")))) {
                                                {
                                                    __auto_type _ = infer_infer_expr(env, clause_elem);
                                                }
                                            }
                                        }
                                    } else if (!_mv_2017.has_value) {
                                    }
                                }
                                __auto_type _mv_2018 = ({ __auto_type _lst = clause_items; size_t _idx = (size_t)(clause_len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_2018.has_value) {
                                    __auto_type body = _mv_2018.value;
                                    {
                                        __auto_type body_type = infer_infer_expr(env, body);
                                        if (!(has_result)) {
                                            result_type = body_type;
                                            has_result = 1;
                                        } else {
                                            result_type = infer_unify_branch_types(env, result_type, body_type, line, col);
                                        }
                                    }
                                } else if (!_mv_2018.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_2015.has_value) {
            }
            i = (i + 1);
        }
        return result_type;
    }
}

void infer_bind_match_pattern(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, types_SExpr* pattern) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((pattern != NULL)), "(!= pattern nil)");
    if (parser_sexpr_is_list(pattern)) {
        if (parser_sexpr_list_len(pattern) > 0) {
            __auto_type _mv_2019 = parser_sexpr_list_get(pattern, 0);
            if (_mv_2019.has_value) {
                __auto_type variant_expr = _mv_2019.value;
                {
                    __auto_type variant_name = parser_sexpr_get_symbol_name(variant_expr);
                    if (!(string_eq(variant_name, SLOP_STR("")))) {
                        if (parser_sexpr_list_len(pattern) > 1) {
                            __auto_type _mv_2020 = parser_sexpr_list_get(pattern, 1);
                            if (_mv_2020.has_value) {
                                __auto_type binding_expr = _mv_2020.value;
                                {
                                    __auto_type binding_name = parser_sexpr_get_symbol_name(binding_expr);
                                    if (!(string_eq(binding_name, SLOP_STR("")))) {
                                        if (!((string_eq(binding_name, SLOP_STR("true")) || string_eq(binding_name, SLOP_STR("false"))))) {
                                            infer_check_binding_name(env, pattern, 1, SLOP_STR("variable"));
                                        }
                                        {
                                            __auto_type scrutinee_name = (*scrutinee_type).name;
                                            __auto_type scrutinee_kind = (*scrutinee_type).kind;
                                            if (string_eq(scrutinee_name, SLOP_STR("T"))) {
                                                type_env_env_bind_var(env, binding_name, type_env_env_get_generic_type(env));
                                            } else {
                                                if ((scrutinee_kind == types_ResolvedTypeKind_rk_option) && string_eq(variant_name, SLOP_STR("some"))) {
                                                    __auto_type _mv_2021 = (*scrutinee_type).inner_type;
                                                    if (_mv_2021.has_value) {
                                                        __auto_type inner = _mv_2021.value;
                                                        type_env_env_bind_var(env, binding_name, inner);
                                                    } else if (!_mv_2021.has_value) {
                                                        type_env_env_bind_var(env, binding_name, type_env_env_get_generic_type(env));
                                                    }
                                                } else {
                                                    if (scrutinee_kind == types_ResolvedTypeKind_rk_result) {
                                                        if (string_eq(variant_name, SLOP_STR("ok"))) {
                                                            __auto_type _mv_2022 = (*scrutinee_type).inner_type;
                                                            if (_mv_2022.has_value) {
                                                                __auto_type inner = _mv_2022.value;
                                                                type_env_env_bind_var(env, binding_name, inner);
                                                            } else if (!_mv_2022.has_value) {
                                                                type_env_env_bind_var(env, binding_name, type_env_env_get_generic_type(env));
                                                            }
                                                        } else if (string_eq(variant_name, SLOP_STR("error"))) {
                                                            __auto_type _mv_2023 = (*scrutinee_type).inner_type2;
                                                            if (_mv_2023.has_value) {
                                                                __auto_type inner2 = _mv_2023.value;
                                                                type_env_env_bind_var(env, binding_name, inner2);
                                                            } else if (!_mv_2023.has_value) {
                                                                type_env_env_bind_var(env, binding_name, type_env_env_get_generic_type(env));
                                                            }
                                                        } else {
                                                            type_env_env_bind_var(env, binding_name, type_env_env_get_generic_type(env));
                                                        }
                                                    } else {
                                                        {
                                                            __auto_type payload_types = types_resolved_type_get_variant_payloads(type_env_env_arena(env), scrutinee_type, variant_name);
                                                            if (((int64_t)((payload_types).len)) > 0) {
                                                                if (!(string_eq(binding_name, SLOP_STR("true"))) && !(string_eq(binding_name, SLOP_STR("false")))) {
                                                                    __auto_type _mv_2024 = ({ __auto_type _lst = payload_types; size_t _idx = (size_t)0; slop_option_types_ResolvedType_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                                    if (_mv_2024.has_value) {
                                                                        __auto_type first_type = _mv_2024.value;
                                                                        type_env_env_bind_var(env, binding_name, first_type);
                                                                    } else if (!_mv_2024.has_value) {
                                                                        type_env_env_bind_var(env, binding_name, type_env_env_get_generic_type(env));
                                                                    }
                                                                }
                                                                {
                                                                    __auto_type pat_len = parser_sexpr_list_len(pattern);
                                                                    __auto_type num_types = ((int64_t)((payload_types).len));
                                                                    for (int64_t pi = 2; pi < pat_len; pi++) {
                                                                        __auto_type _mv_2025 = parser_sexpr_list_get(pattern, pi);
                                                                        if (_mv_2025.has_value) {
                                                                            __auto_type extra_binding = _mv_2025.value;
                                                                            {
                                                                                __auto_type extra_name = parser_sexpr_get_symbol_name(extra_binding);
                                                                                if ((!(string_eq(extra_name, SLOP_STR("")))) && (!(string_eq(extra_name, SLOP_STR("_")))) && (!(string_eq(extra_name, SLOP_STR("true")))) && (!(string_eq(extra_name, SLOP_STR("false"))))) {
                                                                                    infer_check_binding_name(env, pattern, pi, SLOP_STR("variable"));
                                                                                    {
                                                                                        __auto_type type_idx = (pi - 1);
                                                                                        if (type_idx < num_types) {
                                                                                            __auto_type _mv_2026 = ({ __auto_type _lst = payload_types; size_t _idx = (size_t)type_idx; slop_option_types_ResolvedType_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                                                            if (_mv_2026.has_value) {
                                                                                                __auto_type pt = _mv_2026.value;
                                                                                                type_env_env_bind_var(env, extra_name, pt);
                                                                                            } else if (!_mv_2026.has_value) {
                                                                                                type_env_env_bind_var(env, extra_name, type_env_env_get_generic_type(env));
                                                                                            }
                                                                                        } else {
                                                                                            type_env_env_bind_var(env, extra_name, type_env_env_get_generic_type(env));
                                                                                        }
                                                                                    }
                                                                                }
                                                                            }
                                                                        } else if (!_mv_2025.has_value) {
                                                                        }
                                                                    }
                                                                }
                                                            } else {
                                                                type_env_env_bind_var(env, binding_name, type_env_env_get_generic_type(env));
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            } else if (!_mv_2020.has_value) {
                            }
                        }
                    }
                }
            } else if (!_mv_2019.has_value) {
            }
        }
    }
}

slop_string infer_match_pattern_head(types_SExpr* pattern) {
    SLOP_PRE(((pattern != NULL)), "(!= pattern nil)");
    if (parser_sexpr_is_list(pattern)) {
        if (parser_sexpr_list_len(pattern) > 0) {
            __auto_type _mv_2027 = parser_sexpr_list_get(pattern, 0);
            if (_mv_2027.has_value) {
                __auto_type head = _mv_2027.value;
                return parser_sexpr_get_symbol_name(head);
            } else if (!_mv_2027.has_value) {
                return SLOP_STR("");
            }
            SLOP_UNREACHABLE();
        } else {
            return SLOP_STR("");
        }
    } else {
        return parser_sexpr_get_symbol_name(pattern);
    }
}

uint8_t infer_is_wildcard_head(slop_string head) {
    return (string_eq(head, SLOP_STR("_")) || string_eq(head, SLOP_STR("else")));
}

uint8_t infer_pattern_item_is_literal(types_SExpr* item) {
    SLOP_PRE(((item != NULL)), "(!= item nil)");
    __auto_type _mv_2028 = (*item);
    switch (_mv_2028.tag) {
        case types_SExpr_str:
        {
            __auto_type _ = _mv_2028.data.str;
            return 1;
        }
        default: {
            return 0;
        }
    }
}

uint8_t infer_pattern_is_constrained(types_SExpr* pattern) {
    SLOP_PRE(((pattern != NULL)), "(!= pattern nil)");
    if (parser_sexpr_is_list(pattern)) {
        {
            __auto_type n = parser_sexpr_list_len(pattern);
            int64_t i = 1;
            uint8_t found = 0;
            while ((i < n) && !(found)) {
                __auto_type _mv_2029 = parser_sexpr_list_get(pattern, i);
                if (_mv_2029.has_value) {
                    __auto_type item = _mv_2029.value;
                    if (infer_pattern_item_is_literal(item)) {
                        found = 1;
                    }
                } else if (!_mv_2029.has_value) {
                }
                i = (i + 1);
            }
            return found;
        }
    } else {
        return 0;
    }
}

infer_LiteralPatternKind infer_literal_pattern_kind(types_SExpr* item) {
    SLOP_PRE(((item != NULL)), "(!= item nil)");
    __auto_type _mv_2030 = (*item);
    switch (_mv_2030.tag) {
        case types_SExpr_str:
        {
            __auto_type _ = _mv_2030.data.str;
            return infer_LiteralPatternKind_lpk_string;
        }
        case types_SExpr_num:
        {
            __auto_type _ = _mv_2030.data.num;
            return infer_LiteralPatternKind_lpk_number;
        }
        case types_SExpr_sym:
        {
            __auto_type s = _mv_2030.data.sym;
            if (string_eq(s.name, SLOP_STR("true")) || string_eq(s.name, SLOP_STR("false"))) {
                return infer_LiteralPatternKind_lpk_boolean;
            } else {
                return infer_LiteralPatternKind_lpk_none;
            }
        }
        default: {
            return infer_LiteralPatternKind_lpk_none;
        }
    }
}

infer_PatternValueClass infer_pattern_value_class(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type r = infer_resolve_alias_chain(t);
        __auto_type kind = (*r).kind;
        __auto_type name = (*r).name;
        if (((kind == types_ResolvedTypeKind_rk_record)) || ((kind == types_ResolvedTypeKind_rk_union)) || ((kind == types_ResolvedTypeKind_rk_list)) || ((kind == types_ResolvedTypeKind_rk_option)) || ((kind == types_ResolvedTypeKind_rk_result))) {
            return infer_PatternValueClass_pvc_aggregate;
        } else if ((kind == types_ResolvedTypeKind_rk_enum) || infer_is_integer_like(r)) {
            return infer_PatternValueClass_pvc_scalar;
        } else if (kind == types_ResolvedTypeKind_rk_primitive) {
            if (string_eq(name, SLOP_STR("String"))) {
                return infer_PatternValueClass_pvc_string;
            } else if (string_eq(name, SLOP_STR("Bool")) || (infer_float_rank(name) > 0)) {
                return infer_PatternValueClass_pvc_scalar;
            } else {
                return infer_PatternValueClass_pvc_unknown;
            }
        } else {
            return infer_PatternValueClass_pvc_unknown;
        }
    }
}

uint8_t infer_literal_kind_mismatch(infer_LiteralPatternKind lit, infer_PatternValueClass target) {
    if (lit == infer_LiteralPatternKind_lpk_string) {
        return ((target == infer_PatternValueClass_pvc_scalar) || (target == infer_PatternValueClass_pvc_aggregate));
    } else if ((lit == infer_LiteralPatternKind_lpk_number) || (lit == infer_LiteralPatternKind_lpk_boolean)) {
        return ((target == infer_PatternValueClass_pvc_string) || (target == infer_PatternValueClass_pvc_aggregate));
    } else {
        return 0;
    }
}

void infer_check_literal_pattern_item(type_env_TypeEnv* env, types_SExpr* item, types_ResolvedType* value_type, slop_string variant) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((item != NULL)), "(!= item nil)");
    SLOP_PRE(((value_type != NULL)), "(!= value-type nil)");
    {
        __auto_type lit = infer_literal_pattern_kind(item);
        if (infer_literal_kind_mismatch(lit, infer_pattern_value_class(value_type))) {
            {
                __auto_type arena = type_env_env_arena(env);
                __auto_type type_text = types_resolved_type_to_slop_string(arena, value_type);
                __auto_type parts = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("a ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (((lit == infer_LiteralPatternKind_lpk_string) ? SLOP_STR("string") : ((lit == infer_LiteralPatternKind_lpk_number) ? SLOP_STR("numeric") : SLOP_STR("boolean")))); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(" literal pattern cannot match ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                if (string_eq(variant, SLOP_STR(""))) {
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("a value of type ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (type_text); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                } else {
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("the payload of '")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (variant); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("', which is ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (type_text); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                }
                type_env_env_add_error(env, std_strlib_string_build(arena, parts), parser_sexpr_line(item), parser_sexpr_col(item));
            }
        }
    }
}

void infer_check_variant_literal_kinds(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, types_SExpr* pattern) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((scrutinee_type != NULL)), "(!= scrutinee-type nil)");
    SLOP_PRE(((pattern != NULL)), "(!= pattern nil)");
    if ((*scrutinee_type).kind == types_ResolvedTypeKind_rk_union) {
        {
            __auto_type variant = infer_match_pattern_head(pattern);
            __auto_type payloads = types_resolved_type_get_variant_payloads(type_env_env_arena(env), scrutinee_type, variant);
            __auto_type n = parser_sexpr_list_len(pattern);
            for (int64_t i = 1; i < n; i++) {
                __auto_type _mv_2031 = parser_sexpr_list_get(pattern, i);
                if (_mv_2031.has_value) {
                    __auto_type item = _mv_2031.value;
                    __auto_type _mv_2032 = ({ __auto_type _lst = payloads; size_t _idx = (size_t)(i - 1); slop_option_types_ResolvedType_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_2032.has_value) {
                        __auto_type payload_type = _mv_2032.value;
                        infer_check_literal_pattern_item(env, item, payload_type, variant);
                    } else if (!_mv_2032.has_value) {
                    }
                } else if (!_mv_2031.has_value) {
                }
            }
        }
    }
}

slop_option_types_SExpr_ptr infer_match_clause_pattern(types_SExpr* clause, int64_t min_items) {
    SLOP_PRE(((clause != NULL)), "(!= clause nil)");
    if (parser_sexpr_is_list(clause) && (parser_sexpr_list_len(clause) >= min_items)) {
        return parser_sexpr_list_get(clause, 0);
    } else {
        return (slop_option_types_SExpr_ptr){.has_value = false};
    }
}

void infer_check_match_literal_kinds(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((scrutinee_type != NULL)), "(!= scrutinee-type nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        uint8_t has_tagged = 0;
        uint8_t has_top_literal = 0;
        uint8_t has_variant_arm = 0;
        int64_t i = 2;
        while (i < len) {
            __auto_type _mv_2033 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_2033.has_value) {
                __auto_type clause = _mv_2033.value;
                __auto_type _mv_2034 = infer_match_clause_pattern(clause, 1);
                if (_mv_2034.has_value) {
                    __auto_type pattern = _mv_2034.value;
                    {
                        __auto_type head = infer_match_pattern_head(pattern);
                        __auto_type kind = infer_literal_pattern_kind(pattern);
                        if ((string_eq(head, SLOP_STR("some"))) || (string_eq(head, SLOP_STR("none"))) || (string_eq(head, SLOP_STR("ok"))) || (string_eq(head, SLOP_STR("error")))) {
                            has_tagged = 1;
                        } else if (parser_sexpr_is_list(pattern)) {
                            if (!(string_eq(head, SLOP_STR("quote")))) {
                                has_variant_arm = 1;
                            }
                        } else if ((kind == infer_LiteralPatternKind_lpk_string) || (kind == infer_LiteralPatternKind_lpk_number)) {
                            has_top_literal = 1;
                        } else {
                        }
                    }
                } else if (!_mv_2034.has_value) {
                }
            } else if (!_mv_2033.has_value) {
            }
            i = (i + 1);
        }
        if (!(has_tagged)) {
            {
                int64_t j = 2;
                uint8_t live = 1;
                while ((j < len) && live) {
                    __auto_type _mv_2035 = ({ __auto_type _lst = items; size_t _idx = (size_t)j; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_2035.has_value) {
                        __auto_type clause = _mv_2035.value;
                        __auto_type _mv_2036 = infer_match_clause_pattern(clause, 2);
                        if (_mv_2036.has_value) {
                            __auto_type pattern = _mv_2036.value;
                            if (infer_is_wildcard_head(infer_match_pattern_head(pattern))) {
                                live = 0;
                            } else if (parser_sexpr_is_list(pattern)) {
                                if (!(has_top_literal)) {
                                    infer_check_variant_literal_kinds(env, scrutinee_type, pattern);
                                }
                            } else {
                                if (!(has_variant_arm) && (infer_literal_pattern_kind(pattern) != infer_LiteralPatternKind_lpk_boolean)) {
                                    infer_check_literal_pattern_item(env, pattern, scrutinee_type, SLOP_STR(""));
                                }
                            }
                        } else if (!_mv_2036.has_value) {
                        }
                    } else if (!_mv_2035.has_value) {
                    }
                    j = (j + 1);
                }
            }
        }
    }
}

uint8_t infer_string_list_contains(slop_list_string names, slop_string name) {
    {
        __auto_type n = ((int64_t)((names).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < n) && !(found)) {
            __auto_type _mv_2037 = ({ __auto_type _lst = names; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_2037.has_value) {
                __auto_type existing = _mv_2037.value;
                if (string_eq(existing, name)) {
                    found = 1;
                }
            } else if (!_mv_2037.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_list_string infer_match_expected_variants(slop_arena* arena, types_ResolvedType* scrutinee_type) {
    SLOP_PRE(((scrutinee_type != NULL)), "(!= scrutinee-type nil)");
    {
        __auto_type kind = (*scrutinee_type).kind;
        __auto_type result = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        if ((kind == types_ResolvedTypeKind_rk_union) || (kind == types_ResolvedTypeKind_rk_enum)) {
            {
                __auto_type variants = (*scrutinee_type).variants;
                __auto_type n = ((int64_t)((variants).len));
                int64_t i = 0;
                while (i < n) {
                    __auto_type _mv_2038 = ({ __auto_type _lst = variants; size_t _idx = (size_t)i; slop_option_types_ResolvedVariant _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_2038.has_value) {
                        __auto_type v = _mv_2038.value;
                        ({ __auto_type _lst_p = &(result); __auto_type _item = (v.name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    } else if (!_mv_2038.has_value) {
                    }
                    i = (i + 1);
                }
                return result;
            }
        } else if (kind == types_ResolvedTypeKind_rk_option) {
            (void)(({ __auto_type _lst_p = &(result); __auto_type _item = (SLOP_STR("some")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            (void)(({ __auto_type _lst_p = &(result); __auto_type _item = (SLOP_STR("none")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            return result;
        } else if (kind == types_ResolvedTypeKind_rk_result) {
            (void)(({ __auto_type _lst_p = &(result); __auto_type _item = (SLOP_STR("ok")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            (void)(({ __auto_type _lst_p = &(result); __auto_type _item = (SLOP_STR("error")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            return result;
        } else {
            return result;
        }
    }
}

void infer_check_match_exhaustive(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, slop_list_string covered, uint8_t has_wildcard, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((scrutinee_type != NULL)), "(!= scrutinee-type nil)");
    if (!(has_wildcard)) {
        {
            __auto_type arena = type_env_env_arena(env);
            __auto_type type_name = (*scrutinee_type).name;
            __auto_type expected = infer_match_expected_variants(arena, scrutinee_type);
            if ((((int64_t)((expected).len)) > 0) && !(string_eq(type_name, SLOP_STR("T")))) {
                {
                    __auto_type n = ((int64_t)((covered).len));
                    int64_t i = 0;
                    uint8_t all_known = 1;
                    __auto_type missing = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                    while (i < n) {
                        __auto_type _mv_2039 = ({ __auto_type _lst = covered; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_2039.has_value) {
                            __auto_type head = _mv_2039.value;
                            if (!(infer_string_list_contains(expected, head))) {
                                all_known = 0;
                            }
                        } else if (!_mv_2039.has_value) {
                        }
                        i = (i + 1);
                    }
                    if (all_known) {
                        {
                            __auto_type e_len = ((int64_t)((expected).len));
                            int64_t j = 0;
                            while (j < e_len) {
                                __auto_type _mv_2040 = ({ __auto_type _lst = expected; size_t _idx = (size_t)j; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_2040.has_value) {
                                    __auto_type want = _mv_2040.value;
                                    if (!(infer_string_list_contains(covered, want))) {
                                        ({ __auto_type _lst_p = &(missing); __auto_type _item = (want); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                    }
                                } else if (!_mv_2040.has_value) {
                                }
                                j = (j + 1);
                            }
                            if (((int64_t)((missing).len)) > 0) {
                                {
                                    __auto_type parts = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("non-exhaustive match on ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (type_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(": missing ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (std_strlib_join(arena, missing, SLOP_STR(", "))); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                                    type_env_env_add_warning(env, std_strlib_string_build(arena, parts), line, col);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

void infer_check_enum_pattern_form(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, types_SExpr* pattern) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((scrutinee_type != NULL)), "(!= scrutinee-type nil)");
    SLOP_PRE(((pattern != NULL)), "(!= pattern nil)");
    if (((*scrutinee_type).kind == types_ResolvedTypeKind_rk_enum) && parser_sexpr_is_list(pattern)) {
        {
            __auto_type head = infer_match_pattern_head(pattern);
            if (!(string_eq(head, SLOP_STR(""))) && !(string_eq(head, SLOP_STR("quote")))) {
                {
                    __auto_type arena = type_env_env_arena(env);
                    type_env_env_add_error(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 7 * sizeof(slop_string)), .len = 7, .cap = 7, .arena = arena }; _ll.data[0] = SLOP_STR("a match on enum '"); _ll.data[1] = (*scrutinee_type).name; _ll.data[2] = SLOP_STR("' names a variant as '"); _ll.data[3] = head; _ll.data[4] = SLOP_STR(", not ("); _ll.data[5] = head; _ll.data[6] = SLOP_STR(")"); _ll; })), parser_sexpr_line(pattern), parser_sexpr_col(pattern));
                }
            }
        }
    }
}

types_ResolvedType* infer_infer_match_expr(type_env_TypeEnv* env, types_SExpr* expr, types_SExprList lst) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type items = lst.items;
        __auto_type len = ((int64_t)((items).len));
        __auto_type line = parser_sexpr_line(expr);
        __auto_type col = parser_sexpr_col(expr);
        uint8_t has_result = 0;
        uint8_t has_wildcard = 0;
        __auto_type match_arena = type_env_env_arena(env);
        __auto_type covered = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = match_arena });
        types_ResolvedType* result_type = type_env_env_get_unit_type(env);
        __auto_type scrutinee_type = (((len >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type scrutinee = _mv.value; infer_infer_expr(env, scrutinee); }) : (type_env_env_get_unit_type(env)); }) : type_env_env_get_unit_type(env));
        int64_t i = 2;
        infer_check_match_literal_kinds(env, scrutinee_type, items);
        while (i < len) {
            __auto_type _mv_2041 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_2041.has_value) {
                __auto_type clause = _mv_2041.value;
                __auto_type _mv_2042 = (*clause);
                switch (_mv_2042.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type clause_lst = _mv_2042.data.lst;
                        {
                            __auto_type clause_items = clause_lst.items;
                            __auto_type clause_len = ((int64_t)((clause_items).len));
                            if (clause_len > 0) {
                                __auto_type _mv_2043 = ({ __auto_type _lst = clause_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_2043.has_value) {
                                    __auto_type pattern = _mv_2043.value;
                                    infer_check_enum_pattern_form(env, scrutinee_type, pattern);
                                    {
                                        __auto_type head = infer_match_pattern_head(pattern);
                                        if (infer_is_wildcard_head(head)) {
                                            has_wildcard = 1;
                                        } else {
                                            if (!(infer_pattern_is_constrained(pattern))) {
                                                ({ __auto_type _lst_p = &(covered); __auto_type _item = (head); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                            }
                                        }
                                    }
                                } else if (!_mv_2043.has_value) {
                                }
                            }
                            if (clause_len > 1) {
                                type_env_env_push_scope(env);
                                __auto_type _mv_2044 = ({ __auto_type _lst = clause_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_2044.has_value) {
                                    __auto_type pattern = _mv_2044.value;
                                    infer_bind_match_pattern(env, scrutinee_type, pattern);
                                } else if (!_mv_2044.has_value) {
                                }
                                for (int64_t bi = 1; bi < (clause_len - 1); bi++) {
                                    __auto_type _mv_2045 = ({ __auto_type _lst = clause_items; size_t _idx = (size_t)bi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_2045.has_value) {
                                        __auto_type body_expr = _mv_2045.value;
                                        {
                                            __auto_type _ = infer_infer_expr(env, body_expr);
                                        }
                                    } else if (!_mv_2045.has_value) {
                                    }
                                }
                                __auto_type _mv_2046 = ({ __auto_type _lst = clause_items; size_t _idx = (size_t)(clause_len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_2046.has_value) {
                                    __auto_type body = _mv_2046.value;
                                    {
                                        __auto_type body_type = infer_infer_expr(env, body);
                                        if (!(has_result)) {
                                            result_type = body_type;
                                            has_result = 1;
                                        } else {
                                            result_type = infer_unify_branch_types(env, result_type, body_type, line, col);
                                        }
                                    }
                                } else if (!_mv_2046.has_value) {
                                }
                                type_env_env_pop_scope(env);
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_2041.has_value) {
            }
            i = (i + 1);
        }
        infer_check_match_exhaustive(env, scrutinee_type, covered, has_wildcard, line, col);
        return result_type;
    }
}

void infer_check_return_type(type_env_TypeEnv* env, types_SExpr* fn_form, slop_string fn_name, types_ResolvedType* inferred_type, int64_t fn_line, int64_t fn_col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    SLOP_PRE(((inferred_type != NULL)), "(!= inferred-type nil)");
    __auto_type _mv_2047 = (*fn_form);
    switch (_mv_2047.tag) {
        case types_SExpr_lst:
        {
            __auto_type fn_lst = _mv_2047.data.lst;
            {
                __auto_type items = fn_lst.items;
                __auto_type len = ((int64_t)((items).len));
                for (int64_t i = 3; i < len; i++) {
                    __auto_type _mv_2048 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_2048.has_value) {
                        __auto_type item = _mv_2048.value;
                        if (parser_is_form(item, SLOP_STR("@spec"))) {
                            infer_check_spec_return_type(env, item, fn_name, inferred_type, fn_line, fn_col);
                        }
                    } else if (!_mv_2048.has_value) {
                    }
                }
            }
            break;
        }
        default: {
            break;
        }
    }
}

void infer_check_spec_return_type(type_env_TypeEnv* env, types_SExpr* spec_form, slop_string fn_name, types_ResolvedType* inferred_type, int64_t fn_line, int64_t fn_col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((spec_form != NULL)), "(!= spec-form nil)");
    __auto_type _mv_2049 = (*spec_form);
    switch (_mv_2049.tag) {
        case types_SExpr_lst:
        {
            __auto_type spec_lst = _mv_2049.data.lst;
            {
                __auto_type spec_items = spec_lst.items;
                __auto_type _mv_2050 = ({ __auto_type _lst = spec_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_2050.has_value) {
                    __auto_type spec_body = _mv_2050.value;
                    infer_check_spec_body_return(env, spec_body, fn_name, inferred_type, fn_line, fn_col);
                } else if (!_mv_2050.has_value) {
                }
            }
            break;
        }
        default: {
            break;
        }
    }
}

void infer_check_spec_body_return(type_env_TypeEnv* env, types_SExpr* spec_body, slop_string fn_name, types_ResolvedType* inferred_type, int64_t fn_line, int64_t fn_col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((spec_body != NULL)), "(!= spec-body nil)");
    __auto_type _mv_2051 = (*spec_body);
    switch (_mv_2051.tag) {
        case types_SExpr_lst:
        {
            __auto_type body_lst = _mv_2051.data.lst;
            {
                __auto_type body_items = body_lst.items;
                __auto_type body_len = ((int64_t)((body_items).len));
                __auto_type _mv_2052 = ({ __auto_type _lst = body_items; size_t _idx = (size_t)(body_len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_2052.has_value) {
                    __auto_type ret_expr = _mv_2052.value;
                    infer_check_return_expr(env, ret_expr, fn_name, inferred_type, fn_line, fn_col);
                } else if (!_mv_2052.has_value) {
                }
            }
            break;
        }
        default: {
            break;
        }
    }
}

uint8_t infer_checker_is_primitive_type(slop_string name) {
    return (string_eq(name, SLOP_STR("Int")) || (string_eq(name, SLOP_STR("Bool")) || (string_eq(name, SLOP_STR("String")) || (string_eq(name, SLOP_STR("Unit")) || (string_eq(name, SLOP_STR("Arena")) || (string_eq(name, SLOP_STR("I8")) || (string_eq(name, SLOP_STR("I16")) || (string_eq(name, SLOP_STR("I32")) || (string_eq(name, SLOP_STR("I64")) || (string_eq(name, SLOP_STR("U8")) || (string_eq(name, SLOP_STR("U16")) || (string_eq(name, SLOP_STR("U32")) || (string_eq(name, SLOP_STR("U64")) || (string_eq(name, SLOP_STR("F32")) || string_eq(name, SLOP_STR("F64"))))))))))))))));
}

uint8_t infer_is_integer_type(slop_string name) {
    return (string_eq(name, SLOP_STR("Int")) || (string_eq(name, SLOP_STR("I8")) || (string_eq(name, SLOP_STR("I16")) || (string_eq(name, SLOP_STR("I32")) || (string_eq(name, SLOP_STR("I64")) || (string_eq(name, SLOP_STR("U8")) || (string_eq(name, SLOP_STR("U16")) || (string_eq(name, SLOP_STR("U32")) || (string_eq(name, SLOP_STR("U64")) || string_eq(name, SLOP_STR("Size")))))))))));
}

void infer_check_return_expr(type_env_TypeEnv* env, types_SExpr* ret_expr, slop_string fn_name, types_ResolvedType* inferred_type, int64_t fn_line, int64_t fn_col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((ret_expr != NULL)), "(!= ret-expr nil)");
    __auto_type _mv_2053 = (*ret_expr);
    switch (_mv_2053.tag) {
        case types_SExpr_sym:
        {
            __auto_type ret_sym = _mv_2053.data.sym;
            {
                __auto_type declared_name = ret_sym.name;
                __auto_type inferred_name = (*inferred_type).name;
                if (!(string_eq(declared_name, inferred_name)) && ((infer_checker_is_primitive_type(declared_name) && infer_checker_is_primitive_type(inferred_name)) || (string_eq(inferred_name, SLOP_STR("<nil>")) && infer_checker_is_primitive_type(declared_name)))) {
                    {
                        __auto_type arena = type_env_env_arena(env);
                        __auto_type msg = string_concat(arena, SLOP_STR("return value of '"), string_concat(arena, fn_name, string_concat(arena, SLOP_STR("': expected "), string_concat(arena, declared_name, string_concat(arena, SLOP_STR(", got "), inferred_name)))));
                        type_env_env_add_error(env, msg, fn_line, fn_col);
                    }
                }
            }
            break;
        }
        default: {
            break;
        }
    }
}

void infer_check_binding_name(type_env_TypeEnv* env, types_SExpr* form, int64_t idx, slop_string what) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((form != NULL)), "(!= form nil)");
    __auto_type _mv_2054 = parser_sexpr_list_get(form, idx);
    if (_mv_2054.has_value) {
        __auto_type name_expr = _mv_2054.value;
        {
            __auto_type name = parser_sexpr_get_symbol_name(name_expr);
            if (types_is_literal_name(name)) {
                type_env_env_add_error(env, types_literal_name_message(type_env_env_arena(env), name, what), parser_sexpr_line(name_expr), parser_sexpr_col(name_expr));
            }
        }
    } else if (!_mv_2054.has_value) {
    }
}

void infer_bind_param_from_form(type_env_TypeEnv* env, types_SExpr* param_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((param_form != NULL)), "(!= param-form nil)");
    if (parser_sexpr_is_list(param_form) && (parser_sexpr_list_len(param_form) >= 2)) {
        {
            __auto_type first_name = ({ __auto_type _mv = parser_sexpr_list_get(param_form, 0); _mv.has_value ? ({ __auto_type first_expr = _mv.value; parser_sexpr_get_symbol_name(first_expr); }) : (SLOP_STR("")); });
            if (parser_sexpr_list_len(param_form) >= 3) {
                __auto_type _mv_2055 = parser_sexpr_list_get(param_form, 1);
                if (_mv_2055.has_value) {
                    __auto_type name_expr = _mv_2055.value;
                    {
                        __auto_type param_name = parser_sexpr_get_symbol_name(name_expr);
                        if (!(string_eq(param_name, SLOP_STR("")))) {
                            infer_check_binding_name(env, param_form, 1, SLOP_STR("parameter"));
                            {
                                __auto_type param_type = infer_get_param_type_from_form(env, param_form);
                                infer_check_param_mode(env, first_name, param_name, param_type, name_expr);
                                type_env_env_bind_var_as(env, param_name, param_type, string_eq(first_name, SLOP_STR("mut")), types_BindingOrigin_origin_param);
                            }
                        }
                    }
                } else if (!_mv_2055.has_value) {
                }
            } else {
                if (!(string_eq(first_name, SLOP_STR("")))) {
                    infer_check_binding_name(env, param_form, 0, SLOP_STR("parameter"));
                    {
                        __auto_type param_type = infer_get_param_type_from_form(env, param_form);
                        type_env_env_bind_var_as(env, first_name, param_type, 0, types_BindingOrigin_origin_param);
                    }
                }
            }
        }
    }
}

types_ResolvedType* infer_get_param_type_from_form(type_env_TypeEnv* env, types_SExpr* param_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((param_form != NULL)), "(!= param-form nil)");
    {
        __auto_type type_pos = (((parser_sexpr_list_len(param_form) >= 3)) ? 2 : 1);
        __auto_type _mv_2056 = parser_sexpr_list_get(param_form, type_pos);
        if (_mv_2056.has_value) {
            __auto_type type_expr = _mv_2056.value;
            {
                __auto_type type_name = parser_sexpr_get_symbol_name(type_expr);
                if (string_eq(type_name, SLOP_STR(""))) {
                    if (parser_sexpr_is_list(type_expr)) {
                        return infer_resolve_complex_type_expr(env, type_expr);
                    } else {
                        return type_env_env_get_unknown_type(env);
                    }
                } else {
                    return infer_resolve_simple_type(env, type_name);
                }
            }
        } else if (!_mv_2056.has_value) {
            return type_env_env_get_unknown_type(env);
        }
        SLOP_UNREACHABLE();
    }
}

types_ResolvedType* infer_resolve_complex_type_expr(type_env_TypeEnv* env, types_SExpr* type_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((type_expr != NULL)), "(!= type-expr nil)");
    __auto_type _mv_2057 = parser_sexpr_list_get(type_expr, 0);
    if (_mv_2057.has_value) {
        __auto_type head_expr = _mv_2057.value;
        {
            __auto_type head_name = parser_sexpr_get_symbol_name(head_expr);
            if (string_eq(head_name, SLOP_STR("Option"))) {
                {
                    __auto_type inner_type = infer_resolve_option_inner_type(env, type_expr);
                    return type_env_env_make_option_type(env, inner_type);
                }
            } else if (string_eq(head_name, SLOP_STR("Ptr"))) {
                {
                    __auto_type inner_type = infer_resolve_ptr_inner_type(env, type_expr);
                    return type_env_env_make_ptr_type(env, inner_type);
                }
            } else if (string_eq(head_name, SLOP_STR("List"))) {
                {
                    __auto_type arena = type_env_env_arena(env);
                    __auto_type inner_type = infer_resolve_ptr_inner_type(env, type_expr);
                    __auto_type list_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_list, SLOP_STR("List"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_list_t*"));
                    types_resolved_type_set_inner(list_type, inner_type);
                    return list_type;
                }
            } else if (string_eq(head_name, SLOP_STR("Map"))) {
                {
                    __auto_type arena = type_env_env_arena(env);
                    __auto_type key_type = infer_resolve_ptr_inner_type(env, type_expr);
                    __auto_type map_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_map, SLOP_STR("Map"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_map*"));
                    types_resolved_type_set_inner(map_type, key_type);
                    if (parser_sexpr_list_len(type_expr) >= 3) {
                        types_resolved_type_set_inner2(map_type, infer_resolve_type_arg(env, type_expr, 2));
                    }
                    return map_type;
                }
            } else if (string_eq(head_name, SLOP_STR("Set"))) {
                {
                    __auto_type arena = type_env_env_arena(env);
                    __auto_type inner_type = infer_resolve_ptr_inner_type(env, type_expr);
                    __auto_type set_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("Set"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_map*"));
                    types_resolved_type_set_inner(set_type, inner_type);
                    return set_type;
                }
            } else if (string_eq(head_name, SLOP_STR("Thread"))) {
                {
                    __auto_type inner_type = infer_resolve_ptr_inner_type(env, type_expr);
                    __auto_type arena = type_env_env_arena(env);
                    __auto_type t = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_thread, SLOP_STR("Thread"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_thread_int*"));
                    types_resolved_type_set_inner(t, inner_type);
                    return t;
                }
            } else if (string_eq(head_name, SLOP_STR("Chan"))) {
                {
                    __auto_type inner_type = infer_resolve_ptr_inner_type(env, type_expr);
                    __auto_type arena = type_env_env_arena(env);
                    __auto_type t = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_chan, SLOP_STR("Chan"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_chan_int*"));
                    types_resolved_type_set_inner(t, inner_type);
                    return t;
                }
            } else if (string_eq(head_name, SLOP_STR("Result"))) {
                {
                    __auto_type arena = type_env_env_arena(env);
                    __auto_type result_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_result, SLOP_STR("Result"), ((slop_option_string){.has_value = false}), SLOP_STR("Result"));
                    if (parser_sexpr_list_len(type_expr) >= 2) {
                        __auto_type _mv_2058 = parser_sexpr_list_get(type_expr, 1);
                        if (_mv_2058.has_value) {
                            __auto_type ok_expr = _mv_2058.value;
                            {
                                __auto_type ok_name = parser_sexpr_get_symbol_name(ok_expr);
                                {
                                    __auto_type ok_type = ((string_eq(ok_name, SLOP_STR(""))) ? ((parser_sexpr_is_list(ok_expr)) ? infer_resolve_complex_type_expr(env, ok_expr) : type_env_env_get_unknown_type(env)) : infer_resolve_type_lenient(env, ok_name));
                                    types_resolved_type_set_inner(result_type, ok_type);
                                }
                            }
                        } else if (!_mv_2058.has_value) {
                        }
                    }
                    if (parser_sexpr_list_len(type_expr) >= 3) {
                        __auto_type _mv_2059 = parser_sexpr_list_get(type_expr, 2);
                        if (_mv_2059.has_value) {
                            __auto_type err_expr = _mv_2059.value;
                            {
                                __auto_type err_name = parser_sexpr_get_symbol_name(err_expr);
                                {
                                    __auto_type err_type = ((string_eq(err_name, SLOP_STR(""))) ? ((parser_sexpr_is_list(err_expr)) ? infer_resolve_complex_type_expr(env, err_expr) : type_env_env_get_unknown_type(env)) : infer_resolve_type_lenient(env, err_name));
                                    types_resolved_type_set_inner2(result_type, err_type);
                                }
                            }
                        } else if (!_mv_2059.has_value) {
                        }
                    }
                    return result_type;
                }
            } else {
                __auto_type _mv_2060 = type_env_env_lookup_type(env, head_name);
                if (_mv_2060.has_value) {
                    __auto_type t = _mv_2060.value;
                    __auto_type _mv_2061 = types_int_range_expr_bounds(type_expr);
                    if (_mv_2061.has_value) {
                        __auto_type b = _mv_2061.value;
                        return types_resolved_type_with_range(type_env_env_arena(env), t, (slop_option_types_RangeBounds){.has_value = 1, .value = b});
                    } else if (!_mv_2061.has_value) {
                        return t;
                    }
                    SLOP_UNREACHABLE();
                } else if (!_mv_2060.has_value) {
                    return type_env_env_get_unknown_type(env);
                }
                SLOP_UNREACHABLE();
            }
        }
    } else if (!_mv_2057.has_value) {
        return type_env_env_get_unknown_type(env);
    }
    SLOP_UNREACHABLE();
}

types_ResolvedType* infer_resolve_option_inner_type(type_env_TypeEnv* env, types_SExpr* type_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    if (parser_sexpr_list_len(type_expr) < 2) {
        return type_env_env_get_unknown_type(env);
    } else {
        __auto_type _mv_2062 = parser_sexpr_list_get(type_expr, 1);
        if (_mv_2062.has_value) {
            __auto_type inner_expr = _mv_2062.value;
            {
                __auto_type inner_name = parser_sexpr_get_symbol_name(inner_expr);
                if (string_eq(inner_name, SLOP_STR(""))) {
                    return type_env_env_get_unknown_type(env);
                } else {
                    return infer_resolve_simple_type(env, inner_name);
                }
            }
        } else if (!_mv_2062.has_value) {
            return type_env_env_get_unknown_type(env);
        }
        SLOP_UNREACHABLE();
    }
}

types_ResolvedType* infer_infer_for_each_entries(type_env_TypeEnv* env, types_SExpr* pattern, types_SExpr* binding_form, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type key_name = ({ __auto_type _mv = parser_sexpr_list_get(pattern, 0); _mv.has_value ? ({ __auto_type e = _mv.value; parser_sexpr_get_symbol_name(e); }) : (SLOP_STR("")); });
        __auto_type val_name = ({ __auto_type _mv = parser_sexpr_list_get(pattern, 1); _mv.has_value ? ({ __auto_type e = _mv.value; parser_sexpr_get_symbol_name(e); }) : (SLOP_STR("")); });
        __auto_type _mv_2063 = parser_sexpr_list_get(binding_form, 1);
        if (_mv_2063.has_value) {
            __auto_type coll_expr = _mv_2063.value;
            {
                __auto_type operand_type = infer_infer_expr(env, coll_expr);
                __auto_type coll_type = ((((*operand_type).kind == types_ResolvedTypeKind_rk_ptr)) ? ({ __auto_type _mv = (*operand_type).inner_type; _mv.has_value ? ({ __auto_type inner = _mv.value; inner; }) : (operand_type); }) : operand_type);
                __auto_type key_type = ({ __auto_type _mv = (*coll_type).inner_type; _mv.has_value ? ({ __auto_type t = _mv.value; t; }) : (type_env_env_get_unknown_type(env)); });
                __auto_type val_type = ({ __auto_type _mv = (*coll_type).inner_type2; _mv.has_value ? ({ __auto_type t = _mv.value; t; }) : (type_env_env_get_unknown_type(env)); });
                infer_check_binding_name(env, pattern, 0, SLOP_STR("variable"));
                infer_check_binding_name(env, pattern, 1, SLOP_STR("variable"));
                type_env_env_push_scope(env);
                if (!(string_eq(key_name, SLOP_STR("")))) {
                    type_env_env_bind_var(env, key_name, key_type);
                }
                if (!(string_eq(val_name, SLOP_STR("")))) {
                    type_env_env_bind_var(env, val_name, val_type);
                }
                for (int64_t body_idx = 2; body_idx < len; body_idx++) {
                    __auto_type _mv_2064 = ({ __auto_type _lst = items; size_t _idx = (size_t)body_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_2064.has_value) {
                        __auto_type body_expr = _mv_2064.value;
                        {
                            __auto_type _ = infer_infer_expr(env, body_expr);
                        }
                    } else if (!_mv_2064.has_value) {
                    }
                }
                type_env_env_pop_scope(env);
                return type_env_env_get_unit_type(env);
            }
        } else if (!_mv_2063.has_value) {
            return type_env_env_get_unit_type(env);
        }
        SLOP_UNREACHABLE();
    }
}

types_ResolvedType* infer_resolve_ptr_inner_type(type_env_TypeEnv* env, types_SExpr* type_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    return infer_resolve_type_arg(env, type_expr, 1);
}

types_ResolvedType* infer_resolve_type_arg(type_env_TypeEnv* env, types_SExpr* type_expr, int64_t pos) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    if (parser_sexpr_list_len(type_expr) < (pos + 1)) {
        return type_env_env_get_unit_type(env);
    } else {
        __auto_type _mv_2065 = parser_sexpr_list_get(type_expr, pos);
        if (_mv_2065.has_value) {
            __auto_type arg_expr = _mv_2065.value;
            {
                __auto_type arg_name = parser_sexpr_get_symbol_name(arg_expr);
                if (string_eq(arg_name, SLOP_STR(""))) {
                    if (parser_sexpr_is_list(arg_expr)) {
                        return infer_resolve_complex_type_expr(env, arg_expr);
                    } else {
                        return type_env_env_get_unknown_type(env);
                    }
                } else {
                    return infer_resolve_simple_type(env, arg_name);
                }
            }
        } else if (!_mv_2065.has_value) {
            return type_env_env_get_unit_type(env);
        }
        SLOP_UNREACHABLE();
    }
}

types_ResolvedType* infer_resolve_type_lenient(type_env_TypeEnv* env, slop_string type_name) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_2066 = type_env_env_lookup_type(env, type_name);
    if (_mv_2066.has_value) {
        __auto_type t = _mv_2066.value;
        return t;
    } else if (!_mv_2066.has_value) {
        {
            __auto_type arena = type_env_env_arena(env);
            if (string_eq(type_name, SLOP_STR("Int"))) {
                return type_env_env_get_int_type(env);
            } else if (string_eq(type_name, SLOP_STR("Bool"))) {
                return type_env_env_get_bool_type(env);
            } else if (string_eq(type_name, SLOP_STR("String"))) {
                return type_env_env_get_string_type(env);
            } else if (string_eq(type_name, SLOP_STR("Unit"))) {
                return type_env_env_get_unit_type(env);
            } else if (string_eq(type_name, SLOP_STR("Arena"))) {
                return type_env_env_get_arena_type(env);
            } else {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, type_name, ((slop_option_string){.has_value = false}), type_name);
            }
        }
    }
    SLOP_UNREACHABLE();
}

uint8_t infer_report_type_not_imported(type_env_TypeEnv* env, slop_string type_name, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_2067 = type_env_env_lookup_type_elsewhere(env, type_name);
    if (_mv_2067.has_value) {
        __auto_type t = _mv_2067.value;
        __auto_type _mv_2068 = (*t).module_name;
        if (_mv_2068.has_value) {
            __auto_type def_mod = _mv_2068.value;
            {
                __auto_type arena = type_env_env_arena(env);
                type_env_env_add_error(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("type '"); _ll.data[1] = type_name; _ll.data[2] = SLOP_STR("' is defined in module '"); _ll.data[3] = def_mod; _ll.data[4] = SLOP_STR("' but not imported"); _ll; })), line, col);
                return 1;
            }
        } else if (!_mv_2068.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    } else if (!_mv_2067.has_value) {
        return 0;
    }
    SLOP_UNREACHABLE();
}

types_ResolvedType* infer_resolve_simple_type(type_env_TypeEnv* env, slop_string type_name) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_2069 = type_env_env_lookup_type(env, type_name);
    if (_mv_2069.has_value) {
        __auto_type t = _mv_2069.value;
        return t;
    } else if (!_mv_2069.has_value) {
        {
            __auto_type arena = type_env_env_arena(env);
            if (string_eq(type_name, SLOP_STR("Int"))) {
                return type_env_env_get_int_type(env);
            } else if (string_eq(type_name, SLOP_STR("Bool"))) {
                return type_env_env_get_bool_type(env);
            } else if (string_eq(type_name, SLOP_STR("String"))) {
                return type_env_env_get_string_type(env);
            } else if (string_eq(type_name, SLOP_STR("Unit"))) {
                return type_env_env_get_unit_type(env);
            } else if (string_eq(type_name, SLOP_STR("Arena"))) {
                return type_env_env_get_arena_type(env);
            } else if (string_eq(type_name, SLOP_STR("Float"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("Float"), ((slop_option_string){.has_value = false}), SLOP_STR("double"));
            } else if (string_eq(type_name, SLOP_STR("I8"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("I8"), ((slop_option_string){.has_value = false}), SLOP_STR("int8_t"));
            } else if (string_eq(type_name, SLOP_STR("I16"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("I16"), ((slop_option_string){.has_value = false}), SLOP_STR("int16_t"));
            } else if (string_eq(type_name, SLOP_STR("I32"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("I32"), ((slop_option_string){.has_value = false}), SLOP_STR("int32_t"));
            } else if (string_eq(type_name, SLOP_STR("I64"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("I64"), ((slop_option_string){.has_value = false}), SLOP_STR("int64_t"));
            } else if (string_eq(type_name, SLOP_STR("U8"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("U8"), ((slop_option_string){.has_value = false}), SLOP_STR("uint8_t"));
            } else if (string_eq(type_name, SLOP_STR("U16"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("U16"), ((slop_option_string){.has_value = false}), SLOP_STR("uint16_t"));
            } else if (string_eq(type_name, SLOP_STR("U32"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("U32"), ((slop_option_string){.has_value = false}), SLOP_STR("uint32_t"));
            } else if (string_eq(type_name, SLOP_STR("U64"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("U64"), ((slop_option_string){.has_value = false}), SLOP_STR("uint64_t"));
            } else if (string_eq(type_name, SLOP_STR("ThreadHandle"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("ThreadHandle"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_thread_t"));
            } else if (string_eq(type_name, SLOP_STR("Char"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("Char"), ((slop_option_string){.has_value = false}), SLOP_STR("char"));
            } else if (string_eq(type_name, SLOP_STR("Void"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("Void"), ((slop_option_string){.has_value = false}), SLOP_STR("void"));
            } else if (string_eq(type_name, SLOP_STR("Bytes"))) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("Bytes"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_bytes"));
            } else if (type_env_env_is_type_param(env, type_name)) {
                return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_typevar, type_name, ((slop_option_string){.has_value = false}), SLOP_STR("int64_t"));
            } else {
                if (!(infer_report_type_not_imported(env, type_name, 0, 0))) {
                    type_env_env_add_error(env, string_concat(arena, SLOP_STR("Unknown type: "), type_name), 0, 0);
                }
                return type_env_env_get_generic_type(env);
            }
        }
    }
    SLOP_UNREACHABLE();
}

void infer_bind_let_binding(type_env_TypeEnv* env, types_SExpr* binding_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((binding_form != NULL)), "(!= binding-form nil)");
    if (parser_sexpr_is_list(binding_form) && (parser_sexpr_list_len(binding_form) >= 2)) {
        __auto_type _mv_2070 = parser_sexpr_list_get(binding_form, 0);
        if (_mv_2070.has_value) {
            __auto_type first_expr = _mv_2070.value;
            {
                __auto_type first_name = parser_sexpr_get_symbol_name(first_expr);
                if (string_eq(first_name, SLOP_STR("mut"))) {
                    if (parser_sexpr_list_len(binding_form) >= 3) {
                        __auto_type _mv_2071 = parser_sexpr_list_get(binding_form, 1);
                        if (_mv_2071.has_value) {
                            __auto_type name_expr = _mv_2071.value;
                            {
                                __auto_type var_name = parser_sexpr_get_symbol_name(name_expr);
                                if (!(string_eq(var_name, SLOP_STR("")))) {
                                    infer_check_binding_name(env, binding_form, 1, SLOP_STR("variable"));
                                    {
                                        __auto_type binding_len = parser_sexpr_list_len(binding_form);
                                        __auto_type _mv_2072 = parser_sexpr_list_get(binding_form, (binding_len - 1));
                                        if (_mv_2072.has_value) {
                                            __auto_type val_expr = _mv_2072.value;
                                            {
                                                __auto_type val_type = infer_infer_expr(env, val_expr);
                                                __auto_type val_type_name = (*val_type).name;
                                                slop_option_types_SExpr_ptr mut_type_expr = (((binding_len == 4)) ? parser_sexpr_list_get(binding_form, 2) : (slop_option_types_SExpr_ptr){.has_value = false});
                                                if ((binding_len == 3) && string_eq(val_type_name, SLOP_STR("Option_T"))) {
                                                    {
                                                        __auto_type arena = type_env_env_arena(env);
                                                        __auto_type line = parser_sexpr_line(binding_form);
                                                        __auto_type col = parser_sexpr_col(binding_form);
                                                        __auto_type parts = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                                                        ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("mutable variable '")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                        ({ __auto_type _lst_p = &(parts); __auto_type _item = (var_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                        ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("' has ambiguous Option type - add explicit type: (mut ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                        ({ __auto_type _lst_p = &(parts); __auto_type _item = (var_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                        ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(" (Option T) ...)")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                        type_env_env_add_warning(env, std_strlib_string_build(arena, parts), line, col);
                                                        type_env_env_bind_var_as(env, var_name, infer_let_bound_type(env, var_name, mut_type_expr, val_type, val_expr), 1, types_BindingOrigin_origin_local);
                                                    }
                                                } else {
                                                    type_env_env_bind_var_as(env, var_name, infer_let_bound_type(env, var_name, mut_type_expr, val_type, val_expr), 1, types_BindingOrigin_origin_local);
                                                }
                                            }
                                        } else if (!_mv_2072.has_value) {
                                        }
                                    }
                                }
                            }
                        } else if (!_mv_2071.has_value) {
                        }
                    }
                } else {
                    if (!(string_eq(first_name, SLOP_STR("")))) {
                        infer_check_binding_name(env, binding_form, 0, SLOP_STR("variable"));
                        {
                            __auto_type binding_len = parser_sexpr_list_len(binding_form);
                            if (binding_len == 3) {
                                __auto_type _mv_2073 = parser_sexpr_list_get(binding_form, 2);
                                if (_mv_2073.has_value) {
                                    __auto_type val_expr = _mv_2073.value;
                                    {
                                        __auto_type val_type = infer_infer_expr(env, val_expr);
                                        type_env_env_bind_var_as(env, first_name, infer_let_bound_type(env, first_name, parser_sexpr_list_get(binding_form, 1), val_type, val_expr), 0, types_BindingOrigin_origin_local);
                                    }
                                } else if (!_mv_2073.has_value) {
                                }
                            } else {
                                __auto_type _mv_2074 = parser_sexpr_list_get(binding_form, 1);
                                if (_mv_2074.has_value) {
                                    __auto_type val_expr = _mv_2074.value;
                                    {
                                        __auto_type val_type = infer_infer_expr(env, val_expr);
                                        type_env_env_bind_var_as(env, first_name, infer_let_bound_type(env, first_name, ((slop_option_types_SExpr_ptr){.has_value = false}), val_type, val_expr), 0, types_BindingOrigin_origin_local);
                                    }
                                } else if (!_mv_2074.has_value) {
                                }
                            }
                        }
                    }
                }
            }
        } else if (!_mv_2070.has_value) {
        }
    }
}

types_ResolvedType* infer_infer_let_expr(type_env_TypeEnv* env, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    type_env_env_push_scope(env);
    if (parser_sexpr_is_list(expr)) {
        __auto_type _mv_2075 = parser_sexpr_list_get(expr, 1);
        if (_mv_2075.has_value) {
            __auto_type bindings_expr = _mv_2075.value;
            if (parser_sexpr_is_list(bindings_expr)) {
                {
                    __auto_type num_bindings = parser_sexpr_list_len(bindings_expr);
                    for (int64_t i = 0; i < num_bindings; i++) {
                        __auto_type _mv_2076 = parser_sexpr_list_get(bindings_expr, i);
                        if (_mv_2076.has_value) {
                            __auto_type binding = _mv_2076.value;
                            infer_bind_let_binding(env, binding);
                        } else if (!_mv_2076.has_value) {
                        }
                    }
                }
            }
        } else if (!_mv_2075.has_value) {
        }
    }
    {
        __auto_type result_type = ((parser_sexpr_is_list(expr)) ? ({ __auto_type len = parser_sexpr_list_len(expr); types_ResolvedType* last_type = type_env_env_get_unit_type(env); ({ for (int64_t i = 2; i < len; i++) { ({ __auto_type _mv = parser_sexpr_list_get(expr, i); if (_mv.has_value) { __auto_type body_expr = _mv.value; ({ last_type = infer_infer_expr(env, body_expr); (void)0; }); } else { ({ (void)0; }); } (void)0; }); } (void)0; }); last_type; }) : type_env_env_get_unit_type(env));
        type_env_env_pop_scope(env);
        return result_type;
    }
}

types_ResolvedType* infer_infer_with_arena_expr(type_env_TypeEnv* env, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type len = parser_sexpr_list_len(expr);
        if (len < 2) {
            type_env_env_add_error(env, SLOP_STR("with-arena requires size argument"), parser_sexpr_line(expr), parser_sexpr_col(expr));
            return type_env_env_get_unit_type(env);
        } else {
            {
                __auto_type is_named = ({ __auto_type _mv = parser_sexpr_list_get(expr, 1); _mv.has_value ? ({ __auto_type item1 = _mv.value; string_eq(parser_sexpr_get_symbol_name(item1), SLOP_STR(":as")); }) : (0); });
                __auto_type arena_name = ((is_named) ? ({ __auto_type _mv = parser_sexpr_list_get(expr, 2); _mv.has_value ? ({ __auto_type name_expr = _mv.value; parser_sexpr_get_symbol_name(name_expr); }) : (SLOP_STR("arena")); }) : SLOP_STR("arena"));
                __auto_type size_idx = ((is_named) ? 3 : 1);
                __auto_type body_start = ((is_named) ? 4 : 2);
                if (is_named && (len < 4)) {
                    type_env_env_add_error(env, SLOP_STR("with-arena :as requires name and size"), parser_sexpr_line(expr), parser_sexpr_col(expr));
                    return type_env_env_get_unit_type(env);
                } else {
                    __auto_type _mv_2077 = parser_sexpr_list_get(expr, size_idx);
                    if (_mv_2077.has_value) {
                        __auto_type size_expr = _mv_2077.value;
                        __auto_type _mv_2078 = (*size_expr);
                        switch (_mv_2078.tag) {
                            case types_SExpr_num:
                            {
                                __auto_type num = _mv_2078.data.num;
                                if (num.int_value <= 0) {
                                    type_env_env_add_error(env, SLOP_STR("with-arena size must be positive"), num.line, num.col);
                                } else {
                                }
                                break;
                            }
                            default: {
                                break;
                            }
                        }
                    } else if (!_mv_2077.has_value) {
                    }
                    if (is_named) {
                        infer_check_binding_name(env, expr, 2, SLOP_STR("variable"));
                    }
                    type_env_env_push_scope(env);
                    type_env_env_bind_var(env, arena_name, type_env_env_get_arena_type(env));
                    {
                        types_ResolvedType* result_type = type_env_env_get_unit_type(env);
                        for (int64_t i = body_start; i < len; i++) {
                            __auto_type _mv_2079 = parser_sexpr_list_get(expr, i);
                            if (_mv_2079.has_value) {
                                __auto_type body_expr = _mv_2079.value;
                                result_type = infer_infer_expr(env, body_expr);
                            } else if (!_mv_2079.has_value) {
                            }
                        }
                        type_env_env_pop_scope(env);
                        return result_type;
                    }
                }
            }
        }
    }
}

slop_string infer_get_fn_name(types_SExpr* fn_form) {
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    if (!(parser_sexpr_is_list(fn_form))) {
        return SLOP_STR("unknown");
    } else {
        if (parser_sexpr_list_len(fn_form) < 2) {
            return SLOP_STR("unknown");
        } else {
            __auto_type _mv_2080 = parser_sexpr_list_get(fn_form, 1);
            if (_mv_2080.has_value) {
                __auto_type name_expr = _mv_2080.value;
                {
                    __auto_type name = parser_sexpr_get_symbol_name(name_expr);
                    if (string_eq(name, SLOP_STR(""))) {
                        return SLOP_STR("unknown");
                    } else {
                        return name;
                    }
                }
            } else if (!_mv_2080.has_value) {
                return SLOP_STR("unknown");
            }
            SLOP_UNREACHABLE();
        }
    }
}

types_ResolvedType* infer_resolve_hole_type(type_env_TypeEnv* env, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    if (len < 2) {
        return type_env_env_get_unit_type(env);
    } else {
        __auto_type _mv_2081 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_2081.has_value) {
            __auto_type type_expr = _mv_2081.value;
            {
                __auto_type type_name = parser_sexpr_get_symbol_name(type_expr);
                if (string_eq(type_name, SLOP_STR(""))) {
                    return type_env_env_get_unit_type(env);
                } else {
                    __auto_type _mv_2082 = type_env_env_lookup_type(env, type_name);
                    if (_mv_2082.has_value) {
                        __auto_type t = _mv_2082.value;
                        return t;
                    } else if (!_mv_2082.has_value) {
                        if (string_eq(type_name, SLOP_STR("Int"))) {
                            return type_env_env_get_int_type(env);
                        } else if (string_eq(type_name, SLOP_STR("Bool"))) {
                            return type_env_env_get_bool_type(env);
                        } else if (string_eq(type_name, SLOP_STR("String"))) {
                            return type_env_env_get_string_type(env);
                        } else if (string_eq(type_name, SLOP_STR("Unit"))) {
                            return type_env_env_get_unit_type(env);
                        } else {
                            return type_env_env_get_unit_type(env);
                        }
                    }
                    SLOP_UNREACHABLE();
                }
            }
        } else if (!_mv_2081.has_value) {
            return type_env_env_get_unit_type(env);
        }
        SLOP_UNREACHABLE();
    }
}

slop_string infer_get_hole_prompt(slop_list_types_SExpr_ptr items, int64_t len) {
    if (len < 3) {
        return SLOP_STR("(no description)");
    } else {
        __auto_type _mv_2083 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_2083.has_value) {
            __auto_type prompt_expr = _mv_2083.value;
            __auto_type _mv_2084 = (*prompt_expr);
            switch (_mv_2084.tag) {
                case types_SExpr_str:
                {
                    __auto_type str = _mv_2084.data.str;
                    return str.value;
                }
                default: {
                    return SLOP_STR("(no description)");
                }
            }
        } else if (!_mv_2083.has_value) {
            return SLOP_STR("(no description)");
        }
        SLOP_UNREACHABLE();
    }
}

int64_t infer_find_last_body_idx(slop_list_types_SExpr_ptr items) {
    {
        __auto_type len = ((int64_t)((items).len));
        int64_t i = (len - 1);
        while ((i >= 3) && infer_is_c_name_related(items, i)) {
            i = (i - 1);
        }
        return i;
    }
}

uint8_t infer_is_c_name_related(slop_list_types_SExpr_ptr items, int64_t idx) {
    __auto_type _mv_2085 = ({ __auto_type _lst = items; size_t _idx = (size_t)idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_2085.has_value) {
        __auto_type item = _mv_2085.value;
        __auto_type _mv_2086 = (*item);
        switch (_mv_2086.tag) {
            case types_SExpr_sym:
            {
                __auto_type sym = _mv_2086.data.sym;
                return string_eq(sym.name, SLOP_STR(":c-name"));
            }
            case types_SExpr_str:
            {
                __auto_type _ = _mv_2086.data.str;
                if (idx > 0) {
                    __auto_type _mv_2087 = ({ __auto_type _lst = items; size_t _idx = (size_t)(idx - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_2087.has_value) {
                        __auto_type prev = _mv_2087.value;
                        __auto_type _mv_2088 = (*prev);
                        switch (_mv_2088.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_2088.data.sym;
                                return string_eq(sym.name, SLOP_STR(":c-name"));
                            }
                            default: {
                                return 0;
                            }
                        }
                    } else if (!_mv_2087.has_value) {
                        return 0;
                    }
                    SLOP_UNREACHABLE();
                } else {
                    return 0;
                }
            }
            default: {
                return 0;
            }
        }
    } else if (!_mv_2085.has_value) {
        return 0;
    }
    SLOP_UNREACHABLE();
}

uint8_t infer_is_annotation_expr(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    if (parser_sexpr_is_list(expr)) {
        __auto_type _mv_2089 = parser_sexpr_list_get(expr, 0);
        if (_mv_2089.has_value) {
            __auto_type head = _mv_2089.value;
            __auto_type _mv_2090 = (*head);
            switch (_mv_2090.tag) {
                case types_SExpr_sym:
                {
                    __auto_type sym = _mv_2090.data.sym;
                    return std_strlib_starts_with(sym.name, SLOP_STR("@"));
                }
                default: {
                    return 0;
                }
            }
        } else if (!_mv_2089.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    } else {
        return 0;
    }
}

uint8_t infer_is_checkable_annotation(types_SExpr* expr) {
    if (parser_sexpr_is_list(expr)) {
        __auto_type _mv_2091 = parser_sexpr_list_get(expr, 0);
        if (_mv_2091.has_value) {
            __auto_type head = _mv_2091.value;
            __auto_type _mv_2092 = (*head);
            switch (_mv_2092.tag) {
                case types_SExpr_sym:
                {
                    __auto_type sym = _mv_2092.data.sym;
                    {
                        __auto_type name = sym.name;
                        return ((string_eq(name, SLOP_STR("@pre"))) || (string_eq(name, SLOP_STR("@post"))) || (string_eq(name, SLOP_STR("@assume"))) || (string_eq(name, SLOP_STR("@assert"))));
                    }
                }
                default: {
                    return 0;
                }
            }
        } else if (!_mv_2091.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    } else {
        return 0;
    }
}

types_ResolvedType* infer_infer_fn_body(type_env_TypeEnv* env, types_SExpr* fn_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    SLOP_PRE((parser_is_form(fn_form, SLOP_STR("fn"))), "(is-form fn-form \"fn\")");
    {
        __auto_type fn_name = infer_get_fn_name(fn_form);
        __auto_type fn_line = parser_sexpr_line(fn_form);
        __auto_type fn_col = parser_sexpr_col(fn_form);
        __auto_type type_params = collect_find_fn_type_params(type_env_env_arena(env), fn_form);
        type_env_env_set_fn_type_params(env, type_params);
        type_env_env_set_current_return(env, infer_fn_declared_return(env, fn_name));
        type_env_env_push_scope(env);
        if (parser_sexpr_is_list(fn_form)) {
            {
                __auto_type params_len = parser_sexpr_list_len(fn_form);
                if (params_len > 2) {
                    __auto_type _mv_2093 = parser_sexpr_list_get(fn_form, 2);
                    if (_mv_2093.has_value) {
                        __auto_type params_expr = _mv_2093.value;
                        if (parser_sexpr_is_list(params_expr)) {
                            {
                                __auto_type num_params = parser_sexpr_list_len(params_expr);
                                for (int64_t k = 0; k < num_params; k++) {
                                    __auto_type _mv_2094 = parser_sexpr_list_get(params_expr, k);
                                    if (_mv_2094.has_value) {
                                        __auto_type param_form = _mv_2094.value;
                                        infer_bind_param_from_form(env, param_form);
                                    } else if (!_mv_2094.has_value) {
                                    }
                                }
                            }
                        }
                    } else if (!_mv_2093.has_value) {
                    }
                }
            }
        }
        {
            __auto_type result_type = ({ __auto_type _mv = (*fn_form); types_ResolvedType* _mr = {0}; switch (_mv.tag) { case types_SExpr_lst: { __auto_type fn_lst = _mv.data.lst; _mr = ({ __auto_type items = fn_lst.items; __auto_type item_len = ((int64_t)((items).len)); __auto_type last_body_idx = infer_find_last_body_idx(items); __auto_type body_type = type_env_env_get_unit_type(env); ({ for (int64_t bi = 3; bi < (last_body_idx + 1); bi++) { ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)bi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); if (_mv.has_value) { __auto_type body_expr = _mv.value; (((!(infer_is_annotation_expr(body_expr)) && !(infer_is_c_name_related(items, bi)))) ? ({ ({ body_type = infer_infer_expr(env, body_expr); (void)0; }); 0; }) : ({ (void)0; })); } else { ({ (void)0; }); } (void)0; }); } (void)0; }); ({ __auto_type _mv = type_env_env_get_current_return(env); if (_mv.has_value) { __auto_type declared = _mv.value; ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)last_body_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); if (_mv.has_value) { __auto_type tail_expr = _mv.value; ({ __auto_type arena = type_env_env_arena(env); type_env_env_check_range_narrowing(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("return value of '"); _ll.data[1] = fn_name; _ll.data[2] = SLOP_STR("'"); _ll; })), declared, body_type, parser_sexpr_line(tail_expr), parser_sexpr_col(tail_expr)); }); } else { ({ (void)0; }); } (void)0; }); } else { ({ (void)0; }); } (void)0; }); type_env_env_bind_var(env, SLOP_STR("$result"), body_type); ({ __auto_type saved_diags = type_env_env_get_diagnostics(env); ({ for (int64_t bi = 3; bi < (last_body_idx + 1); bi++) { ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)bi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); if (_mv.has_value) { __auto_type ann_expr = _mv.value; ((infer_is_checkable_annotation(ann_expr)) ? ({ (void)(((parser_sexpr_is_list(ann_expr)) ? ({ ({ __auto_type _mv = parser_sexpr_list_get(ann_expr, 1); if (_mv.has_value) { __auto_type cond_expr = _mv.value; ({ __auto_type _ = infer_infer_expr(env, cond_expr); ({ (void)0; }); }); } else { ({ (void)0; }); } (void)0; }); 0; }) : ({ (void)0; }))); 0; }) : ({ (void)0; })); } else { ({ (void)0; }); } (void)0; }); } (void)0; }); ({ (*env).diagnostics = saved_diags; (void)0; }); }); body_type; }); break; } default: { _mr = type_env_env_get_unit_type(env); break; }  } _mr; });
            infer_check_return_type(env, fn_form, fn_name, result_type, fn_line, fn_col);
            type_env_env_pop_scope(env);
            type_env_env_clear_fn_type_params(env);
            type_env_env_set_current_return(env, ((slop_option_types_ResolvedType_ptr){.has_value = false}));
            return result_type;
        }
    }
}

void infer_check_match_patterns(type_env_TypeEnv* env, types_ResolvedType* scrutinee_type, slop_list_types_SExpr_ptr patterns) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((scrutinee_type != NULL)), "(!= scrutinee-type nil)");
    if (types_resolved_type_is_union(scrutinee_type)) {
        {
            __auto_type num_patterns = ((int64_t)((patterns).len));
            for (int64_t i = 0; i < num_patterns; i++) {
                __auto_type _mv_2095 = ({ __auto_type _lst = patterns; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_2095.has_value) {
                    __auto_type pattern_case = _mv_2095.value;
                    __auto_type _mv_2096 = (*pattern_case);
                    switch (_mv_2096.tag) {
                        case types_SExpr_lst:
                        {
                            __auto_type pattern_list = _mv_2096.data.lst;
                            if (((int64_t)((pattern_list.items).len)) > 0) {
                                __auto_type _mv_2097 = ({ __auto_type _lst = pattern_list.items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_2097.has_value) {
                                    __auto_type pattern_expr = _mv_2097.value;
                                    __auto_type _mv_2098 = (*pattern_expr);
                                    switch (_mv_2098.tag) {
                                        case types_SExpr_lst:
                                        {
                                            __auto_type variant_list = _mv_2098.data.lst;
                                            {
                                                __auto_type variant_items = variant_list.items;
                                                if (((int64_t)((variant_items).len)) > 0) {
                                                    __auto_type _mv_2099 = ({ __auto_type _lst = variant_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_2099.has_value) {
                                                        __auto_type variant_name_expr = _mv_2099.value;
                                                        __auto_type _mv_2100 = (*variant_name_expr);
                                                        switch (_mv_2100.tag) {
                                                            case types_SExpr_sym:
                                                            {
                                                                __auto_type variant_sym = _mv_2100.data.sym;
                                                                {
                                                                    __auto_type variant_name = variant_sym.name;
                                                                    {
                                                                        __auto_type payload_types = types_resolved_type_get_variant_payloads(type_env_env_arena(env), scrutinee_type, variant_name);
                                                                        __auto_type num_pt = ((int64_t)((payload_types).len));
                                                                        if (num_pt > 0) {
                                                                            {
                                                                                __auto_type num_vt = ((int64_t)((variant_items).len));
                                                                                for (int64_t vi = 1; vi < num_vt; vi++) {
                                                                                    __auto_type _mv_2101 = ({ __auto_type _lst = variant_items; size_t _idx = (size_t)vi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                                                    if (_mv_2101.has_value) {
                                                                                        __auto_type binding_expr = _mv_2101.value;
                                                                                        __auto_type _mv_2102 = (*binding_expr);
                                                                                        switch (_mv_2102.tag) {
                                                                                            case types_SExpr_sym:
                                                                                            {
                                                                                                __auto_type binding_sym = _mv_2102.data.sym;
                                                                                                {
                                                                                                    __auto_type bname = binding_sym.name;
                                                                                                    __auto_type type_idx = (vi - 1);
                                                                                                    if (!(string_eq(bname, SLOP_STR("_"))) && !(string_eq(bname, SLOP_STR("")))) {
                                                                                                        if (type_idx < num_pt) {
                                                                                                            __auto_type _mv_2103 = ({ __auto_type _lst = payload_types; size_t _idx = (size_t)type_idx; slop_option_types_ResolvedType_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                                                                            if (_mv_2103.has_value) {
                                                                                                                __auto_type pt = _mv_2103.value;
                                                                                                                type_env_env_bind_var(env, bname, pt);
                                                                                                            } else if (!_mv_2103.has_value) {
                                                                                                                type_env_env_bind_var(env, bname, type_env_env_get_generic_type(env));
                                                                                                            }
                                                                                                        } else {
                                                                                                            type_env_env_bind_var(env, bname, type_env_env_get_generic_type(env));
                                                                                                        }
                                                                                                    }
                                                                                                }
                                                                                                break;
                                                                                            }
                                                                                            default: {
                                                                                                break;
                                                                                            }
                                                                                        }
                                                                                    } else if (!_mv_2101.has_value) {
                                                                                    }
                                                                                }
                                                                            }
                                                                        } else {
                                                                            __auto_type _mv_2104 = types_resolved_type_get_variant_index(scrutinee_type, variant_name);
                                                                            if (_mv_2104.has_value) {
                                                                                __auto_type _ = _mv_2104.value;
                                                                            } else if (!_mv_2104.has_value) {
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                                break;
                                                            }
                                                            default: {
                                                                break;
                                                            }
                                                        }
                                                    } else if (!_mv_2099.has_value) {
                                                    }
                                                }
                                            }
                                            break;
                                        }
                                        default: {
                                            break;
                                        }
                                    }
                                } else if (!_mv_2097.has_value) {
                                }
                            }
                            break;
                        }
                        default: {
                            break;
                        }
                    }
                } else if (!_mv_2095.has_value) {
                }
            }
        }
    }
}

