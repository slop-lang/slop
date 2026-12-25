#include "../runtime/slop_runtime.h"
#include "slop_expr.h"

slop_string expr_escape_c_string(context_TranspileContext* ctx, slop_string s);
slop_string expr_wrap_arena_alloc_checked(context_TranspileContext* ctx, slop_string alloc_expr);
uint8_t expr_is_binop(slop_string op);
uint8_t expr_is_comparison_op(slop_string op);
uint8_t expr_is_equality_op(slop_string op);
uint8_t expr_is_unop(slop_string op);
slop_option_string expr_extract_symbol_name(types_SExpr* expr);
slop_string expr_transpile_literal(context_TranspileContext* ctx, types_SExpr* expr);
uint8_t expr_pattern_is_string_literal(types_SExpr* expr);
slop_string expr_literal_pattern_cond(context_TranspileContext* ctx, slop_string lhs, types_SExpr* pattern, slop_string literal_c);
uint8_t expr_pattern_has_literal_payload(types_SExpr* pattern);
slop_string expr_transpile_symbol(context_TranspileContext* ctx, slop_string name);
slop_option_string expr_quoted_variant_name(slop_arena* arena, types_SExpr* expr);
slop_string expr_transpile_expr_narrowed(context_TranspileContext* ctx, types_SExpr* expr, slop_string c_type, slop_string slop_type, slop_string context);
slop_string expr_field_slop_type(context_TranspileContext* ctx, types_SExpr* target_expr, slop_string field_name);
slop_string expr_arg_range_context(context_TranspileContext* ctx, int64_t param_idx, slop_string fn_name);
slop_string expr_transpile_expr_for(context_TranspileContext* ctx, types_SExpr* expr, slop_string expected_type);
slop_string expr_get_prefixed_enum_value(context_TranspileContext* ctx, slop_string enum_name, slop_string variant_name);
slop_string expr_binop_to_c(slop_string op);
slop_string expr_transpile_binop(context_TranspileContext* ctx, slop_string op, slop_string left, slop_string right);
uint8_t expr_is_aggregate_c_type(context_TranspileContext* ctx, slop_string c_type);
uint8_t expr_value_has_identity_part(context_TranspileContext* ctx, slop_string raw_slop_type);
slop_string expr_record_container_field(context_TranspileContext* ctx, slop_string c_type);
slop_string expr_transpile_aggregate_eq(context_TranspileContext* ctx, slop_string op, slop_string left_c, slop_string right_c, slop_string c_type, types_SExpr* site);
slop_string expr_transpile_variadic_binop(context_TranspileContext* ctx, slop_string op, slop_list_types_SExpr_ptr items, int64_t start_idx);
slop_string expr_get_builtin_type_c_name(slop_string type_name);
uint8_t expr_is_pointer_type_expr(types_SExpr* type_expr);
uint8_t expr_is_string_literal(types_SExpr* expr);
uint8_t expr_is_fn_type_expr(types_SExpr* type_expr);
uint8_t expr_is_ptr_void_type(types_SExpr* type_expr);
uint8_t expr_is_closure_typed_expr(context_TranspileContext* ctx, types_SExpr* expr);
slop_string expr_fn_type_to_c_fn_ptr(context_TranspileContext* ctx, types_SExpr* fn_expr);
slop_string expr_build_fn_ptr_args_from_list(context_TranspileContext* ctx, types_SExpr* args_expr);
slop_string expr_transpile_builtin_constructor(context_TranspileContext* ctx, slop_string type_name, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_call(context_TranspileContext* ctx, slop_string fn_name, slop_string args);
slop_string expr_emit_generic_closure_call(context_TranspileContext* ctx, slop_string var_c_name, slop_string slop_type, slop_string args);
slop_string expr_build_closure_fn_cast(context_TranspileContext* ctx, slop_string slop_type);
slop_string expr_fn_type_args_c(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
uint8_t expr_is_fn_type_shape(slop_list_types_SExpr_ptr items);
uint8_t expr_fn_type_arg_list_ok(slop_list_types_SExpr_ptr items);
slop_string expr_closure_cast_error(context_TranspileContext* ctx, slop_string slop_type, slop_string why);
types_SExpr* expr_parse_type_string(slop_arena* arena, slop_string s);
uint8_t expr_type_form_is_wrapped(slop_string s);
slop_list_string expr_split_top_level_types(slop_arena* arena, slop_string s);
uint8_t expr_type_token_is_number(slop_string s);
int64_t expr_type_token_to_int(slop_string s);
slop_string expr_get_base_function_name(slop_arena* arena, slop_string fn_name);
slop_string expr_get_module_from_qualified_name(slop_arena* arena, slop_string fn_name);
uint8_t expr_call_means_std(context_TranspileContext* ctx, slop_string name, slop_string std_module);
slop_string expr_get_runtime_function_name(context_TranspileContext* ctx, slop_string fn_name);
slop_string expr_transpile_enum_variant(context_TranspileContext* ctx, slop_string variant_name);
uint8_t expr_is_empty_do(types_SExpr* expr);
slop_string expr_result_slot_name(context_TranspileContext* ctx, uint8_t is_ok, slop_string slot_c);
slop_string expr_transpile_result_payload(context_TranspileContext* ctx, types_SExpr* val_expr, uint8_t is_ok);
slop_string expr_transpile_ok(context_TranspileContext* ctx, slop_string value_c);
slop_string expr_transpile_error(context_TranspileContext* ctx, slop_string value_c);
slop_option_string expr_checker_c_type(context_TranspileContext* ctx, types_ResolvedType* rt);
void expr_type_variable_unsupported(context_TranspileContext* ctx, slop_string construct, types_ResolvedType* rt, types_SExpr* at);
slop_string expr_infer_option_type(context_TranspileContext* ctx, types_SExpr* val_expr);
slop_string expr_c_type_to_option_type_name(context_TranspileContext* ctx, slop_string c_type);
slop_string expr_infer_field_c_type_from_items(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_option_string expr_option_type_for_type_name(context_TranspileContext* ctx, slop_string name);
slop_string expr_option_type_from_ctor_arg(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, slop_string op);
slop_string expr_infer_list_expr_option_type(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_strip_pointer_suffix(slop_arena* arena, slop_string s);
slop_string expr_extract_chan_elem_type(context_TranspileContext* ctx, slop_string chan_type);
slop_string expr_infer_list_element_option_type(context_TranspileContext* ctx, slop_string op, types_SExpr* list_expr);
slop_string expr_infer_list_element_option_type_fallback(context_TranspileContext* ctx, types_SExpr* list_expr);
slop_string expr_infer_field_access_list_type(context_TranspileContext* ctx, types_SExpr* field_expr);
slop_string expr_list_type_to_option_type(context_TranspileContext* ctx, slop_string c_type);
slop_string expr_prefix_list_element_type(context_TranspileContext* ctx, slop_string elem_type);
slop_string expr_substring_after_prefix(slop_arena* arena, slop_string s, slop_string prefix);
slop_string expr_extract_map_value_from_slop_type(slop_arena* arena, slop_string raw_slop_type);
slop_string expr_slop_value_type_to_c_type(context_TranspileContext* ctx, slop_string slop_type);
slop_string expr_get_var_name_from_expr(types_SExpr* expr);
slop_string expr_extract_map_key_from_slop_type(slop_arena* arena, slop_string raw_slop_type);
slop_string expr_resolve_type_alias(context_TranspileContext* ctx, slop_string slop_type);
slop_string expr_infer_expr_slop_type(context_TranspileContext* ctx, types_SExpr* expr);
slop_string expr_infer_map_key_c_type_from_slop_type(context_TranspileContext* ctx, slop_string slop_type);
slop_string expr_infer_set_elem_c_type_from_slop_type(context_TranspileContext* ctx, slop_string slop_type);
slop_string expr_extract_map_value_from_inferred(context_TranspileContext* ctx, types_SExpr* map_expr);
slop_string expr_extract_list_elem_from_inferred(context_TranspileContext* ctx, types_SExpr* list_expr);
slop_string expr_infer_map_key_c_type(context_TranspileContext* ctx, types_SExpr* map_expr);
uint8_t expr_is_set_type(slop_string slop_type);
uint8_t expr_is_map_type(slop_string slop_type);
slop_string expr_extract_set_elem_from_slop_type(slop_arena* arena, slop_string raw_slop_type);
slop_string expr_infer_set_elem_c_type(context_TranspileContext* ctx, types_SExpr* set_expr);
slop_string expr_compound_slop_type_to_id(slop_arena* arena, slop_string slop_type);
slop_string expr_slop_value_type_to_option_id(slop_arena* arena, slop_string slop_type);
slop_string expr_infer_map_value_slop_type(context_TranspileContext* ctx, types_SExpr* map_expr);
slop_string expr_map_value_c_type(context_TranspileContext* ctx, types_SExpr* map_expr);
slop_string expr_infer_map_value_option_type(context_TranspileContext* ctx, types_SExpr* map_expr);
slop_string expr_option_type_to_value_c_type(slop_arena* arena, slop_string option_type);
slop_string expr_infer_option_inner_slop_type(context_TranspileContext* ctx, types_SExpr* scrutinee);
slop_string expr_fix_ternary_none(context_TranspileContext* ctx, types_SExpr* other_expr, slop_string other_branch, slop_string this_branch);
slop_option_string expr_extract_option_type(slop_arena* arena, slop_string s);
slop_string expr_transpile_array_index(context_TranspileContext* ctx, types_SExpr* arr_expr, slop_string arr_c, slop_string idx_c);
uint8_t expr_is_pointer_step(context_TranspileContext* ctx, types_SExpr* expr);
expr_CMutPath expr_c_mutation_path(context_TranspileContext* ctx, types_SExpr* expr);
expr_CMutPath expr_c_mutation_path_field(context_TranspileContext* ctx, expr_CMutPath base, types_SExpr* base_expr);
uint8_t expr_c_mutation_forbidden(context_VarEntry entry, expr_CMutPath path, types_MutationKind kind);
uint8_t expr_is_known_value_c_type(slop_string c_type);
uint8_t expr_check_c_mutation(context_TranspileContext* ctx, types_SExpr* target, expr_CMutPath path, types_MutationKind kind);
uint8_t expr_check_set_target_c(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, int64_t len);
uint8_t expr_is_pointer_expr(context_TranspileContext* ctx, types_SExpr* expr);
slop_string expr_extract_sizeof_type(context_TranspileContext* ctx, types_SExpr* expr);
slop_string expr_transpile_bit_not(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_expr(context_TranspileContext* ctx, types_SExpr* expr);
slop_string expr_transpile_list_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
uint8_t expr_min_max_operand_plain(types_SExpr* expr);
uint8_t expr_min_max_operand_constant(types_SExpr* expr);
slop_string expr_transpile_min_max(context_TranspileContext* ctx, slop_string fn_name, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_fn_call(context_TranspileContext* ctx, slop_string fn_name, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_print(context_TranspileContext* ctx, types_SExpr* arg, uint8_t newline);
slop_string expr_transpile_print_string(context_TranspileContext* ctx, slop_string arg_c, slop_string nl);
slop_string expr_checker_print_hint(types_SExpr* expr);
slop_string expr_resolved_print_hint(types_ResolvedType* rt, int64_t depth);
slop_string expr_transpile_printf_call(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_raw_string_fn_call(context_TranspileContext* ctx, slop_string fn_name, slop_list_types_SExpr_ptr items);
uint8_t expr_string_contains(slop_string s, slop_string substr);
slop_option_string expr_get_expr_type_hint(context_TranspileContext* ctx, types_SExpr* expr);
void expr_check_if_operands(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_union_constructor(context_TranspileContext* ctx, slop_string type_name, slop_string c_type_name, slop_list_types_SExpr_ptr items);
int64_t expr_union_variant_payload_count(context_TranspileContext* ctx, slop_string c_type_name, slop_string tag);
slop_string expr_union_constructor_of_variant(context_TranspileContext* ctx, slop_string type_name, slop_string c_type_name, slop_string tag_name, slop_list_types_SExpr_ptr args, types_SExpr* at);
slop_string expr_transpile_cond_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_match_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_list_types_SExpr_ptr expr_collect_match_patterns(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_get_expr_pattern_tag(types_SExpr* pat_expr);
uint8_t expr_is_option_patterns(slop_list_types_SExpr_ptr patterns);
uint8_t expr_is_result_patterns(slop_list_types_SExpr_ptr patterns);
uint8_t expr_is_enum_expr_patterns(context_TranspileContext* ctx, slop_list_types_SExpr_ptr patterns);
uint8_t expr_is_union_expr_patterns(context_TranspileContext* ctx, slop_list_types_SExpr_ptr patterns);
slop_option_string expr_get_expr_binding_name(types_SExpr* pat_expr);
slop_string expr_get_match_branch_body(context_TranspileContext* ctx, slop_list_types_SExpr_ptr branch_items);
slop_string expr_transpile_body_forms(context_TranspileContext* ctx, slop_list_types_SExpr_ptr forms, int64_t start);
slop_string expr_transpile_branch_body_with_binding(context_TranspileContext* ctx, types_SExpr* scrutinee, slop_list_types_SExpr_ptr branch_items, slop_string binding_name, slop_string inner_slop_type);
void expr_unsupported_payload_literal(context_TranspileContext* ctx, types_SExpr* pattern);
uint8_t expr_is_catch_all_arm(types_SExpr* arm);
uint8_t expr_second_catch_all(context_TranspileContext* ctx, types_SExpr* arm, uint8_t has_else);
uint8_t expr_match_has_wildcard_arm(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_unmatched_match_value(context_TranspileContext* ctx, slop_string result_type);
uint8_t expr_match_needs_trap(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, slop_string result_type);
slop_string expr_matched_flag_decl(uint8_t track);
slop_string expr_matched_flag_trap(uint8_t track);
slop_string expr_bind_union_case_payloads(context_TranspileContext* ctx, slop_string type_name, slop_string tag, types_SExpr* pattern);
slop_string expr_build_option_match_expr(context_TranspileContext* ctx, types_SExpr* scrutinee, slop_string scrutinee_c, slop_list_types_SExpr_ptr items);
slop_string expr_build_option_match_no_binding(context_TranspileContext* ctx, slop_string scrutinee_c, slop_string some_body, slop_string none_body, slop_string result_type);
slop_string expr_build_option_match_with_binding(context_TranspileContext* ctx, slop_arena* arena, slop_string scrutinee_c, slop_string binding, slop_string some_body, slop_string none_body, slop_string result_type);
slop_string expr_infer_cond_result_c_type(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_infer_match_branch_body_type(context_TranspileContext* ctx, types_SExpr* branch);
slop_string expr_infer_match_result_c_type(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
uint8_t expr_is_partial_result_c_type(slop_string t);
slop_string expr_slop_type_to_c_type(context_TranspileContext* ctx, slop_string slop_type);
slop_string expr_infer_expr_c_type(context_TranspileContext* ctx, types_SExpr* expr);
slop_string expr_build_result_match_expr(context_TranspileContext* ctx, types_SExpr* scrutinee, slop_string scrutinee_c, slop_list_types_SExpr_ptr items);
slop_string expr_build_enum_match_expr(context_TranspileContext* ctx, slop_string scrutinee_c, slop_string scrut_c_type, slop_list_types_SExpr_ptr items);
slop_string expr_build_enum_case_expr(context_TranspileContext* ctx, slop_arena* arena, slop_string cases, slop_string scrut_c_type, types_SExpr* pattern, slop_list_types_SExpr_ptr branch_items, slop_string result_type, uint8_t track);
slop_string expr_build_union_match_expr(context_TranspileContext* ctx, types_SExpr* scrutinee, slop_string scrutinee_c, slop_list_types_SExpr_ptr items);
slop_string expr_typed_none(context_TranspileContext* ctx, slop_string result_type, slop_string body);
slop_string expr_typed_none_arg(context_TranspileContext* ctx, slop_string expected_type, slop_string arg_c);
slop_string expr_wrap_fn_ref_as_closure(context_TranspileContext* ctx, slop_string expected_type, slop_string arg_c, types_SExpr* arg_expr);
slop_string expr_generate_fn_trampoline(context_TranspileContext* ctx, slop_string fn_c_name, context_FuncEntry func_entry);
slop_string expr_build_union_case_expr(context_TranspileContext* ctx, slop_arena* arena, slop_string cases, types_SExpr* scrutinee, types_SExpr* pattern, slop_list_types_SExpr_ptr branch_items, slop_string result_type, uint8_t track);
slop_string expr_build_ternary_match_expr(context_TranspileContext* ctx, slop_string scrutinee_c, slop_list_types_SExpr_ptr items);
uint8_t expr_discard_needs_void(types_SExpr* e);
slop_string expr_transpile_discarded_expr(context_TranspileContext* ctx, types_SExpr* e);
slop_string expr_transpile_let_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
uint8_t expr_is_simple_primitive_c_type(slop_string t);
void expr_register_let_binding_in_context(context_TranspileContext* ctx, types_SExpr* binding);
slop_string expr_transpile_binding_expr(context_TranspileContext* ctx, types_SExpr* binding);
uint8_t expr_binding_has_mut(slop_list_types_SExpr_ptr items);
slop_string expr_transpile_typed_init(context_TranspileContext* ctx, types_SExpr* init_expr, slop_string target_type);
slop_string expr_loop_close_c(context_TranspileContext* ctx, slop_string closers, slop_string after_loop);
slop_string expr_transpile_while_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_do_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_when_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
uint8_t expr_set_is_self_assign(slop_list_types_SExpr_ptr items);
slop_option_types_SExpr_ptr expr_get_some_value(types_SExpr* expr);
uint8_t expr_is_none_form(types_SExpr* expr);
uint8_t expr_is_deref_expr(types_SExpr* expr);
types_SExpr* expr_get_deref_inner(types_SExpr* expr);
slop_string expr_get_symbol_name(context_TranspileContext* ctx, types_SExpr* expr);
slop_string expr_field_set_c(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_typed_field_set_c(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_set_field_c(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_set_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
int64_t expr_trailing_arena_option_at(slop_list_types_SExpr_ptr items);
slop_option_string expr_implicit_arena_c(context_TranspileContext* ctx, slop_string op, slop_string how, slop_list_types_SExpr_ptr items);
slop_string expr_resolve_arena_c_name(context_TranspileContext* ctx, slop_string op, slop_list_types_SExpr_ptr items, int64_t base_len);
uint8_t expr_local_callable_shadows(context_TranspileContext* ctx, slop_string name);
slop_string expr_arena_override_c(context_TranspileContext* ctx, slop_string op, slop_list_types_SExpr_ptr items, int64_t base_len);
uint8_t expr_is_ptr_to_ptr_map(context_TranspileContext* ctx, types_SExpr* expr);
slop_string expr_deref_container_c(context_TranspileContext* ctx, slop_string container_c, slop_string slop_type);
slop_string expr_resolve_container_c(context_TranspileContext* ctx, types_SExpr* container_expr);
slop_string expr_transpile_record_new(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_record_fields(context_TranspileContext* ctx, slop_string type_name, slop_list_types_SExpr_ptr items, int64_t start_idx);
slop_string expr_build_inline_struct_type(context_TranspileContext* ctx, slop_list_types_SExpr_ptr type_items);
slop_string expr_transpile_inline_record_fields(context_TranspileContext* ctx, slop_string struct_def, slop_list_types_SExpr_ptr items, int64_t start_idx);
uint8_t expr_list_literal_elements_constant(slop_list_types_SExpr_ptr items);
slop_string expr_transpile_list_literal(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_build_struct_key_info(context_TranspileContext* ctx, slop_string c_name);
slop_string expr_builtin_map_key_c_info(slop_string name);
slop_string expr_int_c_type_key_info(slop_string c_type);
uint8_t expr_is_range_type_string(slop_string type_str);
slop_string expr_compound_map_key_c_info(context_TranspileContext* ctx, types_SExpr* key_type_expr);
slop_string expr_get_map_key_c_info(context_TranspileContext* ctx, types_SExpr* key_type_expr);
slop_string expr_get_struct_key_info_by_name(context_TranspileContext* ctx, slop_string name);
slop_string expr_map_new_value_c_type(context_TranspileContext* ctx, types_SExpr* value_type_expr);
slop_string expr_transpile_map_new(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
uint8_t expr_is_c_primitive_type(slop_string t);
slop_string expr_map_key_c_type(context_TranspileContext* ctx, types_SExpr* key_expr, types_SExpr* container_expr);
slop_string expr_wrap_map_key_as_ptr(context_TranspileContext* ctx, slop_string key_c, types_SExpr* key_expr, types_SExpr* container_expr);
uint8_t expr_key_expr_is_addressable(types_SExpr* key_expr);
slop_string expr_with_map_key(context_TranspileContext* ctx, slop_string key_c, types_SExpr* key_expr, types_SExpr* container_expr, slop_string prefix, slop_string suffix);
uint8_t expr_map_key_needs_temp(context_TranspileContext* ctx, types_SExpr* key_expr, types_SExpr* container_expr);
slop_string expr_map_key_temp_decl(context_TranspileContext* ctx, slop_string key_c, types_SExpr* key_expr, types_SExpr* container_expr, slop_string temp);
slop_string expr_map_key_ptr(context_TranspileContext* ctx, slop_string key_c, types_SExpr* key_expr, types_SExpr* container_expr, slop_string temp);
slop_string expr_transpile_map_value(context_TranspileContext* ctx, types_SExpr* expr, slop_string c_type, uint8_t is_result);
slop_string expr_transpile_map_put(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_map_get(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_collection_len(context_TranspileContext* ctx, slop_string op, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_map_has(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_map_remove(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_map_keys(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_set_new(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_set_put(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_set_has(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_set_remove(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_set_elements(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_set_literal(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_for_as_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_for_each_as_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_for_each_list_as_expr(context_TranspileContext* ctx, slop_string var_name, types_SExprSymbol var_sym, types_SExpr* coll_expr, slop_list_types_SExpr_ptr items, int64_t len);
slop_string expr_transpile_for_each_set_as_expr(context_TranspileContext* ctx, slop_string var_name, types_SExprSymbol var_sym, types_SExpr* coll_expr, slop_string resolved_type, slop_list_types_SExpr_ptr items, int64_t len);
slop_string expr_transpile_for_each_map_keys_as_expr(context_TranspileContext* ctx, slop_string var_name, types_SExprSymbol var_sym, types_SExpr* coll_expr, slop_string resolved_type, slop_list_types_SExpr_ptr items, int64_t len);
slop_string expr_transpile_for_each_map_kv_as_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr binding_items, slop_list_types_SExpr_ptr items, int64_t len);
slop_string expr_transpile_with_arena_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_lambda_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_lambda_with_params(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, slop_list_types_SExpr_ptr params);
slop_list_string expr_extract_param_names(slop_arena* arena, slop_list_types_SExpr_ptr params);
slop_string expr_infer_lambda_return_type(context_TranspileContext* ctx, types_SExpr* body);
slop_string expr_transpile_simple_lambda(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, slop_list_types_SExpr_ptr params, slop_string lambda_name);
slop_string expr_transpile_closure(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, slop_list_types_SExpr_ptr params, slop_list_string param_names, slop_list_string free_vars, slop_string lambda_name);
slop_string expr_build_closure_struct(context_TranspileContext* ctx, slop_string env_type, slop_list_string free_vars);
slop_string expr_build_closure_params(context_TranspileContext* ctx, slop_list_types_SExpr_ptr params);
void expr_bind_closure_captures(context_TranspileContext* ctx, slop_list_string free_vars);
slop_list_string expr_capture_free_var_accesses(context_TranspileContext* ctx, slop_list_string free_vars);
slop_string expr_build_closure_function(context_TranspileContext* ctx, slop_string name, slop_string env_type, slop_string ret_type, slop_string params, slop_string body, slop_list_string free_vars);
slop_string expr_trim_parens(slop_arena* arena, slop_string s);
slop_string expr_find_arena_ptr_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_build_closure_instance(context_TranspileContext* ctx, slop_string lambda_name, slop_string env_name, slop_string env_type, slop_list_string free_vars, slop_list_string captured_accesses, slop_string env_arena);
slop_string expr_build_env_initializer(context_TranspileContext* ctx, slop_list_string free_vars, slop_list_string captured_accesses);
uint8_t expr_is_param_mode(slop_list_types_SExpr_ptr items);
slop_string expr_param_mode_word(slop_list_types_SExpr_ptr items);
int64_t expr_param_name_index(slop_list_types_SExpr_ptr items);
void expr_check_param_mode(context_TranspileContext* ctx, slop_string mode, slop_string name, slop_string slop_type, types_SExpr* at);
uint8_t expr_is_container_slop_type(context_TranspileContext* ctx, slop_string slop_type);
slop_string expr_build_lambda_params(context_TranspileContext* ctx, slop_list_types_SExpr_ptr params);
void expr_bind_lambda_params(context_TranspileContext* ctx, slop_list_types_SExpr_ptr params);
uint8_t expr_is_pointer_type_sexpr(types_SExpr* type_expr);
slop_string expr_transpile_lambda_body(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, int64_t start, slop_string return_type);
slop_string expr_build_lambda_function(context_TranspileContext* ctx, slop_string name, slop_string ret_type, slop_string params, slop_string body);
uint8_t expr_is_capturing_lambda(types_SExpr* expr);
slop_string expr_transpile_spawn_closure(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, types_SExpr* fn_expr);
slop_string expr_transpile_spawn_with_chan_closure(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, types_SExpr* fn_expr);
void expr_emit_spawn_with_chan_env_header(context_TranspileContext* ctx);
uint8_t expr_lambda_has_captures(context_TranspileContext* ctx, types_SExpr* fn_expr);
slop_list_string expr_lambda_free_vars(context_TranspileContext* ctx, types_SExpr* fn_expr);
void expr_check_thread_captures(context_TranspileContext* ctx, slop_string op, slop_list_types_SExpr_ptr items);
slop_string expr_transpile_regular_fn_call(context_TranspileContext* ctx, slop_string fn_name, slop_list_types_SExpr_ptr items);
slop_string expr_infer_generic_type_binding(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string expr_extract_type_binding_from_slop_type(slop_arena* arena, slop_string slop_type);
slop_string expr_extract_type_binding_from_c_type(slop_arena* arena, slop_string c_type);
slop_string expr_slop_type_to_c_identifier(slop_arena* arena, slop_string slop_type);
int64_t expr_find_matching_paren(slop_string s, int64_t start);
slop_list_string expr_find_free_vars(context_TranspileContext* ctx, slop_list_string param_names, slop_list_types_SExpr_ptr body_items, int64_t start, slop_list_string pending);
void expr_collect_symbols_in_expr(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, types_SExpr* expr);
void expr_collect_symbols_in_list(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items, int64_t start);
void expr_collect_symbols_in_let(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items);
uint8_t expr_is_mut_binding(slop_list_types_SExpr_ptr items);
slop_list_string expr_extract_let_binding_names(slop_arena* arena, types_SExpr* bindings_expr);
void expr_collect_symbols_in_match(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items);
slop_list_string expr_pattern_binder_names(slop_arena* arena, types_SExpr* pattern);
void expr_collect_pattern_binders(slop_arena* arena, slop_list_string* names, types_SExpr* pattern);
void expr_collect_symbols_in_for(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items);
slop_list_string expr_extract_for_loop_var_pending(slop_arena* arena, slop_list_string pending, slop_list_types_SExpr_ptr bind_items);
void expr_collect_symbols_in_with_arena(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items);
void expr_collect_nested_lambda_free_vars(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items);
uint8_t expr_is_special_keyword(slop_string name);
uint8_t expr_is_free_var(context_TranspileContext* ctx, slop_list_string param_names, slop_list_string pending, slop_string sym_name);
uint8_t expr_is_builtin_op(slop_string name);
uint8_t expr_list_contains_string(slop_list_string lst, slop_string needle);
slop_list_string expr_list_concat(slop_arena* arena, slop_list_string a, slop_list_string b);
slop_string expr_extract_first_type_arg(slop_arena* arena, slop_string slop_type, int64_t start);
slop_string expr_extract_second_type_arg(slop_arena* arena, slop_string slop_type, int64_t start);
slop_string expr_infer_result_ok_slop_type(context_TranspileContext* ctx, types_SExpr* scrutinee);
slop_string expr_infer_result_err_slop_type(context_TranspileContext* ctx, types_SExpr* scrutinee);
slop_string expr_infer_collection_element_slop_type(context_TranspileContext* ctx, types_SExpr* coll_expr);
slop_string expr_infer_elem_from_type(context_TranspileContext* ctx, types_SExpr* expr);

slop_string expr_escape_c_string(context_TranspileContext* ctx, slop_string s) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)(s.len));
        __auto_type data = s.data;
        {
            __auto_type buf = ({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, ((len * 2) + 1)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; });
            int64_t out_pos = 0;
            int64_t in_pos = 0;
            while (in_pos < len) {
                {
                    __auto_type c = ((int64_t)(data[in_pos]));
                    if (c == 10) {
                        buf[out_pos] = 92;
                        out_pos = (out_pos + 1);
                        buf[out_pos] = 110;
                        out_pos = (out_pos + 1);
                    } else if (c == 13) {
                        buf[out_pos] = 92;
                        out_pos = (out_pos + 1);
                        buf[out_pos] = 114;
                        out_pos = (out_pos + 1);
                    } else if (c == 9) {
                        buf[out_pos] = 92;
                        out_pos = (out_pos + 1);
                        buf[out_pos] = 116;
                        out_pos = (out_pos + 1);
                    } else if (c == 92) {
                        buf[out_pos] = 92;
                        out_pos = (out_pos + 1);
                        buf[out_pos] = 92;
                        out_pos = (out_pos + 1);
                    } else if (c == 34) {
                        buf[out_pos] = 92;
                        out_pos = (out_pos + 1);
                        buf[out_pos] = 34;
                        out_pos = (out_pos + 1);
                    } else {
                        buf[out_pos] = ((uint8_t)(c));
                        out_pos = (out_pos + 1);
                    }
                }
                in_pos = (in_pos + 1);
            }
            buf[out_pos] = 0;
            return (slop_string){.len = ((uint64_t)(out_pos)), .data = buf};
        }
    }
}

slop_string expr_wrap_arena_alloc_checked(context_TranspileContext* ctx, slop_string alloc_expr) {
    {
        __auto_type prefix = context_ctx_str(ctx, SLOP_STR("({ __auto_type _alloc = "), alloc_expr);
        __auto_type suffix = SLOP_STR("; if (_alloc == NULL) { fprintf(stderr, \"SLOP: arena alloc failed at %s:%d\\n\", __FILE__, __LINE__); abort(); } _alloc; })");
        return context_ctx_str(ctx, prefix, suffix);
    }
}

uint8_t expr_is_binop(slop_string op) {
    return ((string_eq(op, SLOP_STR("+"))) || (string_eq(op, SLOP_STR("-"))) || (string_eq(op, SLOP_STR("*"))) || (string_eq(op, SLOP_STR("/"))) || (string_eq(op, SLOP_STR("%"))) || (string_eq(op, SLOP_STR("and"))) || (string_eq(op, SLOP_STR("or"))) || (string_eq(op, SLOP_STR("bit-and"))) || (string_eq(op, SLOP_STR("bit-or"))) || (string_eq(op, SLOP_STR("bit-xor"))) || (string_eq(op, SLOP_STR("&"))) || (string_eq(op, SLOP_STR("|"))) || (string_eq(op, SLOP_STR("^"))) || (string_eq(op, SLOP_STR("<<"))) || (string_eq(op, SLOP_STR(">>"))));
}

uint8_t expr_is_comparison_op(slop_string op) {
    return ((string_eq(op, SLOP_STR("=="))) || (string_eq(op, SLOP_STR("="))) || (string_eq(op, SLOP_STR("!="))) || (string_eq(op, SLOP_STR("<"))) || (string_eq(op, SLOP_STR(">"))) || (string_eq(op, SLOP_STR("<="))) || (string_eq(op, SLOP_STR(">="))));
}

uint8_t expr_is_equality_op(slop_string op) {
    return ((string_eq(op, SLOP_STR("=="))) || (string_eq(op, SLOP_STR("="))) || (string_eq(op, SLOP_STR("!="))));
}

uint8_t expr_is_unop(slop_string op) {
    return ((string_eq(op, SLOP_STR("not"))) || (string_eq(op, SLOP_STR("bit-not"))) || (string_eq(op, SLOP_STR("-"))));
}

slop_option_string expr_extract_symbol_name(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_240 = (*expr);
    switch (_mv_240.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_240.data.sym;
            return (slop_option_string){.has_value = 1, .value = sym.name};
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_240.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 2) {
                    return (slop_option_string){.has_value = false};
                } else {
                    __auto_type _mv_241 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_241.has_value) {
                        __auto_type head = _mv_241.value;
                        __auto_type _mv_242 = (*head);
                        switch (_mv_242.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type head_sym = _mv_242.data.sym;
                                if (string_eq(head_sym.name, SLOP_STR("quote"))) {
                                    __auto_type _mv_243 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_243.has_value) {
                                        __auto_type inner = _mv_243.value;
                                        __auto_type _mv_244 = (*inner);
                                        switch (_mv_244.tag) {
                                            case types_SExpr_sym:
                                            {
                                                __auto_type inner_sym = _mv_244.data.sym;
                                                return (slop_option_string){.has_value = 1, .value = inner_sym.name};
                                            }
                                            default: {
                                                return (slop_option_string){.has_value = false};
                                            }
                                        }
                                    } else if (!_mv_243.has_value) {
                                        return (slop_option_string){.has_value = false};
                                    }
                                    SLOP_UNREACHABLE();
                                } else {
                                    return (slop_option_string){.has_value = false};
                                }
                            }
                            default: {
                                return (slop_option_string){.has_value = false};
                            }
                        }
                    } else if (!_mv_241.has_value) {
                        return (slop_option_string){.has_value = false};
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        default: {
            return (slop_option_string){.has_value = false};
        }
    }
}

slop_string expr_transpile_literal(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_245 = (*expr);
    switch (_mv_245.tag) {
        case types_SExpr_num:
        {
            __auto_type num = _mv_245.data.num;
            if (num.is_float) {
                return num.raw;
            } else {
                return num.raw;
            }
        }
        case types_SExpr_str:
        {
            __auto_type str = _mv_245.data.str;
            return context_ctx_str3(ctx, SLOP_STR("SLOP_STR(\""), expr_escape_c_string(ctx, str.value), SLOP_STR("\")"));
        }
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_245.data.sym;
            {
                __auto_type name = sym.name;
                if (types_is_literal_name(name)) {
                    {
                        __auto_type what = ({ __auto_type _mv = context_ctx_lookup_var(ctx, name); _mv.has_value ? ({ __auto_type entry = _mv.value; ({ __auto_type _mv = entry.origin; int _mi = (_mv == types_BindingOrigin_origin_const) ? 1 : (_mv == types_BindingOrigin_origin_param) ? 2 : 3; _mi == 1 ? (SLOP_STR("constant")) : _mi == 2 ? (SLOP_STR("parameter")) : (SLOP_STR("variable")); }); }) : (({ __auto_type _mv = context_ctx_lookup_func(ctx, name); _mv.has_value ? ({ __auto_type _ = _mv.value; SLOP_STR("function"); }) : (SLOP_STR("")); })); });
                        if (!(string_eq(what, SLOP_STR("")))) {
                            context_ctx_add_error_at(ctx, types_literal_name_message((*ctx).arena, name, what), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                        }
                    }
                }
                return expr_transpile_symbol(ctx, name);
            }
        }
        case types_SExpr_lst:
        {
            __auto_type _ = _mv_245.data.lst;
            return SLOP_STR("/* error: list is not a literal */");
        }
    }
    SLOP_UNREACHABLE();
}

uint8_t expr_pattern_is_string_literal(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_246 = (*expr);
    switch (_mv_246.tag) {
        case types_SExpr_str:
        {
            __auto_type _ = _mv_246.data.str;
            return 1;
        }
        default: {
            return 0;
        }
    }
}

slop_string expr_literal_pattern_cond(context_TranspileContext* ctx, slop_string lhs, types_SExpr* pattern, slop_string literal_c) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((pattern != NULL)), "(!= pattern nil)");
    if (expr_pattern_is_string_literal(pattern)) {
        return context_ctx_str5(ctx, SLOP_STR("slop_string_eq("), lhs, SLOP_STR(", "), literal_c, SLOP_STR(")"));
    } else {
        return context_ctx_str3(ctx, lhs, SLOP_STR(" == "), literal_c);
    }
}

uint8_t expr_pattern_has_literal_payload(types_SExpr* pattern) {
    SLOP_PRE(((pattern != NULL)), "(!= pattern nil)");
    __auto_type _mv_247 = (*pattern);
    switch (_mv_247.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_247.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type n = ((int64_t)((items).len));
                int64_t i = 1;
                uint8_t found = 0;
                while ((i < n) && !(found)) {
                    __auto_type _mv_248 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_248.has_value) {
                        __auto_type item = _mv_248.value;
                        __auto_type _mv_249 = (*item);
                        switch (_mv_249.tag) {
                            case types_SExpr_num:
                            {
                                __auto_type _ = _mv_249.data.num;
                                found = 1;
                                break;
                            }
                            case types_SExpr_str:
                            {
                                __auto_type _ = _mv_249.data.str;
                                found = 1;
                                break;
                            }
                            case types_SExpr_sym:
                            {
                                __auto_type s = _mv_249.data.sym;
                                {
                                    __auto_type nm = s.name;
                                    if (string_eq(nm, SLOP_STR("true")) || string_eq(nm, SLOP_STR("false"))) {
                                        found = 1;
                                    }
                                }
                                break;
                            }
                            default: {
                                break;
                            }
                        }
                    } else if (!_mv_248.has_value) {
                    }
                    i = (i + 1);
                }
                return found;
            }
        }
        default: {
            return 0;
        }
    }
}

slop_string expr_transpile_symbol(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        if (string_eq(name, SLOP_STR("true"))) {
            return SLOP_STR("1");
        } else if (string_eq(name, SLOP_STR("false"))) {
            return SLOP_STR("0");
        } else if (string_eq(name, SLOP_STR("nil"))) {
            return SLOP_STR("NULL");
        } else if (string_eq(name, SLOP_STR("none"))) {
            return SLOP_STR("none");
        } else if (string_eq(name, SLOP_STR("unit"))) {
            return SLOP_STR("0");
        } else if (std_strlib_starts_with(name, SLOP_STR("'"))) {
            {
                __auto_type name_len = string_len(name);
                __auto_type variant_name = std_strlib_substring(arena, name, 1, ((int64_t)(SLOP_RANGE(int64_t, (name_len - 1), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:322:72"))));
                __auto_type _mv_250 = context_ctx_lookup_enum_variant(ctx, variant_name);
                if (_mv_250.has_value) {
                    __auto_type enum_name = _mv_250.value;
                    return expr_get_prefixed_enum_value(ctx, enum_name, variant_name);
                } else if (!_mv_250.has_value) {
                    return ctype_to_c_name(arena, variant_name);
                }
                SLOP_UNREACHABLE();
            }
        } else if (std_strlib_contains(name, SLOP_STR("."))) {
            __auto_type _mv_251 = std_strlib_index_of(name, SLOP_STR("."));
            if (_mv_251.has_value) {
                __auto_type dot_pos = _mv_251.value;
                {
                    __auto_type base_name = std_strlib_substring(arena, name, 0, dot_pos);
                    __auto_type rest_len = ((int64_t)(SLOP_RANGE(int64_t, (string_len(name) - (dot_pos + 1)), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:335:48")));
                    __auto_type rest_name = std_strlib_substring(arena, name, (dot_pos + 1), SLOP_RANGE(int64_t, rest_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:336:68"));
                    __auto_type c_rest = ctype_to_c_name(arena, rest_name);
                    __auto_type _mv_252 = context_ctx_lookup_var(ctx, base_name);
                    if (_mv_252.has_value) {
                        __auto_type var_entry = _mv_252.value;
                        {
                            __auto_type c_base = var_entry.c_name;
                            __auto_type is_ptr = var_entry.is_pointer;
                            __auto_type accessor = ((is_ptr) ? SLOP_STR("->") : SLOP_STR("."));
                            return context_ctx_str3(ctx, c_base, accessor, c_rest);
                        }
                    } else if (!_mv_252.has_value) {
                        __auto_type _mv_253 = context_ctx_lookup_type(ctx, base_name);
                        if (_mv_253.has_value) {
                            __auto_type type_info = _mv_253.value;
                            return expr_get_prefixed_enum_value(ctx, type_info.c_name, rest_name);
                        } else if (!_mv_253.has_value) {
                            return context_ctx_str3(ctx, base_name, SLOP_STR("_"), c_rest);
                        }
                        SLOP_UNREACHABLE();
                    }
                    SLOP_UNREACHABLE();
                }
            } else if (!_mv_251.has_value) {
                return ctype_to_c_name(arena, name);
            }
            SLOP_UNREACHABLE();
        } else {
            __auto_type _mv_254 = context_ctx_lookup_var(ctx, name);
            if (_mv_254.has_value) {
                __auto_type entry = _mv_254.value;
                return entry.c_name;
            } else if (!_mv_254.has_value) {
                __auto_type _mv_255 = context_ctx_resolve_callable_variant(ctx, name, NULL);
                if (_mv_255.has_value) {
                    __auto_type enum_name = _mv_255.value;
                    return expr_get_prefixed_enum_value(ctx, enum_name, name);
                } else if (!_mv_255.has_value) {
                    {
                        __auto_type c_name = ctype_to_c_name(arena, name);
                        __auto_type _mv_256 = context_ctx_lookup_func(ctx, name);
                        if (_mv_256.has_value) {
                            __auto_type func_entry = _mv_256.value;
                            return func_entry.c_name;
                        } else if (!_mv_256.has_value) {
                            if (context_ctx_strict_unknown_symbols(ctx)) {
                                context_ctx_add_error(ctx, context_ctx_str3(ctx, SLOP_STR("unknown symbol '"), name, SLOP_STR("'")));
                            }
                            return c_name;
                        }
                        SLOP_UNREACHABLE();
                    }
                }
                SLOP_UNREACHABLE();
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_option_string expr_quoted_variant_name(slop_arena* arena, types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_257 = (*expr);
    switch (_mv_257.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_257.data.sym;
            {
                __auto_type name = sym.name;
                if (std_strlib_starts_with(name, SLOP_STR("'")) && (string_len(name) > 1)) {
                    return (slop_option_string){.has_value = 1, .value = std_strlib_substring(arena, name, 1, ((int64_t)(SLOP_RANGE(int64_t, (string_len(name) - 1), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:391:60"))))};
                } else {
                    return (slop_option_string){.has_value = false};
                }
            }
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_257.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) == 2) {
                    __auto_type _mv_258 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_258.has_value) {
                        __auto_type head = _mv_258.value;
                        __auto_type _mv_259 = (*head);
                        switch (_mv_259.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type head_sym = _mv_259.data.sym;
                                if (string_eq(head_sym.name, SLOP_STR("quote"))) {
                                    __auto_type _mv_260 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_260.has_value) {
                                        __auto_type v = _mv_260.value;
                                        __auto_type _mv_261 = (*v);
                                        switch (_mv_261.tag) {
                                            case types_SExpr_sym:
                                            {
                                                __auto_type v_sym = _mv_261.data.sym;
                                                return (slop_option_string){.has_value = 1, .value = v_sym.name};
                                            }
                                            default: {
                                                return (slop_option_string){.has_value = false};
                                            }
                                        }
                                    } else if (!_mv_260.has_value) {
                                        return (slop_option_string){.has_value = false};
                                    }
                                    SLOP_UNREACHABLE();
                                } else {
                                    return (slop_option_string){.has_value = false};
                                }
                            }
                            default: {
                                return (slop_option_string){.has_value = false};
                            }
                        }
                    } else if (!_mv_258.has_value) {
                        return (slop_option_string){.has_value = false};
                    }
                    SLOP_UNREACHABLE();
                } else {
                    return (slop_option_string){.has_value = false};
                }
            }
        }
        default: {
            return (slop_option_string){.has_value = false};
        }
    }
}

slop_string expr_transpile_expr_narrowed(context_TranspileContext* ctx, types_SExpr* expr, slop_string c_type, slop_string slop_type, slop_string context) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    return context_ctx_range_wrap(ctx, expr_transpile_expr_for(ctx, expr, c_type), c_type, slop_type, context, expr);
}

slop_string expr_field_slop_type(context_TranspileContext* ctx, types_SExpr* target_expr, slop_string field_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((target_expr != NULL)), "(!= target-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type t = expr_infer_expr_slop_type(ctx, target_expr);
        __auto_type rec = (((std_strlib_starts_with(t, SLOP_STR("(Ptr ")) && std_strlib_ends_with(t, SLOP_STR(")")))) ? std_strlib_substring(arena, t, 5, SLOP_RANGE(int64_t, (((int64_t)(string_len(t))) - 6), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:431:39")) : t);
        if (string_len(rec) == 0) {
            return SLOP_STR("");
        } else {
            __auto_type _mv_262 = context_ctx_lookup_field_slop_type_for_slop(ctx, rec, field_name);
            if (_mv_262.has_value) {
                __auto_type ft = _mv_262.value;
                return ft;
            } else if (!_mv_262.has_value) {
                return SLOP_STR("");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_arg_range_context(context_TranspileContext* ctx, int64_t param_idx, slop_string fn_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("argument "); _ll.data[1] = int_to_string(arena, (param_idx + 1)); _ll.data[2] = SLOP_STR(" to '"); _ll.data[3] = fn_name; _ll.data[4] = SLOP_STR("'"); _ll; }));
    }
}

slop_string expr_transpile_expr_for(context_TranspileContext* ctx, types_SExpr* expr, slop_string expected_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_263 = expr_quoted_variant_name((*ctx).arena, expr);
    if (_mv_263.has_value) {
        __auto_type variant_name = _mv_263.value;
        __auto_type _mv_264 = context_ctx_resolve_enum_variant_expecting(ctx, variant_name, expected_type, expr);
        if (_mv_264.has_value) {
            __auto_type enum_name = _mv_264.value;
            return expr_get_prefixed_enum_value(ctx, enum_name, variant_name);
        } else if (!_mv_264.has_value) {
            return expr_transpile_expr(ctx, expr);
        }
        SLOP_UNREACHABLE();
    } else if (!_mv_263.has_value) {
        return expr_transpile_expr(ctx, expr);
    }
    SLOP_UNREACHABLE();
}

slop_string expr_get_prefixed_enum_value(context_TranspileContext* ctx, slop_string enum_name, slop_string variant_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        return context_ctx_str3(ctx, enum_name, SLOP_STR("_"), ctype_to_c_name(arena, variant_name));
    }
}

slop_string expr_binop_to_c(slop_string op) {
    if (string_eq(op, SLOP_STR("+"))) {
        return SLOP_STR("+");
    } else if (string_eq(op, SLOP_STR("-"))) {
        return SLOP_STR("-");
    } else if (string_eq(op, SLOP_STR("*"))) {
        return SLOP_STR("*");
    } else if (string_eq(op, SLOP_STR("/"))) {
        return SLOP_STR("/");
    } else if (string_eq(op, SLOP_STR("%"))) {
        return SLOP_STR("%");
    } else if (string_eq(op, SLOP_STR("=="))) {
        return SLOP_STR("==");
    } else if (string_eq(op, SLOP_STR("="))) {
        return SLOP_STR("==");
    } else if (string_eq(op, SLOP_STR("!="))) {
        return SLOP_STR("!=");
    } else if (string_eq(op, SLOP_STR("<"))) {
        return SLOP_STR("<");
    } else if (string_eq(op, SLOP_STR(">"))) {
        return SLOP_STR(">");
    } else if (string_eq(op, SLOP_STR("<="))) {
        return SLOP_STR("<=");
    } else if (string_eq(op, SLOP_STR(">="))) {
        return SLOP_STR(">=");
    } else if (string_eq(op, SLOP_STR("and"))) {
        return SLOP_STR("&&");
    } else if (string_eq(op, SLOP_STR("or"))) {
        return SLOP_STR("||");
    } else if (string_eq(op, SLOP_STR("bit-and"))) {
        return SLOP_STR("&");
    } else if (string_eq(op, SLOP_STR("bit-or"))) {
        return SLOP_STR("|");
    } else if (string_eq(op, SLOP_STR("bit-xor"))) {
        return SLOP_STR("^");
    } else if (string_eq(op, SLOP_STR("&"))) {
        return SLOP_STR("&");
    } else if (string_eq(op, SLOP_STR("|"))) {
        return SLOP_STR("|");
    } else if (string_eq(op, SLOP_STR("^"))) {
        return SLOP_STR("^");
    } else if (string_eq(op, SLOP_STR("<<"))) {
        return SLOP_STR("<<");
    } else if (string_eq(op, SLOP_STR(">>"))) {
        return SLOP_STR(">>");
    } else {
        return op;
    }
}

slop_string expr_transpile_binop(context_TranspileContext* ctx, slop_string op, slop_string left, slop_string right) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type c_op = expr_binop_to_c(op);
        return context_ctx_str5(ctx, SLOP_STR("("), left, SLOP_STR(" "), c_op, context_ctx_str3(ctx, SLOP_STR(" "), right, SLOP_STR(")")));
    }
}

uint8_t expr_is_aggregate_c_type(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (!(std_strlib_ends_with(c_type, SLOP_STR("*"))) && ((((int64_t)((context_ctx_get_union_variants(ctx, c_type)).len)) > 0) || (((int64_t)((context_ctx_get_fields_for_type(ctx, c_type)).len)) > 0)));
}

uint8_t expr_value_has_identity_part(context_TranspileContext* ctx, slop_string raw_slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type st = expr_resolve_type_alias(ctx, raw_slop_type);
        if ((std_strlib_starts_with(st, SLOP_STR("(List "))) || (std_strlib_starts_with(st, SLOP_STR("(Map "))) || (std_strlib_starts_with(st, SLOP_STR("(Set ")))) {
            return 1;
        } else if (std_strlib_starts_with(st, SLOP_STR("(Option "))) {
            return expr_value_has_identity_part(ctx, expr_extract_first_type_arg(arena, st, 8));
        } else if (std_strlib_starts_with(st, SLOP_STR("(Result "))) {
            return (expr_value_has_identity_part(ctx, expr_extract_first_type_arg(arena, st, 8)) || expr_value_has_identity_part(ctx, expr_extract_second_type_arg(arena, st, 8)));
        } else {
            return 0;
        }
    }
}

slop_string expr_record_container_field(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type fields = context_ctx_get_fields_for_type(ctx, c_type);
        __auto_type len = ((int64_t)((fields).len));
        int64_t i = 0;
        __auto_type found = SLOP_STR("");
        while ((i < len) && string_eq(found, SLOP_STR(""))) {
            __auto_type _mv_265 = ({ __auto_type _lst = fields; size_t _idx = (size_t)i; slop_option_context_FieldEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_265.has_value) {
                __auto_type field = _mv_265.value;
                if (expr_value_has_identity_part(ctx, field.slop_type)) {
                    found = field.field_name;
                }
            } else if (!_mv_265.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_string expr_transpile_aggregate_eq(context_TranspileContext* ctx, slop_string op, slop_string left_c, slop_string right_c, slop_string c_type, types_SExpr* site) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((site != NULL)), "(!= site nil)");
    {
        __auto_type l = context_ctx_gensym(ctx, SLOP_STR("_eq_l"));
        __auto_type r = context_ctx_gensym(ctx, SLOP_STR("_eq_r"));
        __auto_type container_field = expr_record_container_field(ctx, c_type);
        context_ctx_register_struct_key_type(ctx, c_type);
        if (!(string_eq(container_field, SLOP_STR("")))) {
            context_ctx_add_warning_at(ctx, context_ctx_str5(ctx, SLOP_STR("== on '"), c_type, SLOP_STR("' compares field '"), container_field, SLOP_STR("' by identity, not contents")), context_ctx_sexpr_line(site), context_ctx_sexpr_col(site));
        }
        {
            __auto_type decl_l = context_ctx_str5(ctx, c_type, SLOP_STR(" "), l, SLOP_STR(" = ("), context_ctx_str(ctx, left_c, SLOP_STR("); ")));
            __auto_type decl_r = context_ctx_str5(ctx, c_type, SLOP_STR(" "), r, SLOP_STR(" = ("), context_ctx_str(ctx, right_c, SLOP_STR("); ")));
            __auto_type call = context_ctx_str5(ctx, SLOP_STR("slop_eq_"), c_type, SLOP_STR("(&"), l, context_ctx_str3(ctx, SLOP_STR(", &"), r, SLOP_STR("); })")));
            {
                __auto_type stmt_expr = context_ctx_str4(ctx, SLOP_STR("({ "), decl_l, decl_r, call);
                if (string_eq(op, SLOP_STR("!="))) {
                    return context_ctx_str3(ctx, SLOP_STR("(!"), stmt_expr, SLOP_STR(")"));
                } else {
                    return stmt_expr;
                }
            }
        }
    }
}

slop_string expr_transpile_variadic_binop(context_TranspileContext* ctx, slop_string op, slop_list_types_SExpr_ptr items, int64_t start_idx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type c_op = expr_binop_to_c(op);
        __auto_type len = ((int64_t)(((int64_t)((items).len))));
        if (len <= (start_idx + 1)) {
            context_ctx_add_error_at(ctx, SLOP_STR("not enough operands"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("0");
        } else {
            {
                __auto_type result = SLOP_STR("(");
                __auto_type _mv_266 = ({ __auto_type _lst = items; size_t _idx = (size_t)start_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_266.has_value) {
                    __auto_type first_arg = _mv_266.value;
                    result = context_ctx_str4(ctx, result, SLOP_STR("("), expr_transpile_expr(ctx, first_arg), SLOP_STR(")"));
                } else if (!_mv_266.has_value) {
                }
                {
                    int64_t i = (start_idx + 1);
                    while (i < len) {
                        __auto_type _mv_267 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_267.has_value) {
                            __auto_type arg = _mv_267.value;
                            {
                                __auto_type arg_str = context_ctx_str3(ctx, SLOP_STR(" ("), expr_transpile_expr(ctx, arg), SLOP_STR(")"));
                                result = context_ctx_str4(ctx, result, SLOP_STR(" "), c_op, arg_str);
                            }
                        } else if (!_mv_267.has_value) {
                        }
                        i = (i + 1);
                    }
                }
                return context_ctx_str(ctx, result, SLOP_STR(")"));
            }
        }
    }
}

slop_string expr_get_builtin_type_c_name(slop_string type_name) {
    if (string_eq(type_name, SLOP_STR("Bytes"))) {
        return SLOP_STR("slop_bytes");
    } else if (string_eq(type_name, SLOP_STR("String"))) {
        return SLOP_STR("slop_string");
    } else {
        return SLOP_STR("");
    }
}

uint8_t expr_is_pointer_type_expr(types_SExpr* type_expr) {
    SLOP_PRE(((type_expr != NULL)), "(!= type-expr nil)");
    __auto_type _mv_268 = (*type_expr);
    switch (_mv_268.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_268.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 1) {
                    return 0;
                } else {
                    __auto_type _mv_269 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_269.has_value) {
                        __auto_type head = _mv_269.value;
                        __auto_type _mv_270 = (*head);
                        switch (_mv_270.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_270.data.sym;
                                return (string_eq(sym.name, SLOP_STR("Ptr")) || string_eq(sym.name, SLOP_STR("ScopedPtr")));
                            }
                            default: {
                                return 0;
                            }
                        }
                    } else if (!_mv_269.has_value) {
                        return 0;
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        default: {
            return 0;
        }
    }
}

uint8_t expr_is_string_literal(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_271 = (*expr);
    switch (_mv_271.tag) {
        case types_SExpr_str:
        {
            __auto_type _ = _mv_271.data.str;
            return 1;
        }
        default: {
            return 0;
        }
    }
}

uint8_t expr_is_fn_type_expr(types_SExpr* type_expr) {
    SLOP_PRE(((type_expr != NULL)), "(!= type-expr nil)");
    __auto_type _mv_272 = (*type_expr);
    switch (_mv_272.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_272.data.lst;
            __auto_type _mv_273 = ({ __auto_type _lst = lst.items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_273.has_value) {
                __auto_type head = _mv_273.value;
                __auto_type _mv_274 = (*head);
                switch (_mv_274.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type sym = _mv_274.data.sym;
                        return string_eq(sym.name, SLOP_STR("Fn"));
                    }
                    default: {
                        return 0;
                    }
                }
            } else if (!_mv_273.has_value) {
                return 0;
            }
            SLOP_UNREACHABLE();
        }
        default: {
            return 0;
        }
    }
}

uint8_t expr_is_ptr_void_type(types_SExpr* type_expr) {
    SLOP_PRE(((type_expr != NULL)), "(!= type-expr nil)");
    __auto_type _mv_275 = (*type_expr);
    switch (_mv_275.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_275.data.lst;
            {
                __auto_type items = lst.items;
                return (((((int64_t)((items).len)) == 2)) && (({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type head = _mv.value; ({ __auto_type _mv = (*head); uint8_t _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type s = _mv.data.sym; _mr = string_eq(s.name, SLOP_STR("Ptr")); break; } default: { _mr = 0; break; }  } _mr; }); }) : (0); })) && (({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner = _mv.value; ({ __auto_type _mv = (*inner); uint8_t _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type s = _mv.data.sym; _mr = string_eq(s.name, SLOP_STR("Void")); break; } default: { _mr = 0; break; }  } _mr; }); }) : (0); })));
            }
        }
        default: {
            return 0;
        }
    }
}

uint8_t expr_is_closure_typed_expr(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_276 = (*expr);
    switch (_mv_276.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_276.data.sym;
            __auto_type _mv_277 = context_ctx_lookup_var(ctx, sym.name);
            if (_mv_277.has_value) {
                __auto_type entry = _mv_277.value;
                return string_eq(entry.c_type, SLOP_STR("slop_closure_t"));
            } else if (!_mv_277.has_value) {
                return 0;
            }
            SLOP_UNREACHABLE();
        }
        default: {
            return 0;
        }
    }
}

slop_string expr_fn_type_to_c_fn_ptr(context_TranspileContext* ctx, types_SExpr* fn_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((fn_expr != NULL)), "(!= fn-expr nil)");
    __auto_type _mv_278 = (*fn_expr);
    switch (_mv_278.tag) {
        case types_SExpr_lst:
        {
            __auto_type l = _mv_278.data.lst;
            {
                __auto_type items = l.items;
                if (((int64_t)((items).len)) < 3) {
                    return SLOP_STR("void*");
                } else {
                    {
                        __auto_type args_expr = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; e; }) : (fn_expr); });
                        __auto_type ret_expr = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; e; }) : (fn_expr); });
                        __auto_type ret_c = context_to_c_type_prefixed(ctx, ret_expr);
                        __auto_type args_c = expr_build_fn_ptr_args_from_list(ctx, args_expr);
                        if (string_eq(args_c, SLOP_STR(""))) {
                            return context_ctx_str(ctx, ret_c, SLOP_STR("(*)(void)"));
                        } else {
                            return context_ctx_str(ctx, ret_c, context_ctx_str(ctx, SLOP_STR("(*)("), context_ctx_str(ctx, args_c, SLOP_STR(")"))));
                        }
                    }
                }
            }
        }
        default: {
            return SLOP_STR("void*");
        }
    }
}

slop_string expr_build_fn_ptr_args_from_list(context_TranspileContext* ctx, types_SExpr* args_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((args_expr != NULL)), "(!= args-expr nil)");
    __auto_type _mv_279 = (*args_expr);
    switch (_mv_279.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_279.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type count = ((int64_t)((items).len));
                __auto_type result = SLOP_STR("");
                int64_t i = 0;
                while (i < count) {
                    __auto_type _mv_280 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_280.has_value) {
                        __auto_type arg_type = _mv_280.value;
                        {
                            __auto_type c_type = context_to_c_type_prefixed(ctx, arg_type);
                            result = (((i == 0)) ? c_type : context_ctx_str3(ctx, result, SLOP_STR(", "), c_type));
                        }
                    } else if (!_mv_280.has_value) {
                    }
                    i = (i + 1);
                }
                return result;
            }
        }
        default: {
            return SLOP_STR("");
        }
    }
}

slop_string expr_transpile_builtin_constructor(context_TranspileContext* ctx, slop_string type_name, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (string_eq(type_name, SLOP_STR("Bytes"))) {
            if (len < 4) {
                return SLOP_STR("(slop_bytes){0}");
            } else {
                {
                    __auto_type data_c = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; expr_transpile_expr(ctx, e); }) : (SLOP_STR("NULL")); });
                    __auto_type len_c = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; expr_transpile_expr(ctx, e); }) : (SLOP_STR("0")); });
                    __auto_type cap_c = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; expr_transpile_expr(ctx, e); }) : (SLOP_STR("0")); });
                    return context_ctx_str(ctx, SLOP_STR("(slop_bytes){.len = "), context_ctx_str(ctx, len_c, context_ctx_str(ctx, SLOP_STR(", .cap = "), context_ctx_str(ctx, cap_c, context_ctx_str(ctx, SLOP_STR(", .data = "), context_ctx_str(ctx, data_c, SLOP_STR("}")))))));
                }
            }
        } else if (string_eq(type_name, SLOP_STR("String"))) {
            if (len < 3) {
                return SLOP_STR("(slop_string){0}");
            } else {
                {
                    __auto_type data_c = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; expr_transpile_expr(ctx, e); }) : (SLOP_STR("NULL")); });
                    __auto_type len_c = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; expr_transpile_expr(ctx, e); }) : (SLOP_STR("0")); });
                    return context_ctx_str(ctx, SLOP_STR("(slop_string){.len = "), context_ctx_str(ctx, len_c, context_ctx_str(ctx, SLOP_STR(", .data = "), context_ctx_str(ctx, data_c, SLOP_STR("}")))));
                }
            }
        } else {
            return SLOP_STR("(/* unknown builtin */)");
        }
    }
}

slop_string expr_transpile_call(context_TranspileContext* ctx, slop_string fn_name, slop_string args) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        {
            __auto_type runtime_name = expr_get_runtime_function_name(ctx, fn_name);
            if (string_len(runtime_name) > 0) {
                return context_ctx_str4(ctx, runtime_name, SLOP_STR("("), args, SLOP_STR(")"));
            } else {
                {
                    __auto_type base_name = expr_get_base_function_name(arena, fn_name);
                    __auto_type mod_name = expr_get_module_from_qualified_name(arena, fn_name);
                    __auto_type _mv_281 = context_ctx_lookup_var(ctx, fn_name);
                    if (_mv_281.has_value) {
                        __auto_type var_entry = _mv_281.value;
                        if (var_entry.is_closure) {
                            {
                                __auto_type lambda_name = var_entry.closure_lambda_name;
                                __auto_type env_type = var_entry.closure_env_type;
                                __auto_type var_c_name = var_entry.c_name;
                                __auto_type slop_type = var_entry.slop_type;
                                if (string_len(lambda_name) > 0) {
                                    if (string_len(args) > 0) {
                                        {
                                            __auto_type s1 = context_ctx_str(ctx, lambda_name, SLOP_STR("(("));
                                            __auto_type s2 = context_ctx_str(ctx, s1, env_type);
                                            __auto_type s3 = context_ctx_str(ctx, s2, SLOP_STR("*)"));
                                            __auto_type s4 = context_ctx_str(ctx, s3, var_c_name);
                                            __auto_type s5 = context_ctx_str(ctx, s4, SLOP_STR(".env, "));
                                            __auto_type s6 = context_ctx_str(ctx, s5, args);
                                            return context_ctx_str(ctx, s6, SLOP_STR(")"));
                                        }
                                    } else {
                                        {
                                            __auto_type s1 = context_ctx_str(ctx, lambda_name, SLOP_STR("(("));
                                            __auto_type s2 = context_ctx_str(ctx, s1, env_type);
                                            __auto_type s3 = context_ctx_str(ctx, s2, SLOP_STR("*)"));
                                            __auto_type s4 = context_ctx_str(ctx, s3, var_c_name);
                                            return context_ctx_str(ctx, s4, SLOP_STR(".env)"));
                                        }
                                    }
                                } else {
                                    return expr_emit_generic_closure_call(ctx, var_c_name, slop_type, args);
                                }
                            }
                        } else {
                            return context_ctx_str4(ctx, var_entry.c_name, SLOP_STR("("), args, SLOP_STR(")"));
                        }
                    } else if (!_mv_281.has_value) {
                        {
                            __auto_type c_name = ({ __auto_type _mv = context_ctx_lookup_func(ctx, base_name); _mv.has_value ? ({ __auto_type func_entry = _mv.value; func_entry.c_name; }) : ((((string_len(mod_name) > 0)) ? ctype_to_c_name(arena, fn_name) : context_ctx_prefix_type(ctx, ctype_to_c_name(arena, fn_name)))); });
                            return context_ctx_str4(ctx, c_name, SLOP_STR("("), args, SLOP_STR(")"));
                        }
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
    }
}

slop_string expr_emit_generic_closure_call(context_TranspileContext* ctx, slop_string var_c_name, slop_string slop_type, slop_string args) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type fn_cast = expr_build_closure_fn_cast(ctx, slop_type);
        __auto_type fn_ptr = context_ctx_str(ctx, var_c_name, SLOP_STR(".fn"));
        __auto_type env_ptr = context_ctx_str(ctx, var_c_name, SLOP_STR(".env"));
        {
            __auto_type cast_expr = context_ctx_str4(ctx, SLOP_STR("(("), fn_cast, SLOP_STR(")"), fn_ptr);
            __auto_type call_open = context_ctx_str(ctx, cast_expr, SLOP_STR(")("));
            if (string_len(args) > 0) {
                return context_ctx_str4(ctx, call_open, env_ptr, SLOP_STR(", "), context_ctx_str(ctx, args, SLOP_STR(")")));
            } else {
                return context_ctx_str(ctx, call_open, context_ctx_str(ctx, env_ptr, SLOP_STR(")")));
            }
        }
    }
}

slop_string expr_build_closure_fn_cast(context_TranspileContext* ctx, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        {
            __auto_type type_expr = expr_parse_type_string(arena, slop_type);
            if (type_expr == NULL) {
                return expr_closure_cast_error(ctx, slop_type, SLOP_STR("type is not a balanced s-expression"));
            } else {
                __auto_type _mv_282 = (*type_expr);
                switch (_mv_282.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type l = _mv_282.data.lst;
                        {
                            __auto_type items = l.items;
                            if (!(expr_is_fn_type_shape(items))) {
                                return expr_closure_cast_error(ctx, slop_type, SLOP_STR("expected (Fn (arg-types) return-type)"));
                            } else {
                                {
                                    __auto_type ret_expr = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)(((int64_t)((items).len)) - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; e; }) : (type_expr); });
                                    __auto_type args_c = expr_fn_type_args_c(ctx, items);
                                    {
                                        __auto_type ret_c = context_to_c_type_prefixed(ctx, ret_expr);
                                        if (string_eq(args_c, SLOP_STR(""))) {
                                            return context_ctx_str(ctx, ret_c, SLOP_STR("(*)(void*)"));
                                        } else {
                                            return context_ctx_str(ctx, ret_c, context_ctx_str(ctx, SLOP_STR("(*)(void*, "), context_ctx_str(ctx, args_c, SLOP_STR(")"))));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    default: {
                        return expr_closure_cast_error(ctx, slop_type, SLOP_STR("expected (Fn (arg-types) return-type)"));
                    }
                }
            }
        }
    }
}

slop_string expr_fn_type_args_c(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (((int64_t)((items).len)) == 2) {
        return SLOP_STR("");
    } else {
        __auto_type _mv_283 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_283.has_value) {
            __auto_type args_expr = _mv_283.value;
            return expr_build_fn_ptr_args_from_list(ctx, args_expr);
        } else if (!_mv_283.has_value) {
            return SLOP_STR("");
        }
        SLOP_UNREACHABLE();
    }
}

uint8_t expr_is_fn_type_shape(slop_list_types_SExpr_ptr items) {
    {
        __auto_type len = ((int64_t)((items).len));
        if (len == 2) {
            return 1;
        } else if (len == 3) {
            return expr_fn_type_arg_list_ok(items);
        } else if (len == 4) {
            return (expr_fn_type_arg_list_ok(items) && ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type arrow = _mv.value; ({ __auto_type _mv = (*arrow); uint8_t _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type s = _mv.data.sym; _mr = string_eq(s.name, SLOP_STR("->")); break; } default: { _mr = 0; break; }  } _mr; }); }) : (0); }));
        } else {
            return 0;
        }
    }
}

uint8_t expr_fn_type_arg_list_ok(slop_list_types_SExpr_ptr items) {
    __auto_type _mv_284 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_284.has_value) {
        __auto_type args_expr = _mv_284.value;
        __auto_type _mv_285 = (*args_expr);
        switch (_mv_285.tag) {
            case types_SExpr_lst:
            {
                __auto_type _ = _mv_285.data.lst;
                return 1;
            }
            default: {
                return 0;
            }
        }
    } else if (!_mv_284.has_value) {
        return 0;
    }
    SLOP_UNREACHABLE();
}

slop_string expr_closure_cast_error(context_TranspileContext* ctx, slop_string slop_type, slop_string why) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    context_ctx_add_error(ctx, context_ctx_str4(ctx, SLOP_STR("cannot build a closure call cast for type '"), slop_type, SLOP_STR("': "), why));
    return SLOP_STR("void(*)(void*)");
}

types_SExpr* expr_parse_type_string(slop_arena* arena, slop_string s) {
    {
        __auto_type len = ((int64_t)(string_len(s)));
        if (len == 0) {
            return NULL;
        } else if (std_strlib_starts_with(s, SLOP_STR("("))) {
            if (!(expr_type_form_is_wrapped(s))) {
                return NULL;
            } else {
                {
                    __auto_type inner = std_strlib_substring(arena, s, 1, SLOP_RANGE(int64_t, ({ __auto_type _mm_286 = ((len - 2)); ((0) > _mm_286 ? (0) : _mm_286); }), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:966:47"));
                    __auto_type items = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                    uint8_t failed = 0;
                    int64_t i = 0;
                    {
                        __auto_type parts = expr_split_top_level_types(arena, inner);
                        {
                            __auto_type count = ((int64_t)((parts).len));
                            while (i < count) {
                                __auto_type _mv_287 = ({ __auto_type _lst = parts; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_287.has_value) {
                                    __auto_type part = _mv_287.value;
                                    {
                                        __auto_type child = expr_parse_type_string(arena, part);
                                        if (child == NULL) {
                                            failed = 1;
                                        } else {
                                            ({ __auto_type _lst_p = &(items); __auto_type _item = (child); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                        }
                                    }
                                } else if (!_mv_287.has_value) {
                                    failed = 1;
                                }
                                i = (i + 1);
                            }
                            if (failed) {
                                return NULL;
                            } else {
                                {
                                    __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                                    (*node) = ((types_SExpr){ .tag = types_SExpr_lst, .data.lst = (types_SExprList){items, 0, 0, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                                    return node;
                                }
                            }
                        }
                    }
                }
            }
        } else if (expr_type_token_is_number(s)) {
            {
                __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                (*node) = ((types_SExpr){ .tag = types_SExpr_num, .data.num = (types_SExprNumber){((int64_t)(expr_type_token_to_int(s))), 0.0, 0, s, 0, 0, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                return node;
            }
        } else {
            {
                __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                (*node) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){s, 0, 0, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                return node;
            }
        }
    }
}

uint8_t expr_type_form_is_wrapped(slop_string s) {
    {
        __auto_type len = ((int64_t)(string_len(s)));
        int64_t depth = 0;
        uint8_t closed_early = 0;
        uint8_t went_negative = 0;
        int64_t i = 0;
        while (i < len) {
            {
                __auto_type c = std_strlib_char_at(s, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1012:46"))));
                if (c == 40) {
                    depth = (depth + 1);
                } else if (c == 41) {
                    depth = (depth - 1);
                    if (depth < 0) {
                        went_negative = 1;
                    }
                    if ((depth == 0) && (i < (len - 1))) {
                        closed_early = 1;
                    }
                } else {
                }
            }
            i = (i + 1);
        }
        return ((depth == 0) && (!(closed_early) && !(went_negative)));
    }
}

slop_list_string expr_split_top_level_types(slop_arena* arena, slop_string s) {
    {
        __auto_type len = ((int64_t)(string_len(s)));
        __auto_type out = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        int64_t token_start = 0;
        int64_t paren_depth = 0;
        int64_t i = 0;
        while (i <= len) {
            {
                __auto_type c = (((i < len)) ? std_strlib_char_at(s, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1034:60")))) : 32);
                if (c == 40) {
                    paren_depth = (paren_depth + 1);
                } else if (c == 41) {
                    paren_depth = (paren_depth - 1);
                } else if ((c == 32) && (paren_depth == 0)) {
                    if (token_start < i) {
                        (void)(({ __auto_type _lst_p = &(out); __auto_type _item = (std_strlib_substring(arena, s, ((int64_t)(SLOP_RANGE(int64_t, token_start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1041:70"))), ((int64_t)(SLOP_RANGE(int64_t, (i - token_start), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1041:100"))))); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    }
                    token_start = (i + 1);
                } else {
                }
            }
            i = (i + 1);
        }
        return out;
    }
}

uint8_t expr_type_token_is_number(slop_string s) {
    {
        __auto_type len = ((int64_t)(string_len(s)));
        int64_t digits = 0;
        int64_t other = 0;
        int64_t i = 0;
        while (i < len) {
            {
                __auto_type c = std_strlib_char_at(s, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1055:46"))));
                if ((c >= 48) && (c <= 57)) {
                    digits = (digits + 1);
                } else if ((i == 0) && (c == 45)) {
                } else {
                    other = (other + 1);
                }
            }
            i = (i + 1);
        }
        return ((digits > 0) && (other == 0));
    }
}

int64_t expr_type_token_to_int(slop_string s) {
    SLOP_PRE(((string_len(s) > 0)), "(> (string-len s) 0)");
    {
        __auto_type len = ((int64_t)(string_len(s)));
        int64_t value = 0;
        int64_t i = 0;
        while (i < len) {
            {
                __auto_type c = std_strlib_char_at(s, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1071:46"))));
                if ((c >= 48) && (c <= 57)) {
                    value = ((value * 10) + (c - 48));
                }
            }
            i = (i + 1);
        }
        if (std_strlib_char_at(s, 0) == 45) {
            return (0 - value);
        } else {
            return value;
        }
    }
}

slop_string expr_get_base_function_name(slop_arena* arena, slop_string fn_name) {
    {
        __auto_type len = ((int64_t)(string_len(fn_name)));
        int64_t dot_pos = -1;
        int64_t i = 0;
        while (i < len) {
            if (std_strlib_char_at(fn_name, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1087:50")))) == 46) {
                dot_pos = i;
            } else {
            }
            i = (i + 1);
        }
        if (dot_pos < 0) {
            return fn_name;
        } else {
            {
                __auto_type start = (dot_pos + 1);
                __auto_type sublen = (len - start);
                return std_strlib_substring(arena, fn_name, ((int64_t)(SLOP_RANGE(int64_t, start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1097:53"))), ((int64_t)(SLOP_RANGE(int64_t, sublen, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1097:77"))));
            }
        }
    }
}

slop_string expr_get_module_from_qualified_name(slop_arena* arena, slop_string fn_name) {
    {
        __auto_type len = ((int64_t)(string_len(fn_name)));
        int64_t dot_pos = -1;
        int64_t i = 0;
        while (i < len) {
            if (std_strlib_char_at(fn_name, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1107:50")))) == 46) {
                dot_pos = i;
            } else {
            }
            i = (i + 1);
        }
        if (dot_pos < 0) {
            return SLOP_STR("");
        } else {
            return std_strlib_substring(arena, fn_name, 0, ((int64_t)(SLOP_RANGE(int64_t, dot_pos, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1115:53"))));
        }
    }
}

uint8_t expr_call_means_std(context_TranspileContext* ctx, slop_string name, slop_string std_module) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_288 = context_ctx_lookup_func(ctx, name);
    if (_mv_288.has_value) {
        __auto_type entry = _mv_288.value;
        return (string_eq(entry.c_name, context_ctx_str3(ctx, context_ctx_module_c_prefix(ctx, std_module), SLOP_STR("_"), ctype_to_c_name((*ctx).arena, name))) || ((string_len(entry.imported_from) > 0) && ({ __auto_type _mv = context_ctx_lookup_func_in_module(ctx, name, entry.imported_from); _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })));
    } else if (!_mv_288.has_value) {
        return 1;
    }
    SLOP_UNREACHABLE();
}

slop_string expr_get_runtime_function_name(context_TranspileContext* ctx, slop_string fn_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (string_eq(fn_name, SLOP_STR("string-eq"))) {
        return SLOP_STR("string_eq");
    } else if (string_eq(fn_name, SLOP_STR("string-concat"))) {
        return SLOP_STR("string_concat");
    } else if (string_eq(fn_name, SLOP_STR("string-len"))) {
        return SLOP_STR("string_len");
    } else if (string_eq(fn_name, SLOP_STR("string-new"))) {
        return SLOP_STR("string_new");
    } else if (string_eq(fn_name, SLOP_STR("int-to-string"))) {
        return SLOP_STR("int_to_string");
    } else if (string_eq(fn_name, SLOP_STR("string-push-char"))) {
        return SLOP_STR("slop_string_push_char");
    } else if (string_eq(fn_name, SLOP_STR("float-to-string-short"))) {
        return SLOP_STR("float_to_string_short");
    } else if (string_eq(fn_name, SLOP_STR("parse-int")) && expr_call_means_std(ctx, fn_name, SLOP_STR("strlib"))) {
        return context_ctx_str(ctx, context_ctx_module_c_prefix(ctx, SLOP_STR("strlib")), SLOP_STR("_parse_int"));
    } else if (string_eq(fn_name, SLOP_STR("parse-float")) && expr_call_means_std(ctx, fn_name, SLOP_STR("strlib"))) {
        return context_ctx_str(ctx, context_ctx_module_c_prefix(ctx, SLOP_STR("strlib")), SLOP_STR("_parse_float"));
    } else if (string_eq(fn_name, SLOP_STR("list-len"))) {
        return SLOP_STR("list_len");
    } else if (string_eq(fn_name, SLOP_STR("list-new"))) {
        return SLOP_STR("list_new");
    } else if (string_eq(fn_name, SLOP_STR("list-push"))) {
        return SLOP_STR("list_push");
    } else if (string_eq(fn_name, SLOP_STR("list-get"))) {
        return SLOP_STR("list_get");
    } else if (string_eq(fn_name, SLOP_STR("bytes-len"))) {
        return SLOP_STR("bytes_len");
    } else if (string_eq(fn_name, SLOP_STR("bytes-new"))) {
        return SLOP_STR("bytes_new");
    } else if (string_eq(fn_name, SLOP_STR("unwrap"))) {
        return SLOP_STR("unwrap");
    } else if (string_eq(fn_name, SLOP_STR("printf"))) {
        return SLOP_STR("printf");
    } else if (string_eq(fn_name, SLOP_STR("fprintf"))) {
        return SLOP_STR("fprintf");
    } else if (string_eq(fn_name, SLOP_STR("sprintf"))) {
        return SLOP_STR("sprintf");
    } else if (string_eq(fn_name, SLOP_STR("snprintf"))) {
        return SLOP_STR("snprintf");
    } else if (string_eq(fn_name, SLOP_STR("malloc"))) {
        return SLOP_STR("malloc");
    } else if (string_eq(fn_name, SLOP_STR("free"))) {
        return SLOP_STR("free");
    } else if (string_eq(fn_name, SLOP_STR("memcpy"))) {
        return SLOP_STR("memcpy");
    } else if (string_eq(fn_name, SLOP_STR("memset"))) {
        return SLOP_STR("memset");
    } else if (string_eq(fn_name, SLOP_STR("strlen"))) {
        return SLOP_STR("strlen");
    } else if (string_eq(fn_name, SLOP_STR("strcmp"))) {
        return SLOP_STR("strcmp");
    } else if (string_eq(fn_name, SLOP_STR("exit"))) {
        return SLOP_STR("exit");
    } else if (string_eq(fn_name, SLOP_STR("abort"))) {
        return SLOP_STR("abort");
    } else if (string_eq(fn_name, SLOP_STR("now-ms"))) {
        return SLOP_STR("slop_now_ms");
    } else if (string_eq(fn_name, SLOP_STR("sleep-ms"))) {
        return SLOP_STR("slop_sleep_ms");
    } else if (string_eq(fn_name, SLOP_STR("arena-new"))) {
        return SLOP_STR("slop_arena_new");
    } else if (string_eq(fn_name, SLOP_STR("arena-free"))) {
        return SLOP_STR("slop_arena_free");
    } else {
        return SLOP_STR("");
    }
}

slop_string expr_transpile_enum_variant(context_TranspileContext* ctx, slop_string variant_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_289 = context_ctx_lookup_enum_variant(ctx, variant_name);
        if (_mv_289.has_value) {
            __auto_type enum_name = _mv_289.value;
            {
                __auto_type enum_c = ctype_to_c_name(arena, enum_name);
                __auto_type variant_c = ctype_to_c_name(arena, variant_name);
                return context_ctx_str3(ctx, enum_c, SLOP_STR("_"), variant_c);
            }
        } else if (!_mv_289.has_value) {
            return ctype_to_c_name(arena, variant_name);
        }
        SLOP_UNREACHABLE();
    }
}

uint8_t expr_is_empty_do(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_290 = (*expr);
    switch (_mv_290.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_290.data.lst;
            return ((((int64_t)((lst.items).len)) == 1) && ({ __auto_type _mv = ({ __auto_type _lst = lst.items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type head = _mv.value; ({ __auto_type _mv = (*head); uint8_t _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type sym = _mv.data.sym; _mr = string_eq(sym.name, SLOP_STR("do")); break; } default: { _mr = 0; break; }  } _mr; }); }) : (0); }));
        }
        default: {
            return 0;
        }
    }
}

slop_string expr_result_slot_name(context_TranspileContext* ctx, uint8_t is_ok, slop_string slot_c) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type declared = expr_resolve_type_alias(ctx, context_ctx_get_current_return_slop_type(ctx));
        if (!(std_strlib_starts_with(declared, SLOP_STR("(Result ")))) {
            return slot_c;
        } else {
            {
                __auto_type parsed = expr_parse_type_string(arena, declared);
                if (parsed == NULL) {
                    return slot_c;
                } else {
                    __auto_type _mv_291 = (*parsed);
                    switch (_mv_291.tag) {
                        case types_SExpr_lst:
                        {
                            __auto_type lst = _mv_291.data.lst;
                            __auto_type _mv_292 = ({ __auto_type _lst = lst.items; size_t _idx = (size_t)((is_ok) ? 1 : 2); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_292.has_value) {
                                __auto_type slot_type = _mv_292.value;
                                if (string_eq(context_to_c_type_prefixed(ctx, slot_type), slot_c)) {
                                    return ctype_sexpr_to_type_string(arena, slot_type);
                                } else {
                                    return slot_c;
                                }
                            } else if (!_mv_292.has_value) {
                                return slot_c;
                            }
                            SLOP_UNREACHABLE();
                        }
                        default: {
                            return slot_c;
                        }
                    }
                }
            }
        }
    }
}

slop_string expr_transpile_result_payload(context_TranspileContext* ctx, types_SExpr* val_expr, uint8_t is_ok) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((val_expr != NULL)), "(!= val-expr nil)");
    if (!(expr_is_empty_do(val_expr))) {
        return expr_transpile_expr(ctx, val_expr);
    } else {
        {
            __auto_type arena = (*ctx).arena;
            __auto_type slot_c = ({ __auto_type _mv = context_ctx_get_current_result_type(ctx); _mv.has_value ? ({ __auto_type result_type = _mv.value; context_ctx_result_slot_c_type(ctx, result_type, is_ok); }) : (SLOP_STR("")); });
            if (string_eq(slot_c, SLOP_STR(""))) {
                return expr_transpile_expr(ctx, val_expr);
            } else if (string_eq(slot_c, SLOP_STR("void"))) {
                return expr_transpile_symbol(ctx, SLOP_STR("unit"));
            } else {
                context_ctx_add_error_at(ctx, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = ((is_ok) ? SLOP_STR("(ok (do))") : SLOP_STR("(error (do))")); _ll.data[1] = SLOP_STR(": an empty (do) is the unit value, but this Result's "); _ll.data[2] = ((is_ok) ? SLOP_STR("ok") : SLOP_STR("error")); _ll.data[3] = SLOP_STR(" type is "); _ll.data[4] = expr_result_slot_name(ctx, is_ok, slot_c); _ll; })), context_ctx_sexpr_line(val_expr), context_ctx_sexpr_col(val_expr));
                return SLOP_STR("0");
            }
        }
    }
}

slop_string expr_transpile_ok(context_TranspileContext* ctx, slop_string value_c) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_293 = context_ctx_get_current_result_type(ctx);
    if (_mv_293.has_value) {
        __auto_type result_type = _mv_293.value;
        return context_ctx_str5(ctx, SLOP_STR("(("), result_type, SLOP_STR("){ .is_ok = true, .data.ok = "), value_c, SLOP_STR(" })"));
    } else if (!_mv_293.has_value) {
        return context_ctx_str3(ctx, SLOP_STR("(slop_result){ .is_ok = true, .data.ok = "), value_c, SLOP_STR(" }"));
    }
    SLOP_UNREACHABLE();
}

slop_string expr_transpile_error(context_TranspileContext* ctx, slop_string value_c) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_294 = context_ctx_get_current_result_type(ctx);
    if (_mv_294.has_value) {
        __auto_type result_type = _mv_294.value;
        return context_ctx_str5(ctx, SLOP_STR("(("), result_type, SLOP_STR("){ .is_ok = false, .data.err = "), value_c, SLOP_STR(" })"));
    } else if (!_mv_294.has_value) {
        return context_ctx_str3(ctx, SLOP_STR("(slop_result){ .is_ok = false, .data.err = "), value_c, SLOP_STR(" }"));
    }
    SLOP_UNREACHABLE();
}

slop_option_string expr_checker_c_type(context_TranspileContext* ctx, types_ResolvedType* rt) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((rt != NULL)), "(!= rt nil)");
    {
        __auto_type c_type = ctype_resolved_type_to_c((*ctx).arena, rt, context_ctx_get_module_packages(ctx));
        if (std_strlib_contains(c_type, SLOP_STR("__typevar_error__"))) {
            return (slop_option_string){.has_value = false};
        } else {
            return (slop_option_string){.has_value = 1, .value = c_type};
        }
    }
}

void expr_type_variable_unsupported(context_TranspileContext* ctx, slop_string construct, types_ResolvedType* rt, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((rt != NULL)), "(!= rt nil)");
    SLOP_PRE(((at != NULL)), "(!= at nil)");
    context_ctx_add_error_at(ctx, context_ctx_str4(ctx, construct, SLOP_STR(" a "), types_resolved_type_to_slop_string((*ctx).arena, rt), SLOP_STR(" inside a @generic function is not supported yet")), context_ctx_sexpr_line(at), context_ctx_sexpr_col(at));
}

slop_string expr_infer_option_type(context_TranspileContext* ctx, types_SExpr* val_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((val_expr != NULL)), "(!= val-expr nil)");
    __auto_type _mv_295 = (*val_expr);
    switch (_mv_295.tag) {
        case types_SExpr_num:
        {
            __auto_type num = _mv_295.data.num;
            if (num.is_float) {
                return SLOP_STR("slop_option_float");
            } else {
                return SLOP_STR("slop_option_int");
            }
        }
        case types_SExpr_str:
        {
            __auto_type _ = _mv_295.data.str;
            return SLOP_STR("slop_option_string");
        }
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_295.data.sym;
            __auto_type _mv_296 = ctype_get_node_resolved_type(val_expr);
            if (_mv_296.has_value) {
                __auto_type rt = _mv_296.value;
                __auto_type _mv_297 = expr_checker_c_type(ctx, rt);
                if (_mv_297.has_value) {
                    __auto_type c_type = _mv_297.value;
                    return expr_c_type_to_option_type_name(ctx, c_type);
                } else if (!_mv_297.has_value) {
                    expr_type_variable_unsupported(ctx, SLOP_STR("some of"), rt, val_expr);
                    return SLOP_STR("__type_error__");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_296.has_value) {
                {
                    __auto_type name = sym.name;
                    __auto_type _mv_298 = context_ctx_lookup_var(ctx, name);
                    if (_mv_298.has_value) {
                        __auto_type var_entry = _mv_298.value;
                        {
                            __auto_type c_type = var_entry.c_type;
                            __auto_type slop_type = var_entry.slop_type;
                            __auto_type arena = (*ctx).arena;
                            if (string_eq(c_type, SLOP_STR("auto"))) {
                                if (string_len(slop_type) > 0) {
                                    {
                                        __auto_type derived_c_type = expr_slop_value_type_to_c_type(ctx, slop_type);
                                        return expr_c_type_to_option_type_name(ctx, derived_c_type);
                                    }
                                } else {
                                    context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Cannot infer Option type for variable '"), name, SLOP_STR("' - type is 'auto' with no SLOP type")), context_ctx_sexpr_line(val_expr), context_ctx_sexpr_col(val_expr));
                                    return SLOP_STR("__type_error__");
                                }
                            } else if (string_eq(c_type, SLOP_STR("int64_t"))) {
                                return SLOP_STR("slop_option_int");
                            } else if (string_eq(c_type, SLOP_STR("double"))) {
                                return SLOP_STR("slop_option_float");
                            } else if (string_eq(c_type, SLOP_STR("slop_string"))) {
                                return SLOP_STR("slop_option_string");
                            } else if (string_eq(c_type, SLOP_STR("char"))) {
                                return SLOP_STR("slop_option_char");
                            } else if (string_eq(c_type, SLOP_STR("uint8_t"))) {
                                return SLOP_STR("slop_option_u8");
                            } else if (std_strlib_ends_with(c_type, SLOP_STR("*"))) {
                                {
                                    __auto_type base_type = expr_strip_pointer_suffix(arena, c_type);
                                    return context_ctx_str3(ctx, SLOP_STR("slop_option_"), base_type, SLOP_STR("_ptr"));
                                }
                            } else {
                                return expr_c_type_to_option_type_name(ctx, c_type);
                            }
                        }
                    } else if (!_mv_298.has_value) {
                        context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Unknown variable '"), name, SLOP_STR("' for Option type inference")), context_ctx_sexpr_line(val_expr), context_ctx_sexpr_col(val_expr));
                        return SLOP_STR("__type_error__");
                    }
                    SLOP_UNREACHABLE();
                }
            }
            SLOP_UNREACHABLE();
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_295.data.lst;
            return expr_infer_list_expr_option_type(ctx, lst.items);
        }
    }
    SLOP_UNREACHABLE();
}

slop_string expr_c_type_to_option_type_name(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        if (std_strlib_ends_with(c_type, SLOP_STR("*"))) {
            {
                __auto_type base_type = expr_strip_pointer_suffix(arena, c_type);
                return context_ctx_str3(ctx, SLOP_STR("slop_option_"), base_type, SLOP_STR("_ptr"));
            }
        } else {
            return context_ctx_str3(ctx, SLOP_STR("slop_option_"), context_ctx_type_id(ctx, c_type), SLOP_STR(""));
        }
    }
}

slop_string expr_infer_field_c_type_from_items(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        __auto_type line = context_ctx_list_first_line(items);
        __auto_type col = context_ctx_list_first_col(items);
        if (len < 3) {
            return SLOP_STR("__auto_type");
        } else {
            __auto_type _mv_299 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_299.has_value) {
                __auto_type obj_expr = _mv_299.value;
                __auto_type _mv_300 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_300.has_value) {
                    __auto_type field_expr = _mv_300.value;
                    __auto_type _mv_301 = (*field_expr);
                    switch (_mv_301.tag) {
                        case types_SExpr_sym:
                        {
                            __auto_type field_sym = _mv_301.data.sym;
                            {
                                __auto_type field_name = field_sym.name;
                                __auto_type obj_c_type = expr_infer_expr_c_type(ctx, obj_expr);
                                __auto_type _mv_302 = context_ctx_lookup_field_type(ctx, obj_c_type, field_name);
                                if (_mv_302.has_value) {
                                    __auto_type c_type = _mv_302.value;
                                    return c_type;
                                } else if (!_mv_302.has_value) {
                                    __auto_type _mv_303 = context_ctx_lookup_var(ctx, expr_get_var_name_from_expr(obj_expr));
                                    if (_mv_303.has_value) {
                                        __auto_type var_entry = _mv_303.value;
                                        {
                                            __auto_type obj_slop_type = var_entry.slop_type;
                                            __auto_type _mv_304 = context_ctx_lookup_field_type_for_slop(ctx, obj_slop_type, field_name);
                                            if (_mv_304.has_value) {
                                                __auto_type c_type2 = _mv_304.value;
                                                return c_type2;
                                            } else if (!_mv_304.has_value) {
                                                return SLOP_STR("__auto_type");
                                            }
                                            SLOP_UNREACHABLE();
                                        }
                                    } else if (!_mv_303.has_value) {
                                        return SLOP_STR("__auto_type");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                                SLOP_UNREACHABLE();
                            }
                        }
                        default: {
                            return SLOP_STR("__auto_type");
                        }
                    }
                } else if (!_mv_300.has_value) {
                    return SLOP_STR("__auto_type");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_299.has_value) {
                return SLOP_STR("__auto_type");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_option_string expr_option_type_for_type_name(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_305 = context_ctx_lookup_type(ctx, name);
    if (_mv_305.has_value) {
        __auto_type type_entry = _mv_305.value;
        return (slop_option_string){.has_value = 1, .value = context_ctx_str3(ctx, SLOP_STR("slop_option_"), type_entry.c_name, SLOP_STR(""))};
    } else if (!_mv_305.has_value) {
        return (slop_option_string){.has_value = false};
    }
    SLOP_UNREACHABLE();
}

slop_string expr_option_type_from_ctor_arg(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, slop_string op) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type line = context_ctx_list_first_line(items);
        __auto_type col = context_ctx_list_first_col(items);
        __auto_type _mv_306 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_306.has_value) {
            __auto_type type_expr = _mv_306.value;
            __auto_type _mv_307 = (*type_expr);
            switch (_mv_307.tag) {
                case types_SExpr_sym:
                {
                    __auto_type type_sym = _mv_307.data.sym;
                    {
                        __auto_type type_name = type_sym.name;
                        __auto_type _mv_308 = expr_option_type_for_type_name(ctx, type_name);
                        if (_mv_308.has_value) {
                            __auto_type opt_type = _mv_308.value;
                            return opt_type;
                        } else if (!_mv_308.has_value) {
                            context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Unknown type '"), type_name, SLOP_STR("' for Option type inference")), context_ctx_sexpr_line(type_expr), context_ctx_sexpr_col(type_expr));
                            return SLOP_STR("__type_error__");
                        }
                        SLOP_UNREACHABLE();
                    }
                }
                default: {
                    context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Non-symbol type name in '"), op, SLOP_STR("' for Option type inference")), context_ctx_sexpr_line(type_expr), context_ctx_sexpr_col(type_expr));
                    return SLOP_STR("__type_error__");
                }
            }
        } else if (!_mv_306.has_value) {
            context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Missing type name in '"), op, SLOP_STR("' for Option type inference")), line, col);
            return SLOP_STR("__type_error__");
        }
        SLOP_UNREACHABLE();
    }
}

slop_string expr_infer_list_expr_option_type(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        __auto_type arena = (*ctx).arena;
        __auto_type line = context_ctx_list_first_line(items);
        __auto_type col = context_ctx_list_first_col(items);
        if (len < 1) {
            context_ctx_add_error_at(ctx, SLOP_STR("Empty list in option type inference"), line, col);
            return SLOP_STR("__type_error__");
        } else {
            __auto_type _mv_309 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_309.has_value) {
                __auto_type head_expr = _mv_309.value;
                __auto_type _mv_310 = (*head_expr);
                switch (_mv_310.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type sym = _mv_310.data.sym;
                        {
                            __auto_type op = sym.name;
                            if (string_eq(op, SLOP_STR("."))) {
                                if (len < 3) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("Incomplete field access for option type inference"), line, col);
                                    return SLOP_STR("__type_error__");
                                } else {
                                    {
                                        __auto_type field_c_type = expr_infer_field_c_type_from_items(ctx, items);
                                        if (!(string_eq(field_c_type, SLOP_STR("__auto_type")))) {
                                            return expr_c_type_to_option_type_name(ctx, field_c_type);
                                        } else {
                                            __auto_type _mv_311 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_311.has_value) {
                                                __auto_type field_expr = _mv_311.value;
                                                __auto_type _mv_312 = (*field_expr);
                                                switch (_mv_312.tag) {
                                                    case types_SExpr_sym:
                                                    {
                                                        __auto_type field_sym = _mv_312.data.sym;
                                                        {
                                                            __auto_type field_name = field_sym.name;
                                                            if (string_eq(field_name, SLOP_STR("name"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("value"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("message"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("c-name"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("c-type"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("slop-name"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("slop-type"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("return-type"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("slop-return-type"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("enum-name"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("variant-name"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(field_name, SLOP_STR("const-type"))) {
                                                                return SLOP_STR("slop_option_types_ResolvedType_ptr");
                                                            } else {
                                                                context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Unknown field '"), field_name, SLOP_STR("' for option type inference")), context_ctx_sexpr_line(field_expr), context_ctx_sexpr_col(field_expr));
                                                                return SLOP_STR("__type_error__");
                                                            }
                                                        }
                                                    }
                                                    default: {
                                                        context_ctx_add_error_at(ctx, SLOP_STR("Non-symbol field for option type inference"), context_ctx_sexpr_line(field_expr), context_ctx_sexpr_col(field_expr));
                                                        return SLOP_STR("__type_error__");
                                                    }
                                                }
                                            } else if (!_mv_311.has_value) {
                                                context_ctx_add_error_at(ctx, SLOP_STR("Missing field for option type inference"), line, col);
                                                return SLOP_STR("__type_error__");
                                            }
                                            SLOP_UNREACHABLE();
                                        }
                                    }
                                }
                            } else if (string_eq(op, SLOP_STR("string-concat")) || (string_eq(op, SLOP_STR("string-copy")) || (string_eq(op, SLOP_STR("int-to-string")) || string_eq(op, SLOP_STR("substring"))))) {
                                return SLOP_STR("slop_option_string");
                            } else if (string_eq(op, SLOP_STR("record-new")) || string_eq(op, SLOP_STR("union-new"))) {
                                return expr_option_type_from_ctor_arg(ctx, items, op);
                            } else if (string_eq(op, SLOP_STR("list-new")) || string_eq(op, SLOP_STR("list"))) {
                                __auto_type _mv_313 = ({ __auto_type _lst = items; size_t _idx = (size_t)((string_eq(op, SLOP_STR("list-new"))) ? 2 : 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_313.has_value) {
                                    __auto_type type_expr = _mv_313.value;
                                    return expr_c_type_to_option_type_name(ctx, context_ctx_str3(ctx, SLOP_STR("slop_list_"), context_ctx_type_id(ctx, context_to_c_type_prefixed(ctx, type_expr)), SLOP_STR("")));
                                } else if (!_mv_313.has_value) {
                                    context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("'"), op, SLOP_STR("' names no element type for Option type inference")), line, col);
                                    return SLOP_STR("__type_error__");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("map-new")) || string_eq(op, SLOP_STR("set-new"))) {
                                {
                                    __auto_type option_type = context_ctx_str(ctx, SLOP_STR("slop_option_"), context_ctx_type_id(ctx, SLOP_STR("slop_map*")));
                                    context_ctx_register_option_type(ctx, SLOP_STR("slop_map*"), option_type);
                                    return option_type;
                                }
                            } else {
                                __auto_type _mv_314 = context_ctx_lookup_func(ctx, op);
                                if (_mv_314.has_value) {
                                    __auto_type func_entry = _mv_314.value;
                                    {
                                        __auto_type ret_type = func_entry.return_type;
                                        if (func_entry.returns_string) {
                                            return SLOP_STR("slop_option_string");
                                        } else if (string_len(ret_type) > 0) {
                                            if (string_eq(ret_type, SLOP_STR("slop_string"))) {
                                                return SLOP_STR("slop_option_string");
                                            } else if (string_eq(ret_type, SLOP_STR("int64_t"))) {
                                                return SLOP_STR("slop_option_int");
                                            } else if (string_eq(ret_type, SLOP_STR("double"))) {
                                                return SLOP_STR("slop_option_float");
                                            } else if (std_strlib_ends_with(ret_type, SLOP_STR("*"))) {
                                                {
                                                    __auto_type ctx_arena = (*ctx).arena;
                                                    __auto_type base_type = expr_strip_pointer_suffix(ctx_arena, ret_type);
                                                    return context_ctx_str3(ctx, SLOP_STR("slop_option_"), base_type, SLOP_STR("_ptr"));
                                                }
                                            } else {
                                                return expr_c_type_to_option_type_name(ctx, ret_type);
                                            }
                                        } else {
                                            context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Cannot infer Option type for function '"), op, SLOP_STR("' - no return type info")), line, col);
                                            return SLOP_STR("__type_error__");
                                        }
                                    }
                                } else if (!_mv_314.has_value) {
                                    __auto_type _mv_315 = expr_option_type_for_type_name(ctx, op);
                                    if (_mv_315.has_value) {
                                        __auto_type opt_type = _mv_315.value;
                                        return opt_type;
                                    } else if (!_mv_315.has_value) {
                                        context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Unknown function '"), op, SLOP_STR("' for Option type inference")), line, col);
                                        return SLOP_STR("__type_error__");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                                SLOP_UNREACHABLE();
                            }
                        }
                    }
                    default: {
                        context_ctx_add_error_at(ctx, SLOP_STR("Non-symbol head in option type inference"), context_ctx_sexpr_line(head_expr), context_ctx_sexpr_col(head_expr));
                        return SLOP_STR("__type_error__");
                    }
                }
            } else if (!_mv_309.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("Missing list head in option type inference"), line, col);
                return SLOP_STR("__type_error__");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_strip_pointer_suffix(slop_arena* arena, slop_string s) {
    {
        __auto_type len = string_len(s);
        if (len < 1) {
            return SLOP_STR("");
        } else {
            return std_strlib_substring(arena, s, ((int64_t)(0)), ((int64_t)(SLOP_RANGE(int64_t, (len - 1), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1636:65"))));
        }
    }
}

slop_string expr_extract_chan_elem_type(context_TranspileContext* ctx, slop_string chan_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type prefix_len = 10;
        {
            __auto_type len = string_len(chan_type);
            if (len <= prefix_len) {
                return SLOP_STR("int64_t");
            } else {
                return std_strlib_substring(arena, chan_type, ((int64_t)(SLOP_RANGE(int64_t, prefix_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1647:55"))), ((int64_t)(SLOP_RANGE(int64_t, len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1647:84"))));
            }
        }
    }
}

slop_string expr_infer_list_element_option_type(context_TranspileContext* ctx, slop_string op, types_SExpr* list_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((list_expr != NULL)), "(!= list-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_316 = ctype_get_node_resolved_type(list_expr);
        if (_mv_316.has_value) {
            __auto_type rt = _mv_316.value;
            __auto_type _mv_317 = (*rt).inner_type;
            if (_mv_317.has_value) {
                __auto_type elem_type = _mv_317.value;
                __auto_type _mv_318 = expr_checker_c_type(ctx, elem_type);
                if (_mv_318.has_value) {
                    __auto_type elem_c = _mv_318.value;
                    return string_concat(arena, SLOP_STR("slop_option_"), context_ctx_type_id(ctx, elem_c));
                } else if (!_mv_318.has_value) {
                    expr_type_variable_unsupported(ctx, context_ctx_str(ctx, op, SLOP_STR(" on")), rt, list_expr);
                    return SLOP_STR("");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_317.has_value) {
                return expr_infer_list_element_option_type_fallback(ctx, list_expr);
            }
            SLOP_UNREACHABLE();
        } else if (!_mv_316.has_value) {
            context_ctx_warn_fallback(ctx, list_expr, SLOP_STR("infer-list-element-option-type"));
            return expr_infer_list_element_option_type_fallback(ctx, list_expr);
        }
        SLOP_UNREACHABLE();
    }
}

slop_string expr_infer_list_element_option_type_fallback(context_TranspileContext* ctx, types_SExpr* list_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((list_expr != NULL)), "(!= list-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type list_c_type = expr_infer_expr_c_type(ctx, list_expr);
        if (std_strlib_starts_with(list_c_type, SLOP_STR("slop_list_"))) {
            {
                __auto_type elem_id = expr_substring_after_prefix(arena, list_c_type, SLOP_STR("slop_list_"));
                __auto_type prefixed_elem = expr_prefix_list_element_type(ctx, elem_id);
                return string_concat(arena, SLOP_STR("slop_option_"), prefixed_elem);
            }
        } else {
            __auto_type _mv_319 = (*list_expr);
            switch (_mv_319.tag) {
                case types_SExpr_sym:
                {
                    __auto_type sym = _mv_319.data.sym;
                    {
                        __auto_type name = sym.name;
                        __auto_type _mv_320 = context_ctx_lookup_var(ctx, name);
                        if (_mv_320.has_value) {
                            __auto_type var_entry = _mv_320.value;
                            return expr_list_type_to_option_type(ctx, var_entry.c_type);
                        } else if (!_mv_320.has_value) {
                            return SLOP_STR("");
                        }
                        SLOP_UNREACHABLE();
                    }
                }
                case types_SExpr_lst:
                {
                    __auto_type lst = _mv_319.data.lst;
                    {
                        __auto_type items = lst.items;
                        if (((int64_t)((items).len)) < 3) {
                            return SLOP_STR("");
                        } else {
                            __auto_type _mv_321 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_321.has_value) {
                                __auto_type head = _mv_321.value;
                                __auto_type _mv_322 = (*head);
                                switch (_mv_322.tag) {
                                    case types_SExpr_sym:
                                    {
                                        __auto_type head_sym = _mv_322.data.sym;
                                        if (string_eq(head_sym.name, SLOP_STR("."))) {
                                            __auto_type _mv_323 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_323.has_value) {
                                                __auto_type field_expr = _mv_323.value;
                                                return expr_infer_field_access_list_type(ctx, field_expr);
                                            } else if (!_mv_323.has_value) {
                                                return SLOP_STR("");
                                            }
                                            SLOP_UNREACHABLE();
                                        } else {
                                            return SLOP_STR("");
                                        }
                                    }
                                    default: {
                                        return SLOP_STR("");
                                    }
                                }
                            } else if (!_mv_321.has_value) {
                                return SLOP_STR("");
                            }
                            SLOP_UNREACHABLE();
                        }
                    }
                }
                default: {
                    return SLOP_STR("");
                }
            }
        }
    }
}

slop_string expr_infer_field_access_list_type(context_TranspileContext* ctx, types_SExpr* field_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((field_expr != NULL)), "(!= field-expr nil)");
    __auto_type _mv_324 = (*field_expr);
    switch (_mv_324.tag) {
        case types_SExpr_sym:
        {
            __auto_type field_sym = _mv_324.data.sym;
            {
                __auto_type field_name = field_sym.name;
                if (string_eq(field_name, SLOP_STR("items"))) {
                    return SLOP_STR("slop_option_types_SExpr_ptr");
                } else if (string_eq(field_name, SLOP_STR("variants"))) {
                    return SLOP_STR("slop_option_types_ResolvedVariant");
                } else if (string_eq(field_name, SLOP_STR("fields"))) {
                    return SLOP_STR("slop_option_types_ResolvedField");
                } else {
                    return SLOP_STR("");
                }
            }
        }
        default: {
            return SLOP_STR("");
        }
    }
}

slop_string expr_list_type_to_option_type(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        if (string_eq(c_type, SLOP_STR("slop_list_string"))) {
            return SLOP_STR("slop_option_string");
        } else if (string_eq(c_type, SLOP_STR("slop_list_int"))) {
            return SLOP_STR("slop_option_int");
        } else if (string_eq(c_type, SLOP_STR("slop_list_float"))) {
            return SLOP_STR("slop_option_float");
        } else if (string_eq(c_type, SLOP_STR("slop_list_char"))) {
            return SLOP_STR("slop_option_char");
        } else if (string_eq(c_type, SLOP_STR("slop_list_u8"))) {
            return SLOP_STR("slop_option_u8");
        } else if (std_strlib_starts_with(c_type, SLOP_STR("slop_list_"))) {
            {
                __auto_type elem_type = expr_substring_after_prefix(arena, c_type, SLOP_STR("slop_list_"));
                {
                    __auto_type prefixed_elem = expr_prefix_list_element_type(ctx, elem_type);
                    return context_ctx_str3(ctx, SLOP_STR("slop_option_"), prefixed_elem, SLOP_STR(""));
                }
            }
        } else {
            return SLOP_STR("");
        }
    }
}

slop_string expr_prefix_list_element_type(context_TranspileContext* ctx, slop_string elem_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        if (std_strlib_ends_with(elem_type, SLOP_STR("_ptr"))) {
            {
                __auto_type base = std_strlib_substring(arena, elem_type, 0, SLOP_RANGE(int64_t, ({ __auto_type _mm_325 = ((((int64_t)(string_len(elem_type))) - 4)); ((0) > _mm_325 ? (0) : _mm_325); }), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1762:50"));
                __auto_type _mv_326 = context_ctx_lookup_type(ctx, base);
                if (_mv_326.has_value) {
                    __auto_type entry = _mv_326.value;
                    return string_concat(arena, entry.c_name, SLOP_STR("_ptr"));
                } else if (!_mv_326.has_value) {
                    return elem_type;
                }
                SLOP_UNREACHABLE();
            }
        } else {
            __auto_type _mv_327 = context_ctx_lookup_type(ctx, elem_type);
            if (_mv_327.has_value) {
                __auto_type entry = _mv_327.value;
                return entry.c_name;
            } else if (!_mv_327.has_value) {
                return elem_type;
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_substring_after_prefix(slop_arena* arena, slop_string s, slop_string prefix) {
    {
        __auto_type prefix_len = string_len(prefix);
        __auto_type s_len = string_len(s);
        if (s_len <= prefix_len) {
            return SLOP_STR("");
        } else {
            {
                __auto_type start = ((int64_t)(SLOP_RANGE(int64_t, prefix_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1781:39")));
                __auto_type len = ((int64_t)(SLOP_RANGE(int64_t, (s_len - prefix_len), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1782:37")));
                return std_strlib_substring(arena, s, SLOP_RANGE(int64_t, start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1783:30"), SLOP_RANGE(int64_t, len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1783:36"));
            }
        }
    }
}

slop_string expr_extract_map_value_from_slop_type(slop_arena* arena, slop_string raw_slop_type) {
    {
        __auto_type slop_type = ctype_unwrap_ptr_container_type(arena, raw_slop_type);
        {
            __auto_type len = string_len(slop_type);
            if (len < 10) {
                return SLOP_STR("");
            } else {
                if (!(std_strlib_starts_with(slop_type, SLOP_STR("(Map ")))) {
                    return SLOP_STR("");
                } else {
                    {
                        int64_t i = 5;
                        int64_t nesting = 1;
                        int64_t key_space = 0;
                        uint8_t found_key = 0;
                        __auto_type end_idx = (len - 1);
                        while ((i < end_idx) && !(found_key)) {
                            {
                                __auto_type c = std_strlib_char_at(slop_type, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1813:62"))));
                                if (c == 40) {
                                    nesting = (nesting + 1);
                                } else if (c == 41) {
                                    nesting = (nesting - 1);
                                } else if ((c == 32) && (nesting == 1)) {
                                    key_space = i;
                                    found_key = 1;
                                } else {
                                }
                            }
                            i = (i + 1);
                        }
                        if (!(found_key)) {
                            return SLOP_STR("");
                        } else {
                            {
                                __auto_type value_start = (key_space + 1);
                                __auto_type value_len = (end_idx - value_start);
                                if (value_len > 0) {
                                    return std_strlib_substring(arena, slop_type, ((int64_t)(SLOP_RANGE(int64_t, value_start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1827:65"))), ((int64_t)(SLOP_RANGE(int64_t, value_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1827:95"))));
                                } else {
                                    return SLOP_STR("");
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

slop_string expr_slop_value_type_to_c_type(context_TranspileContext* ctx, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        if (std_strlib_starts_with(slop_type, SLOP_STR("(Map "))) {
            return SLOP_STR("slop_map*");
        } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Set "))) {
            return SLOP_STR("slop_map*");
        } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Map "))) {
            return SLOP_STR("slop_map**");
        } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Set "))) {
            return SLOP_STR("slop_map**");
        } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Ptr "))) {
            {
                __auto_type inner_len = ({ __auto_type _mm_328 = ((((int64_t)(string_len(slop_type))) - 6)); ((0) > _mm_328 ? (0) : _mm_328); });
                __auto_type inner_type = std_strlib_substring(arena, slop_type, 5, ((int64_t)(SLOP_RANGE(int64_t, inner_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1844:75"))));
                __auto_type inner_c = expr_slop_value_type_to_c_type(ctx, inner_type);
                return string_concat(arena, inner_c, SLOP_STR("*"));
            }
        } else if (std_strlib_starts_with(slop_type, SLOP_STR("("))) {
            {
                __auto_type parsed = expr_parse_type_string(arena, slop_type);
                if (parsed == NULL) {
                    context_ctx_add_error(ctx, context_ctx_str3(ctx, SLOP_STR("cannot read the type '"), slop_type, SLOP_STR("'")));
                    return SLOP_STR("void*");
                } else {
                    return context_to_c_type_prefixed(ctx, parsed);
                }
            }
        } else {
            __auto_type _mv_329 = context_ctx_lookup_type(ctx, slop_type);
            if (_mv_329.has_value) {
                __auto_type entry = _mv_329.value;
                return entry.c_name;
            } else if (!_mv_329.has_value) {
                return ctype_to_c_name(arena, slop_type);
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_get_var_name_from_expr(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_330 = (*expr);
    switch (_mv_330.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_330.data.sym;
            return sym.name;
        }
        default: {
            return SLOP_STR("");
        }
    }
}

slop_string expr_extract_map_key_from_slop_type(slop_arena* arena, slop_string raw_slop_type) {
    {
        __auto_type slop_type = ctype_unwrap_ptr_container_type(arena, raw_slop_type);
        {
            __auto_type len = string_len(slop_type);
            if (len < 10) {
                return SLOP_STR("");
            } else {
                if (!(std_strlib_starts_with(slop_type, SLOP_STR("(Map ")))) {
                    return SLOP_STR("");
                } else {
                    {
                        int64_t i = 5;
                        int64_t nesting = 1;
                        int64_t key_space = 0;
                        uint8_t found_key = 0;
                        __auto_type end_idx = (len - 1);
                        while ((i < end_idx) && !(found_key)) {
                            {
                                __auto_type c = std_strlib_char_at(slop_type, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1893:62"))));
                                if (c == 40) {
                                    nesting = (nesting + 1);
                                } else if (c == 41) {
                                    nesting = (nesting - 1);
                                } else if ((c == 32) && (nesting == 1)) {
                                    key_space = i;
                                    found_key = 1;
                                } else {
                                }
                            }
                            i = (i + 1);
                        }
                        if (!(found_key)) {
                            return SLOP_STR("");
                        } else {
                            {
                                __auto_type key_start = 5;
                                __auto_type key_len = (key_space - key_start);
                                if (key_len > 0) {
                                    return std_strlib_substring(arena, slop_type, ((int64_t)(SLOP_RANGE(int64_t, key_start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1908:65"))), ((int64_t)(SLOP_RANGE(int64_t, key_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1908:93"))));
                                } else {
                                    return SLOP_STR("");
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

slop_string expr_resolve_type_alias(context_TranspileContext* ctx, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (std_strlib_starts_with(slop_type, SLOP_STR("(Map "))) {
        return slop_type;
    } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Set "))) {
        return slop_type;
    } else if (std_strlib_starts_with(slop_type, SLOP_STR("("))) {
        return slop_type;
    } else {
        __auto_type _mv_331 = context_ctx_lookup_type_alias(ctx, slop_type);
        if (_mv_331.has_value) {
            __auto_type alias_def = _mv_331.value;
            return alias_def;
        } else if (!_mv_331.has_value) {
            return slop_type;
        }
        SLOP_UNREACHABLE();
    }
}

slop_string expr_infer_expr_slop_type(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_332 = (*expr);
        switch (_mv_332.tag) {
            case types_SExpr_sym:
            {
                __auto_type sym = _mv_332.data.sym;
                {
                    __auto_type name = sym.name;
                    __auto_type _mv_333 = context_ctx_lookup_var(ctx, name);
                    if (_mv_333.has_value) {
                        __auto_type entry = _mv_333.value;
                        if (string_eq(entry.slop_type, SLOP_STR("")) && (entry.origin == types_BindingOrigin_origin_const)) {
                            __auto_type _mv_334 = ctype_get_node_resolved_type(expr);
                            if (_mv_334.has_value) {
                                __auto_type rt = _mv_334.value;
                                return types_resolved_type_to_slop_string(arena, rt);
                            } else if (!_mv_334.has_value) {
                                return SLOP_STR("");
                            }
                            SLOP_UNREACHABLE();
                        } else {
                            return entry.slop_type;
                        }
                    } else if (!_mv_333.has_value) {
                        return SLOP_STR("");
                    }
                    SLOP_UNREACHABLE();
                }
            }
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_332.data.lst;
                {
                    __auto_type items = lst.items;
                    __auto_type len = ((int64_t)((items).len));
                    if (len < 1) {
                        return SLOP_STR("");
                    } else {
                        __auto_type _mv_335 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_335.has_value) {
                            __auto_type head = _mv_335.value;
                            __auto_type _mv_336 = (*head);
                            switch (_mv_336.tag) {
                                case types_SExpr_sym:
                                {
                                    __auto_type head_sym = _mv_336.data.sym;
                                    {
                                        __auto_type op = head_sym.name;
                                        if (string_eq(op, SLOP_STR(".")) && (len >= 3)) {
                                            __auto_type _mv_337 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_337.has_value) {
                                                __auto_type obj_expr = _mv_337.value;
                                                __auto_type _mv_338 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_338.has_value) {
                                                    __auto_type field_expr = _mv_338.value;
                                                    __auto_type _mv_339 = (*field_expr);
                                                    switch (_mv_339.tag) {
                                                        case types_SExpr_sym:
                                                        {
                                                            __auto_type field_sym = _mv_339.data.sym;
                                                            {
                                                                __auto_type field_name = field_sym.name;
                                                                {
                                                                    __auto_type obj_c_type_raw = expr_infer_expr_c_type(ctx, obj_expr);
                                                                    __auto_type obj_c_type = ((std_strlib_ends_with(obj_c_type_raw, SLOP_STR("*"))) ? std_strlib_substring(arena, obj_c_type_raw, 0, SLOP_RANGE(int64_t, (obj_c_type_raw.len - 1), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1975:97")) : obj_c_type_raw);
                                                                    __auto_type _mv_340 = context_ctx_lookup_field_slop_type(ctx, obj_c_type, field_name);
                                                                    if (_mv_340.has_value) {
                                                                        __auto_type slop_type = _mv_340.value;
                                                                        return slop_type;
                                                                    } else if (!_mv_340.has_value) {
                                                                        {
                                                                            __auto_type obj_slop_type_raw = expr_infer_expr_slop_type(ctx, obj_expr);
                                                                            __auto_type obj_slop_type = ((std_strlib_starts_with(obj_slop_type_raw, SLOP_STR("(Ptr "))) ? std_strlib_substring(arena, obj_slop_type_raw, 5, SLOP_RANGE(int64_t, (obj_slop_type_raw.len - 6), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1983:109")) : obj_slop_type_raw);
                                                                            __auto_type _mv_341 = context_ctx_lookup_field_slop_type_for_slop(ctx, obj_slop_type, field_name);
                                                                            if (_mv_341.has_value) {
                                                                                __auto_type slop_type2 = _mv_341.value;
                                                                                return slop_type2;
                                                                            } else if (!_mv_341.has_value) {
                                                                                return SLOP_STR("");
                                                                            }
                                                                            SLOP_UNREACHABLE();
                                                                        }
                                                                    }
                                                                    SLOP_UNREACHABLE();
                                                                }
                                                            }
                                                        }
                                                        default: {
                                                            return SLOP_STR("");
                                                        }
                                                    }
                                                } else if (!_mv_338.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            } else if (!_mv_337.has_value) {
                                                return SLOP_STR("");
                                            }
                                            SLOP_UNREACHABLE();
                                        } else if (string_eq(op, SLOP_STR("deref")) && (len >= 2)) {
                                            __auto_type _mv_342 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_342.has_value) {
                                                __auto_type ptr_expr = _mv_342.value;
                                                {
                                                    __auto_type ptr_type = expr_resolve_type_alias(ctx, expr_infer_expr_slop_type(ctx, ptr_expr));
                                                    if (std_strlib_starts_with(ptr_type, SLOP_STR("(Ptr "))) {
                                                        return std_strlib_substring(arena, ptr_type, 5, SLOP_RANGE(int64_t, (ptr_type.len - 6), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:1998:65"));
                                                    } else {
                                                        return SLOP_STR("");
                                                    }
                                                }
                                            } else if (!_mv_342.has_value) {
                                                return SLOP_STR("");
                                            }
                                            SLOP_UNREACHABLE();
                                        } else if (string_eq(op, SLOP_STR("map-get")) && (len >= 2)) {
                                            __auto_type _mv_343 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_343.has_value) {
                                                __auto_type map_expr = _mv_343.value;
                                                {
                                                    __auto_type value_slop_type = expr_infer_map_value_slop_type(ctx, map_expr);
                                                    if (string_len(value_slop_type) == 0) {
                                                        return SLOP_STR("");
                                                    } else {
                                                        return context_ctx_str3(ctx, SLOP_STR("(Option "), value_slop_type, SLOP_STR(")"));
                                                    }
                                                }
                                            } else if (!_mv_343.has_value) {
                                                return SLOP_STR("");
                                            }
                                            SLOP_UNREACHABLE();
                                        } else if (string_eq(op, SLOP_STR("record-new"))) {
                                            if (len >= 2) {
                                                __auto_type _mv_344 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_344.has_value) {
                                                    __auto_type type_expr = _mv_344.value;
                                                    __auto_type _mv_345 = (*type_expr);
                                                    switch (_mv_345.tag) {
                                                        case types_SExpr_sym:
                                                        {
                                                            __auto_type type_sym = _mv_345.data.sym;
                                                            return type_sym.name;
                                                        }
                                                        default: {
                                                            return SLOP_STR("");
                                                        }
                                                    }
                                                } else if (!_mv_344.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            } else {
                                                return SLOP_STR("");
                                            }
                                        } else if (string_eq(op, SLOP_STR("map-new"))) {
                                            if (len >= 4) {
                                                __auto_type _mv_346 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_346.has_value) {
                                                    __auto_type key_expr = _mv_346.value;
                                                    __auto_type _mv_347 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_347.has_value) {
                                                        __auto_type val_expr = _mv_347.value;
                                                        {
                                                            __auto_type key_str = ctype_sexpr_to_type_string(arena, key_expr);
                                                            __auto_type val_str = ctype_sexpr_to_type_string(arena, val_expr);
                                                            return context_ctx_str5(ctx, SLOP_STR("(Map "), key_str, SLOP_STR(" "), val_str, SLOP_STR(")"));
                                                        }
                                                    } else if (!_mv_347.has_value) {
                                                        return SLOP_STR("");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                } else if (!_mv_346.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            } else {
                                                return SLOP_STR("");
                                            }
                                        } else if (string_eq(op, SLOP_STR("set-new"))) {
                                            if (len >= 3) {
                                                __auto_type _mv_348 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_348.has_value) {
                                                    __auto_type elem_expr = _mv_348.value;
                                                    {
                                                        __auto_type elem_str = ctype_sexpr_to_type_string(arena, elem_expr);
                                                        return context_ctx_str3(ctx, SLOP_STR("(Set "), elem_str, SLOP_STR(")"));
                                                    }
                                                } else if (!_mv_348.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            } else {
                                                return SLOP_STR("");
                                            }
                                        } else if (string_eq(op, SLOP_STR("set"))) {
                                            if (len >= 2) {
                                                __auto_type _mv_349 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_349.has_value) {
                                                    __auto_type elem_expr = _mv_349.value;
                                                    {
                                                        __auto_type elem_str = ctype_sexpr_to_type_string(arena, elem_expr);
                                                        return context_ctx_str3(ctx, SLOP_STR("(Set "), elem_str, SLOP_STR(")"));
                                                    }
                                                } else if (!_mv_349.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            } else {
                                                return SLOP_STR("");
                                            }
                                        } else if (string_eq(op, SLOP_STR("list"))) {
                                            if (len >= 2) {
                                                __auto_type _mv_350 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_350.has_value) {
                                                    __auto_type elem_expr = _mv_350.value;
                                                    {
                                                        __auto_type elem_str = ctype_sexpr_to_type_string(arena, elem_expr);
                                                        return context_ctx_str3(ctx, SLOP_STR("(List "), elem_str, SLOP_STR(")"));
                                                    }
                                                } else if (!_mv_350.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            } else {
                                                return SLOP_STR("");
                                            }
                                        } else if (string_eq(op, SLOP_STR("list-new"))) {
                                            if (len >= 3) {
                                                __auto_type _mv_351 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_351.has_value) {
                                                    __auto_type elem_expr = _mv_351.value;
                                                    {
                                                        __auto_type elem_str = ctype_sexpr_to_type_string(arena, elem_expr);
                                                        return context_ctx_str3(ctx, SLOP_STR("(List "), elem_str, SLOP_STR(")"));
                                                    }
                                                } else if (!_mv_351.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            } else {
                                                return SLOP_STR("");
                                            }
                                        } else if (string_eq(op, SLOP_STR("chan-buffered")) || std_strlib_ends_with(op, SLOP_STR(":chan-buffered"))) {
                                            if (len >= 4) {
                                                __auto_type _mv_352 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_352.has_value) {
                                                    __auto_type type_expr = _mv_352.value;
                                                    {
                                                        __auto_type type_str = ctype_sexpr_to_type_string(arena, type_expr);
                                                        return context_ctx_str3(ctx, SLOP_STR("(Ptr (Chan "), type_str, SLOP_STR("))"));
                                                    }
                                                } else if (!_mv_352.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            } else {
                                                return SLOP_STR("");
                                            }
                                        } else if (string_eq(op, SLOP_STR("chan")) || std_strlib_ends_with(op, SLOP_STR(":chan"))) {
                                            if (len >= 3) {
                                                __auto_type _mv_353 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_353.has_value) {
                                                    __auto_type type_expr = _mv_353.value;
                                                    {
                                                        __auto_type type_str = ctype_sexpr_to_type_string(arena, type_expr);
                                                        return context_ctx_str3(ctx, SLOP_STR("(Ptr (Chan "), type_str, SLOP_STR("))"));
                                                    }
                                                } else if (!_mv_353.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            } else {
                                                return SLOP_STR("");
                                            }
                                        } else if (string_eq(op, SLOP_STR("?")) && (len >= 2)) {
                                            __auto_type _mv_354 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_354.has_value) {
                                                __auto_type inner_expr = _mv_354.value;
                                                return expr_infer_result_ok_slop_type(ctx, inner_expr);
                                            } else if (!_mv_354.has_value) {
                                                return SLOP_STR("");
                                            }
                                            SLOP_UNREACHABLE();
                                        } else {
                                            __auto_type _mv_355 = context_ctx_lookup_func(ctx, op);
                                            if (_mv_355.has_value) {
                                                __auto_type func_entry = _mv_355.value;
                                                return func_entry.slop_return_type;
                                            } else if (!_mv_355.has_value) {
                                                return SLOP_STR("");
                                            }
                                            SLOP_UNREACHABLE();
                                        }
                                    }
                                }
                                default: {
                                    return SLOP_STR("");
                                }
                            }
                        } else if (!_mv_335.has_value) {
                            return SLOP_STR("");
                        }
                        SLOP_UNREACHABLE();
                    }
                }
            }
            default: {
                return SLOP_STR("");
            }
        }
    }
}

slop_string expr_infer_map_key_c_type_from_slop_type(context_TranspileContext* ctx, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        if (string_len(slop_type) == 0) {
            return SLOP_STR("");
        } else {
            {
                __auto_type resolved_type = expr_resolve_type_alias(ctx, slop_type);
                __auto_type key_slop_type = expr_extract_map_key_from_slop_type(arena, resolved_type);
                if (string_len(key_slop_type) > 0) {
                    return expr_slop_value_type_to_c_type(ctx, key_slop_type);
                } else {
                    {
                        __auto_type elem_slop_type = expr_extract_set_elem_from_slop_type(arena, resolved_type);
                        if (string_len(elem_slop_type) > 0) {
                            return expr_slop_value_type_to_c_type(ctx, elem_slop_type);
                        } else {
                            return SLOP_STR("");
                        }
                    }
                }
            }
        }
    }
}

slop_string expr_infer_set_elem_c_type_from_slop_type(context_TranspileContext* ctx, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        if (string_len(slop_type) == 0) {
            return SLOP_STR("");
        } else {
            {
                __auto_type resolved_type = expr_resolve_type_alias(ctx, slop_type);
                __auto_type elem_slop_type = expr_extract_set_elem_from_slop_type(arena, resolved_type);
                if (string_len(elem_slop_type) > 0) {
                    return expr_slop_value_type_to_c_type(ctx, elem_slop_type);
                } else {
                    return SLOP_STR("");
                }
            }
        }
    }
}

slop_string expr_extract_map_value_from_inferred(context_TranspileContext* ctx, types_SExpr* map_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((map_expr != NULL)), "(!= map-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type inferred_slop_type = expr_infer_expr_slop_type(ctx, map_expr);
        if (string_len(inferred_slop_type) == 0) {
            return SLOP_STR("");
        } else {
            {
                __auto_type resolved_type = expr_resolve_type_alias(ctx, inferred_slop_type);
                return expr_extract_map_value_from_slop_type(arena, resolved_type);
            }
        }
    }
}

slop_string expr_extract_list_elem_from_inferred(context_TranspileContext* ctx, types_SExpr* list_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((list_expr != NULL)), "(!= list-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type inferred_slop_type = expr_infer_expr_slop_type(ctx, list_expr);
        if (string_len(inferred_slop_type) == 0) {
            return SLOP_STR("");
        } else {
            if (std_strlib_starts_with(inferred_slop_type, SLOP_STR("(List "))) {
                {
                    __auto_type elem_len = ((string_len(inferred_slop_type) - 6) - 1);
                    if (elem_len > 0) {
                        return std_strlib_substring(arena, inferred_slop_type, 6, ((int64_t)(SLOP_RANGE(int64_t, elem_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2166:70"))));
                    } else {
                        return SLOP_STR("");
                    }
                }
            } else {
                return SLOP_STR("");
            }
        }
    }
}

slop_string expr_infer_map_key_c_type(context_TranspileContext* ctx, types_SExpr* map_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((map_expr != NULL)), "(!= map-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_356 = (*map_expr);
        switch (_mv_356.tag) {
            case types_SExpr_sym:
            {
                __auto_type sym = _mv_356.data.sym;
                {
                    __auto_type name = sym.name;
                    __auto_type _mv_357 = context_ctx_lookup_var(ctx, name);
                    if (_mv_357.has_value) {
                        __auto_type var_entry = _mv_357.value;
                        {
                            __auto_type slop_type = var_entry.slop_type;
                            if (string_len(slop_type) > 0) {
                                {
                                    __auto_type resolved_type = expr_resolve_type_alias(ctx, slop_type);
                                    __auto_type key_slop_type = expr_extract_map_key_from_slop_type(arena, resolved_type);
                                    if (string_len(key_slop_type) > 0) {
                                        return expr_slop_value_type_to_c_type(ctx, key_slop_type);
                                    } else {
                                        {
                                            __auto_type elem_slop_type = expr_extract_set_elem_from_slop_type(arena, resolved_type);
                                            if (string_len(elem_slop_type) > 0) {
                                                return expr_slop_value_type_to_c_type(ctx, elem_slop_type);
                                            } else {
                                                return SLOP_STR("");
                                            }
                                        }
                                    }
                                }
                            } else {
                                return SLOP_STR("");
                            }
                        }
                    } else if (!_mv_357.has_value) {
                        return SLOP_STR("");
                    }
                    SLOP_UNREACHABLE();
                }
            }
            default: {
                return expr_infer_map_key_c_type_from_slop_type(ctx, expr_infer_expr_slop_type(ctx, map_expr));
            }
        }
    }
}

uint8_t expr_is_set_type(slop_string slop_type) {
    return (std_strlib_starts_with(slop_type, SLOP_STR("(Set ")) || std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Set ")));
}

uint8_t expr_is_map_type(slop_string slop_type) {
    return (std_strlib_starts_with(slop_type, SLOP_STR("(Map ")) || std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Map ")));
}

slop_string expr_extract_set_elem_from_slop_type(slop_arena* arena, slop_string raw_slop_type) {
    {
        __auto_type slop_type = ctype_unwrap_ptr_container_type(arena, raw_slop_type);
        {
            __auto_type len = string_len(slop_type);
            if (len < 7) {
                return SLOP_STR("");
            } else {
                if (!(std_strlib_starts_with(slop_type, SLOP_STR("(Set ")))) {
                    return SLOP_STR("");
                } else {
                    {
                        __auto_type elem_start = 5;
                        __auto_type elem_len = ((len - 1) - elem_start);
                        if (elem_len > 0) {
                            return std_strlib_substring(arena, slop_type, ((int64_t)(SLOP_RANGE(int64_t, elem_start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2235:61"))), ((int64_t)(SLOP_RANGE(int64_t, elem_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2235:90"))));
                        } else {
                            return SLOP_STR("");
                        }
                    }
                }
            }
        }
    }
}

slop_string expr_infer_set_elem_c_type(context_TranspileContext* ctx, types_SExpr* set_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((set_expr != NULL)), "(!= set-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_358 = (*set_expr);
        switch (_mv_358.tag) {
            case types_SExpr_sym:
            {
                __auto_type sym = _mv_358.data.sym;
                {
                    __auto_type name = sym.name;
                    __auto_type _mv_359 = context_ctx_lookup_var(ctx, name);
                    if (_mv_359.has_value) {
                        __auto_type var_entry = _mv_359.value;
                        {
                            __auto_type slop_type = var_entry.slop_type;
                            if (string_len(slop_type) > 0) {
                                {
                                    __auto_type resolved_type = expr_resolve_type_alias(ctx, slop_type);
                                    __auto_type elem_slop_type = expr_extract_set_elem_from_slop_type(arena, resolved_type);
                                    if (string_len(elem_slop_type) > 0) {
                                        return expr_slop_value_type_to_c_type(ctx, elem_slop_type);
                                    } else {
                                        return SLOP_STR("");
                                    }
                                }
                            } else {
                                return SLOP_STR("");
                            }
                        }
                    } else if (!_mv_359.has_value) {
                        return SLOP_STR("");
                    }
                    SLOP_UNREACHABLE();
                }
            }
            default: {
                return expr_infer_set_elem_c_type_from_slop_type(ctx, expr_infer_expr_slop_type(ctx, set_expr));
            }
        }
    }
}

slop_string expr_compound_slop_type_to_id(slop_arena* arena, slop_string slop_type) {
    if (std_strlib_starts_with(slop_type, SLOP_STR("(Set "))) {
        {
            __auto_type inner = expr_extract_set_elem_from_slop_type(arena, slop_type);
            if (string_len(inner) > 0) {
                return string_concat(arena, SLOP_STR("set_"), expr_slop_value_type_to_option_id(arena, inner));
            } else {
                return ctype_to_c_name(arena, slop_type);
            }
        }
    } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Map "))) {
        {
            __auto_type key_type = expr_extract_map_key_from_slop_type(arena, slop_type);
            __auto_type val_type = expr_extract_map_value_from_slop_type(arena, slop_type);
            if ((string_len(key_type) > 0) && (string_len(val_type) > 0)) {
                return string_concat(arena, SLOP_STR("map_"), string_concat(arena, expr_slop_value_type_to_option_id(arena, key_type), string_concat(arena, SLOP_STR("_"), expr_slop_value_type_to_option_id(arena, val_type))));
            } else {
                return ctype_to_c_name(arena, slop_type);
            }
        }
    } else if (std_strlib_starts_with(slop_type, SLOP_STR("(List "))) {
        {
            __auto_type len = string_len(slop_type);
            if (len < 8) {
                return ctype_to_c_name(arena, slop_type);
            } else {
                {
                    __auto_type inner_start = 6;
                    __auto_type inner_len = ((len - 1) - inner_start);
                    if (inner_len > 0) {
                        {
                            __auto_type inner = std_strlib_substring(arena, slop_type, ((int64_t)(SLOP_RANGE(int64_t, inner_start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2293:74"))), ((int64_t)(SLOP_RANGE(int64_t, inner_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2293:104"))));
                            return string_concat(arena, SLOP_STR("list_"), expr_slop_value_type_to_option_id(arena, inner));
                        }
                    } else {
                        return ctype_to_c_name(arena, slop_type);
                    }
                }
            }
        }
    } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Option "))) {
        {
            __auto_type len = string_len(slop_type);
            if (len < 10) {
                return ctype_to_c_name(arena, slop_type);
            } else {
                {
                    __auto_type inner_start = 8;
                    __auto_type inner_len = ((len - 1) - inner_start);
                    if (inner_len > 0) {
                        {
                            __auto_type inner = std_strlib_substring(arena, slop_type, ((int64_t)(SLOP_RANGE(int64_t, inner_start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2304:74"))), ((int64_t)(SLOP_RANGE(int64_t, inner_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2304:104"))));
                            return string_concat(arena, SLOP_STR("option_"), expr_slop_value_type_to_option_id(arena, inner));
                        }
                    } else {
                        return ctype_to_c_name(arena, slop_type);
                    }
                }
            }
        }
    } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Ptr "))) {
        {
            __auto_type len = string_len(slop_type);
            if (len < 7) {
                return ctype_to_c_name(arena, slop_type);
            } else {
                {
                    __auto_type inner_start = 5;
                    __auto_type inner_len = ((len - 1) - inner_start);
                    if (inner_len > 0) {
                        {
                            __auto_type inner = std_strlib_substring(arena, slop_type, ((int64_t)(SLOP_RANGE(int64_t, inner_start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2315:74"))), ((int64_t)(SLOP_RANGE(int64_t, inner_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2315:104"))));
                            return string_concat(arena, expr_slop_value_type_to_option_id(arena, inner), SLOP_STR("_ptr"));
                        }
                    } else {
                        return ctype_to_c_name(arena, slop_type);
                    }
                }
            }
        }
    } else {
        return ctype_to_c_name(arena, slop_type);
    }
}

slop_string expr_slop_value_type_to_option_id(slop_arena* arena, slop_string slop_type) {
    if (string_eq(slop_type, SLOP_STR("Int"))) {
        return SLOP_STR("int");
    } else if (string_eq(slop_type, SLOP_STR("I8"))) {
        return SLOP_STR("int8_t");
    } else if (string_eq(slop_type, SLOP_STR("I16"))) {
        return SLOP_STR("int16_t");
    } else if (string_eq(slop_type, SLOP_STR("I32"))) {
        return SLOP_STR("int32_t");
    } else if (string_eq(slop_type, SLOP_STR("I64"))) {
        return SLOP_STR("int64_t");
    } else if (string_eq(slop_type, SLOP_STR("U8"))) {
        return SLOP_STR("uint8_t");
    } else if (string_eq(slop_type, SLOP_STR("U16"))) {
        return SLOP_STR("uint16_t");
    } else if (string_eq(slop_type, SLOP_STR("U32"))) {
        return SLOP_STR("uint32_t");
    } else if (string_eq(slop_type, SLOP_STR("U64"))) {
        return SLOP_STR("uint64_t");
    } else if (string_eq(slop_type, SLOP_STR("Char"))) {
        return SLOP_STR("char");
    } else if (string_eq(slop_type, SLOP_STR("Float"))) {
        return SLOP_STR("float");
    } else if (string_eq(slop_type, SLOP_STR("F32"))) {
        return SLOP_STR("float");
    } else if (string_eq(slop_type, SLOP_STR("F64"))) {
        return SLOP_STR("double");
    } else if (string_eq(slop_type, SLOP_STR("Bool"))) {
        return SLOP_STR("uint8_t");
    } else if (string_eq(slop_type, SLOP_STR("String"))) {
        return SLOP_STR("string");
    } else if (string_eq(slop_type, SLOP_STR("Bytes"))) {
        return SLOP_STR("bytes");
    } else if (std_strlib_starts_with(slop_type, SLOP_STR("("))) {
        return expr_compound_slop_type_to_id(arena, slop_type);
    } else {
        return ctype_to_c_name(arena, slop_type);
    }
}

slop_string expr_infer_map_value_slop_type(context_TranspileContext* ctx, types_SExpr* map_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((map_expr != NULL)), "(!= map-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type map_slop_type = ({ __auto_type _mv = (*map_expr); slop_string _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type sym = _mv.data.sym; _mr = ({ __auto_type _mv = context_ctx_lookup_var(ctx, sym.name); _mv.has_value ? ({ __auto_type var_entry = _mv.value; var_entry.slop_type; }) : (SLOP_STR("")); }); break; } default: { _mr = expr_infer_expr_slop_type(ctx, map_expr); break; }  } _mr; });
        if (string_len(map_slop_type) == 0) {
            return SLOP_STR("");
        } else {
            {
                __auto_type value_slop_type = expr_extract_map_value_from_slop_type(arena, expr_resolve_type_alias(ctx, map_slop_type));
                if (string_len(value_slop_type) == 0) {
                    return SLOP_STR("");
                } else {
                    return expr_resolve_type_alias(ctx, value_slop_type);
                }
            }
        }
    }
}

slop_string expr_map_value_c_type(context_TranspileContext* ctx, types_SExpr* map_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((map_expr != NULL)), "(!= map-expr nil)");
    {
        __auto_type value_slop_type = expr_infer_map_value_slop_type(ctx, map_expr);
        if (string_len(value_slop_type) == 0) {
            return SLOP_STR("");
        } else {
            return expr_slop_value_type_to_c_type(ctx, value_slop_type);
        }
    }
}

slop_string expr_infer_map_value_option_type(context_TranspileContext* ctx, types_SExpr* map_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((map_expr != NULL)), "(!= map-expr nil)");
    {
        __auto_type value_c = expr_map_value_c_type(ctx, map_expr);
        if (string_len(value_c) == 0) {
            return SLOP_STR("");
        } else {
            return context_ctx_str(ctx, SLOP_STR("slop_option_"), context_ctx_type_id(ctx, value_c));
        }
    }
}

slop_string expr_option_type_to_value_c_type(slop_arena* arena, slop_string option_type) {
    if (string_eq(option_type, SLOP_STR("slop_option_int"))) {
        return SLOP_STR("int64_t");
    } else if (string_eq(option_type, SLOP_STR("slop_option_string"))) {
        return SLOP_STR("slop_string");
    } else if (string_eq(option_type, SLOP_STR("slop_option_bool"))) {
        return SLOP_STR("uint8_t");
    } else if (string_eq(option_type, SLOP_STR("slop_option_float"))) {
        return SLOP_STR("double");
    } else if (string_eq(option_type, SLOP_STR("slop_option_f32"))) {
        return SLOP_STR("float");
    } else if (string_eq(option_type, SLOP_STR("slop_option_char"))) {
        return SLOP_STR("char");
    } else if (string_eq(option_type, SLOP_STR("slop_option_u8"))) {
        return SLOP_STR("uint8_t");
    } else if (string_eq(option_type, SLOP_STR("slop_option_ptr"))) {
        return SLOP_STR("void*");
    } else if (std_strlib_starts_with(option_type, SLOP_STR("slop_option_"))) {
        {
            __auto_type extracted = expr_substring_after_prefix(arena, option_type, SLOP_STR("slop_option_"));
            if (std_strlib_starts_with(extracted, SLOP_STR("set_"))) {
                return SLOP_STR("slop_map*");
            } else if (std_strlib_ends_with(extracted, SLOP_STR("_ptr"))) {
                {
                    __auto_type base_len = (((int64_t)(string_len(extracted))) - 4);
                    return string_concat(arena, std_strlib_substring(arena, extracted, 0, ((int64_t)(SLOP_RANGE(int64_t, base_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2421:84")))), SLOP_STR("*"));
                }
            } else {
                return extracted;
            }
        }
    } else {
        return SLOP_STR("void");
    }
}

slop_string expr_infer_option_inner_slop_type(context_TranspileContext* ctx, types_SExpr* scrutinee) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((scrutinee != NULL)), "(!= scrutinee nil)");
    {
        __auto_type arena = (*ctx).arena;
        {
            __auto_type expr_type = expr_infer_expr_slop_type(ctx, scrutinee);
            {
                __auto_type resolved = (((string_len(expr_type) > 0)) ? expr_resolve_type_alias(ctx, expr_type) : SLOP_STR(""));
                if (std_strlib_starts_with(resolved, SLOP_STR("(Option "))) {
                    {
                        __auto_type len = string_len(resolved);
                        if (len > 9) {
                            {
                                __auto_type inner_len = ((((int64_t)(len)) - 8) - 1);
                                if (inner_len > 0) {
                                    return std_strlib_substring(arena, resolved, 8, ((int64_t)(SLOP_RANGE(int64_t, inner_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2441:66"))));
                                } else {
                                    return SLOP_STR("");
                                }
                            }
                        } else {
                            return SLOP_STR("");
                        }
                    }
                } else {
                    __auto_type _mv_360 = (*scrutinee);
                    switch (_mv_360.tag) {
                        case types_SExpr_lst:
                        {
                            __auto_type lst = _mv_360.data.lst;
                            {
                                __auto_type items = lst.items;
                                __auto_type len = ((int64_t)((items).len));
                                if (len < 2) {
                                    return SLOP_STR("");
                                } else {
                                    __auto_type _mv_361 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_361.has_value) {
                                        __auto_type head_expr = _mv_361.value;
                                        __auto_type _mv_362 = (*head_expr);
                                        switch (_mv_362.tag) {
                                            case types_SExpr_sym:
                                            {
                                                __auto_type sym = _mv_362.data.sym;
                                                {
                                                    __auto_type op = sym.name;
                                                    if (string_eq(op, SLOP_STR("map-get"))) {
                                                        if (len < 2) {
                                                            return SLOP_STR("");
                                                        } else {
                                                            __auto_type _mv_363 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                            if (_mv_363.has_value) {
                                                                __auto_type map_expr = _mv_363.value;
                                                                __auto_type _mv_364 = (*map_expr);
                                                                switch (_mv_364.tag) {
                                                                    case types_SExpr_sym:
                                                                    {
                                                                        __auto_type map_sym = _mv_364.data.sym;
                                                                        {
                                                                            __auto_type map_name = map_sym.name;
                                                                            __auto_type _mv_365 = context_ctx_lookup_var(ctx, map_name);
                                                                            if (_mv_365.has_value) {
                                                                                __auto_type var_entry = _mv_365.value;
                                                                                {
                                                                                    __auto_type slop_type = var_entry.slop_type;
                                                                                    if (string_len(slop_type) > 0) {
                                                                                        {
                                                                                            __auto_type resolved_type = expr_resolve_type_alias(ctx, slop_type);
                                                                                            {
                                                                                                __auto_type value_type = expr_extract_map_value_from_slop_type(arena, resolved_type);
                                                                                                return expr_resolve_type_alias(ctx, value_type);
                                                                                            }
                                                                                        }
                                                                                    } else {
                                                                                        return SLOP_STR("");
                                                                                    }
                                                                                }
                                                                            } else if (!_mv_365.has_value) {
                                                                                return SLOP_STR("");
                                                                            }
                                                                            SLOP_UNREACHABLE();
                                                                        }
                                                                    }
                                                                    default: {
                                                                        return expr_extract_map_value_from_inferred(ctx, map_expr);
                                                                    }
                                                                }
                                                            } else if (!_mv_363.has_value) {
                                                                return SLOP_STR("");
                                                            }
                                                            SLOP_UNREACHABLE();
                                                        }
                                                    } else if (string_eq(op, SLOP_STR("list-get"))) {
                                                        if (len < 2) {
                                                            return SLOP_STR("");
                                                        } else {
                                                            __auto_type _mv_366 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                            if (_mv_366.has_value) {
                                                                __auto_type list_expr = _mv_366.value;
                                                                __auto_type _mv_367 = (*list_expr);
                                                                switch (_mv_367.tag) {
                                                                    case types_SExpr_sym:
                                                                    {
                                                                        __auto_type list_sym = _mv_367.data.sym;
                                                                        {
                                                                            __auto_type list_name = list_sym.name;
                                                                            __auto_type _mv_368 = context_ctx_lookup_var(ctx, list_name);
                                                                            if (_mv_368.has_value) {
                                                                                __auto_type var_entry = _mv_368.value;
                                                                                {
                                                                                    __auto_type slop_type = var_entry.slop_type;
                                                                                    if (std_strlib_starts_with(slop_type, SLOP_STR("(List "))) {
                                                                                        {
                                                                                            __auto_type elem_len = ((string_len(slop_type) - 6) - 1);
                                                                                            if (elem_len > 0) {
                                                                                                return std_strlib_substring(arena, slop_type, 6, ((int64_t)(SLOP_RANGE(int64_t, elem_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2490:105"))));
                                                                                            } else {
                                                                                                return SLOP_STR("");
                                                                                            }
                                                                                        }
                                                                                    } else {
                                                                                        return SLOP_STR("");
                                                                                    }
                                                                                }
                                                                            } else if (!_mv_368.has_value) {
                                                                                return SLOP_STR("");
                                                                            }
                                                                            SLOP_UNREACHABLE();
                                                                        }
                                                                    }
                                                                    default: {
                                                                        return expr_extract_list_elem_from_inferred(ctx, list_expr);
                                                                    }
                                                                }
                                                            } else if (!_mv_366.has_value) {
                                                                return SLOP_STR("");
                                                            }
                                                            SLOP_UNREACHABLE();
                                                        }
                                                    } else {
                                                        return SLOP_STR("");
                                                    }
                                                }
                                            }
                                            default: {
                                                return SLOP_STR("");
                                            }
                                        }
                                    } else if (!_mv_361.has_value) {
                                        return SLOP_STR("");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            }
                        }
                        default: {
                            return SLOP_STR("");
                        }
                    }
                }
            }
        }
    }
}

slop_string expr_fix_ternary_none(context_TranspileContext* ctx, types_SExpr* other_expr, slop_string other_branch, slop_string this_branch) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (string_eq(this_branch, SLOP_STR("none")) && std_strlib_starts_with(other_branch, SLOP_STR("(slop_option_"))) {
        {
            __auto_type arena = (*ctx).arena;
            __auto_type _mv_369 = expr_extract_option_type(arena, other_branch);
            if (_mv_369.has_value) {
                __auto_type opt_type = _mv_369.value;
                return context_ctx_str3(ctx, SLOP_STR("("), opt_type, SLOP_STR("){.has_value = false}"));
            } else if (!_mv_369.has_value) {
                return this_branch;
            }
            SLOP_UNREACHABLE();
        }
    } else {
        if (string_eq(this_branch, SLOP_STR("none"))) {
            {
                __auto_type inferred = expr_infer_expr_c_type(ctx, other_expr);
                if (std_strlib_starts_with(inferred, SLOP_STR("slop_option_"))) {
                    return context_ctx_str3(ctx, SLOP_STR("("), inferred, SLOP_STR("){.has_value = false}"));
                } else {
                    return this_branch;
                }
            }
        } else {
            return this_branch;
        }
    }
}

slop_option_string expr_extract_option_type(slop_arena* arena, slop_string s) {
    if (string_len(s) < 15) {
        return (slop_option_string){.has_value = false};
    } else {
        {
            int64_t i = 1;
            __auto_type len = string_len(s);
            uint8_t found_brace = 0;
            int64_t end_idx = 0;
            while ((i < len) && !(found_brace)) {
                if (std_strlib_char_at(s, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2540:47")))) == 123) {
                    found_brace = 1;
                    end_idx = (i - 2);
                } else {
                    i = (i + 1);
                }
            }
            if (found_brace) {
                return (slop_option_string){.has_value = 1, .value = std_strlib_substring(arena, s, 1, ((int64_t)(SLOP_RANGE(int64_t, end_idx, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:2546:55"))))};
            } else {
                return (slop_option_string){.has_value = false};
            }
        }
    }
}

slop_string expr_transpile_array_index(context_TranspileContext* ctx, types_SExpr* arr_expr, slop_string arr_c, slop_string idx_c) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((arr_expr != NULL)), "(!= arr-expr nil)");
    __auto_type _mv_370 = (*arr_expr);
    switch (_mv_370.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_370.data.sym;
            {
                __auto_type name = sym.name;
                __auto_type _mv_371 = context_ctx_lookup_var(ctx, name);
                if (_mv_371.has_value) {
                    __auto_type var_entry = _mv_371.value;
                    {
                        __auto_type c_type = var_entry.c_type;
                        if ((string_eq(c_type, SLOP_STR("slop_string"))) || (string_eq(c_type, SLOP_STR("string"))) || (std_strlib_starts_with(c_type, SLOP_STR("slop_list_")))) {
                            return context_ctx_str5(ctx, SLOP_STR("("), arr_c, SLOP_STR(").data["), idx_c, SLOP_STR("]"));
                        } else {
                            return context_ctx_str4(ctx, arr_c, SLOP_STR("["), idx_c, SLOP_STR("]"));
                        }
                    }
                } else if (!_mv_371.has_value) {
                    return context_ctx_str4(ctx, arr_c, SLOP_STR("["), idx_c, SLOP_STR("]"));
                }
                SLOP_UNREACHABLE();
            }
        }
        default: {
            return context_ctx_str4(ctx, arr_c, SLOP_STR("["), idx_c, SLOP_STR("]"));
        }
    }
}

uint8_t expr_is_pointer_step(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (expr_is_pointer_expr(ctx, expr) || ({ __auto_type _mv = ctype_get_node_resolved_type(expr); _mv.has_value ? ({ __auto_type t = _mv.value; (types_resolved_type_is_pointer(t) || string_eq((*t).c_name, SLOP_STR("slop_map*"))); }) : (0); }));
}

expr_CMutPath expr_c_mutation_path(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type no_root = (expr_CMutPath){SLOP_STR(""), 0, 0, 0};
        __auto_type _mv_372 = (*expr);
        switch (_mv_372.tag) {
            case types_SExpr_sym:
            {
                __auto_type s = _mv_372.data.sym;
                {
                    __auto_type name = s.name;
                    __auto_type _mv_373 = context_ctx_lookup_var(ctx, name);
                    if (_mv_373.has_value) {
                        __auto_type _ = _mv_373.value;
                        return (expr_CMutPath){name, 1, 0, 0};
                    } else if (!_mv_373.has_value) {
                        __auto_type _mv_374 = std_strlib_index_of(name, SLOP_STR("."));
                        if (_mv_374.has_value) {
                            __auto_type idx = _mv_374.value;
                            if (idx > 0) {
                                {
                                    __auto_type prefix = std_strlib_substring((*ctx).arena, name, 0, idx);
                                    __auto_type _mv_375 = context_ctx_lookup_var(ctx, prefix);
                                    if (_mv_375.has_value) {
                                        __auto_type entry = _mv_375.value;
                                        return (expr_CMutPath){prefix, 1, 1, (entry.is_pointer || std_strlib_ends_with(entry.c_type, SLOP_STR("*")))};
                                    } else if (!_mv_375.has_value) {
                                        return no_root;
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            } else {
                                return no_root;
                            }
                        } else if (!_mv_374.has_value) {
                            return no_root;
                        }
                        SLOP_UNREACHABLE();
                    }
                    SLOP_UNREACHABLE();
                }
            }
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_372.data.lst;
                {
                    __auto_type items = lst.items;
                    __auto_type len = ((int64_t)((items).len));
                    __auto_type _mv_376 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_376.has_value) {
                        __auto_type head = _mv_376.value;
                        __auto_type _mv_377 = (*head);
                        switch (_mv_377.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type hs = _mv_377.data.sym;
                                if (string_eq(hs.name, SLOP_STR(".")) && (len >= 3)) {
                                    __auto_type _mv_378 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_378.has_value) {
                                        __auto_type base = _mv_378.value;
                                        return expr_c_mutation_path_field(ctx, expr_c_mutation_path(ctx, base), base);
                                    } else if (!_mv_378.has_value) {
                                        return no_root;
                                    }
                                    SLOP_UNREACHABLE();
                                } else if ((string_eq(hs.name, SLOP_STR("deref")) || string_eq(hs.name, SLOP_STR("@"))) && (len >= 2)) {
                                    __auto_type _mv_379 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_379.has_value) {
                                        __auto_type base = _mv_379.value;
                                        {
                                            __auto_type inner = expr_c_mutation_path(ctx, base);
                                            return (expr_CMutPath){inner.root, inner.has_root, (inner.depth + 1), 1};
                                        }
                                    } else if (!_mv_379.has_value) {
                                        return no_root;
                                    }
                                    SLOP_UNREACHABLE();
                                } else {
                                    return no_root;
                                }
                            }
                            default: {
                                return no_root;
                            }
                        }
                    } else if (!_mv_376.has_value) {
                        return no_root;
                    }
                    SLOP_UNREACHABLE();
                }
            }
            default: {
                return no_root;
            }
        }
    }
}

expr_CMutPath expr_c_mutation_path_field(context_TranspileContext* ctx, expr_CMutPath base, types_SExpr* base_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (expr_CMutPath){base.root, base.has_root, (base.depth + 1), (base.through || expr_is_pointer_step(ctx, base_expr))};
}

uint8_t expr_c_mutation_forbidden(context_VarEntry entry, expr_CMutPath path, types_MutationKind kind) {
    return ((!(entry.is_mutable)) && (!(path.through)) && ((((entry.origin == types_BindingOrigin_origin_param)) ? (((path.depth != 0)) || ((kind == types_MutationKind_mut_assign)) || (std_strlib_starts_with(entry.c_type, SLOP_STR("slop_list_")))) : ((kind == types_MutationKind_mut_assign) ? 1 : ((kind == types_MutationKind_mut_field) ? expr_is_known_value_c_type(entry.c_type) : ((entry.origin == types_BindingOrigin_origin_bound) ? (((path.depth == 0)) ? (std_strlib_starts_with(entry.c_type, SLOP_STR("slop_list_")) || std_strlib_starts_with(entry.slop_type, SLOP_STR("(List "))) : (((string_len(entry.slop_type) > 0)) && (!(std_strlib_starts_with(entry.slop_type, SLOP_STR("(Ptr ")))) && (!(entry.is_pointer)) && (!(std_strlib_ends_with(entry.c_type, SLOP_STR("*")))))) : 0))))));
}

uint8_t expr_is_known_value_c_type(slop_string c_type) {
    return (((string_len(c_type) > 0)) && (!(std_strlib_ends_with(c_type, SLOP_STR("*")))) && (!(string_eq(c_type, SLOP_STR("auto")))) && (!(string_eq(c_type, SLOP_STR("__auto_type")))));
}

uint8_t expr_check_c_mutation(context_TranspileContext* ctx, types_SExpr* target, expr_CMutPath path, types_MutationKind kind) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (!(path.has_root)) {
        return 1;
    } else {
        __auto_type _mv_380 = context_ctx_lookup_var(ctx, path.root);
        if (_mv_380.has_value) {
            __auto_type entry = _mv_380.value;
            if (expr_c_mutation_forbidden(entry, path, kind)) {
                context_ctx_add_error_at(ctx, types_mutation_error_message((*ctx).arena, kind, entry.origin, path.root, (path.depth > 0)), context_ctx_sexpr_line(target), context_ctx_sexpr_col(target));
                return 0;
            } else {
                return 1;
            }
        } else if (!_mv_380.has_value) {
            return 1;
        }
        SLOP_UNREACHABLE();
    }
}

uint8_t expr_check_set_target_c(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_381 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_381.has_value) {
        __auto_type target = _mv_381.value;
        if (len >= 4) {
            return expr_check_c_mutation(ctx, target, expr_c_mutation_path_field(ctx, expr_c_mutation_path(ctx, target), target), types_MutationKind_mut_field);
        } else {
            {
                __auto_type path = expr_c_mutation_path(ctx, target);
                return expr_check_c_mutation(ctx, target, path, (((path.depth == 0)) ? types_MutationKind_mut_assign : types_MutationKind_mut_field));
            }
        }
    } else if (!_mv_381.has_value) {
        return 1;
    }
    SLOP_UNREACHABLE();
}

uint8_t expr_is_pointer_expr(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_382 = (*expr);
    switch (_mv_382.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_382.data.sym;
            {
                __auto_type name = sym.name;
                __auto_type _mv_383 = context_ctx_lookup_var(ctx, name);
                if (_mv_383.has_value) {
                    __auto_type var_entry = _mv_383.value;
                    return (var_entry.is_pointer || ({ __auto_type c_type = var_entry.c_type; std_strlib_ends_with(c_type, SLOP_STR("*")); }));
                } else if (!_mv_383.has_value) {
                    return 0;
                }
                SLOP_UNREACHABLE();
            }
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_382.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) >= 1) {
                    __auto_type _mv_384 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_384.has_value) {
                        __auto_type head_ptr = _mv_384.value;
                        __auto_type _mv_385 = (*head_ptr);
                        switch (_mv_385.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type head_sym = _mv_385.data.sym;
                                {
                                    __auto_type op = head_sym.name;
                                    if (string_eq(op, SLOP_STR("deref"))) {
                                        return 0;
                                    } else if (string_eq(op, SLOP_STR("addr"))) {
                                        return 1;
                                    } else if (string_eq(op, SLOP_STR("arena-alloc"))) {
                                        return 1;
                                    } else if (string_eq(op, SLOP_STR("cast")) && (((int64_t)((items).len)) >= 2)) {
                                        __auto_type _mv_386 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_386.has_value) {
                                            __auto_type type_expr = _mv_386.value;
                                            return expr_is_pointer_type_expr(type_expr);
                                        } else if (!_mv_386.has_value) {
                                            return 0;
                                        }
                                        SLOP_UNREACHABLE();
                                    } else if (string_eq(op, SLOP_STR(".")) && (((int64_t)((items).len)) >= 3)) {
                                        __auto_type _mv_387 = ctype_get_node_resolved_type(expr);
                                        if (_mv_387.has_value) {
                                            __auto_type t = _mv_387.value;
                                            return types_resolved_type_is_pointer(t);
                                        } else if (!_mv_387.has_value) {
                                            return 0;
                                        }
                                        SLOP_UNREACHABLE();
                                    } else {
                                        __auto_type _mv_388 = context_ctx_lookup_var(ctx, op);
                                        if (_mv_388.has_value) {
                                            __auto_type _ = _mv_388.value;
                                            return 0;
                                        } else if (!_mv_388.has_value) {
                                            __auto_type _mv_389 = context_ctx_lookup_func(ctx, op);
                                            if (_mv_389.has_value) {
                                                __auto_type entry = _mv_389.value;
                                                return entry.returns_pointer;
                                            } else if (!_mv_389.has_value) {
                                                return 0;
                                            }
                                            SLOP_UNREACHABLE();
                                        }
                                        SLOP_UNREACHABLE();
                                    }
                                }
                            }
                            default: {
                                return 0;
                            }
                        }
                    } else if (!_mv_384.has_value) {
                        return 0;
                    }
                    SLOP_UNREACHABLE();
                } else {
                    return 0;
                }
            }
        }
        default: {
            return 0;
        }
    }
}

slop_string expr_extract_sizeof_type(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_390 = (*expr);
        switch (_mv_390.tag) {
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_390.data.lst;
                {
                    __auto_type items = lst.items;
                    __auto_type len = ((int64_t)((items).len));
                    if (len >= 2) {
                        __auto_type _mv_391 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_391.has_value) {
                            __auto_type head_ptr = _mv_391.value;
                            __auto_type _mv_392 = (*head_ptr);
                            switch (_mv_392.tag) {
                                case types_SExpr_sym:
                                {
                                    __auto_type head_sym = _mv_392.data.sym;
                                    {
                                        __auto_type op = head_sym.name;
                                        if (string_eq(op, SLOP_STR("sizeof"))) {
                                            __auto_type _mv_393 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_393.has_value) {
                                                __auto_type type_expr = _mv_393.value;
                                                return context_to_c_type_prefixed(ctx, type_expr);
                                            } else if (!_mv_393.has_value) {
                                                return SLOP_STR("uint8_t");
                                            }
                                            SLOP_UNREACHABLE();
                                        } else if (string_eq(op, SLOP_STR("*")) || (string_eq(op, SLOP_STR("+")) || (string_eq(op, SLOP_STR("-")) || string_eq(op, SLOP_STR("/"))))) {
                                            {
                                                int64_t i = 1;
                                                __auto_type found = SLOP_STR("uint8_t");
                                                while (i < len) {
                                                    __auto_type _mv_394 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_394.has_value) {
                                                        __auto_type arg_expr = _mv_394.value;
                                                        {
                                                            __auto_type result = expr_extract_sizeof_type(ctx, arg_expr);
                                                            if (!(string_eq(result, SLOP_STR("uint8_t")))) {
                                                                found = result;
                                                            }
                                                        }
                                                    } else if (!_mv_394.has_value) {
                                                    }
                                                    i = (i + 1);
                                                }
                                                return found;
                                            }
                                        } else {
                                            return SLOP_STR("uint8_t");
                                        }
                                    }
                                }
                                default: {
                                    return SLOP_STR("uint8_t");
                                }
                            }
                        } else if (!_mv_391.has_value) {
                            return SLOP_STR("uint8_t");
                        }
                        SLOP_UNREACHABLE();
                    } else {
                        return SLOP_STR("uint8_t");
                    }
                }
            }
            default: {
                return SLOP_STR("uint8_t");
            }
        }
    }
}

slop_string expr_transpile_bit_not(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (((int64_t)((items).len)) != 2) {
        context_ctx_add_error_at(ctx, SLOP_STR("bit-not needs exactly one operand"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
    }
    __auto_type _mv_395 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_395.has_value) {
        __auto_type arg = _mv_395.value;
        return context_ctx_str3(ctx, SLOP_STR("(~("), expr_transpile_expr(ctx, arg), SLOP_STR("))"));
    } else if (!_mv_395.has_value) {
        return SLOP_STR("0");
    }
    SLOP_UNREACHABLE();
}

slop_string expr_transpile_expr(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    context_ctx_set_pos(ctx, expr);
    __auto_type _mv_396 = (*expr);
    switch (_mv_396.tag) {
        case types_SExpr_num:
        {
            __auto_type _ = _mv_396.data.num;
            return expr_transpile_literal(ctx, expr);
        }
        case types_SExpr_str:
        {
            __auto_type _ = _mv_396.data.str;
            return expr_transpile_literal(ctx, expr);
        }
        case types_SExpr_sym:
        {
            __auto_type _ = _mv_396.data.sym;
            return expr_transpile_literal(ctx, expr);
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_396.data.lst;
            return expr_transpile_list_expr(ctx, lst.items);
        }
    }
    SLOP_UNREACHABLE();
}

slop_string expr_transpile_list_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        __auto_type arena = (*ctx).arena;
        if (len < 1) {
            context_ctx_add_error_at(ctx, SLOP_STR("empty list"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("0");
        } else {
            __auto_type _mv_397 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_397.has_value) {
                __auto_type head_expr = _mv_397.value;
                __auto_type _mv_398 = (*head_expr);
                switch (_mv_398.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type head_sym = _mv_398.data.sym;
                        {
                            __auto_type op = head_sym.name;
                            if (expr_is_binop(op) && (len < 3)) {
                                context_ctx_add_error_at(ctx, SLOP_STR("binary operator needs at least 2 operands"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                return SLOP_STR("0");
                            } else if (expr_is_binop(op) && (len >= 3)) {
                                if (len > 3) {
                                    return expr_transpile_variadic_binop(ctx, op, items, 1);
                                } else {
                                    __auto_type _mv_399 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_399.has_value) {
                                        __auto_type left = _mv_399.value;
                                        __auto_type _mv_400 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_400.has_value) {
                                            __auto_type right = _mv_400.value;
                                            {
                                                __auto_type left_c = expr_transpile_expr(ctx, left);
                                                __auto_type right_c = expr_transpile_expr(ctx, right);
                                                return expr_transpile_binop(ctx, op, left_c, right_c);
                                            }
                                        } else if (!_mv_400.has_value) {
                                            context_ctx_add_error_at(ctx, SLOP_STR("missing right operand"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                            return SLOP_STR("0");
                                        }
                                        SLOP_UNREACHABLE();
                                    } else if (!_mv_399.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing left operand"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            } else if (expr_is_comparison_op(op) && (len < 3)) {
                                context_ctx_add_error_at(ctx, SLOP_STR("comparison operator needs 2 operands"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                return SLOP_STR("0");
                            } else if (expr_is_comparison_op(op) && (len >= 3)) {
                                if (len > 3) {
                                    __auto_type _mv_401 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_401.has_value) {
                                        __auto_type extra = _mv_401.value;
                                        context_ctx_add_error_at(ctx, types_comparison_operand_count_message((*ctx).arena, op, (len - 1)), context_ctx_sexpr_line(extra), context_ctx_sexpr_col(extra));
                                    } else if (!_mv_401.has_value) {
                                    }
                                }
                                __auto_type _mv_402 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_402.has_value) {
                                    __auto_type left = _mv_402.value;
                                    __auto_type _mv_403 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_403.has_value) {
                                        __auto_type right = _mv_403.value;
                                        {
                                            __auto_type left_c = expr_transpile_expr(ctx, left);
                                            __auto_type right_c = expr_transpile_expr(ctx, right);
                                            __auto_type left_type = expr_infer_expr_c_type(ctx, left);
                                            __auto_type is_eq_op = expr_is_equality_op(op);
                                            if (is_eq_op && string_eq(left_type, SLOP_STR("slop_string"))) {
                                                if (string_eq(op, SLOP_STR("!="))) {
                                                    return context_ctx_str5(ctx, SLOP_STR("(!slop_string_eq("), left_c, SLOP_STR(", "), right_c, SLOP_STR("))"));
                                                } else {
                                                    return context_ctx_str5(ctx, SLOP_STR("slop_string_eq("), left_c, SLOP_STR(", "), right_c, SLOP_STR(")"));
                                                }
                                            } else if (is_eq_op && expr_is_aggregate_c_type(ctx, left_type)) {
                                                return expr_transpile_aggregate_eq(ctx, op, left_c, right_c, left_type, left);
                                            } else if (is_eq_op && ctype_is_container_c_type(left_type)) {
                                                context_ctx_add_error_at(ctx, context_ctx_str5(ctx, SLOP_STR("'"), op, SLOP_STR("' is not defined on '"), left_type, SLOP_STR("' - match on the variants or compare fields")), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                                return SLOP_STR("0");
                                            } else {
                                                return expr_transpile_binop(ctx, op, left_c, right_c);
                                            }
                                        }
                                    } else if (!_mv_403.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing right operand"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_402.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing left operand"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("not")) && (len < 2)) {
                                context_ctx_add_error_at(ctx, SLOP_STR("not needs an argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                return SLOP_STR("0");
                            } else if (string_eq(op, SLOP_STR("not")) && (len >= 2)) {
                                __auto_type _mv_404 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_404.has_value) {
                                    __auto_type arg = _mv_404.value;
                                    return context_ctx_str3(ctx, SLOP_STR("!("), expr_transpile_expr(ctx, arg), SLOP_STR(")"));
                                } else if (!_mv_404.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("if")) && (len < 4)) {
                                context_ctx_add_error_at(ctx, SLOP_STR("if expression needs condition, then, and else branches"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                return SLOP_STR("0");
                            } else if (string_eq(op, SLOP_STR("if")) && (len >= 4)) {
                                expr_check_if_operands(ctx, items);
                                __auto_type _mv_405 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_405.has_value) {
                                    __auto_type cond_expr = _mv_405.value;
                                    __auto_type _mv_406 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_406.has_value) {
                                        __auto_type then_expr = _mv_406.value;
                                        __auto_type _mv_407 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_407.has_value) {
                                            __auto_type else_expr = _mv_407.value;
                                            {
                                                __auto_type cond_c = expr_transpile_expr(ctx, cond_expr);
                                                __auto_type then_c = expr_transpile_expr(ctx, then_expr);
                                                __auto_type else_c = expr_transpile_expr(ctx, else_expr);
                                                {
                                                    __auto_type final_else = expr_fix_ternary_none(ctx, then_expr, then_c, else_c);
                                                    __auto_type final_then = expr_fix_ternary_none(ctx, else_expr, else_c, then_c);
                                                    return context_ctx_str5(ctx, SLOP_STR("(("), cond_c, SLOP_STR(") ? "), context_ctx_str3(ctx, final_then, SLOP_STR(" : "), final_else), SLOP_STR(")"));
                                                }
                                            }
                                        } else if (!_mv_407.has_value) {
                                            context_ctx_add_error_at(ctx, SLOP_STR("missing else"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                            return SLOP_STR("0");
                                        }
                                        SLOP_UNREACHABLE();
                                    } else if (!_mv_406.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing then"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_405.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing condition"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if ((string_eq(op, SLOP_STR("let")) || string_eq(op, SLOP_STR("let*"))) && (len >= 3)) {
                                return expr_transpile_let_expr(ctx, items);
                            } else if (string_eq(op, SLOP_STR("while")) && (len >= 3)) {
                                return expr_transpile_while_expr(ctx, items);
                            } else if (string_eq(op, SLOP_STR("break")) || string_eq(op, SLOP_STR("continue"))) {
                                {
                                    __auto_type code = context_ctx_loop_exit(ctx, op);
                                    if (string_eq(code, SLOP_STR(""))) {
                                        context_ctx_add_error_at(ctx, context_ctx_str(ctx, op, SLOP_STR(" outside a loop")), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return op;
                                    } else if (string_eq(code, context_ctx_str(ctx, op, SLOP_STR(";")))) {
                                        return op;
                                    } else {
                                        return context_ctx_str3(ctx, SLOP_STR("{ "), code, SLOP_STR(" }"));
                                    }
                                }
                            } else if (std_strlib_starts_with(op, SLOP_STR("@")) && !(string_eq(op, SLOP_STR("@")))) {
                                return SLOP_STR("0");
                            } else if (string_eq(op, SLOP_STR("do")) && (len >= 1)) {
                                return expr_transpile_do_expr(ctx, items);
                            } else if (string_eq(op, SLOP_STR("when")) && (len >= 2)) {
                                return expr_transpile_when_expr(ctx, items);
                            } else if (string_eq(op, SLOP_STR("set!")) && (len >= 3)) {
                                return expr_transpile_set_expr(ctx, items);
                            } else if (string_eq(op, SLOP_STR("match")) && (len >= 3)) {
                                return expr_transpile_match_expr(ctx, items);
                            } else if (string_eq(op, SLOP_STR("deref")) && (len >= 2)) {
                                __auto_type _mv_408 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_408.has_value) {
                                    __auto_type arg = _mv_408.value;
                                    return context_ctx_str3(ctx, SLOP_STR("(*"), expr_transpile_expr(ctx, arg), SLOP_STR(")"));
                                } else if (!_mv_408.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR(".")) && (len >= 3)) {
                                __auto_type _mv_409 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_409.has_value) {
                                    __auto_type obj = _mv_409.value;
                                    __auto_type _mv_410 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_410.has_value) {
                                        __auto_type field_expr = _mv_410.value;
                                        __auto_type _mv_411 = (*field_expr);
                                        switch (_mv_411.tag) {
                                            case types_SExpr_sym:
                                            {
                                                __auto_type field_sym = _mv_411.data.sym;
                                                {
                                                    __auto_type obj_c = expr_transpile_expr(ctx, obj);
                                                    __auto_type field_c = ctype_to_c_name(arena, field_sym.name);
                                                    __auto_type is_ptr = expr_is_pointer_expr(ctx, obj);
                                                    if (is_ptr) {
                                                        return context_ctx_str3(ctx, obj_c, SLOP_STR("->"), field_c);
                                                    } else {
                                                        return context_ctx_str3(ctx, obj_c, SLOP_STR("."), field_c);
                                                    }
                                                }
                                            }
                                            default: {
                                                context_ctx_add_error_at(ctx, SLOP_STR("invalid field"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                                return SLOP_STR("0");
                                            }
                                        }
                                    } else if (!_mv_410.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing field"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_409.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing object"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("cast")) && (len >= 3)) {
                                __auto_type _mv_412 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_412.has_value) {
                                    __auto_type type_expr = _mv_412.value;
                                    __auto_type _mv_413 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_413.has_value) {
                                        __auto_type val_expr = _mv_413.value;
                                        {
                                            __auto_type val_c = expr_transpile_expr(ctx, val_expr);
                                            if (expr_is_fn_type_expr(type_expr)) {
                                                {
                                                    __auto_type fn_ptr_type = expr_fn_type_to_c_fn_ptr(ctx, type_expr);
                                                    return context_ctx_str(ctx, SLOP_STR("(("), context_ctx_str(ctx, fn_ptr_type, context_ctx_str(ctx, SLOP_STR(")("), context_ctx_str(ctx, val_c, SLOP_STR("))")))));
                                                }
                                            } else if (expr_is_ptr_void_type(type_expr) && expr_is_closure_typed_expr(ctx, val_expr)) {
                                                return context_ctx_str(ctx, SLOP_STR("((void*)("), context_ctx_str(ctx, val_c, SLOP_STR(".fn))")));
                                            } else {
                                                {
                                                    __auto_type c_type = context_to_c_type_prefixed(ctx, type_expr);
                                                    __auto_type is_ptr_cast = expr_is_pointer_type_expr(type_expr);
                                                    __auto_type is_str_literal = expr_is_string_literal(val_expr);
                                                    if (is_ptr_cast && is_str_literal) {
                                                        return context_ctx_str(ctx, SLOP_STR("(("), context_ctx_str(ctx, c_type, context_ctx_str(ctx, SLOP_STR(")("), context_ctx_str(ctx, val_c, SLOP_STR(".data))")))));
                                                    } else {
                                                        return context_ctx_str5(ctx, SLOP_STR("(("), c_type, SLOP_STR(")("), context_ctx_range_wrap(ctx, val_c, c_type, ctype_sexpr_to_type_string((*ctx).arena, type_expr), SLOP_STR("cast"), val_expr), SLOP_STR("))"));
                                                    }
                                                }
                                            }
                                        }
                                    } else if (!_mv_413.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing cast value"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_412.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing cast type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("c-inline")) && (len >= 2)) {
                                __auto_type _mv_414 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_414.has_value) {
                                    __auto_type str_expr = _mv_414.value;
                                    __auto_type _mv_415 = (*str_expr);
                                    switch (_mv_415.tag) {
                                        case types_SExpr_str:
                                        {
                                            __auto_type str = _mv_415.data.str;
                                            return str.value;
                                        }
                                        default: {
                                            context_ctx_add_error_at(ctx, SLOP_STR("c-inline requires string"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                            return SLOP_STR("");
                                        }
                                    }
                                } else if (!_mv_414.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing c-inline string"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("some")) && (len >= 2)) {
                                __auto_type _mv_416 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_416.has_value) {
                                    __auto_type val_expr = _mv_416.value;
                                    {
                                        __auto_type val_c = expr_transpile_expr(ctx, val_expr);
                                        __auto_type val_type = expr_infer_expr_c_type(ctx, val_expr);
                                        __auto_type option_type = (string_eq(val_type, SLOP_STR("__type_error__")) ? ({ context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Cannot infer Option type for value '"), val_c, SLOP_STR("'")), context_ctx_sexpr_line(val_expr), context_ctx_sexpr_col(val_expr)); SLOP_STR("__type_error__"); }) : (string_eq(val_type, SLOP_STR("slop_string")) ? SLOP_STR("slop_option_string") : (string_eq(val_type, SLOP_STR("int64_t")) ? SLOP_STR("slop_option_int") : (string_eq(val_type, SLOP_STR("double")) ? SLOP_STR("slop_option_float") : (string_eq(val_type, SLOP_STR("auto")) ? ({ context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Cannot infer Option type for value '"), val_c, SLOP_STR("' - type is 'auto'")), context_ctx_sexpr_line(val_expr), context_ctx_sexpr_col(val_expr)); SLOP_STR("__type_error__"); }) : expr_infer_option_type(ctx, val_expr))))));
                                        if (string_eq(option_type, SLOP_STR("__type_error__")) || std_strlib_starts_with(option_type, SLOP_STR("/*"))) {
                                            if (std_strlib_starts_with(option_type, SLOP_STR("/*"))) {
                                                context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Cannot infer Option type for value '"), val_c, SLOP_STR("'")), context_ctx_sexpr_line(val_expr), context_ctx_sexpr_col(val_expr));
                                            }
                                            return SLOP_STR("(slop_option_int){.has_value = 0}");
                                        } else {
                                            context_ctx_register_option_type(ctx, ((string_eq(expr_c_type_to_option_type_name(ctx, val_type), option_type)) ? val_type : expr_option_type_to_value_c_type(arena, option_type)), option_type);
                                            return context_ctx_str5(ctx, SLOP_STR("("), option_type, SLOP_STR("){.has_value = 1, .value = "), val_c, SLOP_STR("}"));
                                        }
                                    }
                                } else if (!_mv_416.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing some value"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("sizeof")) && (len >= 2)) {
                                __auto_type _mv_417 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_417.has_value) {
                                    __auto_type type_expr = _mv_417.value;
                                    {
                                        __auto_type c_type = context_to_c_type_prefixed(ctx, type_expr);
                                        return context_ctx_str3(ctx, SLOP_STR("sizeof("), c_type, SLOP_STR(")"));
                                    }
                                } else if (!_mv_417.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing sizeof type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("addr")) && (len >= 2)) {
                                __auto_type _mv_418 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_418.has_value) {
                                    __auto_type arg = _mv_418.value;
                                    return context_ctx_str3(ctx, SLOP_STR("(&"), expr_transpile_expr(ctx, arg), SLOP_STR(")"));
                                } else if (!_mv_418.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing addr argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("@")) && (len >= 3)) {
                                __auto_type _mv_419 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_419.has_value) {
                                    __auto_type arr_expr = _mv_419.value;
                                    __auto_type _mv_420 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_420.has_value) {
                                        __auto_type idx_expr = _mv_420.value;
                                        {
                                            __auto_type arr_c = expr_transpile_expr(ctx, arr_expr);
                                            __auto_type idx_c = expr_transpile_expr(ctx, idx_expr);
                                            return expr_transpile_array_index(ctx, arr_expr, arr_c, idx_c);
                                        }
                                    } else if (!_mv_420.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing index"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_419.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing array"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("arena-alloc")) && (len >= 3)) {
                                __auto_type _mv_421 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_421.has_value) {
                                    __auto_type arena_expr = _mv_421.value;
                                    __auto_type _mv_422 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_422.has_value) {
                                        __auto_type size_expr = _mv_422.value;
                                        {
                                            __auto_type arena_c = expr_transpile_expr(ctx, arena_expr);
                                            __auto_type _mv_423 = (*size_expr);
                                            switch (_mv_423.tag) {
                                                case types_SExpr_sym:
                                                {
                                                    __auto_type sym = _mv_423.data.sym;
                                                    {
                                                        __auto_type type_name = sym.name;
                                                        __auto_type _mv_424 = context_ctx_lookup_type(ctx, type_name);
                                                        if (_mv_424.has_value) {
                                                            __auto_type entry = _mv_424.value;
                                                            {
                                                                __auto_type c_type = entry.c_name;
                                                                return expr_wrap_arena_alloc_checked(ctx, context_ctx_str(ctx, SLOP_STR("(("), context_ctx_str(ctx, c_type, context_ctx_str(ctx, SLOP_STR("*)slop_arena_alloc("), context_ctx_str(ctx, arena_c, context_ctx_str(ctx, SLOP_STR(", sizeof("), context_ctx_str(ctx, c_type, SLOP_STR(")))"))))))));
                                                            }
                                                        } else if (!_mv_424.has_value) {
                                                            {
                                                                __auto_type size_c = expr_transpile_expr(ctx, size_expr);
                                                                __auto_type cast_type = expr_extract_sizeof_type(ctx, size_expr);
                                                                return expr_wrap_arena_alloc_checked(ctx, context_ctx_str5(ctx, SLOP_STR("("), cast_type, SLOP_STR("*)slop_arena_alloc("), context_ctx_str3(ctx, arena_c, SLOP_STR(", "), size_c), SLOP_STR(")")));
                                                            }
                                                        }
                                                        SLOP_UNREACHABLE();
                                                    }
                                                }
                                                default: {
                                                    {
                                                        __auto_type size_c = expr_transpile_expr(ctx, size_expr);
                                                        __auto_type cast_type = expr_extract_sizeof_type(ctx, size_expr);
                                                        return expr_wrap_arena_alloc_checked(ctx, context_ctx_str5(ctx, SLOP_STR("("), cast_type, SLOP_STR("*)slop_arena_alloc("), context_ctx_str3(ctx, arena_c, SLOP_STR(", "), size_c), SLOP_STR(")")));
                                                    }
                                                }
                                            }
                                        }
                                    } else if (!_mv_422.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing arena-alloc size"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("NULL");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_421.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing arena argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("NULL");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("arena-new")) && (len >= 2)) {
                                __auto_type _mv_425 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_425.has_value) {
                                    __auto_type size_expr = _mv_425.value;
                                    {
                                        __auto_type size_c = expr_transpile_expr(ctx, size_expr);
                                        return context_ctx_str3(ctx, SLOP_STR("({ slop_arena* _new_arena = malloc(sizeof(slop_arena)); if (!_new_arena) { fprintf(stderr, \"SLOP: arena-new malloc failed\\n\"); abort(); } *_new_arena = slop_arena_new("), size_c, SLOP_STR("); _new_arena; })"));
                                    }
                                } else if (!_mv_425.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("arena-new requires size argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("NULL");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("arena-free")) && (len >= 2)) {
                                __auto_type _mv_426 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_426.has_value) {
                                    __auto_type arena_expr = _mv_426.value;
                                    {
                                        __auto_type arena_c = expr_transpile_expr(ctx, arena_expr);
                                        return context_ctx_str5(ctx, SLOP_STR("({ slop_arena_free("), arena_c, SLOP_STR("); free("), arena_c, SLOP_STR("); })"));
                                    }
                                } else if (!_mv_426.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("arena-free requires arena argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("(void)0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("quote")) && (len >= 2)) {
                                __auto_type _mv_427 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_427.has_value) {
                                    __auto_type variant_expr = _mv_427.value;
                                    __auto_type _mv_428 = (*variant_expr);
                                    switch (_mv_428.tag) {
                                        case types_SExpr_sym:
                                        {
                                            __auto_type sym = _mv_428.data.sym;
                                            {
                                                __auto_type variant_name = sym.name;
                                                return expr_transpile_enum_variant(ctx, variant_name);
                                            }
                                        }
                                        default: {
                                            context_ctx_add_error_at(ctx, SLOP_STR("quote requires symbol"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                            return SLOP_STR("0");
                                        }
                                    }
                                } else if (!_mv_427.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing quote argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("record-new")) && (len >= 2)) {
                                return expr_transpile_record_new(ctx, items);
                            } else if (string_eq(op, SLOP_STR("list")) && (len >= 2)) {
                                return expr_transpile_list_literal(ctx, items);
                            } else if (string_eq(op, SLOP_STR("map-new")) && (len >= 2)) {
                                return expr_transpile_map_new(ctx, items);
                            } else if (string_eq(op, SLOP_STR("map-put")) && (len >= 4)) {
                                return expr_transpile_map_put(ctx, items);
                            } else if (string_eq(op, SLOP_STR("map-get")) && (len >= 3)) {
                                return expr_transpile_map_get(ctx, items);
                            } else if (string_eq(op, SLOP_STR("map-has")) && (len >= 3)) {
                                return expr_transpile_map_has(ctx, items);
                            } else if (string_eq(op, SLOP_STR("map-len")) || string_eq(op, SLOP_STR("set-len"))) {
                                return expr_transpile_collection_len(ctx, op, items);
                            } else if (string_eq(op, SLOP_STR("map-keys")) && (len >= 2)) {
                                return expr_transpile_map_keys(ctx, items);
                            } else if (string_eq(op, SLOP_STR("map-remove")) && (len >= 3)) {
                                return expr_transpile_map_remove(ctx, items);
                            } else if (string_eq(op, SLOP_STR("set")) && (len >= 2)) {
                                return expr_transpile_set_literal(ctx, items);
                            } else if (string_eq(op, SLOP_STR("set-new")) && (len >= 3)) {
                                return expr_transpile_set_new(ctx, items);
                            } else if (string_eq(op, SLOP_STR("set-put")) && (len >= 3)) {
                                return expr_transpile_set_put(ctx, items);
                            } else if (string_eq(op, SLOP_STR("set-has")) && (len >= 3)) {
                                return expr_transpile_set_has(ctx, items);
                            } else if (string_eq(op, SLOP_STR("set-remove")) && (len >= 3)) {
                                return expr_transpile_set_remove(ctx, items);
                            } else if (string_eq(op, SLOP_STR("set-elements")) && (len >= 2)) {
                                return expr_transpile_set_elements(ctx, items);
                            } else if (string_eq(op, SLOP_STR("union-new")) && (len >= 3)) {
                                __auto_type _mv_429 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_429.has_value) {
                                    __auto_type type_expr = _mv_429.value;
                                    __auto_type _mv_430 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_430.has_value) {
                                        __auto_type tag_expr = _mv_430.value;
                                        __auto_type _mv_431 = (*type_expr);
                                        switch (_mv_431.tag) {
                                            case types_SExpr_sym:
                                            {
                                                __auto_type type_sym = _mv_431.data.sym;
                                                __auto_type _mv_432 = expr_extract_symbol_name(tag_expr);
                                                if (_mv_432.has_value) {
                                                    __auto_type tag_str = _mv_432.value;
                                                    {
                                                        __auto_type raw_type_name = type_sym.name;
                                                        __auto_type type_name = ({ __auto_type _mv = context_ctx_lookup_type(ctx, raw_type_name); _mv.has_value ? ({ __auto_type entry = _mv.value; entry.c_name; }) : (ctype_to_c_name(arena, raw_type_name)); });
                                                        __auto_type tag_name = ctype_to_c_name(arena, tag_str);
                                                        __auto_type tag_const = context_ctx_str(ctx, type_name, context_ctx_str(ctx, SLOP_STR("_"), tag_name));
                                                        if (len >= 5) {
                                                            {
                                                                slop_string field_init = SLOP_STR("");
                                                                for (int64_t vi = 3; vi < len; vi++) {
                                                                    __auto_type _mv_433 = ({ __auto_type _lst = items; size_t _idx = (size_t)vi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                                    if (_mv_433.has_value) {
                                                                        __auto_type val_expr = _mv_433.value;
                                                                        {
                                                                            __auto_type val_c = expr_transpile_expr(ctx, val_expr);
                                                                            __auto_type field_name = context_ctx_str(ctx, SLOP_STR(".f"), int_to_string(arena, (vi - 3)));
                                                                            __auto_type assignment = context_ctx_str3(ctx, field_name, SLOP_STR(" = "), val_c);
                                                                            field_init = ((string_eq(field_init, SLOP_STR(""))) ? assignment : context_ctx_str3(ctx, field_init, SLOP_STR(", "), assignment));
                                                                        }
                                                                    } else if (!_mv_433.has_value) {
                                                                    }
                                                                }
                                                                return context_ctx_str3(ctx, SLOP_STR("(("), type_name, context_ctx_str3(ctx, SLOP_STR("){ .tag = "), tag_const, context_ctx_str5(ctx, SLOP_STR(", .data."), tag_name, SLOP_STR(" = { "), field_init, SLOP_STR(" } })"))));
                                                            }
                                                        } else if (len >= 4) {
                                                            __auto_type _mv_434 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                            if (_mv_434.has_value) {
                                                                __auto_type val_expr = _mv_434.value;
                                                                {
                                                                    __auto_type val_c = expr_transpile_expr(ctx, val_expr);
                                                                    return context_ctx_str3(ctx, SLOP_STR("(("), type_name, context_ctx_str3(ctx, SLOP_STR("){ .tag = "), tag_const, context_ctx_str5(ctx, SLOP_STR(", .data."), tag_name, SLOP_STR(" = "), val_c, SLOP_STR(" })"))));
                                                                }
                                                            } else if (!_mv_434.has_value) {
                                                                context_ctx_add_error_at(ctx, SLOP_STR("missing union value"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                                                return SLOP_STR("0");
                                                            }
                                                            SLOP_UNREACHABLE();
                                                        } else {
                                                            return context_ctx_str3(ctx, SLOP_STR("(("), type_name, context_ctx_str3(ctx, SLOP_STR("){ .tag = "), tag_const, SLOP_STR(" })")));
                                                        }
                                                    }
                                                } else if (!_mv_432.has_value) {
                                                    context_ctx_add_error_at(ctx, SLOP_STR("union-new tag must be symbol"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                                    return SLOP_STR("0");
                                                }
                                                SLOP_UNREACHABLE();
                                            }
                                            default: {
                                                context_ctx_add_error_at(ctx, SLOP_STR("union-new type must be symbol"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                                return SLOP_STR("0");
                                            }
                                        }
                                    } else if (!_mv_430.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing union tag"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_429.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing union type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("ok")) && (len >= 2)) {
                                __auto_type _mv_435 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_435.has_value) {
                                    __auto_type val_expr = _mv_435.value;
                                    {
                                        __auto_type val_c = expr_transpile_result_payload(ctx, val_expr, 1);
                                        return expr_transpile_ok(ctx, val_c);
                                    }
                                } else if (!_mv_435.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing ok value"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("error")) && (len >= 2)) {
                                __auto_type _mv_436 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_436.has_value) {
                                    __auto_type val_expr = _mv_436.value;
                                    {
                                        __auto_type val_c = expr_transpile_result_payload(ctx, val_expr, 0);
                                        return expr_transpile_error(ctx, val_c);
                                    }
                                } else if (!_mv_436.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing error value"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("?")) && (len >= 2)) {
                                __auto_type _mv_437 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_437.has_value) {
                                    __auto_type result_expr = _mv_437.value;
                                    {
                                        __auto_type result_c = expr_transpile_expr(ctx, result_expr);
                                        __auto_type error_c = ({ __auto_type _mv = context_ctx_get_current_result_type(ctx); _mv.has_value ? ({ __auto_type enclosing_type = _mv.value; context_ctx_str3(ctx, SLOP_STR("(("), enclosing_type, SLOP_STR("){ .is_ok = false, .data.err = _tmp.data.err })")); }) : (SLOP_STR("_tmp")); });
                                        return context_ctx_str5(ctx, SLOP_STR("({ __auto_type _tmp = "), result_c, SLOP_STR("; if (!_tmp.is_ok) "), context_ctx_exit_code(ctx, error_c), SLOP_STR(" _tmp.data.ok; })"));
                                    }
                                } else if (!_mv_437.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing ? argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (((string_eq(op, SLOP_STR("is-none")) || string_eq(op, SLOP_STR("is-some")))) && ((len >= 2)) && (!(expr_local_callable_shadows(ctx, op)))) {
                                __auto_type _mv_438 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_438.has_value) {
                                    __auto_type opt_expr = _mv_438.value;
                                    {
                                        __auto_type opt_c = expr_transpile_expr(ctx, opt_expr);
                                        __auto_type bang = ((string_eq(op, SLOP_STR("is-none"))) ? SLOP_STR("!") : SLOP_STR(""));
                                        return context_ctx_str5(ctx, SLOP_STR("("), bang, SLOP_STR("(("), opt_c, SLOP_STR(").has_value))"));
                                    }
                                } else if (!_mv_438.has_value) {
                                    context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("missing "), op, SLOP_STR(" argument")), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("list-len")) && (len >= 2)) {
                                __auto_type _mv_439 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_439.has_value) {
                                    __auto_type list_expr = _mv_439.value;
                                    {
                                        __auto_type list_c = expr_transpile_expr(ctx, list_expr);
                                        return context_ctx_str3(ctx, SLOP_STR("((int64_t)(("), list_c, SLOP_STR(").len))"));
                                    }
                                } else if (!_mv_439.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing list-len argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("list-get")) && (len >= 3)) {
                                __auto_type _mv_440 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_440.has_value) {
                                    __auto_type list_expr = _mv_440.value;
                                    __auto_type _mv_441 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_441.has_value) {
                                        __auto_type idx_expr = _mv_441.value;
                                        {
                                            __auto_type list_c = expr_transpile_expr(ctx, list_expr);
                                            __auto_type idx_c = expr_transpile_expr(ctx, idx_expr);
                                            __auto_type option_type = expr_infer_list_element_option_type(ctx, op, list_expr);
                                            if (string_len(option_type) > 0) {
                                                return context_ctx_str(ctx, SLOP_STR("({ __auto_type _lst = "), context_ctx_str(ctx, list_c, context_ctx_str(ctx, SLOP_STR("; size_t _idx = (size_t)"), context_ctx_str(ctx, idx_c, context_ctx_str(ctx, SLOP_STR("; "), context_ctx_str(ctx, option_type, SLOP_STR(" _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; })")))))));
                                            } else {
                                                return context_ctx_str(ctx, SLOP_STR("({ __auto_type _lst = "), context_ctx_str(ctx, list_c, context_ctx_str(ctx, SLOP_STR("; size_t _idx = (size_t)"), context_ctx_str(ctx, idx_c, SLOP_STR("; struct { bool has_value; __typeof__(_lst.data[0]) value; } _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; })")))));
                                            }
                                        }
                                    } else if (!_mv_441.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing list-get index"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_440.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing list-get list argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("list-pop")) && (len >= 2)) {
                                __auto_type _mv_442 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_442.has_value) {
                                    __auto_type list_expr = _mv_442.value;
                                    {
                                        __auto_type mutation_ok = expr_check_c_mutation(ctx, list_expr, expr_c_mutation_path(ctx, list_expr), types_MutationKind_mut_pop);
                                        __auto_type list_c = expr_transpile_expr(ctx, list_expr);
                                        __auto_type option_type = expr_infer_list_element_option_type(ctx, op, list_expr);
                                        if (string_len(option_type) > 0) {
                                            return context_ctx_str(ctx, SLOP_STR("({ __auto_type _lst_p = &("), context_ctx_str(ctx, list_c, context_ctx_str(ctx, SLOP_STR("); "), context_ctx_str(ctx, option_type, SLOP_STR(" _r = {0}; if (_lst_p->len > 0) { _lst_p->len--; _r.has_value = true; _r.value = _lst_p->data[_lst_p->len]; } _r; })")))));
                                        } else {
                                            return context_ctx_str(ctx, SLOP_STR("({ __auto_type _lst_p = &("), context_ctx_str(ctx, list_c, SLOP_STR("); struct { bool has_value; __typeof__(_lst_p->data[0]) value; } _r = {0}; if (_lst_p->len > 0) { _lst_p->len--; _r.has_value = true; _r.value = _lst_p->data[_lst_p->len]; } _r; })")));
                                        }
                                    }
                                } else if (!_mv_442.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing list-pop list argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("list-new")) && (len >= 3)) {
                                __auto_type _mv_443 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_443.has_value) {
                                    __auto_type arena_expr = _mv_443.value;
                                    __auto_type _mv_444 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_444.has_value) {
                                        __auto_type type_expr = _mv_444.value;
                                        {
                                            __auto_type arena_c = expr_transpile_expr(ctx, arena_expr);
                                            __auto_type elem_c_type = context_to_c_type_prefixed(ctx, type_expr);
                                            __auto_type elem_id = context_ctx_type_id(ctx, elem_c_type);
                                            __auto_type list_type = context_ctx_str(ctx, SLOP_STR("slop_list_"), elem_id);
                                            context_ctx_register_list_type(ctx, elem_c_type, list_type);
                                            context_ctx_register_option_type(ctx, elem_c_type, context_ctx_str(ctx, SLOP_STR("slop_option_"), elem_id));
                                            return context_ctx_str5(ctx, SLOP_STR("(("), list_type, SLOP_STR("){ .data = NULL, .len = 0, .cap = 0, .arena = "), arena_c, SLOP_STR(" })"));
                                        }
                                    } else if (!_mv_444.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing list-new type argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_443.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing list-new arena argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("list-push")) && (len >= 3)) {
                                __auto_type _mv_445 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_445.has_value) {
                                    __auto_type list_expr = _mv_445.value;
                                    __auto_type _mv_446 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_446.has_value) {
                                        __auto_type item_expr = _mv_446.value;
                                        {
                                            __auto_type mutation_ok = expr_check_c_mutation(ctx, list_expr, expr_c_mutation_path(ctx, list_expr), types_MutationKind_mut_push);
                                            __auto_type list_c = expr_transpile_expr(ctx, list_expr);
                                            __auto_type item_c = expr_transpile_expr_narrowed(ctx, item_expr, SLOP_STR(""), expr_infer_collection_element_slop_type(ctx, list_expr), SLOP_STR("'list-push' element"));
                                            __auto_type override_c = expr_arena_override_c(ctx, SLOP_STR("list-push"), items, 3);
                                            {
                                                __auto_type has_override = (string_len(override_c) > 0);
                                                __auto_type s1 = context_ctx_str(ctx, SLOP_STR("({ __auto_type _lst_p = &("), list_c);
                                                __auto_type s2 = context_ctx_str(ctx, s1, SLOP_STR("); __auto_type _item = ("));
                                                __auto_type s3 = context_ctx_str(ctx, s2, item_c);
                                                __auto_type s4 = ((has_override) ? context_ctx_str4(ctx, s3, SLOP_STR("); slop_arena* _lst_a = ("), override_c, SLOP_STR(")")) : context_ctx_str(ctx, s3, SLOP_STR(")")));
                                                __auto_type s5 = context_ctx_str(ctx, s4, SLOP_STR("; if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw("));
                                                __auto_type s6 = context_ctx_str(ctx, s5, ((has_override) ? SLOP_STR("_lst_a") : SLOP_STR("_lst_p->arena")));
                                                __auto_type s7 = context_ctx_str(ctx, s6, SLOP_STR(", _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; })"));
                                                return s7;
                                            }
                                        }
                                    } else if (!_mv_446.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing list-push item"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_445.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing list-push list"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if ((string_eq(op, SLOP_STR("list-set"))) && ((len >= 4)) && (!(expr_local_callable_shadows(ctx, op)))) {
                                __auto_type _mv_447 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_447.has_value) {
                                    __auto_type list_expr = _mv_447.value;
                                    __auto_type _mv_448 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_448.has_value) {
                                        __auto_type idx_expr = _mv_448.value;
                                        __auto_type _mv_449 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_449.has_value) {
                                            __auto_type val_expr = _mv_449.value;
                                            {
                                                __auto_type list_c = expr_transpile_expr(ctx, list_expr);
                                                __auto_type idx_c = expr_transpile_expr(ctx, idx_expr);
                                                __auto_type val_c = expr_transpile_expr_narrowed(ctx, val_expr, SLOP_STR(""), expr_infer_collection_element_slop_type(ctx, list_expr), SLOP_STR("'list-set' element"));
                                                {
                                                    __auto_type s1 = context_ctx_str(ctx, SLOP_STR("({ __auto_type _set_lst = &("), list_c);
                                                    __auto_type s2 = context_ctx_str(ctx, s1, SLOP_STR("); size_t _set_idx = (size_t)("));
                                                    __auto_type s3 = context_ctx_str(ctx, s2, idx_c);
                                                    __auto_type s4 = context_ctx_str(ctx, s3, SLOP_STR("); __auto_type _set_val = ("));
                                                    __auto_type s5 = context_ctx_str(ctx, s4, val_c);
                                                    __auto_type s6 = context_ctx_str(ctx, s5, SLOP_STR("); bool _set_ok = _set_idx < _set_lst->len; if (_set_ok) { _set_lst->data[_set_idx] = _set_val; } _set_ok; })"));
                                                    return s6;
                                                }
                                            }
                                        } else if (!_mv_449.has_value) {
                                            context_ctx_add_error_at(ctx, SLOP_STR("missing list-set value"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                            return SLOP_STR("0");
                                        }
                                        SLOP_UNREACHABLE();
                                    } else if (!_mv_448.has_value) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("missing list-set index"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                        return SLOP_STR("0");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_447.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("missing list-set list"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("none")) && (len == 1)) {
                                __auto_type _mv_450 = context_ctx_get_current_return_type(ctx);
                                if (_mv_450.has_value) {
                                    __auto_type ret_type = _mv_450.value;
                                    if (std_strlib_starts_with(ret_type, SLOP_STR("slop_option_"))) {
                                        return context_ctx_str3(ctx, SLOP_STR("(("), ret_type, SLOP_STR("){.has_value = false})"));
                                    } else {
                                        return SLOP_STR("none");
                                    }
                                } else if (!_mv_450.has_value) {
                                    return SLOP_STR("none");
                                }
                                SLOP_UNREACHABLE();
                            } else if (string_eq(op, SLOP_STR("cond"))) {
                                return expr_transpile_cond_expr(ctx, items);
                            } else if (string_eq(op, SLOP_STR("for"))) {
                                return expr_transpile_for_as_expr(ctx, items);
                            } else if (string_eq(op, SLOP_STR("for-each"))) {
                                return expr_transpile_for_each_as_expr(ctx, items);
                            } else if (string_eq(op, SLOP_STR("fn"))) {
                                return expr_transpile_lambda_expr(ctx, items);
                            } else if (string_eq(op, SLOP_STR("with-arena"))) {
                                return expr_transpile_with_arena_expr(ctx, items);
                            } else {
                                return expr_transpile_fn_call(ctx, op, items);
                            }
                        }
                    }
                    default: {
                        {
                            __auto_type head_c = expr_transpile_expr(ctx, head_expr);
                            __auto_type args = SLOP_STR("");
                            int64_t i = 1;
                            while (i < len) {
                                __auto_type _mv_451 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_451.has_value) {
                                    __auto_type arg = _mv_451.value;
                                    {
                                        __auto_type arg_c = expr_transpile_expr(ctx, arg);
                                        if (string_eq(args, SLOP_STR(""))) {
                                            args = arg_c;
                                        } else {
                                            args = context_ctx_str3(ctx, args, SLOP_STR(", "), arg_c);
                                        }
                                    }
                                } else if (!_mv_451.has_value) {
                                }
                                i = (i + 1);
                            }
                            return context_ctx_str5(ctx, head_c, SLOP_STR("("), args, SLOP_STR(")"), SLOP_STR(""));
                        }
                    }
                }
            } else if (!_mv_397.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("empty list"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            }
            SLOP_UNREACHABLE();
        }
    }
}

uint8_t expr_min_max_operand_plain(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_452 = (*expr);
    switch (_mv_452.tag) {
        case types_SExpr_num:
        {
            __auto_type n = _mv_452.data.num;
            return 1;
        }
        case types_SExpr_sym:
        {
            __auto_type s = _mv_452.data.sym;
            return 1;
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_452.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) == 3) {
                    __auto_type _mv_453 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_453.has_value) {
                        __auto_type head = _mv_453.value;
                        __auto_type _mv_454 = (*head);
                        switch (_mv_454.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type s = _mv_454.data.sym;
                                if (string_eq(s.name, SLOP_STR("."))) {
                                    __auto_type _mv_455 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_455.has_value) {
                                        __auto_type target = _mv_455.value;
                                        return expr_min_max_operand_plain(target);
                                    } else if (!_mv_455.has_value) {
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
                    } else if (!_mv_453.has_value) {
                        return 0;
                    }
                    SLOP_UNREACHABLE();
                } else {
                    return 0;
                }
            }
        }
        default: {
            return 0;
        }
    }
}

uint8_t expr_min_max_operand_constant(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_456 = (*expr);
    switch (_mv_456.tag) {
        case types_SExpr_num:
        {
            __auto_type n = _mv_456.data.num;
            return 1;
        }
        case types_SExpr_sym:
        {
            __auto_type s = _mv_456.data.sym;
            return string_eq(s.name, SLOP_STR("nil"));
        }
        default: {
            return 0;
        }
    }
}

slop_string expr_transpile_min_max(context_TranspileContext* ctx, slop_string fn_name, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)(((int64_t)((items).len))));
        __auto_type cmp = ((string_eq(fn_name, SLOP_STR("min"))) ? SLOP_STR(" < ") : SLOP_STR(" > "));
        __auto_type in_const = context_ctx_in_const_value(ctx);
        uint8_t all_plain = 1;
        __auto_type decls = SLOP_STR("");
        __auto_type acc = SLOP_STR("");
        if (len < 3) {
            context_ctx_add_error_at(ctx, context_ctx_str(ctx, fn_name, SLOP_STR(": need at least 2 arguments")), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("0");
        } else {
            for (int64_t i = 1; i < len; i++) {
                __auto_type _mv_457 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_457.has_value) {
                    __auto_type operand = _mv_457.value;
                    if (!(expr_min_max_operand_plain(operand))) {
                        all_plain = 0;
                    }
                } else if (!_mv_457.has_value) {
                }
            }
            for (int64_t i = 1; i < len; i++) {
                __auto_type _mv_458 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_458.has_value) {
                    __auto_type operand = _mv_458.value;
                    {
                        __auto_type operand_c = expr_transpile_expr(ctx, operand);
                        __auto_type bind = ((!(in_const)) && (!(all_plain)) && (!(expr_min_max_operand_constant(operand))));
                        __auto_type ref = ((bind) ? context_ctx_gensym(ctx, SLOP_STR("_mm")) : std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("("); _ll.data[1] = operand_c; _ll.data[2] = SLOP_STR(")"); _ll; })));
                        if (bind) {
                            decls = std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 6 * sizeof(slop_string)), .len = 6, .cap = 6, .arena = arena }; _ll.data[0] = decls; _ll.data[1] = SLOP_STR("__auto_type "); _ll.data[2] = ref; _ll.data[3] = SLOP_STR(" = ("); _ll.data[4] = operand_c; _ll.data[5] = SLOP_STR("); "); _ll; }));
                        }
                        if (i == 1) {
                            acc = ref;
                        } else if (in_const || (i == (len - 1))) {
                            acc = std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 9 * sizeof(slop_string)), .len = 9, .cap = 9, .arena = arena }; _ll.data[0] = SLOP_STR("("); _ll.data[1] = acc; _ll.data[2] = cmp; _ll.data[3] = ref; _ll.data[4] = SLOP_STR(" ? "); _ll.data[5] = acc; _ll.data[6] = SLOP_STR(" : "); _ll.data[7] = ref; _ll.data[8] = SLOP_STR(")"); _ll; }));
                        } else {
                            {
                                __auto_type folded = context_ctx_gensym(ctx, SLOP_STR("_mm"));
                                decls = std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 12 * sizeof(slop_string)), .len = 12, .cap = 12, .arena = arena }; _ll.data[0] = decls; _ll.data[1] = SLOP_STR("__auto_type "); _ll.data[2] = folded; _ll.data[3] = SLOP_STR(" = "); _ll.data[4] = acc; _ll.data[5] = cmp; _ll.data[6] = ref; _ll.data[7] = SLOP_STR(" ? "); _ll.data[8] = acc; _ll.data[9] = SLOP_STR(" : "); _ll.data[10] = ref; _ll.data[11] = SLOP_STR("; "); _ll; }));
                                acc = folded;
                            }
                        }
                    }
                } else if (!_mv_458.has_value) {
                }
            }
            if (string_eq(decls, SLOP_STR(""))) {
                return acc;
            } else {
                return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 4 * sizeof(slop_string)), .len = 4, .cap = 4, .arena = arena }; _ll.data[0] = SLOP_STR("({ "); _ll.data[1] = decls; _ll.data[2] = acc; _ll.data[3] = SLOP_STR("; })"); _ll; }));
            }
        }
    }
}

slop_string expr_transpile_fn_call(context_TranspileContext* ctx, slop_string fn_name, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (string_eq(fn_name, SLOP_STR("println"))) {
            if (len < 2) {
                return SLOP_STR("printf(\"\\n\")");
            } else {
                __auto_type _mv_459 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_459.has_value) {
                    __auto_type arg = _mv_459.value;
                    return expr_transpile_print(ctx, arg, 1);
                } else if (!_mv_459.has_value) {
                    return SLOP_STR("printf(\"\\n\")");
                }
                SLOP_UNREACHABLE();
            }
        } else if (string_eq(fn_name, SLOP_STR("print"))) {
            if (len < 2) {
                context_ctx_add_error_at(ctx, SLOP_STR("print: missing argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            } else {
                __auto_type _mv_460 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_460.has_value) {
                    __auto_type arg = _mv_460.value;
                    return expr_transpile_print(ctx, arg, 0);
                } else if (!_mv_460.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("print: missing argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("0");
                }
                SLOP_UNREACHABLE();
            }
        } else if (string_eq(fn_name, SLOP_STR("printf"))) {
            return expr_transpile_printf_call(ctx, items);
        } else if (string_eq(fn_name, SLOP_STR("string-new"))) {
            return expr_transpile_raw_string_fn_call(ctx, fn_name, items);
        } else if (string_eq(fn_name, SLOP_STR("min")) || string_eq(fn_name, SLOP_STR("max"))) {
            return expr_transpile_min_max(ctx, fn_name, items);
        } else if (string_eq(fn_name, SLOP_STR("spawn")) && expr_call_means_std(ctx, fn_name, SLOP_STR("thread"))) {
            if (len < 3) {
                context_ctx_add_error_at(ctx, SLOP_STR("spawn: need arena and function arguments"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("NULL");
            } else {
                __auto_type _mv_461 = ({ expr_check_thread_captures(ctx, fn_name, items); ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); });
                if (_mv_461.has_value) {
                    __auto_type fn_expr = _mv_461.value;
                    if (expr_is_capturing_lambda(fn_expr)) {
                        return expr_transpile_spawn_closure(ctx, items, fn_expr);
                    } else {
                        return expr_transpile_regular_fn_call(ctx, fn_name, items);
                    }
                } else if (!_mv_461.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("spawn: missing function argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("NULL");
                }
                SLOP_UNREACHABLE();
            }
        } else if (((string_eq(fn_name, SLOP_STR("spawn-closure"))) || (std_strlib_ends_with(fn_name, SLOP_STR(":spawn-closure")))) && expr_call_means_std(ctx, fn_name, SLOP_STR("thread"))) {
            expr_check_thread_captures(ctx, fn_name, items);
            return expr_transpile_regular_fn_call(ctx, fn_name, items);
        } else if (((string_eq(fn_name, SLOP_STR("spawn-with-chan"))) || (std_strlib_ends_with(fn_name, SLOP_STR(":spawn-with-chan")))) && expr_call_means_std(ctx, fn_name, SLOP_STR("thread"))) {
            expr_check_thread_captures(ctx, fn_name, items);
            __auto_type _mv_9001 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_9001.has_value) {
                __auto_type fn_expr = _mv_9001.value;
                if (expr_is_capturing_lambda(fn_expr)) {
                    if (expr_lambda_has_captures(ctx, fn_expr)) {
                        return expr_transpile_spawn_with_chan_closure(ctx, items, fn_expr);
                    } else {
                        return expr_transpile_regular_fn_call(ctx, fn_name, items);
                    }
                } else {
                    return expr_transpile_regular_fn_call(ctx, fn_name, items);
                }
            } else {
                return expr_transpile_regular_fn_call(ctx, fn_name, items);
            }
        } else if (string_eq(fn_name, SLOP_STR("chan-buffered")) || std_strlib_ends_with(fn_name, SLOP_STR(":chan-buffered"))) {
            if (len < 4) {
                context_ctx_add_error_at(ctx, SLOP_STR("chan-buffered: need Type, arena, and capacity arguments"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("NULL");
            } else {
                __auto_type _mv_462 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_462.has_value) {
                    __auto_type type_expr = _mv_462.value;
                    __auto_type _mv_463 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_463.has_value) {
                        __auto_type arena_expr = _mv_463.value;
                        __auto_type _mv_464 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_464.has_value) {
                            __auto_type cap_expr = _mv_464.value;
                            {
                                __auto_type elem_c = context_to_c_type_prefixed(ctx, type_expr);
                                __auto_type elem_id = context_ctx_type_id(ctx, elem_c);
                                __auto_type chan_type = context_ctx_str(ctx, SLOP_STR("slop_chan_"), elem_id);
                                __auto_type arena_c = expr_transpile_expr(ctx, arena_expr);
                                __auto_type cap_c = expr_transpile_expr(ctx, cap_expr);
                                context_ctx_register_chan_type(ctx, elem_c, chan_type);
                                {
                                    __auto_type call = context_ctx_str5(ctx, context_ctx_str(ctx, context_ctx_module_c_prefix(ctx, SLOP_STR("thread")), SLOP_STR("_chan_buffered(")), arena_c, SLOP_STR(", "), cap_c, SLOP_STR(")"));
                                    return context_ctx_str5(ctx, SLOP_STR("("), chan_type, SLOP_STR("*)"), call, SLOP_STR(""));
                                }
                            }
                        } else if (!_mv_464.has_value) {
                            context_ctx_add_error_at(ctx, SLOP_STR("chan-buffered: missing capacity argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                            return SLOP_STR("NULL");
                        }
                        SLOP_UNREACHABLE();
                    } else if (!_mv_463.has_value) {
                        context_ctx_add_error_at(ctx, SLOP_STR("chan-buffered: missing arena argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                        return SLOP_STR("NULL");
                    }
                    SLOP_UNREACHABLE();
                } else if (!_mv_462.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("chan-buffered: missing type argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("NULL");
                }
                SLOP_UNREACHABLE();
            }
        } else if (string_eq(fn_name, SLOP_STR("chan")) || std_strlib_ends_with(fn_name, SLOP_STR(":chan"))) {
            if (len < 3) {
                context_ctx_add_error_at(ctx, SLOP_STR("chan: need Type and arena arguments"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("NULL");
            } else {
                __auto_type _mv_465 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_465.has_value) {
                    __auto_type type_expr = _mv_465.value;
                    __auto_type _mv_466 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_466.has_value) {
                        __auto_type arena_expr = _mv_466.value;
                        {
                            __auto_type elem_c = context_to_c_type_prefixed(ctx, type_expr);
                            __auto_type elem_id = context_ctx_type_id(ctx, elem_c);
                            __auto_type chan_type = context_ctx_str(ctx, SLOP_STR("slop_chan_"), elem_id);
                            __auto_type arena_c = expr_transpile_expr(ctx, arena_expr);
                            context_ctx_register_chan_type(ctx, elem_c, chan_type);
                            {
                                __auto_type call = context_ctx_str3(ctx, context_ctx_str(ctx, context_ctx_module_c_prefix(ctx, SLOP_STR("thread")), SLOP_STR("_chan(")), arena_c, SLOP_STR(")"));
                                return context_ctx_str5(ctx, SLOP_STR("("), chan_type, SLOP_STR("*)"), call, SLOP_STR(""));
                            }
                        }
                    } else if (!_mv_466.has_value) {
                        context_ctx_add_error_at(ctx, SLOP_STR("chan: missing arena argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                        return SLOP_STR("NULL");
                    }
                    SLOP_UNREACHABLE();
                } else if (!_mv_465.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("chan: missing type argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("NULL");
                }
                SLOP_UNREACHABLE();
            }
        } else if (string_eq(fn_name, SLOP_STR("send")) && expr_call_means_std(ctx, fn_name, SLOP_STR("thread"))) {
            if (len < 3) {
                context_ctx_add_error_at(ctx, SLOP_STR("send: need channel and value arguments"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            } else {
                __auto_type _mv_467 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_467.has_value) {
                    __auto_type chan_expr = _mv_467.value;
                    __auto_type _mv_468 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_468.has_value) {
                        __auto_type value_expr = _mv_468.value;
                        {
                            __auto_type chan_c = expr_transpile_expr(ctx, chan_expr);
                            __auto_type value_c = expr_transpile_expr(ctx, value_expr);
                            __auto_type chan_c_type = expr_infer_expr_c_type(ctx, chan_expr);
                            {
                                __auto_type chan_type = expr_strip_pointer_suffix(arena, chan_c_type);
                                if (std_strlib_starts_with(chan_type, SLOP_STR("slop_chan_")) && !(string_eq(chan_type, SLOP_STR("slop_chan_int")))) {
                                    {
                                        __auto_type s1 = context_ctx_str3(ctx, SLOP_STR("thread_send_"), chan_type, SLOP_STR("("));
                                        __auto_type s2 = context_ctx_str(ctx, s1, chan_c);
                                        __auto_type s3 = context_ctx_str(ctx, s2, SLOP_STR(", "));
                                        return context_ctx_str(ctx, s3, context_ctx_str(ctx, value_c, SLOP_STR(")")));
                                    }
                                } else {
                                    return context_ctx_str5(ctx, context_ctx_str(ctx, context_ctx_module_c_prefix(ctx, SLOP_STR("thread")), SLOP_STR("_send(")), chan_c, SLOP_STR(", "), value_c, SLOP_STR(")"));
                                }
                            }
                        }
                    } else if (!_mv_468.has_value) {
                        context_ctx_add_error_at(ctx, SLOP_STR("send: missing value argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                        return SLOP_STR("0");
                    }
                    SLOP_UNREACHABLE();
                } else if (!_mv_467.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("send: missing channel argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("0");
                }
                SLOP_UNREACHABLE();
            }
        } else if (string_eq(fn_name, SLOP_STR("recv")) && expr_call_means_std(ctx, fn_name, SLOP_STR("thread"))) {
            if (len < 2) {
                context_ctx_add_error_at(ctx, SLOP_STR("recv: need channel argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            } else {
                __auto_type _mv_469 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_469.has_value) {
                    __auto_type chan_expr = _mv_469.value;
                    {
                        __auto_type chan_c = expr_transpile_expr(ctx, chan_expr);
                        __auto_type chan_c_type = expr_infer_expr_c_type(ctx, chan_expr);
                        {
                            __auto_type chan_type = expr_strip_pointer_suffix(arena, chan_c_type);
                            if (std_strlib_starts_with(chan_type, SLOP_STR("slop_chan_")) && !(string_eq(chan_type, SLOP_STR("slop_chan_int")))) {
                                {
                                    __auto_type s1 = context_ctx_str(ctx, SLOP_STR("thread_recv_"), chan_type);
                                    __auto_type s2 = context_ctx_str(ctx, s1, SLOP_STR("("));
                                    __auto_type s3 = context_ctx_str(ctx, s2, chan_c);
                                    return context_ctx_str(ctx, s3, SLOP_STR(")"));
                                }
                            } else {
                                return context_ctx_str3(ctx, context_ctx_str(ctx, context_ctx_module_c_prefix(ctx, SLOP_STR("thread")), SLOP_STR("_recv(")), chan_c, SLOP_STR(")"));
                            }
                        }
                    }
                } else if (!_mv_469.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("recv: missing channel argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("0");
                }
                SLOP_UNREACHABLE();
            }
        } else {
            {
                __auto_type builtin_c_name = expr_get_builtin_type_c_name(fn_name);
                if (string_len(builtin_c_name) > 0) {
                    return expr_transpile_builtin_constructor(ctx, fn_name, items);
                } else {
                    __auto_type _mv_470 = context_ctx_lookup_type(ctx, fn_name);
                    if (_mv_470.has_value) {
                        __auto_type type_entry = _mv_470.value;
                        if (({ __auto_type _mv = context_ctx_range_bounds_of(ctx, fn_name); _mv.has_value ? ({ __auto_type _ = _mv.value; 1; }) : (0); })) {
                            __auto_type _mv_471 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_471.has_value) {
                                __auto_type arg = _mv_471.value;
                                return expr_transpile_expr_narrowed(ctx, arg, type_entry.c_name, fn_name, SLOP_STR("constructor"));
                            } else if (!_mv_471.has_value) {
                                return context_ctx_str3(ctx, SLOP_STR("(("), type_entry.c_name, SLOP_STR(")0)"));
                            }
                            SLOP_UNREACHABLE();
                        } else if (type_entry.is_union) {
                            return expr_transpile_union_constructor(ctx, fn_name, type_entry.c_name, items);
                        } else {
                            {
                                __auto_type c_name = type_entry.c_name;
                                __auto_type type_name = c_name;
                                __auto_type args = SLOP_STR("");
                                int64_t i = 1;
                                int64_t field_idx = 0;
                                while (i < len) {
                                    __auto_type _mv_472 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_472.has_value) {
                                        __auto_type arg = _mv_472.value;
                                        {
                                            __auto_type field_type_opt = context_ctx_lookup_field_type_by_index(ctx, type_name, field_idx);
                                            __auto_type field_slop = ({ __auto_type _mv = context_ctx_lookup_field_slop_type_by_index(ctx, type_name, field_idx); _mv.has_value ? ({ __auto_type t = _mv.value; t; }) : (SLOP_STR("")); });
                                            __auto_type arg_c = expr_transpile_expr_narrowed(ctx, arg, ({ __auto_type _mv = field_type_opt; _mv.has_value ? ({ __auto_type field_type = _mv.value; field_type; }) : (SLOP_STR("")); }), field_slop, SLOP_STR("constructor"));
                                            __auto_type final_arg = ({ __auto_type _mv = field_type_opt; _mv.has_value ? ({ __auto_type field_type = _mv.value; expr_typed_none_arg(ctx, field_type, arg_c); }) : (arg_c); });
                                            if (string_eq(args, SLOP_STR(""))) {
                                                args = final_arg;
                                            } else {
                                                args = context_ctx_str3(ctx, args, SLOP_STR(", "), final_arg);
                                            }
                                            field_idx = (field_idx + 1);
                                        }
                                    } else if (!_mv_472.has_value) {
                                    }
                                    i = (i + 1);
                                }
                                return context_ctx_str5(ctx, SLOP_STR("("), c_name, SLOP_STR("){"), args, SLOP_STR("}"));
                            }
                        }
                    } else if (!_mv_470.has_value) {
                        __auto_type _mv_473 = context_ctx_resolve_callable_variant(ctx, fn_name, NULL);
                        if (_mv_473.has_value) {
                            __auto_type type_name = _mv_473.value;
                            {
                                __auto_type c_variant = ctype_to_c_name(arena, fn_name);
                                __auto_type c_tag_enum = context_ctx_str3(ctx, type_name, SLOP_STR("_"), c_variant);
                                if (len > 2) {
                                    {
                                        __auto_type vals = SLOP_STR("");
                                        int64_t vi = 1;
                                        while (vi < len) {
                                            __auto_type _mv_474 = ({ __auto_type _lst = items; size_t _idx = (size_t)vi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_474.has_value) {
                                                __auto_type v = _mv_474.value;
                                                {
                                                    __auto_type v_c = expr_transpile_expr(ctx, v);
                                                    if (string_eq(vals, SLOP_STR(""))) {
                                                        vals = v_c;
                                                    } else {
                                                        vals = context_ctx_str3(ctx, vals, SLOP_STR(", "), v_c);
                                                    }
                                                }
                                            } else if (!_mv_474.has_value) {
                                            }
                                            vi = (vi + 1);
                                        }
                                        return context_ctx_str3(ctx, SLOP_STR("(("), type_name, context_ctx_str3(ctx, SLOP_STR("){ .tag = "), c_tag_enum, context_ctx_str5(ctx, SLOP_STR(", .data."), c_variant, SLOP_STR(" = { "), vals, SLOP_STR(" } })"))));
                                    }
                                } else if (len == 2) {
                                    __auto_type _mv_475 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_475.has_value) {
                                        __auto_type value_expr = _mv_475.value;
                                        {
                                            __auto_type value_c = expr_transpile_expr(ctx, value_expr);
                                            return context_ctx_str3(ctx, SLOP_STR("(("), type_name, context_ctx_str3(ctx, SLOP_STR("){ .tag = "), c_tag_enum, context_ctx_str5(ctx, SLOP_STR(", .data."), c_variant, SLOP_STR(" = "), value_c, SLOP_STR(" })"))));
                                        }
                                    } else if (!_mv_475.has_value) {
                                        return context_ctx_str3(ctx, SLOP_STR("(("), type_name, context_ctx_str3(ctx, SLOP_STR("){ .tag = "), c_tag_enum, SLOP_STR(" })")));
                                    }
                                    SLOP_UNREACHABLE();
                                } else {
                                    return context_ctx_str3(ctx, SLOP_STR("(("), type_name, context_ctx_str3(ctx, SLOP_STR("){ .tag = "), c_tag_enum, SLOP_STR(" })")));
                                }
                            }
                        } else if (!_mv_473.has_value) {
                            {
                                __auto_type func_opt = context_ctx_lookup_func(ctx, fn_name);
                                __auto_type args = SLOP_STR("");
                                int64_t i = 1;
                                int64_t param_idx = 0;
                                __auto_type _mv_476 = func_opt;
                                if (!_mv_476.has_value) {
                                    {
                                        __auto_type runtime_name = expr_get_runtime_function_name(ctx, fn_name);
                                        __auto_type var_opt = context_ctx_lookup_var(ctx, fn_name);
                                        if ((string_len(runtime_name) == 0) && ({ __auto_type _mv = var_opt; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
                                            if (string_eq(fn_name, SLOP_STR("bit-not"))) {
                                                return expr_transpile_bit_not(ctx, items);
                                            } else {
                                                context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("undefined function '"), fn_name, SLOP_STR("' - check imports")), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                                return SLOP_STR("0");
                                            }
                                        } else {
                                            while (i < len) {
                                                __auto_type _mv_477 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_477.has_value) {
                                                    __auto_type arg = _mv_477.value;
                                                    {
                                                        __auto_type arg_c = expr_transpile_expr(ctx, arg);
                                                        if (string_eq(args, SLOP_STR(""))) {
                                                            args = arg_c;
                                                        } else {
                                                            args = context_ctx_str3(ctx, args, SLOP_STR(", "), arg_c);
                                                        }
                                                    }
                                                } else if (!_mv_477.has_value) {
                                                }
                                                i = (i + 1);
                                            }
                                            return expr_transpile_call(ctx, fn_name, args);
                                        }
                                    }
                                } else if (_mv_476.has_value) {
                                    __auto_type func_entry = _mv_476.value;
                                    while (i < len) {
                                        __auto_type _mv_478 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_478.has_value) {
                                            __auto_type arg = _mv_478.value;
                                            {
                                                __auto_type expected_type = ({ __auto_type _mv = ({ __auto_type _lst = func_entry.param_types; size_t _idx = (size_t)param_idx; slop_option_context_FuncParamType_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type p = _mv.value; (*p).c_type; }) : (SLOP_STR("")); });
                                                __auto_type expected_slop = ({ __auto_type _mv = ({ __auto_type _lst = func_entry.param_types; size_t _idx = (size_t)param_idx; slop_option_context_FuncParamType_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type p = _mv.value; (*p).slop_type; }) : (SLOP_STR("")); });
                                                __auto_type arg_c = expr_transpile_expr_narrowed(ctx, arg, expected_type, expected_slop, expr_arg_range_context(ctx, param_idx, fn_name));
                                                __auto_type arg_c2 = expr_typed_none_arg(ctx, expected_type, arg_c);
                                                __auto_type final_arg = expr_wrap_fn_ref_as_closure(ctx, expected_type, arg_c2, arg);
                                                if (string_eq(args, SLOP_STR(""))) {
                                                    args = final_arg;
                                                } else {
                                                    args = context_ctx_str3(ctx, args, SLOP_STR(", "), final_arg);
                                                }
                                                param_idx = (param_idx + 1);
                                            }
                                        } else if (!_mv_478.has_value) {
                                        }
                                        i = (i + 1);
                                    }
                                    return expr_transpile_call(ctx, fn_name, args);
                                }
                                SLOP_UNREACHABLE();
                            }
                        }
                        SLOP_UNREACHABLE();
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
    }
}

slop_string expr_transpile_print(context_TranspileContext* ctx, types_SExpr* arg, uint8_t newline) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((arg != NULL)), "(!= arg nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type nl = ((newline) ? SLOP_STR("\\n") : SLOP_STR(""));
        __auto_type _mv_479 = (*arg);
        switch (_mv_479.tag) {
            case types_SExpr_str:
            {
                __auto_type s = _mv_479.data.str;
                return context_ctx_str5(ctx, SLOP_STR("printf(\"%s"), nl, SLOP_STR("\", \""), expr_escape_c_string(ctx, s.value), SLOP_STR("\")"));
            }
            case types_SExpr_num:
            {
                __auto_type n = _mv_479.data.num;
                if (expr_string_contains(n.raw, SLOP_STR("."))) {
                    return context_ctx_str5(ctx, SLOP_STR("printf(\"%f"), nl, SLOP_STR("\", "), n.raw, SLOP_STR(")"));
                } else {
                    return context_ctx_str5(ctx, SLOP_STR("printf(\"%lld"), nl, SLOP_STR("\", (long long)("), n.raw, SLOP_STR("))"));
                }
            }
            default: {
                {
                    __auto_type arg_c = expr_transpile_expr(ctx, arg);
                    __auto_type type_hint = ({ __auto_type _mv = expr_get_expr_type_hint(ctx, arg); _mv.has_value ? ({ __auto_type h = _mv.value; h; }) : (expr_checker_print_hint(arg)); });
                    if (string_eq(type_hint, SLOP_STR("String")) || string_eq(type_hint, SLOP_STR("slop_string"))) {
                        return expr_transpile_print_string(ctx, arg_c, nl);
                    } else if (string_eq(type_hint, SLOP_STR("Bool")) || string_eq(type_hint, SLOP_STR("uint8_t"))) {
                        return context_ctx_str5(ctx, SLOP_STR("printf(\"%s"), nl, SLOP_STR("\", ("), arg_c, SLOP_STR(") ? \"true\" : \"false\")"));
                    } else if (string_eq(type_hint, SLOP_STR("Float")) || string_eq(type_hint, SLOP_STR("double"))) {
                        return context_ctx_str5(ctx, SLOP_STR("printf(\"%f"), nl, SLOP_STR("\", "), arg_c, SLOP_STR(")"));
                    } else {
                        return context_ctx_str5(ctx, SLOP_STR("printf(\"%lld"), nl, SLOP_STR("\", (long long)("), arg_c, SLOP_STR("))"));
                    }
                }
            }
        }
    }
}

slop_string expr_transpile_print_string(context_TranspileContext* ctx, slop_string arg_c, slop_string nl) {
    {
        __auto_type tmp = context_ctx_gensym(ctx, SLOP_STR("_ps"));
        return context_ctx_str4(ctx, context_ctx_str3(ctx, SLOP_STR("({ slop_string "), tmp, SLOP_STR(" = (")), arg_c, context_ctx_str(ctx, SLOP_STR("); printf(\"%.*s"), nl), context_ctx_str5(ctx, SLOP_STR("\", (int)"), tmp, SLOP_STR(".len, "), tmp, SLOP_STR(".data); })")));
    }
}

slop_string expr_checker_print_hint(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_480 = ctype_get_node_resolved_type(expr);
    if (_mv_480.has_value) {
        __auto_type rt = _mv_480.value;
        return expr_resolved_print_hint(rt, 0);
    } else if (!_mv_480.has_value) {
        return SLOP_STR("");
    }
    SLOP_UNREACHABLE();
}

slop_string expr_resolved_print_hint(types_ResolvedType* rt, int64_t depth) {
    SLOP_PRE(((rt != NULL)), "(!= rt nil)");
    {
        __auto_type name = (*rt).name;
        if (!(((*rt).kind == types_ResolvedTypeKind_rk_primitive))) {
            return SLOP_STR("");
        } else if (string_eq(name, SLOP_STR("String"))) {
            return SLOP_STR("slop_string");
        } else if (string_eq(name, SLOP_STR("Bool"))) {
            return SLOP_STR("uint8_t");
        } else if ((string_eq(name, SLOP_STR("Float"))) || (string_eq(name, SLOP_STR("F64"))) || (string_eq(name, SLOP_STR("F32")))) {
            return SLOP_STR("double");
        } else if (depth > 8) {
            return SLOP_STR("");
        } else {
            __auto_type _mv_481 = (*rt).inner_type;
            if (_mv_481.has_value) {
                __auto_type inner = _mv_481.value;
                return expr_resolved_print_hint(inner, (depth + 1));
            } else if (!_mv_481.has_value) {
                return SLOP_STR("");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_printf_call(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type args = SLOP_STR("");
        int64_t i = 1;
        while (i < len) {
            __auto_type _mv_482 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_482.has_value) {
                __auto_type arg = _mv_482.value;
                {
                    __auto_type arg_c = ({ __auto_type _mv = (*arg); slop_string _mr = {0}; switch (_mv.tag) { case types_SExpr_str: { __auto_type s = _mv.data.str; _mr = context_ctx_str3(ctx, SLOP_STR("\""), expr_escape_c_string(ctx, s.value), SLOP_STR("\"")); break; } default: { _mr = expr_transpile_expr(ctx, arg); break; }  } _mr; });
                    if (string_eq(args, SLOP_STR(""))) {
                        args = arg_c;
                    } else {
                        args = context_ctx_str3(ctx, args, SLOP_STR(", "), arg_c);
                    }
                }
            } else if (!_mv_482.has_value) {
            }
            i = (i + 1);
        }
        return context_ctx_str3(ctx, SLOP_STR("printf("), args, SLOP_STR(")"));
    }
}

slop_string expr_transpile_raw_string_fn_call(context_TranspileContext* ctx, slop_string fn_name, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type args = SLOP_STR("");
        int64_t i = 1;
        while (i < len) {
            __auto_type _mv_483 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_483.has_value) {
                __auto_type arg = _mv_483.value;
                {
                    __auto_type arg_c = ({ __auto_type _mv = (*arg); slop_string _mr = {0}; switch (_mv.tag) { case types_SExpr_str: { __auto_type s = _mv.data.str; _mr = context_ctx_str3(ctx, SLOP_STR("\""), expr_escape_c_string(ctx, s.value), SLOP_STR("\"")); break; } default: { _mr = expr_transpile_expr(ctx, arg); break; }  } _mr; });
                    if (string_eq(args, SLOP_STR(""))) {
                        args = arg_c;
                    } else {
                        args = context_ctx_str3(ctx, args, SLOP_STR(", "), arg_c);
                    }
                }
            } else if (!_mv_483.has_value) {
            }
            i = (i + 1);
        }
        return expr_transpile_call(ctx, fn_name, args);
    }
}

uint8_t expr_string_contains(slop_string s, slop_string substr) {
    return (std_strlib_count_occurrences(s, substr) > 0);
}

slop_option_string expr_get_expr_type_hint(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type slop_type = context_ctx_resolve_plain_type_alias(ctx, expr_infer_expr_slop_type(ctx, expr));
        if (string_eq(slop_type, SLOP_STR("String"))) {
            return (slop_option_string){.has_value = 1, .value = SLOP_STR("slop_string")};
        } else if (string_eq(slop_type, SLOP_STR("Bool"))) {
            return (slop_option_string){.has_value = 1, .value = SLOP_STR("uint8_t")};
        } else if (string_eq(slop_type, SLOP_STR("Int"))) {
            return (slop_option_string){.has_value = 1, .value = SLOP_STR("int64_t")};
        } else if (string_eq(slop_type, SLOP_STR("Float"))) {
            return (slop_option_string){.has_value = 1, .value = SLOP_STR("double")};
        } else {
            __auto_type _mv_484 = (*expr);
            switch (_mv_484.tag) {
                case types_SExpr_sym:
                {
                    __auto_type sym = _mv_484.data.sym;
                    __auto_type _mv_485 = context_ctx_lookup_var(ctx, sym.name);
                    if (_mv_485.has_value) {
                        __auto_type entry = _mv_485.value;
                        {
                            __auto_type ct = entry.c_type;
                            if (string_eq(ct, SLOP_STR("auto"))) {
                                return (slop_option_string){.has_value = false};
                            } else {
                                return (slop_option_string){.has_value = 1, .value = ct};
                            }
                        }
                    } else if (!_mv_485.has_value) {
                        return (slop_option_string){.has_value = false};
                    }
                    SLOP_UNREACHABLE();
                }
                case types_SExpr_lst:
                {
                    __auto_type lst = _mv_484.data.lst;
                    {
                        __auto_type items = lst.items;
                        if (((int64_t)((items).len)) >= 1) {
                            __auto_type _mv_486 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_486.has_value) {
                                __auto_type head = _mv_486.value;
                                __auto_type _mv_487 = (*head);
                                switch (_mv_487.tag) {
                                    case types_SExpr_sym:
                                    {
                                        __auto_type head_sym = _mv_487.data.sym;
                                        {
                                            __auto_type op = head_sym.name;
                                            if (string_eq(op, SLOP_STR(".")) && (((int64_t)((items).len)) >= 3)) {
                                                {
                                                    __auto_type c_type = expr_infer_expr_c_type(ctx, expr);
                                                    if (string_eq(c_type, SLOP_STR("slop_string"))) {
                                                        return (slop_option_string){.has_value = 1, .value = SLOP_STR("slop_string")};
                                                    } else if (string_eq(c_type, SLOP_STR("uint8_t"))) {
                                                        return (slop_option_string){.has_value = 1, .value = SLOP_STR("uint8_t")};
                                                    } else if (string_eq(c_type, SLOP_STR("double"))) {
                                                        return (slop_option_string){.has_value = 1, .value = SLOP_STR("double")};
                                                    } else if (string_eq(c_type, SLOP_STR("int64_t"))) {
                                                        return (slop_option_string){.has_value = 1, .value = SLOP_STR("int64_t")};
                                                    } else {
                                                        __auto_type _mv_488 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                        if (_mv_488.has_value) {
                                                            __auto_type obj_expr = _mv_488.value;
                                                            __auto_type _mv_489 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                            if (_mv_489.has_value) {
                                                                __auto_type field_expr = _mv_489.value;
                                                                __auto_type _mv_490 = (*field_expr);
                                                                switch (_mv_490.tag) {
                                                                    case types_SExpr_sym:
                                                                    {
                                                                        __auto_type field_sym = _mv_490.data.sym;
                                                                        {
                                                                            __auto_type field_name = field_sym.name;
                                                                            __auto_type obj_slop_type = expr_infer_expr_slop_type(ctx, obj_expr);
                                                                            if (string_len(obj_slop_type) > 0) {
                                                                                __auto_type _mv_491 = context_ctx_lookup_field_slop_type_for_slop(ctx, obj_slop_type, field_name);
                                                                                if (_mv_491.has_value) {
                                                                                    __auto_type fst = _mv_491.value;
                                                                                    if (string_eq(fst, SLOP_STR("String"))) {
                                                                                        return (slop_option_string){.has_value = 1, .value = SLOP_STR("slop_string")};
                                                                                    } else if (string_eq(fst, SLOP_STR("Bool"))) {
                                                                                        return (slop_option_string){.has_value = 1, .value = SLOP_STR("uint8_t")};
                                                                                    } else if (string_eq(fst, SLOP_STR("Int"))) {
                                                                                        return (slop_option_string){.has_value = 1, .value = SLOP_STR("int64_t")};
                                                                                    } else if (string_eq(fst, SLOP_STR("Float"))) {
                                                                                        return (slop_option_string){.has_value = 1, .value = SLOP_STR("double")};
                                                                                    } else {
                                                                                        return (slop_option_string){.has_value = false};
                                                                                    }
                                                                                } else if (!_mv_491.has_value) {
                                                                                    return (slop_option_string){.has_value = false};
                                                                                }
                                                                                SLOP_UNREACHABLE();
                                                                            } else {
                                                                                return (slop_option_string){.has_value = false};
                                                                            }
                                                                        }
                                                                    }
                                                                    default: {
                                                                        return (slop_option_string){.has_value = false};
                                                                    }
                                                                }
                                                            } else if (!_mv_489.has_value) {
                                                                return (slop_option_string){.has_value = false};
                                                            }
                                                            SLOP_UNREACHABLE();
                                                        } else if (!_mv_488.has_value) {
                                                            return (slop_option_string){.has_value = false};
                                                        }
                                                        SLOP_UNREACHABLE();
                                                    }
                                                }
                                            } else if (string_eq(op, SLOP_STR("int-to-string")) || (string_eq(op, SLOP_STR("string-copy")) || (string_eq(op, SLOP_STR("string-concat")) || string_eq(op, SLOP_STR("pretty-print"))))) {
                                                return (slop_option_string){.has_value = 1, .value = SLOP_STR("slop_string")};
                                            } else {
                                                __auto_type _mv_492 = context_ctx_lookup_func(ctx, op);
                                                if (_mv_492.has_value) {
                                                    __auto_type func_entry = _mv_492.value;
                                                    if (func_entry.returns_string) {
                                                        return (slop_option_string){.has_value = 1, .value = SLOP_STR("slop_string")};
                                                    } else {
                                                        return (slop_option_string){.has_value = false};
                                                    }
                                                } else if (!_mv_492.has_value) {
                                                    return (slop_option_string){.has_value = false};
                                                }
                                                SLOP_UNREACHABLE();
                                            }
                                        }
                                    }
                                    default: {
                                        return (slop_option_string){.has_value = false};
                                    }
                                }
                            } else if (!_mv_486.has_value) {
                                return (slop_option_string){.has_value = false};
                            }
                            SLOP_UNREACHABLE();
                        } else {
                            return (slop_option_string){.has_value = false};
                        }
                    }
                }
                default: {
                    return (slop_option_string){.has_value = false};
                }
            }
        }
    }
}

void expr_check_if_operands(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (((int64_t)((items).len)) > 4) {
        __auto_type _mv_493 = ({ __auto_type _lst = items; size_t _idx = (size_t)4; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_493.has_value) {
            __auto_type extra = _mv_493.value;
            context_ctx_add_error_at(ctx, types_if_operand_count_message((*ctx).arena, (((int64_t)((items).len)) - 1)), context_ctx_sexpr_line(extra), context_ctx_sexpr_col(extra));
        } else if (!_mv_493.has_value) {
        }
    }
}

slop_string expr_transpile_union_constructor(context_TranspileContext* ctx, slop_string type_name, slop_string c_type_name, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len != 2) {
            __auto_type _mv_494 = ({ __auto_type _lst = items; size_t _idx = (size_t)(((len > 2)) ? 2 : 0); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_494.has_value) {
                __auto_type at = _mv_494.value;
                context_ctx_add_error_at(ctx, types_union_type_constructor_message(arena, type_name), context_ctx_sexpr_line(at), context_ctx_sexpr_col(at));
            } else if (!_mv_494.has_value) {
                context_ctx_add_error(ctx, types_union_type_constructor_message(arena, type_name));
            }
            return SLOP_STR("0");
        } else {
            __auto_type _mv_495 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_495.has_value) {
                __auto_type tag_expr = _mv_495.value;
                {
                    __auto_type tag_name = SLOP_STR("");
                    __auto_type args = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                    __auto_type _mv_496 = (*tag_expr);
                    switch (_mv_496.tag) {
                        case types_SExpr_sym:
                        {
                            __auto_type sym = _mv_496.data.sym;
                            tag_name = sym.name;
                            break;
                        }
                        case types_SExpr_lst:
                        {
                            __auto_type tag_list = _mv_496.data.lst;
                            {
                                __auto_type tag_items = tag_list.items;
                                __auto_type _mv_497 = ({ __auto_type _lst = tag_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_497.has_value) {
                                    __auto_type head = _mv_497.value;
                                    __auto_type _mv_498 = (*head);
                                    switch (_mv_498.tag) {
                                        case types_SExpr_sym:
                                        {
                                            __auto_type head_sym = _mv_498.data.sym;
                                            tag_name = head_sym.name;
                                            for (int64_t ai = 1; ai < ((int64_t)((tag_items).len)); ai++) {
                                                __auto_type _mv_499 = ({ __auto_type _lst = tag_items; size_t _idx = (size_t)ai; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_499.has_value) {
                                                    __auto_type a = _mv_499.value;
                                                    ({ __auto_type _lst_p = &(args); __auto_type _item = (a); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                } else if (!_mv_499.has_value) {
                                                }
                                            }
                                            break;
                                        }
                                        default: {
                                            break;
                                        }
                                    }
                                } else if (!_mv_497.has_value) {
                                }
                            }
                            break;
                        }
                        default: {
                            break;
                        }
                    }
                    if (string_eq(tag_name, SLOP_STR(""))) {
                        context_ctx_add_error_at(ctx, types_union_type_constructor_message(arena, type_name), context_ctx_sexpr_line(tag_expr), context_ctx_sexpr_col(tag_expr));
                        return SLOP_STR("0");
                    } else {
                        return expr_union_constructor_of_variant(ctx, type_name, c_type_name, tag_name, args, tag_expr);
                    }
                }
            } else if (!_mv_495.has_value) {
                return SLOP_STR("0");
            }
            SLOP_UNREACHABLE();
        }
    }
}

int64_t expr_union_variant_payload_count(context_TranspileContext* ctx, slop_string c_type_name, slop_string tag) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_500 = context_ctx_lookup_field_type(ctx, c_type_name, context_ctx_str(ctx, tag, SLOP_STR("__count")));
    if (_mv_500.has_value) {
        __auto_type _ = _mv_500.value;
        {
            int64_t n = 0;
            while (({ __auto_type _mv = context_ctx_lookup_field_type(ctx, c_type_name, context_ctx_str3(ctx, tag, SLOP_STR("__"), int_to_string((*ctx).arena, n))); _mv.has_value ? ({ __auto_type _ = _mv.value; 1; }) : (0); })) {
                n = (n + 1);
            }
            return n;
        }
    } else if (!_mv_500.has_value) {
        __auto_type _mv_501 = context_ctx_lookup_field_type(ctx, c_type_name, tag);
        if (_mv_501.has_value) {
            __auto_type _ = _mv_501.value;
            return 1;
        } else if (!_mv_501.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    }
    SLOP_UNREACHABLE();
}

slop_string expr_union_constructor_of_variant(context_TranspileContext* ctx, slop_string type_name, slop_string c_type_name, slop_string tag_name, slop_list_types_SExpr_ptr args, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((at != NULL)), "(!= at nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type c_tag_name = ctype_to_c_name(arena, tag_name);
        __auto_type c_tag_enum = context_ctx_str3(ctx, c_type_name, SLOP_STR("_"), c_tag_name);
        __auto_type nargs = ((int64_t)((args).len));
        __auto_type is_variant = ({ __auto_type _mv = context_ctx_resolve_enum_variant_for(ctx, tag_name, c_type_name, at); _mv.has_value ? ({ __auto_type t = _mv.value; string_eq(t, c_type_name); }) : (0); });
        if (!(is_variant)) {
            context_ctx_add_error_at(ctx, context_ctx_str5(ctx, SLOP_STR("'"), tag_name, SLOP_STR("' is not a variant of '"), type_name, SLOP_STR("'")), context_ctx_sexpr_line(at), context_ctx_sexpr_col(at));
            return SLOP_STR("0");
        } else {
            {
                __auto_type want = expr_union_variant_payload_count(ctx, c_type_name, tag_name);
                if (want != nargs) {
                    context_ctx_add_error_at(ctx, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 8 * sizeof(slop_string)), .len = 8, .cap = 8, .arena = arena }; _ll.data[0] = SLOP_STR("variant '"); _ll.data[1] = tag_name; _ll.data[2] = SLOP_STR("' of '"); _ll.data[3] = type_name; _ll.data[4] = SLOP_STR("' takes "); _ll.data[5] = int_to_string(arena, want); _ll.data[6] = SLOP_STR(" payload(s), got "); _ll.data[7] = int_to_string(arena, nargs); _ll; })), context_ctx_sexpr_line(at), context_ctx_sexpr_col(at));
                    return SLOP_STR("0");
                } else if (nargs == 0) {
                    return context_ctx_str5(ctx, SLOP_STR("(("), c_type_name, SLOP_STR("){ .tag = "), c_tag_enum, SLOP_STR(" })"));
                } else if (nargs == 1) {
                    __auto_type _mv_502 = ({ __auto_type _lst = args; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_502.has_value) {
                        __auto_type value_expr = _mv_502.value;
                        return context_ctx_str5(ctx, SLOP_STR("(("), c_type_name, SLOP_STR("){ .tag = "), c_tag_enum, context_ctx_str5(ctx, SLOP_STR(", .data."), c_tag_name, SLOP_STR(" = "), expr_transpile_expr(ctx, value_expr), SLOP_STR(" })")));
                    } else if (!_mv_502.has_value) {
                        return SLOP_STR("0");
                    }
                    SLOP_UNREACHABLE();
                } else {
                    {
                        __auto_type field_init = SLOP_STR("");
                        for (int64_t fi = 0; fi < nargs; fi++) {
                            __auto_type _mv_503 = ({ __auto_type _lst = args; size_t _idx = (size_t)fi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_503.has_value) {
                                __auto_type value_expr = _mv_503.value;
                                {
                                    __auto_type assignment = context_ctx_str4(ctx, SLOP_STR(".f"), int_to_string(arena, fi), SLOP_STR(" = "), expr_transpile_expr(ctx, value_expr));
                                    field_init = ((string_eq(field_init, SLOP_STR(""))) ? assignment : context_ctx_str3(ctx, field_init, SLOP_STR(", "), assignment));
                                }
                            } else if (!_mv_503.has_value) {
                            }
                        }
                        return context_ctx_str5(ctx, SLOP_STR("(("), c_type_name, SLOP_STR("){ .tag = "), c_tag_enum, context_ctx_str5(ctx, SLOP_STR(", .data."), c_tag_name, SLOP_STR(" = { "), field_init, SLOP_STR(" } })")));
                    }
                }
            }
        }
    }
}

slop_string expr_transpile_cond_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        __auto_type result_type = expr_infer_cond_result_c_type(ctx, items);
        __auto_type result = SLOP_STR("");
        int64_t opened = 0;
        uint8_t has_else = 0;
        int64_t i = 1;
        while ((i < len) && !(has_else)) {
            __auto_type _mv_504 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_504.has_value) {
                __auto_type clause_expr = _mv_504.value;
                __auto_type _mv_505 = (*clause_expr);
                switch (_mv_505.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type clause_lst = _mv_505.data.lst;
                        {
                            __auto_type clause_items = clause_lst.items;
                            __auto_type clause_len = ((int64_t)((clause_items).len));
                            if (clause_len >= 2) {
                                __auto_type _mv_506 = ({ __auto_type _lst = clause_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_506.has_value) {
                                    __auto_type test_expr = _mv_506.value;
                                    {
                                        __auto_type is_else = ({ __auto_type _mv = (*test_expr); uint8_t _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type sym = _mv.data.sym; _mr = string_eq(sym.name, SLOP_STR("else")); break; } default: { _mr = 0; break; }  } _mr; });
                                        __auto_type test_c = ((is_else) ? SLOP_STR("") : expr_transpile_expr(ctx, test_expr));
                                        __auto_type body_c = expr_typed_none(ctx, result_type, expr_transpile_body_forms(ctx, clause_items, 1));
                                        if (is_else) {
                                            has_else = 1;
                                            result = context_ctx_str(ctx, result, body_c);
                                        } else {
                                            opened = (opened + 1);
                                            result = context_ctx_str(ctx, result, context_ctx_str5(ctx, SLOP_STR("("), test_c, SLOP_STR(" ? "), body_c, SLOP_STR(" : ")));
                                        }
                                    }
                                } else if (!_mv_506.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_504.has_value) {
            }
            i = (i + 1);
        }
        if ((opened == 0) && !(has_else)) {
            return SLOP_STR("0");
        } else {
            {
                __auto_type closed = ((has_else) ? result : context_ctx_str(ctx, result, ((string_eq(result_type, SLOP_STR("void"))) ? SLOP_STR("((void)0)") : expr_unmatched_match_value(ctx, result_type))));
                int64_t k = 0;
                while (k < opened) {
                    closed = context_ctx_str(ctx, closed, SLOP_STR(")"));
                    k = (k + 1);
                }
                return closed;
            }
        }
    }
}

slop_string expr_transpile_match_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            context_ctx_add_error_at(ctx, SLOP_STR("invalid match expr"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("0");
        } else {
            __auto_type _mv_507 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_507.has_value) {
                __auto_type scrutinee = _mv_507.value;
                {
                    __auto_type scrutinee_c = expr_transpile_expr(ctx, scrutinee);
                    __auto_type patterns = expr_collect_match_patterns(ctx, items);
                    if (expr_is_option_patterns(patterns)) {
                        {
                            __auto_type scrut_type = expr_resolve_type_alias(ctx, expr_infer_expr_slop_type(ctx, scrutinee));
                            if (std_strlib_starts_with(scrut_type, SLOP_STR("(Result "))) {
                                context_ctx_add_error_at(ctx, SLOP_STR("match uses Option patterns (some/none) but scrutinee has Result type - use (ok)/(error) patterns"), context_ctx_sexpr_line(scrutinee), context_ctx_sexpr_col(scrutinee));
                            }
                        }
                        return expr_build_option_match_expr(ctx, scrutinee, scrutinee_c, items);
                    } else if (expr_is_result_patterns(patterns)) {
                        return expr_build_result_match_expr(ctx, scrutinee, scrutinee_c, items);
                    } else if (expr_is_enum_expr_patterns(ctx, patterns)) {
                        return expr_build_enum_match_expr(ctx, scrutinee_c, expr_infer_expr_c_type(ctx, scrutinee), items);
                    } else if (expr_is_union_expr_patterns(ctx, patterns)) {
                        return expr_build_union_match_expr(ctx, scrutinee, scrutinee_c, items);
                    } else {
                        return expr_build_ternary_match_expr(ctx, scrutinee_c, items);
                    }
                }
            } else if (!_mv_507.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("missing match scrutinee"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_list_types_SExpr_ptr expr_collect_match_patterns(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type result = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        int64_t i = 2;
        while (i < len) {
            __auto_type _mv_508 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_508.has_value) {
                __auto_type branch = _mv_508.value;
                __auto_type _mv_509 = (*branch);
                switch (_mv_509.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type branch_lst = _mv_509.data.lst;
                        {
                            __auto_type branch_items = branch_lst.items;
                            if (((int64_t)((branch_items).len)) >= 1) {
                                __auto_type _mv_510 = ({ __auto_type _lst = branch_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_510.has_value) {
                                    __auto_type pattern = _mv_510.value;
                                    ({ __auto_type _lst_p = &(result); __auto_type _item = (pattern); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                } else if (!_mv_510.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_508.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

slop_string expr_get_expr_pattern_tag(types_SExpr* pat_expr) {
    SLOP_PRE(((pat_expr != NULL)), "(!= pat-expr nil)");
    __auto_type _mv_511 = (*pat_expr);
    switch (_mv_511.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_511.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 1) {
                    return SLOP_STR("");
                } else {
                    __auto_type _mv_512 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_512.has_value) {
                        __auto_type head = _mv_512.value;
                        __auto_type _mv_513 = (*head);
                        switch (_mv_513.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_513.data.sym;
                                return sym.name;
                            }
                            default: {
                                return SLOP_STR("");
                            }
                        }
                    } else if (!_mv_512.has_value) {
                        return SLOP_STR("");
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_511.data.sym;
            return sym.name;
        }
        default: {
            return SLOP_STR("");
        }
    }
}

uint8_t expr_is_option_patterns(slop_list_types_SExpr_ptr patterns) {
    {
        __auto_type len = ((int64_t)((patterns).len));
        uint8_t found = 0;
        int64_t i = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_514 = ({ __auto_type _lst = patterns; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_514.has_value) {
                __auto_type pat = _mv_514.value;
                {
                    __auto_type tag = expr_get_expr_pattern_tag(pat);
                    if (string_eq(tag, SLOP_STR("some")) || string_eq(tag, SLOP_STR("none"))) {
                        found = 1;
                    }
                }
            } else if (!_mv_514.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

uint8_t expr_is_result_patterns(slop_list_types_SExpr_ptr patterns) {
    {
        __auto_type len = ((int64_t)((patterns).len));
        uint8_t found = 0;
        int64_t i = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_515 = ({ __auto_type _lst = patterns; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_515.has_value) {
                __auto_type pat = _mv_515.value;
                {
                    __auto_type tag = expr_get_expr_pattern_tag(pat);
                    if (string_eq(tag, SLOP_STR("ok")) || string_eq(tag, SLOP_STR("error"))) {
                        found = 1;
                    }
                }
            } else if (!_mv_515.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

uint8_t expr_is_enum_expr_patterns(context_TranspileContext* ctx, slop_list_types_SExpr_ptr patterns) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((patterns).len));
        uint8_t all_symbols = 1;
        uint8_t has_enum_variant = 0;
        int64_t i = 0;
        while ((i < len) && all_symbols) {
            __auto_type _mv_516 = ({ __auto_type _lst = patterns; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_516.has_value) {
                __auto_type pat_expr = _mv_516.value;
                __auto_type _mv_517 = (*pat_expr);
                switch (_mv_517.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type s = _mv_517.data.sym;
                        {
                            __auto_type name = s.name;
                            if (!(string_eq(name, SLOP_STR("else"))) && !(string_eq(name, SLOP_STR("_")))) {
                                if (context_ctx_enum_variant_known(ctx, name)) {
                                    has_enum_variant = 1;
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        all_symbols = 0;
                        break;
                    }
                }
            } else if (!_mv_516.has_value) {
            }
            i = (i + 1);
        }
        return (all_symbols && has_enum_variant);
    }
}

uint8_t expr_is_union_expr_patterns(context_TranspileContext* ctx, slop_list_types_SExpr_ptr patterns) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((patterns).len));
        uint8_t has_union_variant = 0;
        int64_t i = 0;
        while ((i < len) && !(has_union_variant)) {
            __auto_type _mv_518 = ({ __auto_type _lst = patterns; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_518.has_value) {
                __auto_type pat_expr = _mv_518.value;
                {
                    __auto_type tag = expr_get_expr_pattern_tag(pat_expr);
                    if ((!(string_eq(tag, SLOP_STR("")))) && (!(string_eq(tag, SLOP_STR("some")))) && (!(string_eq(tag, SLOP_STR("none")))) && (!(string_eq(tag, SLOP_STR("ok")))) && (!(string_eq(tag, SLOP_STR("error")))) && (!(string_eq(tag, SLOP_STR("else")))) && (!(string_eq(tag, SLOP_STR("_"))))) {
                        if (context_ctx_enum_variant_known(ctx, tag)) {
                            has_union_variant = 1;
                        }
                    }
                }
            } else if (!_mv_518.has_value) {
            }
            i = (i + 1);
        }
        return has_union_variant;
    }
}

slop_option_string expr_get_expr_binding_name(types_SExpr* pat_expr) {
    SLOP_PRE(((pat_expr != NULL)), "(!= pat-expr nil)");
    __auto_type _mv_519 = (*pat_expr);
    switch (_mv_519.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_519.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 2) {
                    return (slop_option_string){.has_value = false};
                } else {
                    __auto_type _mv_520 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_520.has_value) {
                        __auto_type binding = _mv_520.value;
                        __auto_type _mv_521 = (*binding);
                        switch (_mv_521.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_521.data.sym;
                                return (slop_option_string){.has_value = 1, .value = sym.name};
                            }
                            default: {
                                return (slop_option_string){.has_value = false};
                            }
                        }
                    } else if (!_mv_520.has_value) {
                        return (slop_option_string){.has_value = false};
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        default: {
            return (slop_option_string){.has_value = false};
        }
    }
}

slop_string expr_get_match_branch_body(context_TranspileContext* ctx, slop_list_types_SExpr_ptr branch_items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (((int64_t)((branch_items).len)) < 2) {
        return SLOP_STR("0");
    } else {
        return expr_transpile_body_forms(ctx, branch_items, 1);
    }
}

slop_string expr_transpile_body_forms(context_TranspileContext* ctx, slop_list_types_SExpr_ptr forms, int64_t start) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((forms).len));
        if ((len - start) == 1) {
            __auto_type _mv_522 = ({ __auto_type _lst = forms; size_t _idx = (size_t)start; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_522.has_value) {
                __auto_type form = _mv_522.value;
                return expr_transpile_expr(ctx, form);
            } else if (!_mv_522.has_value) {
                return SLOP_STR("0");
            }
            SLOP_UNREACHABLE();
        } else {
            {
                __auto_type out = SLOP_STR("({ ");
                int64_t k = start;
                while (k < len) {
                    __auto_type _mv_523 = ({ __auto_type _lst = forms; size_t _idx = (size_t)k; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_523.has_value) {
                        __auto_type form = _mv_523.value;
                        out = context_ctx_str3(ctx, out, expr_transpile_expr(ctx, form), SLOP_STR("; "));
                    } else if (!_mv_523.has_value) {
                    }
                    k = (k + 1);
                }
                return context_ctx_str(ctx, out, SLOP_STR("})"));
            }
        }
    }
}

slop_string expr_transpile_branch_body_with_binding(context_TranspileContext* ctx, types_SExpr* scrutinee, slop_list_types_SExpr_ptr branch_items, slop_string binding_name, slop_string inner_slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((scrutinee != NULL)), "(!= scrutinee nil)");
    context_ctx_push_scope(ctx);
    if (!(string_eq(binding_name, SLOP_STR("")))) {
        {
            __auto_type arena = (*ctx).arena;
            __auto_type c_name = ctype_to_c_name(arena, binding_name);
            __auto_type is_ptr = std_strlib_starts_with(inner_slop_type, SLOP_STR("(Ptr "));
            __auto_type c_type = ((is_ptr) ? expr_slop_value_type_to_c_type(ctx, inner_slop_type) : SLOP_STR("auto"));
            context_ctx_bind_var(ctx, (context_VarEntry){binding_name, c_name, c_type, inner_slop_type, is_ptr, 0, 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_bound});
        }
    }
    {
        __auto_type result = expr_get_match_branch_body(ctx, branch_items);
        context_ctx_pop_scope(ctx);
        return result;
    }
}

void expr_unsupported_payload_literal(context_TranspileContext* ctx, types_SExpr* pattern) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((pattern != NULL)), "(!= pattern nil)");
    context_ctx_add_error_at(ctx, SLOP_STR("a literal pattern in an Option or Result payload is not supported; bind the payload and test it in the body"), context_ctx_sexpr_line(pattern), context_ctx_sexpr_col(pattern));
}

uint8_t expr_is_catch_all_arm(types_SExpr* arm) {
    SLOP_PRE(((arm != NULL)), "(!= arm nil)");
    __auto_type _mv_524 = (*arm);
    switch (_mv_524.tag) {
        case types_SExpr_lst:
        {
            __auto_type arm_lst = _mv_524.data.lst;
            __auto_type _mv_525 = ({ __auto_type _lst = arm_lst.items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_525.has_value) {
                __auto_type pattern = _mv_525.value;
                {
                    __auto_type tag = expr_get_expr_pattern_tag(pattern);
                    return (string_eq(tag, SLOP_STR("else")) || string_eq(tag, SLOP_STR("_")));
                }
            } else if (!_mv_525.has_value) {
                return 0;
            }
            SLOP_UNREACHABLE();
        }
        default: {
            return 0;
        }
    }
}

uint8_t expr_second_catch_all(context_TranspileContext* ctx, types_SExpr* arm, uint8_t has_else) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((arm != NULL)), "(!= arm nil)");
    if (has_else && expr_is_catch_all_arm(arm)) {
        context_ctx_add_error_at(ctx, SLOP_STR("a second catch-all arm (_ or else) can never match"), context_ctx_sexpr_line(arm), context_ctx_sexpr_col(arm));
        return 1;
    } else {
        return 0;
    }
}

uint8_t expr_match_has_wildcard_arm(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type patterns = expr_collect_match_patterns(ctx, items);
        __auto_type n = ((int64_t)((patterns).len));
        uint8_t found = 0;
        int64_t i = 0;
        while ((i < n) && !(found)) {
            __auto_type _mv_526 = ({ __auto_type _lst = patterns; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_526.has_value) {
                __auto_type pat = _mv_526.value;
                {
                    __auto_type tag = expr_get_expr_pattern_tag(pat);
                    if (string_eq(tag, SLOP_STR("else")) || string_eq(tag, SLOP_STR("_"))) {
                        found = 1;
                    }
                }
            } else if (!_mv_526.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_string expr_unmatched_match_value(context_TranspileContext* ctx, slop_string result_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return context_ctx_str3(ctx, SLOP_STR("({ SLOP_UNREACHABLE(); ("), result_type, SLOP_STR("){0}; })"));
}

uint8_t expr_match_needs_trap(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, slop_string result_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (!(string_eq(result_type, SLOP_STR("void"))) && !(expr_match_has_wildcard_arm(ctx, items)));
}

slop_string expr_matched_flag_decl(uint8_t track) {
    if (track) {
        return SLOP_STR(" _mr = {0}; int _mm = 0; ");
    } else {
        return SLOP_STR(" _mr = {0}; ");
    }
}

slop_string expr_matched_flag_trap(uint8_t track) {
    if (track) {
        return SLOP_STR("if (!_mm) { SLOP_UNREACHABLE(); } ");
    } else {
        return SLOP_STR("");
    }
}

slop_string expr_bind_union_case_payloads(context_TranspileContext* ctx, slop_string type_name, slop_string tag, types_SExpr* pattern) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((pattern != NULL)), "(!= pattern nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type c_tag = ctype_to_c_name(arena, tag);
        __auto_type is_multi = ({ __auto_type _mv = context_ctx_lookup_field_type(ctx, type_name, context_ctx_str(ctx, tag, SLOP_STR("__count"))); _mv.has_value ? ({ __auto_type _ = _mv.value; 1; }) : (0); });
        __auto_type decls = SLOP_STR("");
        __auto_type _mv_527 = (*pattern);
        switch (_mv_527.tag) {
            case types_SExpr_lst:
            {
                __auto_type pat_lst = _mv_527.data.lst;
                {
                    __auto_type pat_items = pat_lst.items;
                    __auto_type pat_len = ((int64_t)((pat_items).len));
                    for (int64_t bi = 1; bi < pat_len; bi++) {
                        __auto_type _mv_528 = ({ __auto_type _lst = pat_items; size_t _idx = (size_t)bi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_528.has_value) {
                            __auto_type binding_expr = _mv_528.value;
                            __auto_type _mv_529 = (*binding_expr);
                            switch (_mv_529.tag) {
                                case types_SExpr_sym:
                                {
                                    __auto_type s = _mv_529.data.sym;
                                    {
                                        __auto_type binding_name = s.name;
                                        __auto_type field_idx = (bi - 1);
                                        __auto_type field_key = ((is_multi) ? context_ctx_str3(ctx, tag, SLOP_STR("__"), int_to_string(arena, field_idx)) : tag);
                                        __auto_type has_field = (((is_multi || (bi == 1))) ? ({ __auto_type _mv = context_ctx_lookup_field_slop_type(ctx, type_name, field_key); _mv.has_value ? ({ __auto_type _ = _mv.value; 1; }) : (0); }) : 0);
                                        if (!(has_field)) {
                                            context_ctx_add_error_at(ctx, context_ctx_str5(ctx, SLOP_STR("pattern binds more payloads than variant '"), tag, SLOP_STR("' of '"), type_name, SLOP_STR("' has")), context_ctx_sexpr_line(binding_expr), context_ctx_sexpr_col(binding_expr));
                                        } else if (string_eq(binding_name, SLOP_STR("_"))) {
                                        } else {
                                            {
                                                __auto_type payload_slop_type = ({ __auto_type _mv = context_ctx_lookup_field_slop_type(ctx, type_name, field_key); _mv.has_value ? ({ __auto_type st = _mv.value; st; }) : (SLOP_STR("")); });
                                                __auto_type is_ptr = std_strlib_starts_with(payload_slop_type, SLOP_STR("(Ptr "));
                                                __auto_type c_type = ((is_ptr) ? expr_slop_value_type_to_c_type(ctx, payload_slop_type) : SLOP_STR("auto"));
                                                __auto_type c_binding = ctype_to_c_name(arena, binding_name);
                                                __auto_type access = ((is_multi) ? context_ctx_str4(ctx, SLOP_STR("_mv.data."), c_tag, SLOP_STR(".f"), int_to_string(arena, field_idx)) : context_ctx_str(ctx, SLOP_STR("_mv.data."), c_tag));
                                                context_ctx_bind_var(ctx, (context_VarEntry){binding_name, c_binding, c_type, payload_slop_type, is_ptr, 0, 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_bound});
                                                decls = context_ctx_str(ctx, decls, context_ctx_str5(ctx, SLOP_STR("__auto_type "), c_binding, SLOP_STR(" = "), access, SLOP_STR("; ")));
                                            }
                                        }
                                    }
                                    break;
                                }
                                default: {
                                    break;
                                }
                            }
                        } else if (!_mv_528.has_value) {
                        }
                    }
                }
                break;
            }
            default: {
                break;
            }
        }
        return decls;
    }
}

slop_string expr_build_option_match_expr(context_TranspileContext* ctx, types_SExpr* scrutinee, slop_string scrutinee_c, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((scrutinee != NULL)), "(!= scrutinee nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type some_body = SLOP_STR("0");
        __auto_type none_body = SLOP_STR("0");
        __auto_type some_binding = SLOP_STR("");
        __auto_type else_body = SLOP_STR("");
        uint8_t saw_some = 0;
        uint8_t saw_none = 0;
        int64_t i = 2;
        while (i < len) {
            __auto_type _mv_530 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_530.has_value) {
                __auto_type branch = _mv_530.value;
                __auto_type _mv_531 = (*branch);
                switch (_mv_531.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type branch_lst = _mv_531.data.lst;
                        {
                            __auto_type branch_items = branch_lst.items;
                            if (((int64_t)((branch_items).len)) >= 2) {
                                __auto_type _mv_532 = ({ __auto_type _lst = branch_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_532.has_value) {
                                    __auto_type pattern = _mv_532.value;
                                    {
                                        __auto_type tag = expr_get_expr_pattern_tag(pattern);
                                        if (expr_pattern_has_literal_payload(pattern)) {
                                            expr_unsupported_payload_literal(ctx, pattern);
                                        } else if (string_eq(tag, SLOP_STR("some"))) {
                                            saw_some = 1;
                                            __auto_type _mv_533 = expr_get_expr_binding_name(pattern);
                                            if (_mv_533.has_value) {
                                                __auto_type name = _mv_533.value;
                                                some_binding = name;
                                                some_body = expr_transpile_branch_body_with_binding(ctx, scrutinee, branch_items, name, expr_infer_option_inner_slop_type(ctx, scrutinee));
                                            } else if (!_mv_533.has_value) {
                                                some_body = expr_get_match_branch_body(ctx, branch_items);
                                            }
                                        } else if (string_eq(tag, SLOP_STR("none"))) {
                                            saw_none = 1;
                                            none_body = expr_get_match_branch_body(ctx, branch_items);
                                        } else if (string_eq(tag, SLOP_STR("else")) || string_eq(tag, SLOP_STR("_"))) {
                                            else_body = expr_get_match_branch_body(ctx, branch_items);
                                        } else {
                                        }
                                    }
                                } else if (!_mv_532.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_530.has_value) {
            }
            i = (i + 1);
        }
        if (!(string_eq(else_body, SLOP_STR("")))) {
            if (!(saw_some)) {
                some_body = else_body;
            }
            if (!(saw_none)) {
                none_body = else_body;
            }
        }
        {
            __auto_type result_type = expr_infer_match_result_c_type(ctx, items);
            if (string_eq(else_body, SLOP_STR("")) && !(string_eq(result_type, SLOP_STR("void")))) {
                if (!(saw_some)) {
                    some_body = expr_unmatched_match_value(ctx, result_type);
                }
                if (!(saw_none)) {
                    none_body = expr_unmatched_match_value(ctx, result_type);
                }
            }
            if (string_eq(some_binding, SLOP_STR(""))) {
                return expr_build_option_match_no_binding(ctx, scrutinee_c, some_body, none_body, result_type);
            } else {
                return expr_build_option_match_with_binding(ctx, arena, scrutinee_c, some_binding, some_body, none_body, result_type);
            }
        }
    }
}

slop_string expr_build_option_match_no_binding(context_TranspileContext* ctx, slop_string scrutinee_c, slop_string some_body, slop_string none_body, slop_string result_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (string_eq(result_type, SLOP_STR("void"))) {
        {
            __auto_type s1 = context_ctx_str(ctx, SLOP_STR("({ __auto_type _mv = "), scrutinee_c);
            __auto_type s2 = context_ctx_str(ctx, s1, SLOP_STR("; if (_mv.has_value) { "));
            __auto_type s3 = context_ctx_str(ctx, s2, some_body);
            __auto_type s4 = context_ctx_str(ctx, s3, SLOP_STR("; } else { "));
            __auto_type s5 = context_ctx_str(ctx, s4, none_body);
            __auto_type s6 = context_ctx_str(ctx, s5, SLOP_STR("; } (void)0; })"));
            return s6;
        }
    } else {
        {
            __auto_type typed_none_body = expr_typed_none(ctx, result_type, none_body);
            __auto_type s1 = context_ctx_str(ctx, SLOP_STR("({ __auto_type _mv = "), scrutinee_c);
            __auto_type s2 = context_ctx_str(ctx, s1, SLOP_STR("; _mv.has_value ? ("));
            __auto_type s3 = context_ctx_str(ctx, s2, some_body);
            __auto_type s4 = context_ctx_str(ctx, s3, SLOP_STR(") : ("));
            __auto_type s5 = context_ctx_str(ctx, s4, typed_none_body);
            __auto_type s6 = context_ctx_str(ctx, s5, SLOP_STR("); })"));
            return s6;
        }
    }
}

slop_string expr_build_option_match_with_binding(context_TranspileContext* ctx, slop_arena* arena, slop_string scrutinee_c, slop_string binding, slop_string some_body, slop_string none_body, slop_string result_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type var_c = ctype_to_c_name(arena, binding);
        if (string_eq(result_type, SLOP_STR("void"))) {
            {
                __auto_type s1 = context_ctx_str(ctx, SLOP_STR("({ __auto_type _mv = "), scrutinee_c);
                __auto_type s2 = context_ctx_str(ctx, s1, SLOP_STR("; if (_mv.has_value) { __auto_type "));
                __auto_type s3 = context_ctx_str(ctx, s2, var_c);
                __auto_type s4 = context_ctx_str(ctx, s3, SLOP_STR(" = _mv.value; "));
                __auto_type s5 = context_ctx_str(ctx, s4, some_body);
                __auto_type s6 = context_ctx_str(ctx, s5, SLOP_STR("; } else { "));
                __auto_type s7 = context_ctx_str(ctx, s6, none_body);
                __auto_type s8 = context_ctx_str(ctx, s7, SLOP_STR("; } (void)0; })"));
                return s8;
            }
        } else {
            {
                __auto_type typed_none_body = expr_typed_none(ctx, result_type, none_body);
                __auto_type s1 = context_ctx_str(ctx, SLOP_STR("({ __auto_type _mv = "), scrutinee_c);
                __auto_type s2 = context_ctx_str(ctx, s1, SLOP_STR("; _mv.has_value ? ({ __auto_type "));
                __auto_type s3 = context_ctx_str(ctx, s2, var_c);
                __auto_type s4 = context_ctx_str(ctx, s3, SLOP_STR(" = _mv.value; "));
                __auto_type s5 = context_ctx_str(ctx, s4, some_body);
                __auto_type s6 = context_ctx_str(ctx, s5, SLOP_STR("; }) : ("));
                __auto_type s7 = context_ctx_str(ctx, s6, typed_none_body);
                __auto_type s8 = context_ctx_str(ctx, s7, SLOP_STR("); })"));
                return s8;
            }
        }
    }
}

slop_string expr_infer_cond_result_c_type(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 2) {
            return SLOP_STR("int64_t");
        } else {
            __auto_type _mv_534 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_534.has_value) {
                __auto_type first_clause = _mv_534.value;
                __auto_type _mv_535 = (*first_clause);
                switch (_mv_535.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type clause_lst = _mv_535.data.lst;
                        {
                            __auto_type clause_items = clause_lst.items;
                            __auto_type clause_len = ((int64_t)((clause_items).len));
                            if (clause_len < 2) {
                                return SLOP_STR("int64_t");
                            } else {
                                __auto_type _mv_536 = ({ __auto_type _lst = clause_items; size_t _idx = (size_t)(clause_len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_536.has_value) {
                                    __auto_type body_expr = _mv_536.value;
                                    return expr_infer_expr_c_type(ctx, body_expr);
                                } else if (!_mv_536.has_value) {
                                    return SLOP_STR("int64_t");
                                }
                                SLOP_UNREACHABLE();
                            }
                        }
                    }
                    default: {
                        return SLOP_STR("int64_t");
                    }
                }
            } else if (!_mv_534.has_value) {
                return SLOP_STR("int64_t");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_infer_match_branch_body_type(context_TranspileContext* ctx, types_SExpr* branch) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((branch != NULL)), "(!= branch nil)");
    __auto_type _mv_537 = (*branch);
    switch (_mv_537.tag) {
        case types_SExpr_lst:
        {
            __auto_type branch_lst = _mv_537.data.lst;
            {
                __auto_type branch_items = branch_lst.items;
                __auto_type branch_len = ((int64_t)((branch_items).len));
                if (branch_len < 2) {
                    return SLOP_STR("__type_error__");
                } else {
                    __auto_type _mv_538 = ({ __auto_type _lst = branch_items; size_t _idx = (size_t)(branch_len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_538.has_value) {
                        __auto_type body_expr = _mv_538.value;
                        return expr_infer_expr_c_type(ctx, body_expr);
                    } else if (!_mv_538.has_value) {
                        return SLOP_STR("__type_error__");
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        default: {
            return SLOP_STR("__type_error__");
        }
    }
}

slop_string expr_infer_match_result_c_type(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        int64_t i = 2;
        __auto_type result = SLOP_STR("__type_error__");
        __auto_type partial = SLOP_STR("__type_error__");
        if (len < 3) {
            return SLOP_STR("int64_t");
        } else {
            while ((i < len) && string_eq(result, SLOP_STR("__type_error__"))) {
                __auto_type _mv_539 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_539.has_value) {
                    __auto_type branch = _mv_539.value;
                    {
                        __auto_type t = expr_infer_match_branch_body_type(ctx, branch);
                        if (string_eq(t, SLOP_STR("__type_error__"))) {
                        } else if (expr_is_partial_result_c_type(t)) {
                            if (string_eq(partial, SLOP_STR("__type_error__"))) {
                                partial = t;
                            }
                        } else {
                            result = t;
                        }
                    }
                } else if (!_mv_539.has_value) {
                }
                i = (i + 1);
            }
            if (!(string_eq(result, SLOP_STR("__type_error__")))) {
                return result;
            } else if (!(string_eq(partial, SLOP_STR("__type_error__")))) {
                return partial;
            } else {
                return SLOP_STR("int64_t");
            }
        }
    }
}

uint8_t expr_is_partial_result_c_type(slop_string t) {
    return ((string_eq(t, SLOP_STR("void*"))) || (std_strlib_contains(t, SLOP_STR("TRANSPILER_ERROR"))) || (std_strlib_starts_with(t, SLOP_STR("slop_result_void_"))) || (string_eq(t, SLOP_STR("_slop_option_generic"))));
}

slop_string expr_slop_type_to_c_type(context_TranspileContext* ctx, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_540 = context_ctx_lookup_type(ctx, slop_type);
        if (_mv_540.has_value) {
            __auto_type entry = _mv_540.value;
            return entry.c_name;
        } else if (!_mv_540.has_value) {
            if (std_strlib_starts_with(slop_type, SLOP_STR("(Ptr "))) {
                {
                    __auto_type inner = std_strlib_substring(arena, slop_type, 5, SLOP_RANGE(int64_t, ({ __auto_type _mm_541 = ((((int64_t)(string_len(slop_type))) - 6)); ((0) > _mm_541 ? (0) : _mm_541); }), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:5161:57"));
                    return context_ctx_str(ctx, expr_slop_type_to_c_type(ctx, inner), SLOP_STR("*"));
                }
            } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Map ")) || std_strlib_starts_with(slop_type, SLOP_STR("(Set "))) {
                return SLOP_STR("slop_map*");
            } else if (std_strlib_starts_with(slop_type, SLOP_STR("(List "))) {
                {
                    __auto_type inner = std_strlib_substring(arena, slop_type, 6, SLOP_RANGE(int64_t, ({ __auto_type _mm_542 = ((((int64_t)(string_len(slop_type))) - 7)); ((0) > _mm_542 ? (0) : _mm_542); }), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:5168:57"));
                    return context_ctx_str(ctx, SLOP_STR("slop_list_"), context_ctx_type_id(ctx, expr_slop_type_to_c_type(ctx, inner)));
                }
            } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Option "))) {
                {
                    __auto_type inner = std_strlib_substring(arena, slop_type, 8, SLOP_RANGE(int64_t, ({ __auto_type _mm_543 = ((((int64_t)(string_len(slop_type))) - 9)); ((0) > _mm_543 ? (0) : _mm_543); }), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:5172:57"));
                    return context_ctx_str(ctx, SLOP_STR("slop_option_"), context_ctx_type_id(ctx, expr_slop_type_to_c_type(ctx, inner)));
                }
            } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Chan "))) {
                {
                    __auto_type inner = std_strlib_substring(arena, slop_type, 6, SLOP_RANGE(int64_t, ({ __auto_type _mm_544 = ((((int64_t)(string_len(slop_type))) - 7)); ((0) > _mm_544 ? (0) : _mm_544); }), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:5176:57"));
                    return context_ctx_str(ctx, SLOP_STR("slop_chan_"), context_ctx_type_id(ctx, expr_slop_type_to_c_type(ctx, inner)));
                }
            } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Thread "))) {
                {
                    __auto_type inner = std_strlib_substring(arena, slop_type, 8, SLOP_RANGE(int64_t, ({ __auto_type _mm_545 = ((((int64_t)(string_len(slop_type))) - 9)); ((0) > _mm_545 ? (0) : _mm_545); }), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:5180:57"));
                    return context_ctx_str(ctx, SLOP_STR("slop_thread_"), context_ctx_type_id(ctx, expr_slop_type_to_c_type(ctx, inner)));
                }
            } else {
                return slop_type;
            }
        }
        SLOP_UNREACHABLE();
    }
}

slop_string expr_infer_expr_c_type(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type checker_type = ({ __auto_type _mv = ctype_get_node_resolved_type(expr); _mv.has_value ? ({ __auto_type rt = _mv.value; ({ __auto_type _mv = expr_checker_c_type(ctx, rt); _mv.has_value ? ({ __auto_type c_type = _mv.value; c_type; }) : (SLOP_STR("")); }); }) : (SLOP_STR("")); });
        if (string_len(checker_type) > 0) {
            return checker_type;
        } else {
            context_ctx_warn_fallback(ctx, expr, SLOP_STR("infer-expr-c-type"));
            __auto_type _mv_546 = (*expr);
            switch (_mv_546.tag) {
                case types_SExpr_str:
                {
                    __auto_type _ = _mv_546.data.str;
                    return SLOP_STR("slop_string");
                }
                case types_SExpr_num:
                {
                    __auto_type num = _mv_546.data.num;
                    if (num.is_float) {
                        return SLOP_STR("double");
                    } else {
                        return SLOP_STR("int64_t");
                    }
                }
                case types_SExpr_sym:
                {
                    __auto_type sym = _mv_546.data.sym;
                    {
                        __auto_type name = sym.name;
                        __auto_type _mv_547 = context_ctx_lookup_var(ctx, name);
                        if (_mv_547.has_value) {
                            __auto_type entry = _mv_547.value;
                            {
                                __auto_type c_type = entry.c_type;
                                __auto_type slop_type = entry.slop_type;
                                if (string_eq(c_type, SLOP_STR("auto")) || (string_len(c_type) == 0)) {
                                    if (string_len(slop_type) > 0) {
                                        return expr_slop_type_to_c_type(ctx, slop_type);
                                    } else {
                                        return SLOP_STR("int64_t");
                                    }
                                } else {
                                    return c_type;
                                }
                            }
                        } else if (!_mv_547.has_value) {
                            return SLOP_STR("int64_t");
                        }
                        SLOP_UNREACHABLE();
                    }
                }
                case types_SExpr_lst:
                {
                    __auto_type lst = _mv_546.data.lst;
                    {
                        __auto_type items = lst.items;
                        if (((int64_t)((items).len)) < 1) {
                            return SLOP_STR("int64_t");
                        } else {
                            __auto_type _mv_548 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_548.has_value) {
                                __auto_type head = _mv_548.value;
                                __auto_type _mv_549 = (*head);
                                switch (_mv_549.tag) {
                                    case types_SExpr_sym:
                                    {
                                        __auto_type sym = _mv_549.data.sym;
                                        {
                                            __auto_type op = sym.name;
                                            if (({ __auto_type _mv = context_ctx_lookup_func(ctx, op); _mv.has_value ? ({ __auto_type func_entry = _mv.value; func_entry.returns_string; }) : (0); })) {
                                                return SLOP_STR("slop_string");
                                            } else if (string_eq(op, SLOP_STR("."))) {
                                                return expr_infer_field_c_type_from_items(ctx, items);
                                            } else if (string_eq(op, SLOP_STR("let")) || string_eq(op, SLOP_STR("let*"))) {
                                                if (((int64_t)((items).len)) < 3) {
                                                    return SLOP_STR("int64_t");
                                                } else {
                                                    __auto_type _mv_550 = ({ __auto_type _lst = items; size_t _idx = (size_t)(((int64_t)((items).len)) - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_550.has_value) {
                                                        __auto_type body = _mv_550.value;
                                                        return expr_infer_expr_c_type(ctx, body);
                                                    } else if (!_mv_550.has_value) {
                                                        return SLOP_STR("int64_t");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("do"))) {
                                                if (((int64_t)((items).len)) < 2) {
                                                    return SLOP_STR("void");
                                                } else {
                                                    __auto_type _mv_551 = ({ __auto_type _lst = items; size_t _idx = (size_t)(((int64_t)((items).len)) - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_551.has_value) {
                                                        __auto_type last_expr = _mv_551.value;
                                                        return expr_infer_expr_c_type(ctx, last_expr);
                                                    } else if (!_mv_551.has_value) {
                                                        return SLOP_STR("void");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("cond"))) {
                                                return expr_infer_cond_result_c_type(ctx, items);
                                            } else if (string_eq(op, SLOP_STR("with-arena"))) {
                                                if (((int64_t)((items).len)) < 3) {
                                                    return SLOP_STR("int64_t");
                                                } else {
                                                    __auto_type _mv_552 = ({ __auto_type _lst = items; size_t _idx = (size_t)(((int64_t)((items).len)) - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_552.has_value) {
                                                        __auto_type body = _mv_552.value;
                                                        return expr_infer_expr_c_type(ctx, body);
                                                    } else if (!_mv_552.has_value) {
                                                        return SLOP_STR("int64_t");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("match"))) {
                                                return expr_infer_match_result_c_type(ctx, items);
                                            } else if (string_eq(op, SLOP_STR("if"))) {
                                                if (((int64_t)((items).len)) < 3) {
                                                    return SLOP_STR("int64_t");
                                                } else {
                                                    __auto_type _mv_553 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_553.has_value) {
                                                        __auto_type then_expr = _mv_553.value;
                                                        return expr_infer_expr_c_type(ctx, then_expr);
                                                    } else if (!_mv_553.has_value) {
                                                        return SLOP_STR("int64_t");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("some"))) {
                                                if (((int64_t)((items).len)) < 2) {
                                                    context_ctx_add_error_at(ctx, SLOP_STR("some constructor requires a value"), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                                    return SLOP_STR("__type_error__");
                                                } else {
                                                    __auto_type _mv_554 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_554.has_value) {
                                                        __auto_type val_expr = _mv_554.value;
                                                        {
                                                            __auto_type val_type = expr_infer_expr_c_type(ctx, val_expr);
                                                            if (string_eq(val_type, SLOP_STR("slop_string"))) {
                                                                return SLOP_STR("slop_option_string");
                                                            } else if (string_eq(val_type, SLOP_STR("int64_t"))) {
                                                                return SLOP_STR("slop_option_int");
                                                            } else if (string_eq(val_type, SLOP_STR("double"))) {
                                                                return SLOP_STR("slop_option_float");
                                                            } else if (std_strlib_ends_with(val_type, SLOP_STR("*"))) {
                                                                {
                                                                    __auto_type ctx_arena = (*ctx).arena;
                                                                    __auto_type base_type = expr_strip_pointer_suffix(ctx_arena, val_type);
                                                                    return context_ctx_str3(ctx, SLOP_STR("slop_option_"), base_type, SLOP_STR("_ptr"));
                                                                }
                                                            } else {
                                                                return expr_c_type_to_option_type_name(ctx, val_type);
                                                            }
                                                        }
                                                    } else if (!_mv_554.has_value) {
                                                        context_ctx_add_error_at(ctx, SLOP_STR("some constructor: missing value expression"), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                                        return SLOP_STR("__type_error__");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("none"))) {
                                                __auto_type _mv_555 = context_ctx_get_current_return_type(ctx);
                                                if (_mv_555.has_value) {
                                                    __auto_type ret_type = _mv_555.value;
                                                    if (std_strlib_starts_with(ret_type, SLOP_STR("slop_option_"))) {
                                                        return ret_type;
                                                    } else {
                                                        return SLOP_STR("slop_option_int");
                                                    }
                                                } else if (!_mv_555.has_value) {
                                                    return SLOP_STR("slop_option_int");
                                                }
                                                SLOP_UNREACHABLE();
                                            } else if (string_eq(op, SLOP_STR("list-push"))) {
                                                return SLOP_STR("void");
                                            } else if (string_eq(op, SLOP_STR("list-set"))) {
                                                return SLOP_STR("bool");
                                            } else if (string_eq(op, SLOP_STR("set!"))) {
                                                return SLOP_STR("void");
                                            } else if (string_eq(op, SLOP_STR("cast"))) {
                                                if (((int64_t)((items).len)) < 2) {
                                                    return SLOP_STR("void*");
                                                } else {
                                                    __auto_type _mv_556 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_556.has_value) {
                                                        __auto_type type_expr = _mv_556.value;
                                                        return context_to_c_type_prefixed(ctx, type_expr);
                                                    } else if (!_mv_556.has_value) {
                                                        return SLOP_STR("void*");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("deref"))) {
                                                if (((int64_t)((items).len)) < 2) {
                                                    return SLOP_STR("int64_t");
                                                } else {
                                                    __auto_type _mv_557 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_557.has_value) {
                                                        __auto_type inner = _mv_557.value;
                                                        {
                                                            __auto_type inner_type = expr_infer_expr_c_type(ctx, inner);
                                                            if (std_strlib_ends_with(inner_type, SLOP_STR("*"))) {
                                                                return expr_strip_pointer_suffix((*ctx).arena, inner_type);
                                                            } else {
                                                                return inner_type;
                                                            }
                                                        }
                                                    } else if (!_mv_557.has_value) {
                                                        return SLOP_STR("int64_t");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("string-concat"))) {
                                                return SLOP_STR("slop_string");
                                            } else if ((string_eq(op, SLOP_STR("list-len"))) || (string_eq(op, SLOP_STR("map-len"))) || (string_eq(op, SLOP_STR("set-len")))) {
                                                return SLOP_STR("int64_t");
                                            } else if (string_eq(op, SLOP_STR("is-none")) || string_eq(op, SLOP_STR("is-some"))) {
                                                return SLOP_STR("bool");
                                            } else if (string_eq(op, SLOP_STR("string-len"))) {
                                                return SLOP_STR("int64_t");
                                            } else if (string_eq(op, SLOP_STR("string-eq"))) {
                                                return SLOP_STR("uint8_t");
                                            } else if (string_eq(op, SLOP_STR("addr"))) {
                                                if (((int64_t)((items).len)) < 2) {
                                                    return SLOP_STR("void*");
                                                } else {
                                                    __auto_type _mv_558 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_558.has_value) {
                                                        __auto_type inner = _mv_558.value;
                                                        return context_ctx_str3(ctx, expr_infer_expr_c_type(ctx, inner), SLOP_STR("*"), SLOP_STR(""));
                                                    } else if (!_mv_558.has_value) {
                                                        return SLOP_STR("void*");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("send")) || std_strlib_ends_with(op, SLOP_STR(":send"))) {
                                                return context_ctx_str3(ctx, SLOP_STR("slop_result_void_"), context_ctx_module_c_prefix(ctx, SLOP_STR("thread")), SLOP_STR("_ChanError"));
                                            } else if (string_eq(op, SLOP_STR("recv")) || std_strlib_ends_with(op, SLOP_STR(":recv"))) {
                                                if (((int64_t)((items).len)) < 2) {
                                                    return context_ctx_str3(ctx, SLOP_STR("slop_result_int64_t_"), context_ctx_module_c_prefix(ctx, SLOP_STR("thread")), SLOP_STR("_ChanError"));
                                                } else {
                                                    __auto_type _mv_559 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_559.has_value) {
                                                        __auto_type chan_arg = _mv_559.value;
                                                        {
                                                            __auto_type chan_c_type = expr_infer_expr_c_type(ctx, chan_arg);
                                                            __auto_type chan_type = expr_strip_pointer_suffix((*ctx).arena, chan_c_type);
                                                            if (std_strlib_starts_with(chan_type, SLOP_STR("slop_chan_"))) {
                                                                {
                                                                    __auto_type inner_id = expr_substring_after_prefix((*ctx).arena, chan_type, SLOP_STR("slop_chan_"));
                                                                    return context_ctx_str3(ctx, SLOP_STR("slop_result_"), inner_id, context_ctx_str3(ctx, SLOP_STR("_"), context_ctx_module_c_prefix(ctx, SLOP_STR("thread")), SLOP_STR("_ChanError")));
                                                                }
                                                            } else {
                                                                return context_ctx_str3(ctx, SLOP_STR("slop_result_int64_t_"), context_ctx_module_c_prefix(ctx, SLOP_STR("thread")), SLOP_STR("_ChanError"));
                                                            }
                                                        }
                                                    } else if (!_mv_559.has_value) {
                                                        return context_ctx_str3(ctx, SLOP_STR("slop_result_int64_t_"), context_ctx_module_c_prefix(ctx, SLOP_STR("thread")), SLOP_STR("_ChanError"));
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("join")) || std_strlib_ends_with(op, SLOP_STR(":join"))) {
                                                return SLOP_STR("int64_t");
                                            } else if (string_eq(op, SLOP_STR("spawn")) || std_strlib_ends_with(op, SLOP_STR(":spawn"))) {
                                                return SLOP_STR("slop_thread*");
                                            } else if (string_eq(op, SLOP_STR("chan-buffered")) || std_strlib_ends_with(op, SLOP_STR(":chan-buffered"))) {
                                                if (((int64_t)((items).len)) < 4) {
                                                    return SLOP_STR("slop_chan_int*");
                                                } else {
                                                    __auto_type _mv_560 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_560.has_value) {
                                                        __auto_type type_expr = _mv_560.value;
                                                        {
                                                            __auto_type elem_c = context_to_c_type_prefixed(ctx, type_expr);
                                                            __auto_type elem_id = context_ctx_type_id(ctx, elem_c);
                                                            return context_ctx_str3(ctx, SLOP_STR("slop_chan_"), elem_id, SLOP_STR("*"));
                                                        }
                                                    } else if (!_mv_560.has_value) {
                                                        return SLOP_STR("slop_chan_int*");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("chan")) || std_strlib_ends_with(op, SLOP_STR(":chan"))) {
                                                if (((int64_t)((items).len)) < 3) {
                                                    return SLOP_STR("slop_chan_int*");
                                                } else {
                                                    __auto_type _mv_561 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_561.has_value) {
                                                        __auto_type type_expr = _mv_561.value;
                                                        {
                                                            __auto_type elem_c = context_to_c_type_prefixed(ctx, type_expr);
                                                            __auto_type elem_id = context_ctx_type_id(ctx, elem_c);
                                                            return context_ctx_str3(ctx, SLOP_STR("slop_chan_"), elem_id, SLOP_STR("*"));
                                                        }
                                                    } else if (!_mv_561.has_value) {
                                                        return SLOP_STR("slop_chan_int*");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("arena-alloc"))) {
                                                return SLOP_STR("void*");
                                            } else if (string_eq(op, SLOP_STR("arena-new"))) {
                                                return SLOP_STR("slop_arena*");
                                            } else if (string_eq(op, SLOP_STR("arena-free"))) {
                                                return SLOP_STR("void");
                                            } else if (string_eq(op, SLOP_STR("list-new"))) {
                                                if (((int64_t)((items).len)) < 3) {
                                                    context_ctx_add_error_at(ctx, SLOP_STR("Cannot infer list-new type: missing element type argument"), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                                    return SLOP_STR("__type_error__");
                                                } else {
                                                    __auto_type _mv_562 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_562.has_value) {
                                                        __auto_type type_expr = _mv_562.value;
                                                        {
                                                            __auto_type elem_c = ctype_to_c_type((*ctx).arena, type_expr);
                                                            return context_ctx_str3(ctx, SLOP_STR("slop_list_"), context_ctx_type_id(ctx, elem_c), SLOP_STR(""));
                                                        }
                                                    } else if (!_mv_562.has_value) {
                                                        context_ctx_add_error_at(ctx, SLOP_STR("Cannot infer list-new element type"), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                                        return SLOP_STR("__type_error__");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("list-get"))) {
                                                if (((int64_t)((items).len)) < 2) {
                                                    context_ctx_add_error_at(ctx, SLOP_STR("Cannot infer list-get type: missing list argument"), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                                    return SLOP_STR("__type_error__");
                                                } else {
                                                    __auto_type _mv_563 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_563.has_value) {
                                                        __auto_type list_arg = _mv_563.value;
                                                        {
                                                            __auto_type list_c_type = expr_infer_expr_c_type(ctx, list_arg);
                                                            if (std_strlib_starts_with(list_c_type, SLOP_STR("slop_list_"))) {
                                                                {
                                                                    __auto_type elem_id = expr_substring_after_prefix((*ctx).arena, list_c_type, SLOP_STR("slop_list_"));
                                                                    return context_ctx_str3(ctx, SLOP_STR("slop_option_"), elem_id, SLOP_STR(""));
                                                                }
                                                            } else {
                                                                context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("Cannot infer list-get element type from '"), list_c_type, SLOP_STR("'")), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                                                return SLOP_STR("__type_error__");
                                                            }
                                                        }
                                                    } else if (!_mv_563.has_value) {
                                                        context_ctx_add_error_at(ctx, SLOP_STR("Cannot infer list-get type: missing argument"), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                                        return SLOP_STR("__type_error__");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            } else if (string_eq(op, SLOP_STR("int-to-string"))) {
                                                return SLOP_STR("slop_string");
                                            } else if (string_eq(op, SLOP_STR("when"))) {
                                                return SLOP_STR("void");
                                            } else if (string_eq(op, SLOP_STR("for")) || string_eq(op, SLOP_STR("for-each"))) {
                                                return SLOP_STR("int64_t");
                                            } else if (string_eq(op, SLOP_STR("+")) || (string_eq(op, SLOP_STR("-")) || (string_eq(op, SLOP_STR("*")) || (string_eq(op, SLOP_STR("/")) || string_eq(op, SLOP_STR("%")))))) {
                                                return SLOP_STR("int64_t");
                                            } else if (string_eq(op, SLOP_STR("=")) || (string_eq(op, SLOP_STR(">")) || (string_eq(op, SLOP_STR("<")) || (string_eq(op, SLOP_STR(">=")) || (string_eq(op, SLOP_STR("<=")) || (string_eq(op, SLOP_STR("==")) || string_eq(op, SLOP_STR("!=")))))))) {
                                                return SLOP_STR("uint8_t");
                                            } else if (string_eq(op, SLOP_STR("and")) || (string_eq(op, SLOP_STR("or")) || string_eq(op, SLOP_STR("not")))) {
                                                return SLOP_STR("uint8_t");
                                            } else if (string_eq(op, SLOP_STR("@"))) {
                                                return SLOP_STR("uint8_t");
                                            } else {
                                                __auto_type _mv_564 = context_ctx_lookup_type(ctx, op);
                                                if (_mv_564.has_value) {
                                                    __auto_type type_entry = _mv_564.value;
                                                    return type_entry.c_name;
                                                } else if (!_mv_564.has_value) {
                                                    __auto_type _mv_565 = context_ctx_lookup_func(ctx, op);
                                                    if (_mv_565.has_value) {
                                                        __auto_type func_entry = _mv_565.value;
                                                        {
                                                            __auto_type ret_type = func_entry.return_type;
                                                            if (func_entry.returns_string) {
                                                                return SLOP_STR("slop_string");
                                                            } else if (string_eq(ret_type, SLOP_STR("void"))) {
                                                                return SLOP_STR("void");
                                                            } else if (string_len(ret_type) > 0) {
                                                                return ret_type;
                                                            } else {
                                                                context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("function '"), op, SLOP_STR("' has no return type information")), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                                                return SLOP_STR("__type_error__");
                                                            }
                                                        }
                                                    } else if (!_mv_565.has_value) {
                                                        context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("unknown function or type '"), op, SLOP_STR("'")), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                                        return SLOP_STR("__type_error__");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                                SLOP_UNREACHABLE();
                                            }
                                        }
                                    }
                                    default: {
                                        context_ctx_add_error_at(ctx, SLOP_STR("cannot infer type: list head is not a symbol"), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                        return SLOP_STR("__type_error__");
                                    }
                                }
                            } else if (!_mv_548.has_value) {
                                context_ctx_add_error_at(ctx, SLOP_STR("cannot infer type of empty list"), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                                return SLOP_STR("__type_error__");
                            }
                            SLOP_UNREACHABLE();
                        }
                    }
                }
                default: {
                    context_ctx_add_error_at(ctx, SLOP_STR("cannot infer type of expression"), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
                    return SLOP_STR("__type_error__");
                }
            }
        }
    }
}

slop_string expr_build_result_match_expr(context_TranspileContext* ctx, types_SExpr* scrutinee, slop_string scrutinee_c, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type result_type = expr_infer_match_result_c_type(ctx, items);
        __auto_type ok_body = SLOP_STR("0");
        __auto_type err_body = SLOP_STR("0");
        __auto_type ok_binding = SLOP_STR("");
        __auto_type err_binding = SLOP_STR("");
        __auto_type else_body = SLOP_STR("");
        uint8_t saw_ok = 0;
        uint8_t saw_err = 0;
        int64_t i = 2;
        while (i < len) {
            __auto_type _mv_566 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_566.has_value) {
                __auto_type branch = _mv_566.value;
                __auto_type _mv_567 = (*branch);
                switch (_mv_567.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type branch_lst = _mv_567.data.lst;
                        {
                            __auto_type branch_items = branch_lst.items;
                            if (((int64_t)((branch_items).len)) >= 2) {
                                __auto_type _mv_568 = ({ __auto_type _lst = branch_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_568.has_value) {
                                    __auto_type pattern = _mv_568.value;
                                    {
                                        __auto_type tag = expr_get_expr_pattern_tag(pattern);
                                        if (expr_pattern_has_literal_payload(pattern)) {
                                            expr_unsupported_payload_literal(ctx, pattern);
                                        } else if (string_eq(tag, SLOP_STR("ok"))) {
                                            saw_ok = 1;
                                            __auto_type _mv_569 = expr_get_expr_binding_name(pattern);
                                            if (_mv_569.has_value) {
                                                __auto_type name = _mv_569.value;
                                                ok_binding = name;
                                                ok_body = expr_transpile_branch_body_with_binding(ctx, scrutinee, branch_items, name, expr_infer_result_ok_slop_type(ctx, scrutinee));
                                            } else if (!_mv_569.has_value) {
                                                ok_body = expr_get_match_branch_body(ctx, branch_items);
                                            }
                                        } else if (string_eq(tag, SLOP_STR("error"))) {
                                            saw_err = 1;
                                            __auto_type _mv_570 = expr_get_expr_binding_name(pattern);
                                            if (_mv_570.has_value) {
                                                __auto_type name = _mv_570.value;
                                                err_binding = name;
                                                err_body = expr_transpile_branch_body_with_binding(ctx, scrutinee, branch_items, name, expr_infer_result_err_slop_type(ctx, scrutinee));
                                            } else if (!_mv_570.has_value) {
                                                err_body = expr_get_match_branch_body(ctx, branch_items);
                                            }
                                        } else if (string_eq(tag, SLOP_STR("else")) || string_eq(tag, SLOP_STR("_"))) {
                                            else_body = expr_get_match_branch_body(ctx, branch_items);
                                        } else {
                                        }
                                    }
                                } else if (!_mv_568.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_566.has_value) {
            }
            i = (i + 1);
        }
        if (!(string_eq(else_body, SLOP_STR("")))) {
            if (!(saw_ok)) {
                ok_body = else_body;
            }
            if (!(saw_err)) {
                err_body = else_body;
            }
        }
        if (string_eq(else_body, SLOP_STR("")) && !(string_eq(result_type, SLOP_STR("void")))) {
            if (!(saw_ok)) {
                ok_body = expr_unmatched_match_value(ctx, result_type);
            }
            if (!(saw_err)) {
                err_body = expr_unmatched_match_value(ctx, result_type);
            }
        }
        {
            __auto_type ok_bind = ((string_eq(ok_binding, SLOP_STR(""))) ? SLOP_STR("") : context_ctx_str3(ctx, SLOP_STR("__auto_type "), ctype_to_c_name(arena, ok_binding), SLOP_STR(" = _mv.data.ok; ")));
            __auto_type err_bind = ((string_eq(err_binding, SLOP_STR(""))) ? SLOP_STR("") : context_ctx_str3(ctx, SLOP_STR("__auto_type "), ctype_to_c_name(arena, err_binding), SLOP_STR(" = _mv.data.err; ")));
            if (string_eq(result_type, SLOP_STR("void"))) {
                context_ctx_str(ctx, context_ctx_str(ctx, SLOP_STR("({ __auto_type _mv = "), scrutinee_c), context_ctx_str(ctx, SLOP_STR("; if (_mv.is_ok) { "), context_ctx_str(ctx, ok_bind, context_ctx_str(ctx, ok_body, context_ctx_str(ctx, SLOP_STR("; } else { "), context_ctx_str(ctx, err_bind, context_ctx_str(ctx, err_body, SLOP_STR("; } (void)0; })"))))))));
            }
            return context_ctx_str(ctx, context_ctx_str(ctx, SLOP_STR("({ __auto_type _mv = "), scrutinee_c), context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("; "), result_type, SLOP_STR(" _mr; if (_mv.is_ok) { ")), context_ctx_str(ctx, ok_bind, context_ctx_str(ctx, SLOP_STR("_mr = "), context_ctx_str(ctx, ok_body, context_ctx_str(ctx, SLOP_STR("; } else { "), context_ctx_str(ctx, err_bind, context_ctx_str(ctx, SLOP_STR("_mr = "), context_ctx_str(ctx, err_body, SLOP_STR("; } _mr; })"))))))))));
        }
    }
}

slop_string expr_build_enum_match_expr(context_TranspileContext* ctx, slop_string scrutinee_c, slop_string scrut_c_type, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type result_type = expr_infer_match_result_c_type(ctx, items);
        __auto_type track = expr_match_needs_trap(ctx, items, result_type);
        __auto_type cases = SLOP_STR("");
        uint8_t has_else = 0;
        int64_t i = 2;
        context_ctx_enter_switch(ctx);
        while (i < len) {
            __auto_type _mv_571 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_571.has_value) {
                __auto_type branch = _mv_571.value;
                __auto_type _mv_572 = (*branch);
                switch (_mv_572.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type branch_lst = _mv_572.data.lst;
                        {
                            __auto_type branch_items = branch_lst.items;
                            if ((((int64_t)((branch_items).len)) >= 2) && !(expr_second_catch_all(ctx, branch, has_else))) {
                                if (expr_is_catch_all_arm(branch)) {
                                    has_else = 1;
                                }
                                __auto_type _mv_573 = ({ __auto_type _lst = branch_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_573.has_value) {
                                    __auto_type pattern = _mv_573.value;
                                    cases = expr_build_enum_case_expr(ctx, arena, cases, scrut_c_type, pattern, branch_items, result_type, track);
                                } else if (!_mv_573.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_571.has_value) {
            }
            i = (i + 1);
        }
        context_ctx_exit_switch(ctx);
        if (string_eq(result_type, SLOP_STR("void"))) {
            {
                __auto_type s1 = context_ctx_str(ctx, SLOP_STR("({ __auto_type _mv = "), scrutinee_c);
                __auto_type s2 = context_ctx_str(ctx, s1, SLOP_STR("; switch (_mv) { "));
                __auto_type s3 = context_ctx_str(ctx, s2, cases);
                __auto_type s4 = context_ctx_str(ctx, s3, SLOP_STR(" } (void)0; })"));
                return s4;
            }
        } else {
            {
                __auto_type s1 = context_ctx_str(ctx, SLOP_STR("({ __auto_type _mv = "), scrutinee_c);
                __auto_type s2 = context_ctx_str(ctx, s1, context_ctx_str3(ctx, SLOP_STR("; "), result_type, expr_matched_flag_decl(track)));
                __auto_type s3 = context_ctx_str3(ctx, s2, SLOP_STR("switch (_mv) { "), cases);
                __auto_type s4 = context_ctx_str3(ctx, s3, SLOP_STR(" } "), expr_matched_flag_trap(track));
                return context_ctx_str(ctx, s4, SLOP_STR("_mr; })"));
            }
        }
    }
}

slop_string expr_build_enum_case_expr(context_TranspileContext* ctx, slop_arena* arena, slop_string cases, slop_string scrut_c_type, types_SExpr* pattern, slop_list_types_SExpr_ptr branch_items, slop_string result_type, uint8_t track) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type tag = expr_get_expr_pattern_tag(pattern);
        __auto_type is_void = string_eq(result_type, SLOP_STR("void"));
        if (string_eq(tag, SLOP_STR("else")) || string_eq(tag, SLOP_STR("_"))) {
            {
                __auto_type body = expr_typed_none(ctx, result_type, expr_get_match_branch_body(ctx, branch_items));
                if (is_void) {
                    return context_ctx_str(ctx, cases, context_ctx_str3(ctx, SLOP_STR("default: { "), body, SLOP_STR("; break; } ")));
                } else {
                    return context_ctx_str(ctx, cases, context_ctx_str3(ctx, SLOP_STR("default: { _mr = "), body, SLOP_STR("; break; } ")));
                }
            }
        } else {
            __auto_type _mv_574 = context_ctx_resolve_enum_variant_for(ctx, tag, scrut_c_type, pattern);
            if (_mv_574.has_value) {
                __auto_type type_name = _mv_574.value;
                {
                    __auto_type c_tag = ctype_to_c_name(arena, tag);
                    __auto_type case_label = context_ctx_str4(ctx, type_name, SLOP_STR("_"), c_tag, SLOP_STR(""));
                    __auto_type body = expr_typed_none(ctx, result_type, expr_get_match_branch_body(ctx, branch_items));
                    if (is_void) {
                        return context_ctx_str(ctx, cases, context_ctx_str(ctx, SLOP_STR("case "), context_ctx_str(ctx, case_label, context_ctx_str3(ctx, SLOP_STR(": { "), body, SLOP_STR("; break; } ")))));
                    } else if (track) {
                        return context_ctx_str(ctx, cases, context_ctx_str(ctx, SLOP_STR("case "), context_ctx_str(ctx, case_label, context_ctx_str3(ctx, SLOP_STR(": { _mr = "), body, SLOP_STR("; _mm = 1; break; } ")))));
                    } else {
                        return context_ctx_str(ctx, cases, context_ctx_str(ctx, SLOP_STR("case "), context_ctx_str(ctx, case_label, context_ctx_str3(ctx, SLOP_STR(": { _mr = "), body, SLOP_STR("; break; } ")))));
                    }
                }
            } else if (!_mv_574.has_value) {
                context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("unknown enum variant '"), tag, SLOP_STR("' in match expression")), context_ctx_sexpr_line(pattern), context_ctx_sexpr_col(pattern));
                return cases;
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_build_union_match_expr(context_TranspileContext* ctx, types_SExpr* scrutinee, slop_string scrutinee_c, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type result_type = expr_infer_match_result_c_type(ctx, items);
        __auto_type track = expr_match_needs_trap(ctx, items, result_type);
        __auto_type cases = SLOP_STR("");
        uint8_t has_else = 0;
        int64_t i = 2;
        context_ctx_enter_switch(ctx);
        while (i < len) {
            __auto_type _mv_575 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_575.has_value) {
                __auto_type branch = _mv_575.value;
                __auto_type _mv_576 = (*branch);
                switch (_mv_576.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type branch_lst = _mv_576.data.lst;
                        {
                            __auto_type branch_items = branch_lst.items;
                            if ((((int64_t)((branch_items).len)) >= 2) && !(expr_second_catch_all(ctx, branch, has_else))) {
                                if (expr_is_catch_all_arm(branch)) {
                                    has_else = 1;
                                }
                                __auto_type _mv_577 = ({ __auto_type _lst = branch_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_577.has_value) {
                                    __auto_type pattern = _mv_577.value;
                                    if (expr_pattern_has_literal_payload(pattern)) {
                                        context_ctx_add_error_at(ctx, SLOP_STR("a literal pattern in a variant payload is not supported for a match in expression position; bind the payload and test it in the body"), context_ctx_sexpr_line(pattern), context_ctx_sexpr_col(pattern));
                                    } else {
                                        cases = expr_build_union_case_expr(ctx, arena, cases, scrutinee, pattern, branch_items, result_type, track);
                                    }
                                } else if (!_mv_577.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_575.has_value) {
            }
            i = (i + 1);
        }
        context_ctx_exit_switch(ctx);
        {
            __auto_type scrut_c_type = expr_infer_expr_c_type(ctx, scrutinee);
            __auto_type scrut_val = (((context_ends_with_star(scrut_c_type) || expr_is_pointer_expr(ctx, scrutinee))) ? context_ctx_str3(ctx, SLOP_STR("*("), scrutinee_c, SLOP_STR(")")) : scrutinee_c);
            if (string_eq(result_type, SLOP_STR("void"))) {
                {
                    __auto_type s1 = context_ctx_str(ctx, SLOP_STR("({ __auto_type _mv = "), scrut_val);
                    __auto_type s2 = context_ctx_str(ctx, s1, SLOP_STR("; switch (_mv.tag) { "));
                    __auto_type s3 = context_ctx_str(ctx, s2, cases);
                    __auto_type s4 = context_ctx_str(ctx, s3, SLOP_STR(" } (void)0; })"));
                    return s4;
                }
            } else {
                {
                    __auto_type s1 = context_ctx_str(ctx, SLOP_STR("({ __auto_type _mv = "), scrut_val);
                    __auto_type s2 = context_ctx_str(ctx, s1, context_ctx_str3(ctx, SLOP_STR("; "), result_type, expr_matched_flag_decl(track)));
                    __auto_type s3 = context_ctx_str3(ctx, s2, SLOP_STR("switch (_mv.tag) { "), cases);
                    __auto_type s4 = context_ctx_str3(ctx, s3, SLOP_STR(" } "), expr_matched_flag_trap(track));
                    return context_ctx_str(ctx, s4, SLOP_STR("_mr; })"));
                }
            }
        }
    }
}

slop_string expr_typed_none(context_TranspileContext* ctx, slop_string result_type, slop_string body) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (string_eq(body, SLOP_STR("none")) && context_ctx_is_option_c_type(ctx, result_type)) {
        return context_ctx_str3(ctx, SLOP_STR("("), result_type, SLOP_STR("){.has_value = false}"));
    } else {
        return body;
    }
}

slop_string expr_typed_none_arg(context_TranspileContext* ctx, slop_string expected_type, slop_string arg_c) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (string_eq(arg_c, SLOP_STR("none")) && context_ctx_is_option_c_type(ctx, expected_type)) {
        return context_ctx_str3(ctx, SLOP_STR("(("), expected_type, SLOP_STR("){.has_value = false})"));
    } else {
        return arg_c;
    }
}

slop_string expr_wrap_fn_ref_as_closure(context_TranspileContext* ctx, slop_string expected_type, slop_string arg_c, types_SExpr* arg_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (string_eq(expected_type, SLOP_STR("slop_closure_t"))) {
        __auto_type _mv_578 = (*arg_expr);
        switch (_mv_578.tag) {
            case types_SExpr_sym:
            {
                __auto_type sym = _mv_578.data.sym;
                {
                    __auto_type slop_name = sym.name;
                    __auto_type _mv_579 = context_ctx_lookup_func(ctx, slop_name);
                    if (_mv_579.has_value) {
                        __auto_type func_entry = _mv_579.value;
                        {
                            __auto_type trampoline_name = expr_generate_fn_trampoline(ctx, arg_c, func_entry);
                            return context_ctx_str5(ctx, SLOP_STR("(slop_closure_t){(void*)"), trampoline_name, SLOP_STR(", NULL}"), SLOP_STR(""), SLOP_STR(""));
                        }
                    } else if (!_mv_579.has_value) {
                        return arg_c;
                    }
                    SLOP_UNREACHABLE();
                }
            }
            default: {
                return arg_c;
            }
        }
    } else {
        return arg_c;
    }
}

slop_string expr_generate_fn_trampoline(context_TranspileContext* ctx, slop_string fn_c_name, context_FuncEntry func_entry) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type trampoline_name = context_ctx_str(ctx, SLOP_STR("_wrap_"), fn_c_name);
        if (context_ctx_skip_trampoline_generation(ctx)) {
            return trampoline_name;
        } else {
            if (context_ctx_has_trampoline(ctx, fn_c_name)) {
                return trampoline_name;
            } else {
                {
                    __auto_type ret_type = func_entry.return_type;
                    __auto_type param_types = func_entry.param_types;
                    __auto_type count = ((int64_t)((param_types).len));
                    __auto_type param_str = SLOP_STR("");
                    __auto_type arg_str = SLOP_STR("");
                    int64_t i = 0;
                    while (i < count) {
                        __auto_type _mv_580 = ({ __auto_type _lst = param_types; size_t _idx = (size_t)i; slop_option_context_FuncParamType_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_580.has_value) {
                            __auto_type param_type_ptr = _mv_580.value;
                            {
                                __auto_type c_type = (*param_type_ptr).c_type;
                                __auto_type arg_name = context_ctx_str3(ctx, SLOP_STR("_p"), int_to_string(arena, i), SLOP_STR(""));
                                param_str = context_ctx_str(ctx, param_str, context_ctx_str3(ctx, SLOP_STR(", "), c_type, context_ctx_str(ctx, SLOP_STR(" "), arg_name)));
                                if (i == 0) {
                                    arg_str = arg_name;
                                } else {
                                    arg_str = context_ctx_str3(ctx, arg_str, SLOP_STR(", "), arg_name);
                                }
                            }
                        } else if (!_mv_580.has_value) {
                        }
                        i = (i + 1);
                    }
                    {
                        __auto_type fn_def = context_ctx_str(ctx, SLOP_STR("static "), context_ctx_str(ctx, ret_type, context_ctx_str(ctx, SLOP_STR(" "), context_ctx_str(ctx, trampoline_name, context_ctx_str(ctx, SLOP_STR("(void* _env"), context_ctx_str(ctx, param_str, context_ctx_str(ctx, SLOP_STR(") { return "), context_ctx_str(ctx, fn_c_name, context_ctx_str(ctx, SLOP_STR("("), context_ctx_str(ctx, arg_str, SLOP_STR("); }")))))))))));
                        context_ctx_add_deferred_lambda(ctx, fn_def);
                        context_ctx_add_trampoline(ctx, fn_c_name);
                        return trampoline_name;
                    }
                }
            }
        }
    }
}

slop_string expr_build_union_case_expr(context_TranspileContext* ctx, slop_arena* arena, slop_string cases, types_SExpr* scrutinee, types_SExpr* pattern, slop_list_types_SExpr_ptr branch_items, slop_string result_type, uint8_t track) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type tag = expr_get_expr_pattern_tag(pattern);
        __auto_type is_void = string_eq(result_type, SLOP_STR("void"));
        if (string_eq(tag, SLOP_STR("else")) || string_eq(tag, SLOP_STR("_"))) {
            {
                __auto_type body = expr_typed_none(ctx, result_type, expr_get_match_branch_body(ctx, branch_items));
                if (is_void) {
                    return context_ctx_str(ctx, cases, context_ctx_str3(ctx, SLOP_STR("default: { "), body, SLOP_STR("; break; } ")));
                } else {
                    return context_ctx_str(ctx, cases, context_ctx_str3(ctx, SLOP_STR("default: { _mr = "), body, SLOP_STR("; break; } ")));
                }
            }
        } else {
            __auto_type _mv_581 = context_ctx_resolve_enum_variant_for(ctx, tag, expr_infer_expr_c_type(ctx, scrutinee), pattern);
            if (_mv_581.has_value) {
                __auto_type type_name = _mv_581.value;
                {
                    __auto_type c_tag = ctype_to_c_name(arena, tag);
                    __auto_type case_label = context_ctx_str4(ctx, type_name, SLOP_STR("_"), c_tag, SLOP_STR(""));
                    context_ctx_push_scope(ctx);
                    {
                        __auto_type decls = expr_bind_union_case_payloads(ctx, type_name, tag, pattern);
                        __auto_type body = expr_typed_none(ctx, result_type, expr_get_match_branch_body(ctx, branch_items));
                        __auto_type assign = (is_void ? context_ctx_str(ctx, body, SLOP_STR("; ")) : (track ? context_ctx_str3(ctx, SLOP_STR("_mr = "), body, SLOP_STR("; _mm = 1; ")) : context_ctx_str3(ctx, SLOP_STR("_mr = "), body, SLOP_STR("; "))));
                        context_ctx_pop_scope(ctx);
                        return context_ctx_str(ctx, cases, context_ctx_str5(ctx, SLOP_STR("case "), case_label, SLOP_STR(": { "), decls, context_ctx_str(ctx, assign, SLOP_STR("break; } "))));
                    }
                }
            } else if (!_mv_581.has_value) {
                context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("unknown union variant '"), tag, SLOP_STR("' in match expression")), context_ctx_sexpr_line(pattern), context_ctx_sexpr_col(pattern));
                return cases;
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_build_ternary_match_expr(context_TranspileContext* ctx, slop_string scrutinee_c, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type result_type = expr_infer_match_result_c_type(ctx, items);
        __auto_type is_void = string_eq(result_type, SLOP_STR("void"));
        __auto_type chain = SLOP_STR("");
        __auto_type picks = SLOP_STR("");
        __auto_type values = SLOP_STR("");
        __auto_type last_body = SLOP_STR("");
        int64_t tests = 0;
        uint8_t has_else = 0;
        int64_t i = 2;
        while ((i < len) && !(has_else)) {
            __auto_type _mv_582 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_582.has_value) {
                __auto_type branch = _mv_582.value;
                __auto_type _mv_583 = (*branch);
                switch (_mv_583.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type branch_lst = _mv_583.data.lst;
                        {
                            __auto_type branch_items = branch_lst.items;
                            if (((int64_t)((branch_items).len)) >= 2) {
                                __auto_type _mv_584 = ({ __auto_type _lst = branch_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_584.has_value) {
                                    __auto_type pattern = _mv_584.value;
                                    {
                                        __auto_type tag = expr_get_expr_pattern_tag(pattern);
                                        __auto_type is_wild = (string_eq(tag, SLOP_STR("else")) || string_eq(tag, SLOP_STR("_")));
                                        __auto_type cond_c = ((is_wild) ? SLOP_STR("") : expr_literal_pattern_cond(ctx, SLOP_STR("_mv"), pattern, expr_transpile_expr(ctx, pattern)));
                                        __auto_type body = expr_typed_none(ctx, result_type, expr_get_match_branch_body(ctx, branch_items));
                                        if (is_void) {
                                            {
                                                __auto_type block = context_ctx_str3(ctx, SLOP_STR("{ "), body, SLOP_STR("; } "));
                                                if (is_wild) {
                                                    chain = ((string_eq(chain, SLOP_STR(""))) ? block : context_ctx_str3(ctx, chain, SLOP_STR("else "), block));
                                                } else {
                                                    {
                                                        __auto_type test = context_ctx_str3(ctx, SLOP_STR("if ("), cond_c, SLOP_STR(") "));
                                                        chain = ((string_eq(chain, SLOP_STR(""))) ? context_ctx_str(ctx, test, block) : context_ctx_str4(ctx, chain, SLOP_STR("else "), test, block));
                                                    }
                                                }
                                            }
                                        } else {
                                            {
                                                __auto_type k = int_to_string(arena, (tests + 1));
                                                if (!(string_eq(last_body, SLOP_STR("")))) {
                                                    values = context_ctx_str(ctx, values, context_ctx_str5(ctx, SLOP_STR("_mi == "), int_to_string(arena, tests), SLOP_STR(" ? ("), last_body, SLOP_STR(") : ")));
                                                }
                                                last_body = body;
                                                picks = context_ctx_str(ctx, picks, ((is_wild) ? k : context_ctx_str5(ctx, SLOP_STR("("), cond_c, SLOP_STR(") ? "), k, SLOP_STR(" : "))));
                                                tests = (tests + 1);
                                            }
                                        }
                                        if (is_wild) {
                                            has_else = 1;
                                        }
                                    }
                                } else if (!_mv_584.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_582.has_value) {
            }
            i = (i + 1);
        }
        {
            __auto_type head = context_ctx_str3(ctx, SLOP_STR("({ __auto_type _mv = "), scrutinee_c, SLOP_STR("; "));
            if (is_void) {
                return context_ctx_str4(ctx, head, chain, SLOP_STR(""), SLOP_STR("(void)0; })"));
            } else if (tests == 0) {
                return SLOP_STR("0");
            } else {
                {
                    __auto_type pick_expr = ((has_else) ? picks : context_ctx_str(ctx, picks, SLOP_STR("0")));
                    __auto_type trap = ((has_else) ? SLOP_STR("") : SLOP_STR("if (!_mi) { SLOP_UNREACHABLE(); } "));
                    return context_ctx_str5(ctx, head, context_ctx_str3(ctx, SLOP_STR("int _mi = "), pick_expr, SLOP_STR("; ")), trap, context_ctx_str3(ctx, values, SLOP_STR("("), last_body), SLOP_STR("); })"));
                }
            }
        }
    }
}

uint8_t expr_discard_needs_void(types_SExpr* e) {
    __auto_type _mv_585 = (*e);
    switch (_mv_585.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_585.data.lst;
            __auto_type _mv_586 = ({ __auto_type _lst = lst.items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_586.has_value) {
                __auto_type head = _mv_586.value;
                __auto_type _mv_587 = (*head);
                switch (_mv_587.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type sym = _mv_587.data.sym;
                        {
                            __auto_type name = sym.name;
                            return (string_eq(name, SLOP_STR("if")) || (string_eq(name, SLOP_STR("when")) || string_eq(name, SLOP_STR("cond"))));
                        }
                    }
                    default: {
                        return 0;
                    }
                }
            } else if (!_mv_586.has_value) {
                return 0;
            }
            SLOP_UNREACHABLE();
        }
        default: {
            return 0;
        }
    }
}

slop_string expr_transpile_discarded_expr(context_TranspileContext* ctx, types_SExpr* e) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type c = expr_transpile_expr(ctx, e);
        if (expr_discard_needs_void(e)) {
            return context_ctx_str3(ctx, SLOP_STR("(void)("), c, SLOP_STR(")"));
        } else {
            return c;
        }
    }
}

slop_string expr_transpile_let_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            return SLOP_STR("({ (void)0; })");
        } else {
            __auto_type _mv_588 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_588.has_value) {
                __auto_type bindings_expr = _mv_588.value;
                __auto_type _mv_589 = (*bindings_expr);
                switch (_mv_589.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type bindings_lst = _mv_589.data.lst;
                        context_ctx_push_scope(ctx);
                        {
                            __auto_type result = SLOP_STR("({ ");
                            __auto_type bindings_items = bindings_lst.items;
                            __auto_type bindings_len = ((int64_t)((bindings_items).len));
                            int64_t bi = 0;
                            while (bi < bindings_len) {
                                __auto_type _mv_590 = ({ __auto_type _lst = bindings_items; size_t _idx = (size_t)bi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_590.has_value) {
                                    __auto_type binding = _mv_590.value;
                                    expr_register_let_binding_in_context(ctx, binding);
                                } else if (!_mv_590.has_value) {
                                }
                                bi = (bi + 1);
                            }
                            bi = 0;
                            while (bi < bindings_len) {
                                __auto_type _mv_591 = ({ __auto_type _lst = bindings_items; size_t _idx = (size_t)bi; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_591.has_value) {
                                    __auto_type binding = _mv_591.value;
                                    {
                                        __auto_type binding_c = expr_transpile_binding_expr(ctx, binding);
                                        result = context_ctx_str3(ctx, result, binding_c, SLOP_STR(" "));
                                    }
                                } else if (!_mv_591.has_value) {
                                }
                                bi = (bi + 1);
                            }
                            {
                                int64_t i = 2;
                                while (i < (len - 1)) {
                                    __auto_type _mv_592 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_592.has_value) {
                                        __auto_type body_expr = _mv_592.value;
                                        {
                                            __auto_type body_c = expr_transpile_discarded_expr(ctx, body_expr);
                                            result = context_ctx_str3(ctx, result, body_c, SLOP_STR("; "));
                                        }
                                    } else if (!_mv_592.has_value) {
                                    }
                                    i = (i + 1);
                                }
                                {
                                    __auto_type final_result = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)(len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type last_expr = _mv.value; ({ __auto_type last_c = expr_transpile_expr(ctx, last_expr); context_ctx_str3(ctx, result, last_c, SLOP_STR("; })")); }); }) : (context_ctx_str(ctx, result, SLOP_STR("0; })"))); });
                                    context_ctx_pop_scope(ctx);
                                    return final_result;
                                }
                            }
                        }
                    }
                    default: {
                        return SLOP_STR("({ (void)0; })");
                    }
                }
            } else if (!_mv_588.has_value) {
                return SLOP_STR("({ (void)0; })");
            }
            SLOP_UNREACHABLE();
        }
    }
}

uint8_t expr_is_simple_primitive_c_type(slop_string t) {
    if (string_eq(t, SLOP_STR("int64_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("int32_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("int16_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("int8_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("uint64_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("uint32_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("uint16_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("uint8_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("double"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("float"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("size_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("bool"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("int"))) {
        return 1;
    } else {
        return 0;
    }
}

void expr_register_let_binding_in_context(context_TranspileContext* ctx, types_SExpr* binding) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((binding != NULL)), "(!= binding nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_593 = (*binding);
        switch (_mv_593.tag) {
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_593.data.lst;
                {
                    __auto_type items = lst.items;
                    __auto_type len = ((int64_t)((items).len));
                    if (len >= 2) {
                        {
                            __auto_type has_mut = expr_binding_has_mut(items);
                            __auto_type name_idx = ((has_mut) ? 1 : 0);
                            __auto_type has_type = ((has_mut) ? (len >= 4) : (len >= 3));
                            __auto_type type_idx = (name_idx + 1);
                            __auto_type init_idx = ((has_mut) ? ((has_type) ? 3 : 2) : ((has_type) ? 2 : 1));
                            __auto_type _mv_594 = ({ __auto_type _lst = items; size_t _idx = (size_t)name_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_594.has_value) {
                                __auto_type name_expr = _mv_594.value;
                                __auto_type _mv_595 = (*name_expr);
                                switch (_mv_595.tag) {
                                    case types_SExpr_sym:
                                    {
                                        __auto_type name_sym = _mv_595.data.sym;
                                        {
                                            __auto_type var_name = name_sym.name;
                                            __auto_type c_name = ctype_to_c_name(arena, var_name);
                                            __auto_type c_type = ((has_type) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)type_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type type_expr = _mv.value; context_to_c_type_prefixed(ctx, type_expr); }) : (SLOP_STR("int64_t")); }) : ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)init_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type init_expr = _mv.value; expr_infer_expr_c_type(ctx, init_expr); }) : (SLOP_STR("int64_t")); }));
                                            context_ctx_bind_var(ctx, (context_VarEntry){var_name, c_name, c_type, SLOP_STR(""), std_strlib_ends_with(c_type, SLOP_STR("*")), has_mut, 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_local});
                                        }
                                        break;
                                    }
                                    default: {
                                        break;
                                    }
                                }
                            } else if (!_mv_594.has_value) {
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
    }
}

slop_string expr_transpile_binding_expr(context_TranspileContext* ctx, types_SExpr* binding) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((binding != NULL)), "(!= binding nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_596 = (*binding);
        switch (_mv_596.tag) {
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_596.data.lst;
                {
                    __auto_type items = lst.items;
                    __auto_type len = ((int64_t)((items).len));
                    if (len < 2) {
                        return SLOP_STR("");
                    } else {
                        {
                            __auto_type has_mut = expr_binding_has_mut(items);
                            __auto_type name_idx = ((has_mut) ? 1 : 0);
                            __auto_type _mv_597 = ({ __auto_type _lst = items; size_t _idx = (size_t)name_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_597.has_value) {
                                __auto_type name_expr = _mv_597.value;
                                __auto_type _mv_598 = (*name_expr);
                                switch (_mv_598.tag) {
                                    case types_SExpr_sym:
                                    {
                                        __auto_type name_sym = _mv_598.data.sym;
                                        {
                                            __auto_type var_name = ctype_to_c_name(arena, name_sym.name);
                                            __auto_type has_type = ((has_mut) ? (len >= 4) : (len >= 3));
                                            __auto_type type_idx = (name_idx + 1);
                                            __auto_type init_idx = ((has_mut) ? ((has_type) ? 3 : 2) : ((has_type) ? 2 : 1));
                                            if (has_type) {
                                                __auto_type _mv_599 = ({ __auto_type _lst = items; size_t _idx = (size_t)type_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_599.has_value) {
                                                    __auto_type type_expr = _mv_599.value;
                                                    {
                                                        __auto_type c_type = context_to_c_type_prefixed(ctx, type_expr);
                                                        __auto_type _mv_600 = ({ __auto_type _lst = items; size_t _idx = (size_t)init_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                        if (_mv_600.has_value) {
                                                            __auto_type init_expr = _mv_600.value;
                                                            {
                                                                __auto_type init_c = context_ctx_range_wrap(ctx, expr_transpile_typed_init(ctx, init_expr, c_type), c_type, ctype_sexpr_to_type_string(arena, type_expr), context_ctx_str3(ctx, SLOP_STR("'"), name_sym.name, SLOP_STR("'")), init_expr);
                                                                return context_ctx_str5(ctx, c_type, SLOP_STR(" "), context_ctx_str3(ctx, var_name, SLOP_STR(" = "), init_c), SLOP_STR(";"), SLOP_STR(""));
                                                            }
                                                        } else if (!_mv_600.has_value) {
                                                            return context_ctx_str5(ctx, c_type, SLOP_STR(" "), var_name, SLOP_STR(" = {0};"), SLOP_STR(""));
                                                        }
                                                        SLOP_UNREACHABLE();
                                                    }
                                                } else if (!_mv_599.has_value) {
                                                    __auto_type _mv_601 = ({ __auto_type _lst = items; size_t _idx = (size_t)init_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_601.has_value) {
                                                        __auto_type init_expr = _mv_601.value;
                                                        {
                                                            __auto_type init_c = expr_transpile_expr(ctx, init_expr);
                                                            return context_ctx_str5(ctx, SLOP_STR("__auto_type "), var_name, SLOP_STR(" = "), init_c, SLOP_STR(";"));
                                                        }
                                                    } else if (!_mv_601.has_value) {
                                                        return context_ctx_str3(ctx, SLOP_STR("__auto_type "), var_name, SLOP_STR(" = 0;"));
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                                SLOP_UNREACHABLE();
                                            } else {
                                                {
                                                    __auto_type registered_type = ({ __auto_type _mv = context_ctx_lookup_var(ctx, name_sym.name); _mv.has_value ? ({ __auto_type entry = _mv.value; entry.c_type; }) : (SLOP_STR("")); });
                                                    __auto_type decl_type = (((has_mut && expr_is_simple_primitive_c_type(registered_type))) ? context_ctx_str(ctx, registered_type, SLOP_STR(" ")) : SLOP_STR("__auto_type "));
                                                    __auto_type _mv_602 = ({ __auto_type _lst = items; size_t _idx = (size_t)init_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_602.has_value) {
                                                        __auto_type init_expr = _mv_602.value;
                                                        {
                                                            __auto_type init_c = expr_transpile_expr(ctx, init_expr);
                                                            return context_ctx_str5(ctx, decl_type, var_name, SLOP_STR(" = "), init_c, SLOP_STR(";"));
                                                        }
                                                    } else if (!_mv_602.has_value) {
                                                        return context_ctx_str3(ctx, decl_type, var_name, SLOP_STR(" = 0;"));
                                                    }
                                                    SLOP_UNREACHABLE();
                                                }
                                            }
                                        }
                                    }
                                    default: {
                                        return SLOP_STR("");
                                    }
                                }
                            } else if (!_mv_597.has_value) {
                                return SLOP_STR("");
                            }
                            SLOP_UNREACHABLE();
                        }
                    }
                }
            }
            default: {
                return SLOP_STR("");
            }
        }
    }
}

uint8_t expr_binding_has_mut(slop_list_types_SExpr_ptr items) {
    if (((int64_t)((items).len)) < 1) {
        return 0;
    } else {
        __auto_type _mv_603 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_603.has_value) {
            __auto_type first = _mv_603.value;
            __auto_type _mv_604 = (*first);
            switch (_mv_604.tag) {
                case types_SExpr_sym:
                {
                    __auto_type sym = _mv_604.data.sym;
                    return string_eq(sym.name, SLOP_STR("mut"));
                }
                default: {
                    return 0;
                }
            }
        } else if (!_mv_603.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    }
}

slop_string expr_transpile_typed_init(context_TranspileContext* ctx, types_SExpr* init_expr, slop_string target_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((init_expr != NULL)), "(!= init-expr nil)");
    __auto_type _mv_605 = (*init_expr);
    switch (_mv_605.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_605.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 1) {
                    return expr_transpile_expr_for(ctx, init_expr, target_type);
                } else {
                    __auto_type _mv_606 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_606.has_value) {
                        __auto_type head = _mv_606.value;
                        __auto_type _mv_607 = (*head);
                        switch (_mv_607.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_607.data.sym;
                                {
                                    __auto_type op = sym.name;
                                    if (string_eq(op, SLOP_STR("some"))) {
                                        if (((int64_t)((items).len)) < 2) {
                                            return expr_transpile_expr_for(ctx, init_expr, target_type);
                                        } else {
                                            __auto_type _mv_608 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_608.has_value) {
                                                __auto_type val_expr = _mv_608.value;
                                                {
                                                    __auto_type val_c = expr_transpile_expr(ctx, val_expr);
                                                    return context_ctx_str5(ctx, SLOP_STR("("), target_type, SLOP_STR("){.has_value = 1, .value = "), val_c, SLOP_STR("}"));
                                                }
                                            } else if (!_mv_608.has_value) {
                                                return expr_transpile_expr_for(ctx, init_expr, target_type);
                                            }
                                            SLOP_UNREACHABLE();
                                        }
                                    } else if (string_eq(op, SLOP_STR("none"))) {
                                        return context_ctx_str3(ctx, SLOP_STR("("), target_type, SLOP_STR("){.has_value = false}"));
                                    } else {
                                        return expr_transpile_expr_for(ctx, init_expr, target_type);
                                    }
                                }
                            }
                            default: {
                                return expr_transpile_expr_for(ctx, init_expr, target_type);
                            }
                        }
                    } else if (!_mv_606.has_value) {
                        return expr_transpile_expr_for(ctx, init_expr, target_type);
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        default: {
            return expr_transpile_expr_for(ctx, init_expr, target_type);
        }
    }
}

slop_string expr_loop_close_c(context_TranspileContext* ctx, slop_string closers, slop_string after_loop) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return context_ctx_str3(ctx, closers, ((string_eq(after_loop, SLOP_STR(""))) ? SLOP_STR("") : context_ctx_str(ctx, after_loop, SLOP_STR(" "))), SLOP_STR("(void)0; })"));
}

slop_string expr_transpile_while_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            return SLOP_STR("({ (void)0; })");
        } else {
            __auto_type _mv_609 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_609.has_value) {
                __auto_type cond_expr = _mv_609.value;
                {
                    __auto_type cond_c = expr_transpile_expr(ctx, cond_expr);
                    __auto_type body_str = SLOP_STR("");
                    context_ctx_enter_loop(ctx);
                    {
                        int64_t i = 2;
                        while (i < len) {
                            __auto_type _mv_610 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_610.has_value) {
                                __auto_type body_expr = _mv_610.value;
                                {
                                    __auto_type body_c = expr_transpile_discarded_expr(ctx, body_expr);
                                    body_str = context_ctx_str3(ctx, body_str, body_c, SLOP_STR("; "));
                                }
                            } else if (!_mv_610.has_value) {
                            }
                            i = (i + 1);
                        }
                    }
                    {
                        __auto_type part1 = context_ctx_str3(ctx, SLOP_STR("({ while ("), cond_c, SLOP_STR(") { "));
                        __auto_type part2 = context_ctx_str(ctx, body_str, expr_loop_close_c(ctx, SLOP_STR("} "), context_ctx_exit_loop(ctx)));
                        return context_ctx_str(ctx, part1, part2);
                    }
                }
            } else if (!_mv_609.has_value) {
                return SLOP_STR("({ (void)0; })");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_do_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len <= 1) {
            return SLOP_STR("({ (void)0; })");
        } else {
            {
                __auto_type result = SLOP_STR("({ ");
                int64_t i = 1;
                while (i < len) {
                    __auto_type _mv_611 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_611.has_value) {
                        __auto_type expr = _mv_611.value;
                        {
                            __auto_type is_last = (i == (len - 1));
                            __auto_type expr_c = (((i == (len - 1))) ? expr_transpile_expr(ctx, expr) : expr_transpile_discarded_expr(ctx, expr));
                            result = context_ctx_str3(ctx, result, expr_c, SLOP_STR("; "));
                        }
                    } else if (!_mv_611.has_value) {
                    }
                    i = (i + 1);
                }
                return context_ctx_str(ctx, result, SLOP_STR("})"));
            }
        }
    }
}

slop_string expr_transpile_when_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 2) {
            return SLOP_STR("({ (void)0; })");
        } else {
            __auto_type _mv_612 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_612.has_value) {
                __auto_type cond_expr = _mv_612.value;
                {
                    __auto_type cond_c = expr_transpile_expr(ctx, cond_expr);
                    __auto_type body_c = SLOP_STR("({ ");
                    {
                        int64_t i = 2;
                        while (i < len) {
                            __auto_type _mv_613 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_613.has_value) {
                                __auto_type body_expr = _mv_613.value;
                                body_c = context_ctx_str3(ctx, body_c, expr_transpile_discarded_expr(ctx, body_expr), SLOP_STR("; "));
                            } else if (!_mv_613.has_value) {
                            }
                            i = (i + 1);
                        }
                    }
                    body_c = context_ctx_str(ctx, body_c, SLOP_STR("0; })"));
                    return context_ctx_str5(ctx, SLOP_STR("(("), cond_c, SLOP_STR(") ? "), body_c, SLOP_STR(" : ({ (void)0; }))"));
                }
            } else if (!_mv_612.has_value) {
                return SLOP_STR("({ (void)0; })");
            }
            SLOP_UNREACHABLE();
        }
    }
}

uint8_t expr_set_is_self_assign(slop_list_types_SExpr_ptr items) {
    if (((int64_t)((items).len)) == 3) {
        __auto_type _mv_614 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_614.has_value) {
            __auto_type target_expr = _mv_614.value;
            __auto_type _mv_615 = (*target_expr);
            switch (_mv_615.tag) {
                case types_SExpr_sym:
                {
                    __auto_type tsym = _mv_615.data.sym;
                    __auto_type _mv_616 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_616.has_value) {
                        __auto_type value_expr = _mv_616.value;
                        __auto_type _mv_617 = (*value_expr);
                        switch (_mv_617.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type vsym = _mv_617.data.sym;
                                return string_eq(tsym.name, vsym.name);
                            }
                            default: {
                                return 0;
                            }
                        }
                    } else if (!_mv_616.has_value) {
                        return 0;
                    }
                    SLOP_UNREACHABLE();
                }
                default: {
                    return 0;
                }
            }
        } else if (!_mv_614.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    } else {
        return 0;
    }
}

slop_option_types_SExpr_ptr expr_get_some_value(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        slop_option_types_SExpr_ptr result = (slop_option_types_SExpr_ptr){.has_value = false};
        __auto_type _mv_618 = (*expr);
        switch (_mv_618.tag) {
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_618.data.lst;
                {
                    __auto_type items = lst.items;
                    if (((int64_t)((items).len)) >= 2) {
                        __auto_type _mv_619 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_619.has_value) {
                            __auto_type head_expr = _mv_619.value;
                            __auto_type _mv_620 = (*head_expr);
                            switch (_mv_620.tag) {
                                case types_SExpr_sym:
                                {
                                    __auto_type sym = _mv_620.data.sym;
                                    if (string_eq(sym.name, SLOP_STR("some"))) {
                                        __auto_type _mv_621 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_621.has_value) {
                                            __auto_type val = _mv_621.value;
                                            result = (slop_option_types_SExpr_ptr){.has_value = 1, .value = val};
                                        } else if (!_mv_621.has_value) {
                                        }
                                    }
                                    break;
                                }
                                default: {
                                    break;
                                }
                            }
                        } else if (!_mv_619.has_value) {
                        }
                    }
                }
                break;
            }
            default: {
                break;
            }
        }
        return result;
    }
}

uint8_t expr_is_none_form(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_622 = (*expr);
    switch (_mv_622.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_622.data.sym;
            return string_eq(sym.name, SLOP_STR("none"));
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_622.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) == 1) {
                    __auto_type _mv_623 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_623.has_value) {
                        __auto_type head = _mv_623.value;
                        __auto_type _mv_624 = (*head);
                        switch (_mv_624.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_624.data.sym;
                                return string_eq(sym.name, SLOP_STR("none"));
                            }
                            default: {
                                return 0;
                            }
                        }
                    } else if (!_mv_623.has_value) {
                        return 0;
                    }
                    SLOP_UNREACHABLE();
                } else {
                    return 0;
                }
            }
        }
        default: {
            return 0;
        }
    }
}

uint8_t expr_is_deref_expr(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_625 = (*expr);
    switch (_mv_625.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_625.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 1) {
                    return 0;
                } else {
                    __auto_type _mv_626 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_626.has_value) {
                        __auto_type head = _mv_626.value;
                        __auto_type _mv_627 = (*head);
                        switch (_mv_627.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_627.data.sym;
                                return string_eq(sym.name, SLOP_STR("deref"));
                            }
                            default: {
                                return 0;
                            }
                        }
                    } else if (!_mv_626.has_value) {
                        return 0;
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        default: {
            return 0;
        }
    }
}

types_SExpr* expr_get_deref_inner(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_628 = (*expr);
    switch (_mv_628.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_628.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type _mv_629 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_629.has_value) {
                    __auto_type inner = _mv_629.value;
                    return inner;
                } else if (!_mv_629.has_value) {
                    return expr;
                }
                SLOP_UNREACHABLE();
            }
        }
        default: {
            return expr;
        }
    }
}

slop_string expr_get_symbol_name(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_630 = (*expr);
    switch (_mv_630.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_630.data.sym;
            return ctype_to_c_name((*ctx).arena, sym.name);
        }
        default: {
            context_ctx_add_error_at(ctx, SLOP_STR("set!: the field of (set! target field value) must be a field name; assign a variable with (set! x value), without a type"), context_ctx_sexpr_line(expr), context_ctx_sexpr_col(expr));
            return SLOP_STR("0");
        }
    }
}

slop_string expr_field_set_c(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_631 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_631.has_value) {
        __auto_type target_expr = _mv_631.value;
        __auto_type _mv_632 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_632.has_value) {
            __auto_type field_expr = _mv_632.value;
            __auto_type _mv_633 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_633.has_value) {
                __auto_type value_expr = _mv_633.value;
                {
                    __auto_type field_name = expr_get_symbol_name(ctx, field_expr);
                    __auto_type value_c = expr_transpile_expr_narrowed(ctx, value_expr, SLOP_STR(""), expr_field_slop_type(ctx, target_expr, ({ __auto_type _mv = (*field_expr); slop_string _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type fs = _mv.data.sym; _mr = fs.name; break; } default: { _mr = SLOP_STR(""); break; }  } _mr; })), SLOP_STR("assignment"));
                    if (expr_is_deref_expr(target_expr)) {
                        {
                            __auto_type inner_expr = expr_get_deref_inner(target_expr);
                            __auto_type inner_c = expr_transpile_expr(ctx, inner_expr);
                            return context_ctx_str(ctx, SLOP_STR("(*"), context_ctx_str(ctx, inner_c, context_ctx_str(ctx, SLOP_STR(")."), context_ctx_str(ctx, field_name, context_ctx_str(ctx, SLOP_STR(" = "), context_ctx_str(ctx, value_c, SLOP_STR(";")))))));
                        }
                    } else {
                        {
                            __auto_type target_c = expr_transpile_expr(ctx, target_expr);
                            __auto_type is_ptr = expr_is_pointer_expr(ctx, target_expr);
                            if (is_ptr) {
                                return context_ctx_str(ctx, target_c, context_ctx_str(ctx, SLOP_STR("->"), context_ctx_str(ctx, field_name, context_ctx_str(ctx, SLOP_STR(" = "), context_ctx_str(ctx, value_c, SLOP_STR(";"))))));
                            } else {
                                return context_ctx_str(ctx, target_c, context_ctx_str(ctx, SLOP_STR("."), context_ctx_str(ctx, field_name, context_ctx_str(ctx, SLOP_STR(" = "), context_ctx_str(ctx, value_c, SLOP_STR(";"))))));
                            }
                        }
                    }
                }
            } else if (!_mv_633.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("missing set! value"), context_ctx_sexpr_line(target_expr), context_ctx_sexpr_col(target_expr));
                return SLOP_STR("");
            }
            SLOP_UNREACHABLE();
        } else if (!_mv_632.has_value) {
            context_ctx_add_error_at(ctx, SLOP_STR("missing set! field"), context_ctx_sexpr_line(target_expr), context_ctx_sexpr_col(target_expr));
            return SLOP_STR("");
        }
        SLOP_UNREACHABLE();
    } else if (!_mv_631.has_value) {
        context_ctx_add_error_at(ctx, SLOP_STR("missing set! target"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
        return SLOP_STR("");
    }
    SLOP_UNREACHABLE();
}

slop_string expr_typed_field_set_c(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_634 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_634.has_value) {
            __auto_type target_expr = _mv_634.value;
            __auto_type _mv_635 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_635.has_value) {
                __auto_type field_expr = _mv_635.value;
                __auto_type _mv_636 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_636.has_value) {
                    __auto_type type_expr = _mv_636.value;
                    __auto_type _mv_637 = ({ __auto_type _lst = items; size_t _idx = (size_t)4; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_637.has_value) {
                        __auto_type value_expr = _mv_637.value;
                        {
                            __auto_type field_name = expr_get_symbol_name(ctx, field_expr);
                            __auto_type c_type = ctype_to_c_type(arena, type_expr);
                            {
                                __auto_type target_access = ((expr_is_deref_expr(target_expr)) ? ({ __auto_type inner_expr = expr_get_deref_inner(target_expr); __auto_type inner_c = expr_transpile_expr(ctx, inner_expr); context_ctx_str(ctx, SLOP_STR("(*"), context_ctx_str(ctx, inner_c, SLOP_STR(")."))); }) : ({ __auto_type target_c = expr_transpile_expr(ctx, target_expr); __auto_type is_ptr = expr_is_pointer_expr(ctx, target_expr); ((is_ptr) ? context_ctx_str(ctx, target_c, SLOP_STR("->")) : context_ctx_str(ctx, target_c, SLOP_STR("."))); }));
                                if (context_ctx_is_option_c_type(ctx, c_type)) {
                                    if (expr_is_none_form(value_expr)) {
                                        return context_ctx_str(ctx, target_access, context_ctx_str(ctx, field_name, context_ctx_str3(ctx, SLOP_STR(" = ("), c_type, SLOP_STR("){.has_value = false};"))));
                                    } else {
                                        __auto_type _mv_638 = expr_get_some_value(value_expr);
                                        if (_mv_638.has_value) {
                                            __auto_type inner_val = _mv_638.value;
                                            {
                                                __auto_type val_c = expr_transpile_expr(ctx, inner_val);
                                                return context_ctx_str(ctx, target_access, context_ctx_str(ctx, field_name, context_ctx_str5(ctx, SLOP_STR(" = ("), c_type, SLOP_STR("){.has_value = 1, .value = "), val_c, SLOP_STR("};"))));
                                            }
                                        } else if (!_mv_638.has_value) {
                                            {
                                                __auto_type val_c = expr_transpile_expr_narrowed(ctx, value_expr, c_type, ctype_sexpr_to_type_string(arena, type_expr), SLOP_STR("assignment"));
                                                return context_ctx_str(ctx, target_access, context_ctx_str(ctx, field_name, context_ctx_str(ctx, SLOP_STR(" = "), context_ctx_str(ctx, val_c, SLOP_STR(";")))));
                                            }
                                        }
                                        SLOP_UNREACHABLE();
                                    }
                                } else {
                                    {
                                        __auto_type val_c = expr_transpile_expr_narrowed(ctx, value_expr, c_type, ctype_sexpr_to_type_string(arena, type_expr), SLOP_STR("assignment"));
                                        return context_ctx_str(ctx, target_access, context_ctx_str(ctx, field_name, context_ctx_str(ctx, SLOP_STR(" = "), context_ctx_str(ctx, val_c, SLOP_STR(";")))));
                                    }
                                }
                            }
                        }
                    } else if (!_mv_637.has_value) {
                        context_ctx_add_error_at(ctx, SLOP_STR("missing set! value"), context_ctx_sexpr_line(type_expr), context_ctx_sexpr_col(type_expr));
                        return SLOP_STR("");
                    }
                    SLOP_UNREACHABLE();
                } else if (!_mv_636.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("missing set! type"), context_ctx_sexpr_line(field_expr), context_ctx_sexpr_col(field_expr));
                    return SLOP_STR("");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_635.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("missing set! field"), context_ctx_sexpr_line(target_expr), context_ctx_sexpr_col(target_expr));
                return SLOP_STR("");
            }
            SLOP_UNREACHABLE();
        } else if (!_mv_634.has_value) {
            context_ctx_add_error_at(ctx, SLOP_STR("missing set! target"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("");
        }
        SLOP_UNREACHABLE();
    }
}

slop_string expr_set_field_c(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (((int64_t)((items).len)) == 5) {
        return expr_typed_field_set_c(ctx, items);
    } else {
        return expr_field_set_c(ctx, items);
    }
}

slop_string expr_transpile_set_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type mutation_ok = expr_check_set_target_c(ctx, items, len);
        if (expr_set_is_self_assign(items)) {
            return SLOP_STR("({ (void)0; })");
        } else {
            if (len < 3) {
                return SLOP_STR("({ (void)0; })");
            } else {
                if ((len == 4) || (len == 5)) {
                    return context_ctx_str3(ctx, SLOP_STR("({ "), expr_set_field_c(ctx, items), SLOP_STR(" (void)0; })"));
                } else {
                    __auto_type _mv_639 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_639.has_value) {
                        __auto_type target_expr = _mv_639.value;
                        __auto_type _mv_640 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_640.has_value) {
                            __auto_type val_expr = _mv_640.value;
                            {
                                __auto_type val_c = expr_transpile_expr_narrowed(ctx, val_expr, SLOP_STR(""), expr_infer_expr_slop_type(ctx, target_expr), SLOP_STR("assignment"));
                                __auto_type _mv_641 = (*target_expr);
                                switch (_mv_641.tag) {
                                    case types_SExpr_lst:
                                    {
                                        __auto_type target_lst = _mv_641.data.lst;
                                        {
                                            __auto_type target_items = target_lst.items;
                                            if (((int64_t)((target_items).len)) < 1) {
                                                return context_ctx_str5(ctx, SLOP_STR("({ "), expr_transpile_expr(ctx, target_expr), SLOP_STR(" = "), val_c, SLOP_STR("; (void)0; })"));
                                            } else {
                                                __auto_type _mv_642 = ({ __auto_type _lst = target_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_642.has_value) {
                                                    __auto_type head = _mv_642.value;
                                                    __auto_type _mv_643 = (*head);
                                                    switch (_mv_643.tag) {
                                                        case types_SExpr_sym:
                                                        {
                                                            __auto_type sym = _mv_643.data.sym;
                                                            {
                                                                __auto_type op = sym.name;
                                                                if (string_eq(op, SLOP_STR("@"))) {
                                                                    if (((int64_t)((target_items).len)) < 3) {
                                                                        return SLOP_STR("({ (void)0; })");
                                                                    } else {
                                                                        __auto_type _mv_644 = ({ __auto_type _lst = target_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                                        if (_mv_644.has_value) {
                                                                            __auto_type arr_expr = _mv_644.value;
                                                                            __auto_type _mv_645 = ({ __auto_type _lst = target_items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                                            if (_mv_645.has_value) {
                                                                                __auto_type idx_expr = _mv_645.value;
                                                                                {
                                                                                    __auto_type arr_c = expr_transpile_expr(ctx, arr_expr);
                                                                                    __auto_type idx_c = expr_transpile_expr(ctx, idx_expr);
                                                                                    return context_ctx_str(ctx, SLOP_STR("({ "), context_ctx_str(ctx, arr_c, context_ctx_str(ctx, SLOP_STR("["), context_ctx_str(ctx, idx_c, context_ctx_str(ctx, SLOP_STR("] = "), context_ctx_str(ctx, val_c, SLOP_STR("; (void)0; })")))))));
                                                                                }
                                                                            } else if (!_mv_645.has_value) {
                                                                                return SLOP_STR("({ (void)0; })");
                                                                            }
                                                                            SLOP_UNREACHABLE();
                                                                        } else if (!_mv_644.has_value) {
                                                                            return SLOP_STR("({ (void)0; })");
                                                                        }
                                                                        SLOP_UNREACHABLE();
                                                                    }
                                                                } else if (string_eq(op, SLOP_STR("."))) {
                                                                    {
                                                                        __auto_type target_c = expr_transpile_expr(ctx, target_expr);
                                                                        return context_ctx_str5(ctx, SLOP_STR("({ "), target_c, SLOP_STR(" = "), val_c, SLOP_STR("; (void)0; })"));
                                                                    }
                                                                } else {
                                                                    {
                                                                        __auto_type target_c = expr_transpile_expr(ctx, target_expr);
                                                                        return context_ctx_str5(ctx, SLOP_STR("({ "), target_c, SLOP_STR(" = "), val_c, SLOP_STR("; (void)0; })"));
                                                                    }
                                                                }
                                                            }
                                                        }
                                                        default: {
                                                            {
                                                                __auto_type target_c = expr_transpile_expr(ctx, target_expr);
                                                                return context_ctx_str5(ctx, SLOP_STR("({ "), target_c, SLOP_STR(" = "), val_c, SLOP_STR("; (void)0; })"));
                                                            }
                                                        }
                                                    }
                                                } else if (!_mv_642.has_value) {
                                                    return SLOP_STR("({ (void)0; })");
                                                }
                                                SLOP_UNREACHABLE();
                                            }
                                        }
                                    }
                                    case types_SExpr_sym:
                                    {
                                        __auto_type sym = _mv_641.data.sym;
                                        {
                                            __auto_type var_name = sym.name;
                                            __auto_type target_c = ({ __auto_type _mv = context_ctx_lookup_var(ctx, var_name); _mv.has_value ? ({ __auto_type entry = _mv.value; entry.c_name; }) : (ctype_to_c_name(arena, var_name)); });
                                            return context_ctx_str5(ctx, SLOP_STR("({ "), target_c, SLOP_STR(" = "), val_c, SLOP_STR("; (void)0; })"));
                                        }
                                    }
                                    default: {
                                        {
                                            __auto_type target_c = expr_transpile_expr(ctx, target_expr);
                                            return context_ctx_str5(ctx, SLOP_STR("({ "), target_c, SLOP_STR(" = "), val_c, SLOP_STR("; (void)0; })"));
                                        }
                                    }
                                }
                            }
                        } else if (!_mv_640.has_value) {
                            return SLOP_STR("({ (void)0; })");
                        }
                        SLOP_UNREACHABLE();
                    } else if (!_mv_639.has_value) {
                        return SLOP_STR("({ (void)0; })");
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
    }
}

int64_t expr_trailing_arena_option_at(slop_list_types_SExpr_ptr items) {
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 2) {
            return len;
        } else {
            __auto_type _mv_646 = ({ __auto_type _lst = items; size_t _idx = (size_t)(len - 2); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_646.has_value) {
                __auto_type e = _mv_646.value;
                __auto_type _mv_647 = (*e);
                switch (_mv_647.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type s = _mv_647.data.sym;
                        if (string_eq(s.name, SLOP_STR(":arena"))) {
                            return (len - 2);
                        } else {
                            return len;
                        }
                    }
                    default: {
                        return len;
                    }
                }
            } else if (!_mv_646.has_value) {
                return len;
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_option_string expr_implicit_arena_c(context_TranspileContext* ctx, slop_string op, slop_string how, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_648 = context_ctx_lookup_var(ctx, SLOP_STR("arena"));
    if (_mv_648.has_value) {
        __auto_type entry = _mv_648.value;
        return (slop_option_string){.has_value = 1, .value = entry.c_name};
    } else if (!_mv_648.has_value) {
        {
            __auto_type vars = context_ctx_visible_arena_vars(ctx);
            __auto_type n = ((int64_t)((vars).len));
            if (n == 0) {
                return (slop_option_string){.has_value = false};
            } else if (n == 1) {
                __auto_type _mv_649 = ({ __auto_type _lst = vars; size_t _idx = (size_t)0; slop_option_context_VarEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_649.has_value) {
                    __auto_type entry = _mv_649.value;
                    return (slop_option_string){.has_value = 1, .value = entry.c_name};
                } else if (!_mv_649.has_value) {
                    return (slop_option_string){.has_value = false};
                }
                SLOP_UNREACHABLE();
            } else {
                {
                    __auto_type names = SLOP_STR("");
                    int64_t i = 0;
                    while (i < n) {
                        __auto_type _mv_650 = ({ __auto_type _lst = vars; size_t _idx = (size_t)i; slop_option_context_VarEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_650.has_value) {
                            __auto_type entry = _mv_650.value;
                            names = context_ctx_str3(ctx, names, (((i == 0)) ? SLOP_STR("") : SLOP_STR(", ")), entry.name);
                        } else if (!_mv_650.has_value) {
                        }
                        i = (i + 1);
                    }
                    context_ctx_add_error_at(ctx, context_ctx_str5(ctx, op, SLOP_STR(": "), int_to_string((*ctx).arena, n), context_ctx_str3(ctx, SLOP_STR(" arenas in scope ("), names, SLOP_STR(") and none is named arena")), context_ctx_str(ctx, SLOP_STR("; say which: "), how)), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    __auto_type _mv_651 = ({ __auto_type _lst = vars; size_t _idx = (size_t)0; slop_option_context_VarEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_651.has_value) {
                        __auto_type entry = _mv_651.value;
                        return (slop_option_string){.has_value = 1, .value = entry.c_name};
                    } else if (!_mv_651.has_value) {
                        return (slop_option_string){.has_value = false};
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
    }
    SLOP_UNREACHABLE();
}

slop_string expr_resolve_arena_c_name(context_TranspileContext* ctx, slop_string op, slop_list_types_SExpr_ptr items, int64_t base_len) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type override = expr_arena_override_c(ctx, op, items, base_len);
        if (!(string_eq(override, SLOP_STR("")))) {
            return override;
        } else {
            __auto_type _mv_652 = expr_implicit_arena_c(ctx, op, context_ctx_str3(ctx, SLOP_STR("("), op, SLOP_STR(" ... :arena <name>)")), items);
            if (_mv_652.has_value) {
                __auto_type c_name = _mv_652.value;
                return c_name;
            } else if (!_mv_652.has_value) {
                context_ctx_add_error_at(ctx, context_ctx_str(ctx, op, SLOP_STR(": no arena in scope")), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("arena");
            }
            SLOP_UNREACHABLE();
        }
    }
}

uint8_t expr_local_callable_shadows(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_653 = context_ctx_lookup_var(ctx, name);
    if (_mv_653.has_value) {
        __auto_type entry = _mv_653.value;
        return (entry.is_closure || std_strlib_starts_with(entry.slop_type, SLOP_STR("(Fn")));
    } else if (!_mv_653.has_value) {
        return 0;
    }
    SLOP_UNREACHABLE();
}

slop_string expr_arena_override_c(context_TranspileContext* ctx, slop_string op, slop_list_types_SExpr_ptr items, int64_t base_len) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        __auto_type kw = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)base_len; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; ({ __auto_type _mv = (*e); slop_string _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type s = _mv.data.sym; _mr = s.name; break; } default: { _mr = SLOP_STR(""); break; }  } _mr; }); }) : (SLOP_STR("")); });
        if (len <= base_len) {
            return SLOP_STR("");
        } else if (string_eq(kw, SLOP_STR(":arena"))) {
            __auto_type _mv_654 = ({ __auto_type _lst = items; size_t _idx = (size_t)(base_len + 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_654.has_value) {
                __auto_type arena_expr = _mv_654.value;
                if (len == (base_len + 2)) {
                    {
                        __auto_type arena_c = expr_transpile_expr(ctx, arena_expr);
                        __auto_type arena_c_type = expr_infer_expr_c_type(ctx, arena_expr);
                        if (string_eq(arena_c_type, SLOP_STR("slop_arena*")) || string_eq(arena_c_type, SLOP_STR(""))) {
                            return arena_c;
                        } else {
                            context_ctx_add_error_at(ctx, context_ctx_str4(ctx, SLOP_STR("'"), op, SLOP_STR("' :arena: expected Arena, got "), expr_infer_expr_slop_type(ctx, arena_expr)), context_ctx_sexpr_line(arena_expr), context_ctx_sexpr_col(arena_expr));
                            return SLOP_STR("");
                        }
                    }
                } else {
                    context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("'"), op, SLOP_STR("' :arena needs exactly one arena after it")), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("");
                }
            } else if (!_mv_654.has_value) {
                context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("'"), op, SLOP_STR("' :arena needs exactly one arena after it")), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("");
            }
            SLOP_UNREACHABLE();
        } else if (std_strlib_starts_with(kw, SLOP_STR(":"))) {
            context_ctx_add_error_at(ctx, context_ctx_str5(ctx, SLOP_STR("'"), op, SLOP_STR("' has no option "), kw, SLOP_STR("; the only one is :arena")), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("");
        } else {
            {
                __auto_type arena = (*ctx).arena;
                context_ctx_add_error_at(ctx, context_ctx_str(ctx, context_ctx_str4(ctx, SLOP_STR("'"), op, SLOP_STR("' expects "), int_to_string(arena, (base_len - 1))), context_ctx_str(ctx, SLOP_STR(" argument(s), got "), int_to_string(arena, (len - 1)))), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("");
            }
        }
    }
}

uint8_t expr_is_ptr_to_ptr_map(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_655 = (*expr);
    switch (_mv_655.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_655.data.sym;
            {
                __auto_type name = sym.name;
                __auto_type _mv_656 = context_ctx_lookup_var(ctx, name);
                if (_mv_656.has_value) {
                    __auto_type entry = _mv_656.value;
                    {
                        __auto_type c_type = entry.c_type;
                        return std_strlib_ends_with(c_type, SLOP_STR("**"));
                    }
                } else if (!_mv_656.has_value) {
                    return 0;
                }
                SLOP_UNREACHABLE();
            }
        }
        default: {
            {
                __auto_type slop_type = expr_resolve_type_alias(ctx, expr_infer_expr_slop_type(ctx, expr));
                return (std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Map ")) || std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Set ")));
            }
        }
    }
}

slop_string expr_deref_container_c(context_TranspileContext* ctx, slop_string container_c, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Map ")) || std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Set "))) {
        return context_ctx_str3(ctx, SLOP_STR("(*"), container_c, SLOP_STR(")"));
    } else {
        return container_c;
    }
}

slop_string expr_resolve_container_c(context_TranspileContext* ctx, types_SExpr* container_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((container_expr != NULL)), "(!= container-expr nil)");
    {
        __auto_type c = expr_transpile_expr(ctx, container_expr);
        if (expr_is_ptr_to_ptr_map(ctx, container_expr)) {
            return context_ctx_str3(ctx, SLOP_STR("(*"), c, SLOP_STR(")"));
        } else {
            return c;
        }
    }
}

slop_string expr_transpile_record_new(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len < 2) {
            context_ctx_add_error_at(ctx, SLOP_STR("record-new: missing type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("0");
        } else {
            __auto_type _mv_657 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_657.has_value) {
                __auto_type type_expr = _mv_657.value;
                __auto_type _mv_658 = (*type_expr);
                switch (_mv_658.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type type_sym = _mv_658.data.sym;
                        {
                            __auto_type raw_type_name = type_sym.name;
                            __auto_type type_name = ({ __auto_type _mv = context_ctx_lookup_type(ctx, raw_type_name); _mv.has_value ? ({ __auto_type entry = _mv.value; entry.c_name; }) : (context_ctx_prefix_type(ctx, ctype_to_c_name(arena, raw_type_name))); });
                            return expr_transpile_record_fields(ctx, type_name, items, 2);
                        }
                    }
                    case types_SExpr_lst:
                    {
                        __auto_type type_lst = _mv_658.data.lst;
                        {
                            __auto_type type_items = type_lst.items;
                            if (((int64_t)((type_items).len)) < 1) {
                                context_ctx_add_error_at(ctx, SLOP_STR("record-new: invalid inline type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                return SLOP_STR("0");
                            } else {
                                __auto_type _mv_659 = ({ __auto_type _lst = type_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_659.has_value) {
                                    __auto_type head = _mv_659.value;
                                    __auto_type _mv_660 = (*head);
                                    switch (_mv_660.tag) {
                                        case types_SExpr_sym:
                                        {
                                            __auto_type head_sym = _mv_660.data.sym;
                                            if (string_eq(head_sym.name, SLOP_STR("record"))) {
                                                {
                                                    __auto_type type_name = context_to_c_type_prefixed(ctx, type_expr);
                                                    return expr_transpile_record_fields(ctx, type_name, items, 2);
                                                }
                                            } else {
                                                context_ctx_add_error_at(ctx, SLOP_STR("record-new: expected record keyword"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                                return SLOP_STR("0");
                                            }
                                        }
                                        default: {
                                            context_ctx_add_error_at(ctx, SLOP_STR("record-new: invalid type head"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                            return SLOP_STR("0");
                                        }
                                    }
                                } else if (!_mv_659.has_value) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("record-new: empty type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                }
                                SLOP_UNREACHABLE();
                            }
                        }
                    }
                    default: {
                        context_ctx_add_error_at(ctx, SLOP_STR("record-new: invalid type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                        return SLOP_STR("0");
                    }
                }
            } else if (!_mv_657.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("record-new: missing type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_record_fields(context_TranspileContext* ctx, slop_string type_name, slop_list_types_SExpr_ptr items, int64_t start_idx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type result = context_ctx_str(ctx, SLOP_STR("(("), context_ctx_str(ctx, type_name, SLOP_STR("){")));
        int64_t i = start_idx;
        uint8_t first = 1;
        while (i < len) {
            __auto_type _mv_661 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_661.has_value) {
                __auto_type field_expr = _mv_661.value;
                __auto_type _mv_662 = (*field_expr);
                switch (_mv_662.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type field_lst = _mv_662.data.lst;
                        {
                            __auto_type field_items = field_lst.items;
                            if (((int64_t)((field_items).len)) >= 2) {
                                __auto_type _mv_663 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_663.has_value) {
                                    __auto_type name_expr = _mv_663.value;
                                    __auto_type _mv_664 = (*name_expr);
                                    switch (_mv_664.tag) {
                                        case types_SExpr_sym:
                                        {
                                            __auto_type name_sym = _mv_664.data.sym;
                                            __auto_type _mv_665 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_665.has_value) {
                                                __auto_type val_expr = _mv_665.value;
                                                {
                                                    __auto_type raw_field_name = name_sym.name;
                                                    __auto_type field_name = ctype_to_c_name(arena, raw_field_name);
                                                    __auto_type field_type_opt = context_ctx_lookup_field_type(ctx, type_name, raw_field_name);
                                                    __auto_type field_val = context_ctx_range_wrap(ctx, ({ __auto_type _mv = field_type_opt; _mv.has_value ? ({ __auto_type field_type = _mv.value; expr_transpile_typed_init(ctx, val_expr, field_type); }) : (expr_transpile_expr(ctx, val_expr)); }), ({ __auto_type _mv = field_type_opt; _mv.has_value ? ({ __auto_type ft = _mv.value; ft; }) : (SLOP_STR("")); }), ({ __auto_type _mv = context_ctx_lookup_field_slop_type(ctx, type_name, raw_field_name); _mv.has_value ? ({ __auto_type st = _mv.value; st; }) : (SLOP_STR("")); }), context_ctx_str3(ctx, SLOP_STR("field '"), raw_field_name, SLOP_STR("'")), val_expr);
                                                    if (first) {
                                                        result = context_ctx_str(ctx, result, context_ctx_str(ctx, SLOP_STR("."), context_ctx_str(ctx, field_name, context_ctx_str(ctx, SLOP_STR(" = "), field_val))));
                                                    } else {
                                                        result = context_ctx_str(ctx, result, context_ctx_str(ctx, SLOP_STR(", ."), context_ctx_str(ctx, field_name, context_ctx_str(ctx, SLOP_STR(" = "), field_val))));
                                                    }
                                                    first = 0;
                                                }
                                            } else if (!_mv_665.has_value) {
                                            }
                                            break;
                                        }
                                        default: {
                                            break;
                                        }
                                    }
                                } else if (!_mv_663.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_661.has_value) {
            }
            i = (i + 1);
        }
        return context_ctx_str(ctx, result, SLOP_STR("})"));
    }
}

slop_string expr_build_inline_struct_type(context_TranspileContext* ctx, slop_list_types_SExpr_ptr type_items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((type_items).len));
        __auto_type result = SLOP_STR("struct { ");
        int64_t i = 1;
        while (i < len) {
            __auto_type _mv_666 = ({ __auto_type _lst = type_items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_666.has_value) {
                __auto_type field_expr = _mv_666.value;
                __auto_type _mv_667 = (*field_expr);
                switch (_mv_667.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type field_lst = _mv_667.data.lst;
                        {
                            __auto_type field_items = field_lst.items;
                            if (((int64_t)((field_items).len)) >= 2) {
                                __auto_type _mv_668 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_668.has_value) {
                                    __auto_type name_expr = _mv_668.value;
                                    __auto_type _mv_669 = (*name_expr);
                                    switch (_mv_669.tag) {
                                        case types_SExpr_sym:
                                        {
                                            __auto_type name_sym = _mv_669.data.sym;
                                            __auto_type _mv_670 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_670.has_value) {
                                                __auto_type type_expr = _mv_670.value;
                                                {
                                                    __auto_type field_name = ctype_to_c_name(arena, name_sym.name);
                                                    __auto_type field_type = context_to_c_type_prefixed(ctx, type_expr);
                                                    result = context_ctx_str(ctx, result, context_ctx_str(ctx, field_type, context_ctx_str(ctx, SLOP_STR(" "), context_ctx_str(ctx, field_name, SLOP_STR("; ")))));
                                                }
                                            } else if (!_mv_670.has_value) {
                                            }
                                            break;
                                        }
                                        default: {
                                            break;
                                        }
                                    }
                                } else if (!_mv_668.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_666.has_value) {
            }
            i = (i + 1);
        }
        return context_ctx_str(ctx, result, SLOP_STR("}"));
    }
}

slop_string expr_transpile_inline_record_fields(context_TranspileContext* ctx, slop_string struct_def, slop_list_types_SExpr_ptr items, int64_t start_idx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type result = context_ctx_str(ctx, SLOP_STR("(("), context_ctx_str(ctx, struct_def, SLOP_STR("){")));
        int64_t i = start_idx;
        uint8_t first = 1;
        while (i < len) {
            __auto_type _mv_671 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_671.has_value) {
                __auto_type field_expr = _mv_671.value;
                __auto_type _mv_672 = (*field_expr);
                switch (_mv_672.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type field_lst = _mv_672.data.lst;
                        {
                            __auto_type field_items = field_lst.items;
                            if (((int64_t)((field_items).len)) >= 2) {
                                __auto_type _mv_673 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_673.has_value) {
                                    __auto_type name_expr = _mv_673.value;
                                    __auto_type _mv_674 = (*name_expr);
                                    switch (_mv_674.tag) {
                                        case types_SExpr_sym:
                                        {
                                            __auto_type name_sym = _mv_674.data.sym;
                                            __auto_type _mv_675 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_675.has_value) {
                                                __auto_type val_expr = _mv_675.value;
                                                {
                                                    __auto_type field_name = ctype_to_c_name(arena, name_sym.name);
                                                    __auto_type field_val = expr_transpile_expr(ctx, val_expr);
                                                    if (first) {
                                                        result = context_ctx_str(ctx, result, context_ctx_str(ctx, SLOP_STR("."), context_ctx_str(ctx, field_name, context_ctx_str(ctx, SLOP_STR(" = "), field_val))));
                                                    } else {
                                                        result = context_ctx_str(ctx, result, context_ctx_str(ctx, SLOP_STR(", ."), context_ctx_str(ctx, field_name, context_ctx_str(ctx, SLOP_STR(" = "), field_val))));
                                                    }
                                                    first = 0;
                                                }
                                            } else if (!_mv_675.has_value) {
                                            }
                                            break;
                                        }
                                        default: {
                                            break;
                                        }
                                    }
                                } else if (!_mv_673.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_671.has_value) {
            }
            i = (i + 1);
        }
        return context_ctx_str(ctx, result, SLOP_STR("})"));
    }
}

uint8_t expr_list_literal_elements_constant(slop_list_types_SExpr_ptr items) {
    {
        uint8_t ok = 1;
        int64_t i = 2;
        while (ok && (i < ((int64_t)((items).len)))) {
            __auto_type _mv_676 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_676.has_value) {
                __auto_type e = _mv_676.value;
                __auto_type _mv_677 = (*e);
                switch (_mv_677.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type s = _mv_677.data.sym;
                        if (!((string_eq(s.name, SLOP_STR("true")) || string_eq(s.name, SLOP_STR("false"))))) {
                            ok = 0;
                        }
                        break;
                    }
                    case types_SExpr_num:
                    {
                        __auto_type _ = _mv_677.data.num;
                        break;
                    }
                    case types_SExpr_str:
                    {
                        __auto_type _ = _mv_677.data.str;
                        break;
                    }
                    default: {
                        ok = 0;
                        break;
                    }
                }
            } else if (!_mv_676.has_value) {
            }
            i = (i + 1);
        }
        return ok;
    }
}

slop_string expr_transpile_list_literal(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = expr_trailing_arena_option_at(items);
        __auto_type has_override = (len < ((int64_t)((items).len)));
        if (len < 2) {
            context_ctx_add_error_at(ctx, SLOP_STR("list: missing type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("0");
        } else {
            __auto_type _mv_678 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_678.has_value) {
                __auto_type type_expr = _mv_678.value;
                {
                    __auto_type elem_type = context_to_c_type_prefixed(ctx, type_expr);
                    __auto_type elem_count = (len - 2);
                    {
                        __auto_type type_id = context_ctx_type_id(ctx, elem_type);
                        __auto_type count_str = int_to_string(arena, elem_count);
                        __auto_type elem_codes = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                        int64_t i = 2;
                        context_ctx_register_list_type(ctx, elem_type, context_ctx_str(ctx, SLOP_STR("slop_list_"), type_id));
                        context_ctx_register_option_type(ctx, elem_type, context_ctx_str(ctx, SLOP_STR("slop_option_"), type_id));
                        while (i < len) {
                            __auto_type _mv_679 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_679.has_value) {
                                __auto_type elem_expr = _mv_679.value;
                                ({ __auto_type _lst_p = &(elem_codes); __auto_type _item = (expr_transpile_expr(ctx, elem_expr)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                            } else if (!_mv_679.has_value) {
                            }
                            i = (i + 1);
                        }
                        {
                            __auto_type arena_var = ((has_override) ? (slop_option_string){.has_value = 1, .value = expr_arena_override_c(ctx, SLOP_STR("list"), items, len)} : expr_implicit_arena_c(ctx, SLOP_STR("list"), SLOP_STR("(list T ... :arena <name>)"), items));
                            __auto_type _mv_680 = arena_var;
                            if (_mv_680.has_value) {
                                __auto_type arena_c = _mv_680.value;
                                {
                                    __auto_type list_type = context_ctx_str(ctx, SLOP_STR("slop_list_"), type_id);
                                    __auto_type result = context_ctx_str(ctx, SLOP_STR("({ "), context_ctx_str(ctx, list_type, context_ctx_str(ctx, SLOP_STR(" _ll = ("), context_ctx_str(ctx, list_type, SLOP_STR("){ .data = (")))));
                                    result = context_ctx_str(ctx, result, context_ctx_str(ctx, elem_type, context_ctx_str(ctx, SLOP_STR("*)slop_arena_alloc("), context_ctx_str(ctx, arena_c, context_ctx_str(ctx, SLOP_STR(", "), context_ctx_str(ctx, count_str, context_ctx_str(ctx, SLOP_STR(" * sizeof("), context_ctx_str(ctx, elem_type, SLOP_STR("))")))))))));
                                    result = context_ctx_str(ctx, result, context_ctx_str(ctx, SLOP_STR(", .len = "), context_ctx_str(ctx, count_str, context_ctx_str(ctx, SLOP_STR(", .cap = "), context_ctx_str(ctx, count_str, context_ctx_str3(ctx, SLOP_STR(", .arena = "), arena_c, SLOP_STR(" };")))))));
                                    i = 0;
                                    while (i < ((int64_t)((elem_codes).len))) {
                                        __auto_type _mv_681 = ({ __auto_type _lst = elem_codes; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_681.has_value) {
                                            __auto_type ec = _mv_681.value;
                                            {
                                                __auto_type idx_str = int_to_string(arena, i);
                                                result = context_ctx_str(ctx, result, context_ctx_str(ctx, SLOP_STR(" _ll.data["), context_ctx_str(ctx, idx_str, context_ctx_str(ctx, SLOP_STR("] = "), context_ctx_str(ctx, ec, SLOP_STR(";"))))));
                                            }
                                        } else if (!_mv_681.has_value) {
                                        }
                                        i = (i + 1);
                                    }
                                    return context_ctx_str(ctx, result, SLOP_STR(" _ll; })"));
                                }
                            } else if (!_mv_680.has_value) {
                                if (!(string_eq((*ctx).current_fn_c_name, SLOP_STR("")))) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("list: no arena in scope"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                } else if (!(expr_list_literal_elements_constant(items))) {
                                    context_ctx_add_error_at(ctx, SLOP_STR("list: a module-level list literal needs literal elements"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                                    return SLOP_STR("0");
                                } else {
                                    {
                                        __auto_type result = context_ctx_str(ctx, SLOP_STR("((slop_list_"), context_ctx_str(ctx, type_id, SLOP_STR("){")));
                                        __auto_type data_part = context_ctx_str(ctx, SLOP_STR(".len = "), context_ctx_str(ctx, count_str, context_ctx_str(ctx, SLOP_STR(", .cap = "), context_ctx_str(ctx, count_str, context_ctx_str(ctx, SLOP_STR(", .arena = NULL, .data = ("), context_ctx_str(ctx, elem_type, SLOP_STR("[]){")))))));
                                        uint8_t first = 1;
                                        i = 0;
                                        while (i < ((int64_t)((elem_codes).len))) {
                                            __auto_type _mv_682 = ({ __auto_type _lst = elem_codes; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_682.has_value) {
                                                __auto_type ec = _mv_682.value;
                                                if (first) {
                                                    data_part = context_ctx_str(ctx, data_part, ec);
                                                } else {
                                                    data_part = context_ctx_str(ctx, data_part, context_ctx_str(ctx, SLOP_STR(", "), ec));
                                                }
                                                first = 0;
                                            } else if (!_mv_682.has_value) {
                                            }
                                            i = (i + 1);
                                        }
                                        return context_ctx_str(ctx, result, context_ctx_str(ctx, data_part, SLOP_STR("}})")));
                                    }
                                }
                            }
                            SLOP_UNREACHABLE();
                        }
                    }
                }
            } else if (!_mv_678.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("list: missing type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_build_struct_key_info(context_TranspileContext* ctx, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return context_ctx_str(ctx, c_name, context_ctx_str(ctx, SLOP_STR(", slop_hash_"), context_ctx_str(ctx, c_name, context_ctx_str(ctx, SLOP_STR(", slop_eq_"), context_ctx_str(ctx, c_name, SLOP_STR(", SLOP_KEY_HASHED"))))));
}

slop_string expr_builtin_map_key_c_info(slop_string name) {
    if (string_eq(name, SLOP_STR("String"))) {
        return SLOP_STR("slop_string, slop_hash_string, slop_eq_string, SLOP_KEY_HASHED");
    } else if (string_eq(name, SLOP_STR("Int")) || string_eq(name, SLOP_STR("I64"))) {
        return SLOP_STR("int64_t, slop_hash_int, slop_eq_int, SLOP_KEY_BITS");
    } else if (string_eq(name, SLOP_STR("I32"))) {
        return SLOP_STR("int32_t, slop_hash_i32, slop_eq_i32, SLOP_KEY_BITS");
    } else if (string_eq(name, SLOP_STR("I16"))) {
        return SLOP_STR("int16_t, slop_hash_i16, slop_eq_i16, SLOP_KEY_BITS");
    } else if (string_eq(name, SLOP_STR("I8"))) {
        return SLOP_STR("int8_t, slop_hash_i8, slop_eq_i8, SLOP_KEY_BITS");
    } else if (string_eq(name, SLOP_STR("Uint")) || string_eq(name, SLOP_STR("U64"))) {
        return SLOP_STR("uint64_t, slop_hash_uint, slop_eq_uint, SLOP_KEY_BITS");
    } else if (string_eq(name, SLOP_STR("U32"))) {
        return SLOP_STR("uint32_t, slop_hash_u32, slop_eq_u32, SLOP_KEY_BITS");
    } else if (string_eq(name, SLOP_STR("U16"))) {
        return SLOP_STR("uint16_t, slop_hash_u16, slop_eq_u16, SLOP_KEY_BITS");
    } else if (string_eq(name, SLOP_STR("U8"))) {
        return SLOP_STR("uint8_t, slop_hash_u8, slop_eq_u8, SLOP_KEY_BITS");
    } else if (string_eq(name, SLOP_STR("Bool"))) {
        return SLOP_STR("bool, slop_hash_bool, slop_eq_bool, SLOP_KEY_BITS");
    } else if (string_eq(name, SLOP_STR("Float")) || string_eq(name, SLOP_STR("F64"))) {
        return SLOP_STR("double, slop_hash_double, slop_eq_double, SLOP_KEY_CALL");
    } else if (string_eq(name, SLOP_STR("F32"))) {
        return SLOP_STR("float, slop_hash_float, slop_eq_float, SLOP_KEY_CALL");
    } else if (string_eq(name, SLOP_STR("Symbol"))) {
        return SLOP_STR("int64_t, slop_hash_symbol, slop_eq_symbol, SLOP_KEY_BITS");
    } else {
        return SLOP_STR("");
    }
}

slop_string expr_int_c_type_key_info(slop_string c_type) {
    if (string_eq(c_type, SLOP_STR("int64_t"))) {
        return expr_builtin_map_key_c_info(SLOP_STR("Int"));
    } else if (string_eq(c_type, SLOP_STR("int32_t"))) {
        return expr_builtin_map_key_c_info(SLOP_STR("I32"));
    } else if (string_eq(c_type, SLOP_STR("int16_t"))) {
        return expr_builtin_map_key_c_info(SLOP_STR("I16"));
    } else if (string_eq(c_type, SLOP_STR("int8_t"))) {
        return expr_builtin_map_key_c_info(SLOP_STR("I8"));
    } else if (string_eq(c_type, SLOP_STR("uint64_t"))) {
        return expr_builtin_map_key_c_info(SLOP_STR("U64"));
    } else if (string_eq(c_type, SLOP_STR("uint32_t"))) {
        return expr_builtin_map_key_c_info(SLOP_STR("U32"));
    } else if (string_eq(c_type, SLOP_STR("uint16_t"))) {
        return expr_builtin_map_key_c_info(SLOP_STR("U16"));
    } else if (string_eq(c_type, SLOP_STR("uint8_t"))) {
        return expr_builtin_map_key_c_info(SLOP_STR("U8"));
    } else {
        return SLOP_STR("");
    }
}

uint8_t expr_is_range_type_string(slop_string type_str) {
    return ((std_strlib_starts_with(type_str, SLOP_STR("(Int "))) || (std_strlib_starts_with(type_str, SLOP_STR("(I64 "))) || (std_strlib_starts_with(type_str, SLOP_STR("(I32 "))) || (std_strlib_starts_with(type_str, SLOP_STR("(I16 "))) || (std_strlib_starts_with(type_str, SLOP_STR("(I8 "))) || (std_strlib_starts_with(type_str, SLOP_STR("(U64 "))) || (std_strlib_starts_with(type_str, SLOP_STR("(U32 "))) || (std_strlib_starts_with(type_str, SLOP_STR("(U16 "))) || (std_strlib_starts_with(type_str, SLOP_STR("(U8 "))));
}

slop_string expr_compound_map_key_c_info(context_TranspileContext* ctx, types_SExpr* key_type_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((key_type_expr != NULL)), "(!= key-type-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type type_str = ctype_sexpr_to_type_string(arena, key_type_expr);
        if (std_strlib_starts_with(type_str, SLOP_STR("(Ptr "))) {
            return SLOP_STR("void*, slop_hash_ptr, slop_eq_ptr, SLOP_KEY_BITS");
        } else if (expr_is_range_type_string(type_str) && (string_len(expr_int_c_type_key_info(ctype_to_c_type(arena, key_type_expr))) > 0)) {
            return expr_int_c_type_key_info(ctype_to_c_type(arena, key_type_expr));
        } else if (std_strlib_starts_with(type_str, SLOP_STR("(Option ")) || std_strlib_starts_with(type_str, SLOP_STR("(Result "))) {
            {
                __auto_type c_type = context_to_c_type_prefixed(ctx, key_type_expr);
                context_ctx_register_value_key_type(ctx, c_type, type_str);
                return expr_build_struct_key_info(ctx, c_type);
            }
        } else {
            context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("'"), type_str, SLOP_STR("' cannot be a Map key or Set element - it has no structural hash")), context_ctx_sexpr_line(key_type_expr), context_ctx_sexpr_col(key_type_expr));
            return SLOP_STR("void*, slop_hash_ptr, slop_eq_ptr, SLOP_KEY_BITS");
        }
    }
}

slop_string expr_get_map_key_c_info(context_TranspileContext* ctx, types_SExpr* key_type_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((key_type_expr != NULL)), "(!= key-type-expr nil)");
    __auto_type _mv_683 = (*key_type_expr);
    switch (_mv_683.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_683.data.sym;
            {
                __auto_type name = sym.name;
                __auto_type builtin = expr_builtin_map_key_c_info(name);
                if (string_len(builtin) > 0) {
                    return builtin;
                } else {
                    __auto_type _mv_684 = context_ctx_lookup_type_alias(ctx, name);
                    if (_mv_684.has_value) {
                        __auto_type underlying = _mv_684.value;
                        {
                            __auto_type parsed = expr_parse_type_string((*ctx).arena, underlying);
                            if (parsed == NULL) {
                                context_ctx_add_error_at(ctx, context_ctx_str3(ctx, SLOP_STR("cannot read the type alias '"), name, SLOP_STR("' as a key type")), context_ctx_sexpr_line(key_type_expr), context_ctx_sexpr_col(key_type_expr));
                                return SLOP_STR("void*, slop_hash_ptr, slop_eq_ptr, SLOP_KEY_BITS");
                            } else {
                                return expr_get_map_key_c_info(ctx, parsed);
                            }
                        }
                    } else if (!_mv_684.has_value) {
                        {
                            __auto_type arena = (*ctx).arena;
                            __auto_type result = expr_get_struct_key_info_by_name(ctx, name);
                            if (string_len(result) > 0) {
                                return result;
                            } else {
                                {
                                    __auto_type c_name = ctype_to_c_name(arena, name);
                                    context_ctx_register_struct_key_type(ctx, c_name);
                                    return expr_build_struct_key_info(ctx, c_name);
                                }
                            }
                        }
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        case types_SExpr_lst:
        {
            __auto_type _ = _mv_683.data.lst;
            return expr_compound_map_key_c_info(ctx, key_type_expr);
        }
        default: {
            context_ctx_add_error_at(ctx, SLOP_STR("a Map key or Set element type must be a type name or a type form"), context_ctx_sexpr_line(key_type_expr), context_ctx_sexpr_col(key_type_expr));
            return SLOP_STR("void*, slop_hash_ptr, slop_eq_ptr, SLOP_KEY_BITS");
        }
    }
}

slop_string expr_get_struct_key_info_by_name(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_685 = context_ctx_lookup_type(ctx, name);
    if (_mv_685.has_value) {
        __auto_type type_entry = _mv_685.value;
        {
            __auto_type c_name = type_entry.c_name;
            context_ctx_register_struct_key_type(ctx, c_name);
            return expr_build_struct_key_info(ctx, c_name);
        }
    } else if (!_mv_685.has_value) {
        return SLOP_STR("");
    }
    SLOP_UNREACHABLE();
}

slop_string expr_map_new_value_c_type(context_TranspileContext* ctx, types_SExpr* value_type_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((value_type_expr != NULL)), "(!= value-type-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type type_str = ctype_sexpr_to_type_string(arena, value_type_expr);
        if (string_len(type_str) == 0) {
            context_ctx_add_error_at(ctx, SLOP_STR("map-new: cannot read the value type"), context_ctx_sexpr_line(value_type_expr), context_ctx_sexpr_col(value_type_expr));
            return SLOP_STR("");
        } else {
            return expr_slop_value_type_to_c_type(ctx, expr_resolve_type_alias(ctx, type_str));
        }
    }
}

slop_string expr_transpile_map_new(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (((int64_t)((items).len)) != 4) {
        context_ctx_add_error_at(ctx, SLOP_STR("map-new: expects (map-new arena KeyType ValueType)"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
        return SLOP_STR("NULL");
    } else {
        __auto_type _mv_686 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_686.has_value) {
            __auto_type arena_expr = _mv_686.value;
            __auto_type _mv_687 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_687.has_value) {
                __auto_type key_type_expr = _mv_687.value;
                __auto_type _mv_688 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_688.has_value) {
                    __auto_type value_type_expr = _mv_688.value;
                    {
                        __auto_type arena_c = expr_transpile_expr(ctx, arena_expr);
                        __auto_type key_info = expr_get_map_key_c_info(ctx, key_type_expr);
                        __auto_type value_c = expr_map_new_value_c_type(ctx, value_type_expr);
                        if (string_len(value_c) == 0) {
                            return SLOP_STR("NULL");
                        } else {
                            return context_ctx_str(ctx, SLOP_STR("({ static const slop_map_desc _d = SLOP_MAP_DESC("), context_ctx_str(ctx, key_info, context_ctx_str(ctx, SLOP_STR(", "), context_ctx_str(ctx, value_c, context_ctx_str(ctx, SLOP_STR("); slop_map_new_ptr("), context_ctx_str(ctx, arena_c, SLOP_STR(", 0, &_d); })")))))));
                        }
                    }
                } else if (!_mv_688.has_value) {
                    return SLOP_STR("NULL");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_687.has_value) {
                return SLOP_STR("NULL");
            }
            SLOP_UNREACHABLE();
        } else if (!_mv_686.has_value) {
            return SLOP_STR("NULL");
        }
        SLOP_UNREACHABLE();
    }
}

uint8_t expr_is_c_primitive_type(slop_string t) {
    if (string_eq(t, SLOP_STR("int64_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("int32_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("int16_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("int8_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("uint64_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("uint32_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("uint16_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("uint8_t"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("double"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("float"))) {
        return 1;
    } else if (string_eq(t, SLOP_STR("bool"))) {
        return 1;
    } else {
        return 0;
    }
}

slop_string expr_map_key_c_type(context_TranspileContext* ctx, types_SExpr* key_expr, types_SExpr* container_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((key_expr != NULL)), "(!= key-expr nil)");
    {
        __auto_type container_key_type = (((container_expr != NULL)) ? ({ __auto_type map_type = expr_infer_map_key_c_type(ctx, container_expr); (((string_len(map_type) > 0)) ? map_type : expr_infer_set_elem_c_type(ctx, container_expr)); }) : SLOP_STR(""));
        if (string_len(container_key_type) > 0) {
            return container_key_type;
        } else {
            return expr_infer_expr_c_type(ctx, key_expr);
        }
    }
}

slop_string expr_wrap_map_key_as_ptr(context_TranspileContext* ctx, slop_string key_c, types_SExpr* key_expr, types_SExpr* container_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((key_expr != NULL)), "(!= key-expr nil)");
    {
        __auto_type key_type = expr_map_key_c_type(ctx, key_expr, container_expr);
        if (string_eq(key_type, SLOP_STR("slop_string"))) {
            return context_ctx_str(ctx, SLOP_STR("&("), context_ctx_str(ctx, key_c, SLOP_STR(")")));
        } else if (context_ends_with_star(key_type)) {
            return context_ctx_str(ctx, SLOP_STR("&(void*){"), context_ctx_str(ctx, key_c, SLOP_STR("}")));
        } else if (expr_is_c_primitive_type(key_type)) {
            return context_ctx_str(ctx, SLOP_STR("&("), context_ctx_str(ctx, key_type, context_ctx_str(ctx, SLOP_STR("){"), context_ctx_str(ctx, key_c, SLOP_STR("}")))));
        } else {
            return context_ctx_str(ctx, SLOP_STR("&("), context_ctx_str(ctx, key_c, SLOP_STR(")")));
        }
    }
}

uint8_t expr_key_expr_is_addressable(types_SExpr* key_expr) {
    SLOP_PRE(((key_expr != NULL)), "(!= key-expr nil)");
    __auto_type _mv_689 = (*key_expr);
    switch (_mv_689.tag) {
        case types_SExpr_sym:
        {
            __auto_type _ = _mv_689.data.sym;
            return 1;
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_689.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 1) {
                    return 0;
                } else {
                    __auto_type _mv_690 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_690.has_value) {
                        __auto_type head = _mv_690.value;
                        __auto_type _mv_691 = (*head);
                        switch (_mv_691.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type head_sym = _mv_691.data.sym;
                                {
                                    __auto_type op = head_sym.name;
                                    return (string_eq(op, SLOP_STR(".")) || (string_eq(op, SLOP_STR("deref")) || string_eq(op, SLOP_STR("@"))));
                                }
                            }
                            default: {
                                return 0;
                            }
                        }
                    } else if (!_mv_690.has_value) {
                        return 0;
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        default: {
            return 0;
        }
    }
}

slop_string expr_with_map_key(context_TranspileContext* ctx, slop_string key_c, types_SExpr* key_expr, types_SExpr* container_expr, slop_string prefix, slop_string suffix) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((key_expr != NULL)), "(!= key-expr nil)");
    {
        __auto_type temp = context_ctx_gensym(ctx, SLOP_STR("_key"));
        {
            __auto_type decl = expr_map_key_temp_decl(ctx, key_c, key_expr, container_expr, temp);
            __auto_type key_ptr = expr_map_key_ptr(ctx, key_c, key_expr, container_expr, temp);
            if (string_eq(decl, SLOP_STR(""))) {
                return context_ctx_str3(ctx, prefix, key_ptr, suffix);
            } else {
                return context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("({ "), decl, prefix), context_ctx_str3(ctx, key_ptr, suffix, SLOP_STR("; })")));
            }
        }
    }
}

uint8_t expr_map_key_needs_temp(context_TranspileContext* ctx, types_SExpr* key_expr, types_SExpr* container_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((key_expr != NULL)), "(!= key-expr nil)");
    {
        __auto_type key_type = expr_map_key_c_type(ctx, key_expr, container_expr);
        return (!(context_ends_with_star(key_type)) && (!(expr_is_c_primitive_type(key_type)) && !(expr_key_expr_is_addressable(key_expr))));
    }
}

slop_string expr_map_key_temp_decl(context_TranspileContext* ctx, slop_string key_c, types_SExpr* key_expr, types_SExpr* container_expr, slop_string temp) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((key_expr != NULL)), "(!= key-expr nil)");
    if (expr_map_key_needs_temp(ctx, key_expr, container_expr)) {
        return context_ctx_str5(ctx, expr_map_key_c_type(ctx, key_expr, container_expr), SLOP_STR(" "), temp, SLOP_STR(" = ("), context_ctx_str(ctx, key_c, SLOP_STR("); ")));
    } else {
        return SLOP_STR("");
    }
}

slop_string expr_map_key_ptr(context_TranspileContext* ctx, slop_string key_c, types_SExpr* key_expr, types_SExpr* container_expr, slop_string temp) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((key_expr != NULL)), "(!= key-expr nil)");
    if (expr_map_key_needs_temp(ctx, key_expr, container_expr)) {
        return context_ctx_str(ctx, SLOP_STR("&"), temp);
    } else {
        return expr_wrap_map_key_as_ptr(ctx, key_c, key_expr, container_expr);
    }
}

slop_string expr_transpile_map_value(context_TranspileContext* ctx, types_SExpr* expr, slop_string c_type, uint8_t is_result) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    if (!(is_result)) {
        return expr_typed_none_arg(ctx, c_type, expr_transpile_expr_for(ctx, expr, c_type));
    } else {
        {
            __auto_type saved = context_ctx_get_current_result_type(ctx);
            context_ctx_set_current_result_type(ctx, c_type);
            {
                __auto_type out = expr_transpile_expr_for(ctx, expr, c_type);
                __auto_type _mv_692 = saved;
                if (_mv_692.has_value) {
                    __auto_type prev = _mv_692.value;
                    context_ctx_set_current_result_type(ctx, prev);
                } else if (!_mv_692.has_value) {
                    context_ctx_clear_current_result_type(ctx);
                }
                return out;
            }
        }
    }
}

slop_string expr_transpile_map_put(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 4) {
            context_ctx_add_error_at(ctx, SLOP_STR("map-put: needs map, key, val"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("0");
        } else {
            __auto_type _mv_693 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_693.has_value) {
                __auto_type map_expr = _mv_693.value;
                __auto_type _mv_694 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_694.has_value) {
                    __auto_type key_expr = _mv_694.value;
                    __auto_type _mv_695 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_695.has_value) {
                        __auto_type val_expr = _mv_695.value;
                        {
                            __auto_type map_c = expr_resolve_container_c(ctx, map_expr);
                            __auto_type key_c = expr_transpile_expr(ctx, key_expr);
                            __auto_type key_temp = context_ctx_gensym(ctx, SLOP_STR("_key"));
                            __auto_type key_decl = expr_map_key_temp_decl(ctx, key_c, key_expr, map_expr, key_temp);
                            __auto_type key_ptr = expr_map_key_ptr(ctx, key_c, key_expr, map_expr, key_temp);
                            __auto_type val_c_type = expr_map_value_c_type(ctx, map_expr);
                            __auto_type val_c = context_ctx_range_wrap(ctx, expr_transpile_map_value(ctx, val_expr, val_c_type, std_strlib_starts_with(expr_infer_map_value_slop_type(ctx, map_expr), SLOP_STR("(Result "))), val_c_type, expr_infer_map_value_slop_type(ctx, map_expr), SLOP_STR("'map-put' value"), val_expr);
                            __auto_type override_c = expr_arena_override_c(ctx, SLOP_STR("map-put"), items, 4);
                            __auto_type arena_c = (((string_len(override_c) > 0)) ? override_c : SLOP_STR("NULL"));
                            if (string_len(val_c_type) == 0) {
                                context_ctx_add_error_at(ctx, SLOP_STR("map-put: cannot determine the value type of this map"), context_ctx_sexpr_line(map_expr), context_ctx_sexpr_col(map_expr));
                                return SLOP_STR("0");
                            } else {
                                return context_ctx_str(ctx, context_ctx_str4(ctx, context_ctx_str(ctx, SLOP_STR("({ "), key_decl), val_c_type, SLOP_STR(" _val = "), val_c), context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("; slop_map_put("), arena_c, SLOP_STR(", ")), context_ctx_str(ctx, map_c, context_ctx_str(ctx, SLOP_STR(", "), context_ctx_str(ctx, key_ptr, SLOP_STR(", &_val, sizeof(_val)); })"))))));
                            }
                        }
                    } else if (!_mv_695.has_value) {
                        context_ctx_add_error_at(ctx, SLOP_STR("map-put: missing val"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                        return SLOP_STR("0");
                    }
                    SLOP_UNREACHABLE();
                } else if (!_mv_694.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("map-put: missing key"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("0");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_693.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("map-put: missing map"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_map_get(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        __auto_type arena = (*ctx).arena;
        if (len < 3) {
            context_ctx_add_error_at(ctx, SLOP_STR("map-get: needs map, key"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("NULL");
        } else {
            __auto_type _mv_696 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_696.has_value) {
                __auto_type map_expr = _mv_696.value;
                __auto_type _mv_697 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_697.has_value) {
                    __auto_type key_expr = _mv_697.value;
                    {
                        __auto_type map_c = expr_resolve_container_c(ctx, map_expr);
                        __auto_type key_c = expr_transpile_expr(ctx, key_expr);
                        __auto_type key_temp = context_ctx_gensym(ctx, SLOP_STR("_key"));
                        __auto_type key_decl = expr_map_key_temp_decl(ctx, key_c, key_expr, map_expr, key_temp);
                        __auto_type key_ptr = expr_map_key_ptr(ctx, key_c, key_expr, map_expr, key_temp);
                        __auto_type option_type = expr_infer_map_value_option_type(ctx, map_expr);
                        if (string_len(option_type) > 0) {
                            {
                                __auto_type value_c_type = expr_map_value_c_type(ctx, map_expr);
                                context_ctx_register_option_type(ctx, value_c_type, option_type);
                                return context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("({ "), key_decl, SLOP_STR("void* _ptr = slop_map_get(")), context_ctx_str(ctx, map_c, context_ctx_str(ctx, SLOP_STR(", "), context_ctx_str(ctx, key_ptr, context_ctx_str(ctx, SLOP_STR("); _ptr ? ("), context_ctx_str(ctx, option_type, context_ctx_str(ctx, SLOP_STR("){ .has_value = true, .value = *("), context_ctx_str(ctx, value_c_type, context_ctx_str(ctx, SLOP_STR("*)_ptr } : ("), context_ctx_str(ctx, option_type, SLOP_STR("){ .has_value = false }; })")))))))))));
                            }
                        } else {
                            context_ctx_add_error_at(ctx, SLOP_STR("map-get: cannot determine the value type of this map"), context_ctx_sexpr_line(map_expr), context_ctx_sexpr_col(map_expr));
                            return SLOP_STR("NULL");
                        }
                    }
                } else if (!_mv_697.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("map-get: missing key"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("NULL");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_696.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("map-get: missing map"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("NULL");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_collection_len(context_TranspileContext* ctx, slop_string op, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (((int64_t)((items).len)) != 2) {
        context_ctx_add_error_at(ctx, context_ctx_str(ctx, op, SLOP_STR(": expects exactly one argument")), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
        return SLOP_STR("0");
    } else {
        __auto_type _mv_698 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_698.has_value) {
            __auto_type coll_expr = _mv_698.value;
            return context_ctx_str3(ctx, SLOP_STR("((int64_t)("), expr_resolve_container_c(ctx, coll_expr), SLOP_STR(")->len)"));
        } else if (!_mv_698.has_value) {
            return SLOP_STR("0");
        }
        SLOP_UNREACHABLE();
    }
}

slop_string expr_transpile_map_has(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            context_ctx_add_error_at(ctx, SLOP_STR("map-has: needs map, key"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("false");
        } else {
            __auto_type _mv_699 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_699.has_value) {
                __auto_type map_expr = _mv_699.value;
                __auto_type _mv_700 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_700.has_value) {
                    __auto_type key_expr = _mv_700.value;
                    {
                        __auto_type map_c = expr_resolve_container_c(ctx, map_expr);
                        __auto_type key_c = expr_transpile_expr(ctx, key_expr);
                        __auto_type prefix = context_ctx_str3(ctx, SLOP_STR("slop_map_has("), map_c, SLOP_STR(", "));
                        return expr_with_map_key(ctx, key_c, key_expr, map_expr, prefix, SLOP_STR(")"));
                    }
                } else if (!_mv_700.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("map-has: missing key"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("false");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_699.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("map-has: missing map"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("false");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_map_remove(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            context_ctx_add_error_at(ctx, SLOP_STR("map-remove: needs map, key"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("0");
        } else {
            __auto_type _mv_701 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_701.has_value) {
                __auto_type map_expr = _mv_701.value;
                __auto_type _mv_702 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_702.has_value) {
                    __auto_type key_expr = _mv_702.value;
                    {
                        __auto_type map_c = expr_resolve_container_c(ctx, map_expr);
                        __auto_type key_c = expr_transpile_expr(ctx, key_expr);
                        __auto_type prefix = context_ctx_str3(ctx, SLOP_STR("slop_map_remove("), map_c, SLOP_STR(", "));
                        return expr_with_map_key(ctx, key_c, key_expr, map_expr, prefix, SLOP_STR(")"));
                    }
                } else if (!_mv_702.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("map-remove: missing key"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("0");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_701.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("map-remove: missing map"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_map_keys(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        __auto_type arena = (*ctx).arena;
        if (len < 2) {
            context_ctx_add_error_at(ctx, SLOP_STR("map-keys: needs map"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("NULL");
        } else {
            __auto_type _mv_703 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_703.has_value) {
                __auto_type map_expr = _mv_703.value;
                {
                    __auto_type map_c = expr_resolve_container_c(ctx, map_expr);
                    __auto_type key_c_type = expr_infer_map_key_c_type(ctx, map_expr);
                    __auto_type arena_c = expr_resolve_arena_c_name(ctx, SLOP_STR("map-keys"), items, 2);
                    if (string_eq(key_c_type, SLOP_STR("slop_string"))) {
                        return context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("slop_map_keys("), arena_c, SLOP_STR(", ")), context_ctx_str(ctx, map_c, SLOP_STR(")")));
                    } else if (string_len(key_c_type) == 0) {
                        context_ctx_add_error_at(ctx, SLOP_STR("map-keys: cannot infer key type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                        return SLOP_STR("NULL");
                    } else {
                        {
                            __auto_type key_id = context_ctx_type_id(ctx, key_c_type);
                            __auto_type list_type = context_ctx_str(ctx, SLOP_STR("slop_list_"), context_ctx_type_id(ctx, key_c_type));
                            context_ctx_register_list_type(ctx, key_c_type, list_type);
                            context_ctx_register_option_type(ctx, key_c_type, context_ctx_str(ctx, SLOP_STR("slop_option_"), key_id));
                            return context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("({ slop_set_elements_result _r = slop_set_elements_raw("), arena_c, SLOP_STR(", ")), context_ctx_str(ctx, map_c, context_ctx_str(ctx, SLOP_STR("); ("), context_ctx_str(ctx, list_type, context_ctx_str(ctx, SLOP_STR("){.data = ("), context_ctx_str(ctx, key_c_type, context_ctx_str3(ctx, SLOP_STR("*)_r.data, .len = _r.len, .cap = _r.cap, .arena = "), arena_c, SLOP_STR("}; })"))))))));
                        }
                    }
                }
            } else if (!_mv_703.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("map-keys: missing map"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("NULL");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_set_new(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            context_ctx_add_error_at(ctx, SLOP_STR("set-new: needs arena and ElementType"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("NULL");
        } else {
            __auto_type _mv_704 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_704.has_value) {
                __auto_type arena_expr = _mv_704.value;
                __auto_type _mv_705 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_705.has_value) {
                    __auto_type elem_type_expr = _mv_705.value;
                    {
                        __auto_type arena_c = expr_transpile_expr(ctx, arena_expr);
                        __auto_type elem_info = expr_get_map_key_c_info(ctx, elem_type_expr);
                        return context_ctx_str(ctx, SLOP_STR("({ static const slop_map_desc _d = SLOP_SET_DESC("), context_ctx_str(ctx, elem_info, context_ctx_str(ctx, SLOP_STR("); slop_map_new_ptr("), context_ctx_str(ctx, arena_c, SLOP_STR(", 0, &_d); })")))));
                    }
                } else if (!_mv_705.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("set-new: missing ElementType"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("NULL");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_704.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("set-new: missing arena"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("NULL");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_set_put(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            context_ctx_add_error_at(ctx, SLOP_STR("set-put: needs set, element"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("0");
        } else {
            __auto_type _mv_706 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_706.has_value) {
                __auto_type set_expr = _mv_706.value;
                __auto_type _mv_707 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_707.has_value) {
                    __auto_type elem_expr = _mv_707.value;
                    {
                        __auto_type set_c = expr_resolve_container_c(ctx, set_expr);
                        __auto_type elem_c = expr_transpile_expr(ctx, elem_expr);
                        __auto_type elem_temp = context_ctx_gensym(ctx, SLOP_STR("_key"));
                        __auto_type elem_decl = expr_map_key_temp_decl(ctx, elem_c, elem_expr, set_expr, elem_temp);
                        __auto_type elem_ptr = expr_map_key_ptr(ctx, elem_c, elem_expr, set_expr, elem_temp);
                        __auto_type override_c = expr_arena_override_c(ctx, SLOP_STR("set-put"), items, 3);
                        __auto_type arena_c = (((string_len(override_c) > 0)) ? override_c : SLOP_STR("NULL"));
                        return context_ctx_str(ctx, context_ctx_str3(ctx, context_ctx_str3(ctx, SLOP_STR("({ "), elem_decl, SLOP_STR("slop_map_put(")), arena_c, SLOP_STR(", ")), context_ctx_str(ctx, set_c, context_ctx_str(ctx, SLOP_STR(", "), context_ctx_str(ctx, elem_ptr, SLOP_STR(", NULL, 0); })")))));
                    }
                } else if (!_mv_707.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("set-put: missing element"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("0");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_706.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("set-put: missing set"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_set_has(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            context_ctx_add_error_at(ctx, SLOP_STR("set-has: needs set, element"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("false");
        } else {
            __auto_type _mv_708 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_708.has_value) {
                __auto_type set_expr = _mv_708.value;
                __auto_type _mv_709 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_709.has_value) {
                    __auto_type elem_expr = _mv_709.value;
                    {
                        __auto_type set_c = expr_resolve_container_c(ctx, set_expr);
                        __auto_type elem_c = expr_transpile_expr(ctx, elem_expr);
                        __auto_type prefix = context_ctx_str3(ctx, SLOP_STR("slop_map_has("), set_c, SLOP_STR(", "));
                        return expr_with_map_key(ctx, elem_c, elem_expr, set_expr, prefix, SLOP_STR(")"));
                    }
                } else if (!_mv_709.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("set-has: missing element"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("false");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_708.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("set-has: missing set"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("false");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_set_remove(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            context_ctx_add_error_at(ctx, SLOP_STR("set-remove: needs set, element"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("0");
        } else {
            __auto_type _mv_710 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_710.has_value) {
                __auto_type set_expr = _mv_710.value;
                __auto_type _mv_711 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_711.has_value) {
                    __auto_type elem_expr = _mv_711.value;
                    {
                        __auto_type set_c = expr_resolve_container_c(ctx, set_expr);
                        __auto_type elem_c = expr_transpile_expr(ctx, elem_expr);
                        __auto_type prefix = context_ctx_str3(ctx, SLOP_STR("slop_map_remove("), set_c, SLOP_STR(", "));
                        return expr_with_map_key(ctx, elem_c, elem_expr, set_expr, prefix, SLOP_STR(")"));
                    }
                } else if (!_mv_711.has_value) {
                    context_ctx_add_error_at(ctx, SLOP_STR("set-remove: missing element"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("0");
                }
                SLOP_UNREACHABLE();
            } else if (!_mv_710.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("set-remove: missing set"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("0");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_set_elements(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        __auto_type arena = (*ctx).arena;
        if (len < 2) {
            context_ctx_add_error_at(ctx, SLOP_STR("set-elements: needs set"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("NULL");
        } else {
            __auto_type _mv_712 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_712.has_value) {
                __auto_type set_expr = _mv_712.value;
                {
                    __auto_type set_c = expr_resolve_container_c(ctx, set_expr);
                    __auto_type elem_c_type = expr_infer_set_elem_c_type(ctx, set_expr);
                    __auto_type arena_c = expr_resolve_arena_c_name(ctx, SLOP_STR("set-elements"), items, 2);
                    if (string_eq(elem_c_type, SLOP_STR("slop_string"))) {
                        return context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("slop_map_keys("), arena_c, SLOP_STR(", ")), context_ctx_str(ctx, set_c, SLOP_STR(")")));
                    } else if (string_len(elem_c_type) == 0) {
                        context_ctx_add_error_at(ctx, SLOP_STR("set-elements: cannot infer element type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                        return SLOP_STR("NULL");
                    } else {
                        {
                            __auto_type elem_id = context_ctx_type_id(ctx, elem_c_type);
                            __auto_type list_type = context_ctx_str(ctx, SLOP_STR("slop_list_"), context_ctx_type_id(ctx, elem_c_type));
                            context_ctx_register_list_type(ctx, elem_c_type, list_type);
                            context_ctx_register_option_type(ctx, elem_c_type, context_ctx_str(ctx, SLOP_STR("slop_option_"), elem_id));
                            return context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("({ slop_set_elements_result _r = slop_set_elements_raw("), arena_c, SLOP_STR(", ")), context_ctx_str(ctx, set_c, context_ctx_str(ctx, SLOP_STR("); ("), context_ctx_str(ctx, list_type, context_ctx_str(ctx, SLOP_STR("){.data = ("), context_ctx_str(ctx, elem_c_type, context_ctx_str3(ctx, SLOP_STR("*)_r.data, .len = _r.len, .cap = _r.cap, .arena = "), arena_c, SLOP_STR("}; })"))))))));
                        }
                    }
                }
            } else if (!_mv_712.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("set-elements: missing set"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("NULL");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_set_literal(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = expr_trailing_arena_option_at(items);
        if (len < 2) {
            context_ctx_add_error_at(ctx, SLOP_STR("set: needs at least Type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("NULL");
        } else {
            __auto_type _mv_713 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_713.has_value) {
                __auto_type type_expr = _mv_713.value;
                {
                    __auto_type elem_info = expr_get_map_key_c_info(ctx, type_expr);
                    __auto_type arena_c = expr_resolve_arena_c_name(ctx, SLOP_STR("set"), items, len);
                    __auto_type num_elems = (len - 2);
                    __auto_type init_cap = num_elems;
                    __auto_type result = context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("({ static const slop_map_desc _d = SLOP_SET_DESC("), elem_info, SLOP_STR("); ")), context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("slop_map* _s = slop_map_new_ptr("), arena_c, SLOP_STR(", ")), context_ctx_str(ctx, int_to_string(arena, init_cap), SLOP_STR(", &_d); "))));
                    {
                        int64_t i = 2;
                        while (i < len) {
                            __auto_type _mv_714 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_714.has_value) {
                                __auto_type elem_expr = _mv_714.value;
                                {
                                    __auto_type elem_c = expr_transpile_expr(ctx, elem_expr);
                                    __auto_type elem_temp = context_ctx_gensym(ctx, SLOP_STR("_key"));
                                    {
                                        __auto_type elem_decl = expr_map_key_temp_decl(ctx, elem_c, elem_expr, NULL, elem_temp);
                                        __auto_type elem_ptr = expr_map_key_ptr(ctx, elem_c, elem_expr, NULL, elem_temp);
                                        result = context_ctx_str(ctx, result, context_ctx_str(ctx, context_ctx_str3(ctx, elem_decl, context_ctx_str3(ctx, SLOP_STR("slop_map_put("), arena_c, SLOP_STR(", _s, ")), SLOP_STR("")), context_ctx_str(ctx, elem_ptr, SLOP_STR(", NULL, 0); "))));
                                    }
                                }
                            } else if (!_mv_714.has_value) {
                            }
                            i = (i + 1);
                        }
                    }
                    return context_ctx_str(ctx, result, SLOP_STR("_s; })"));
                }
            } else if (!_mv_713.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("set: missing type"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("NULL");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_for_as_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len < 2) {
            return SLOP_STR("({ /* for: need binding */ 0; })");
        } else {
            __auto_type _mv_715 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_715.has_value) {
                __auto_type binding_expr = _mv_715.value;
                __auto_type _mv_716 = (*binding_expr);
                switch (_mv_716.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type binding_lst = _mv_716.data.lst;
                        {
                            __auto_type binding_items = binding_lst.items;
                            __auto_type binding_len = ((int64_t)((binding_items).len));
                            if (binding_len < 3) {
                                return SLOP_STR("({ /* for: binding needs (var start end) */ 0; })");
                            } else {
                                __auto_type _mv_717 = ({ __auto_type _lst = binding_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_717.has_value) {
                                    __auto_type var_expr = _mv_717.value;
                                    __auto_type _mv_718 = (*var_expr);
                                    switch (_mv_718.tag) {
                                        case types_SExpr_sym:
                                        {
                                            __auto_type var_sym = _mv_718.data.sym;
                                            {
                                                __auto_type var_name = ctype_to_c_name(arena, var_sym.name);
                                                __auto_type _mv_719 = ({ __auto_type _lst = binding_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_719.has_value) {
                                                    __auto_type start_expr = _mv_719.value;
                                                    __auto_type _mv_720 = ({ __auto_type _lst = binding_items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_720.has_value) {
                                                        __auto_type end_expr = _mv_720.value;
                                                        {
                                                            __auto_type start_c = expr_transpile_expr(ctx, start_expr);
                                                            __auto_type end_c = expr_transpile_expr(ctx, end_expr);
                                                            __auto_type result = context_ctx_str5(ctx, SLOP_STR("({ for (int64_t "), var_name, SLOP_STR(" = "), start_c, context_ctx_str5(ctx, SLOP_STR("; "), var_name, SLOP_STR(" < "), end_c, context_ctx_str3(ctx, SLOP_STR("; "), var_name, SLOP_STR("++) { "))));
                                                            context_ctx_push_scope(ctx);
                                                            context_ctx_bind_var(ctx, (context_VarEntry){var_sym.name, var_name, SLOP_STR("int64_t"), SLOP_STR(""), 0, 0, 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_bound});
                                                            context_ctx_enter_loop(ctx);
                                                            {
                                                                int64_t i = 2;
                                                                while (i < len) {
                                                                    __auto_type _mv_721 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                                    if (_mv_721.has_value) {
                                                                        __auto_type body_expr = _mv_721.value;
                                                                        {
                                                                            __auto_type body_c = expr_transpile_expr(ctx, body_expr);
                                                                            result = context_ctx_str3(ctx, result, body_c, SLOP_STR("; "));
                                                                        }
                                                                    } else if (!_mv_721.has_value) {
                                                                    }
                                                                    i = (i + 1);
                                                                }
                                                            }
                                                            context_ctx_pop_scope(ctx);
                                                            return context_ctx_str(ctx, result, expr_loop_close_c(ctx, SLOP_STR("} "), context_ctx_exit_loop(ctx)));
                                                        }
                                                    } else if (!_mv_720.has_value) {
                                                        return SLOP_STR("({ /* for: missing end */ 0; })");
                                                    }
                                                    SLOP_UNREACHABLE();
                                                } else if (!_mv_719.has_value) {
                                                    return SLOP_STR("({ /* for: missing start */ 0; })");
                                                }
                                                SLOP_UNREACHABLE();
                                            }
                                        }
                                        default: {
                                            return SLOP_STR("({ /* for: var must be symbol */ 0; })");
                                        }
                                    }
                                } else if (!_mv_717.has_value) {
                                    return SLOP_STR("({ /* for: missing var */ 0; })");
                                }
                                SLOP_UNREACHABLE();
                            }
                        }
                    }
                    default: {
                        return SLOP_STR("({ /* for: binding must be list */ 0; })");
                    }
                }
            } else if (!_mv_715.has_value) {
                return SLOP_STR("({ /* for: missing binding */ 0; })");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_for_each_as_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len < 2) {
            return SLOP_STR("({ /* for-each: need binding */ 0; })");
        } else {
            __auto_type _mv_722 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_722.has_value) {
                __auto_type binding_expr = _mv_722.value;
                __auto_type _mv_723 = (*binding_expr);
                switch (_mv_723.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type binding_lst = _mv_723.data.lst;
                        {
                            __auto_type binding_items = binding_lst.items;
                            __auto_type binding_len = ((int64_t)((binding_items).len));
                            if (binding_len < 2) {
                                return SLOP_STR("({ /* for-each: binding needs (var coll) */ 0; })");
                            } else {
                                __auto_type _mv_724 = ({ __auto_type _lst = binding_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_724.has_value) {
                                    __auto_type first_elem = _mv_724.value;
                                    __auto_type _mv_725 = (*first_elem);
                                    switch (_mv_725.tag) {
                                        case types_SExpr_lst:
                                        {
                                            __auto_type _ = _mv_725.data.lst;
                                            return expr_transpile_for_each_map_kv_as_expr(ctx, binding_items, items, len);
                                        }
                                        case types_SExpr_sym:
                                        {
                                            __auto_type var_sym = _mv_725.data.sym;
                                            {
                                                __auto_type var_name = ctype_to_c_name(arena, var_sym.name);
                                                __auto_type _mv_726 = ({ __auto_type _lst = binding_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_726.has_value) {
                                                    __auto_type coll_expr = _mv_726.value;
                                                    {
                                                        __auto_type coll_slop_type = expr_infer_expr_slop_type(ctx, coll_expr);
                                                        __auto_type resolved_type = expr_resolve_type_alias(ctx, coll_slop_type);
                                                        if (expr_is_set_type(resolved_type)) {
                                                            return expr_transpile_for_each_set_as_expr(ctx, var_name, var_sym, coll_expr, resolved_type, items, len);
                                                        } else if (expr_is_map_type(resolved_type)) {
                                                            return expr_transpile_for_each_map_keys_as_expr(ctx, var_name, var_sym, coll_expr, resolved_type, items, len);
                                                        } else {
                                                            return expr_transpile_for_each_list_as_expr(ctx, var_name, var_sym, coll_expr, items, len);
                                                        }
                                                    }
                                                } else if (!_mv_726.has_value) {
                                                    return SLOP_STR("({ /* for-each: missing collection */ 0; })");
                                                }
                                                SLOP_UNREACHABLE();
                                            }
                                        }
                                        default: {
                                            return SLOP_STR("({ /* for-each: var must be symbol or list */ 0; })");
                                        }
                                    }
                                } else if (!_mv_724.has_value) {
                                    return SLOP_STR("({ /* for-each: missing var */ 0; })");
                                }
                                SLOP_UNREACHABLE();
                            }
                        }
                    }
                    default: {
                        return SLOP_STR("({ /* for-each: binding must be list */ 0; })");
                    }
                }
            } else if (!_mv_722.has_value) {
                return SLOP_STR("({ /* for-each: missing binding */ 0; })");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_for_each_list_as_expr(context_TranspileContext* ctx, slop_string var_name, types_SExprSymbol var_sym, types_SExpr* coll_expr, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((coll_expr != NULL)), "(!= coll-expr nil)");
    {
        __auto_type coll_c = expr_transpile_expr(ctx, coll_expr);
        __auto_type elem_slop_type = expr_infer_collection_element_slop_type(ctx, coll_expr);
        __auto_type result = context_ctx_str3(ctx, SLOP_STR("({ __auto_type _coll = "), coll_c, context_ctx_str3(ctx, SLOP_STR("; for (size_t _i = 0; _i < _coll.len; _i++) { __auto_type "), var_name, SLOP_STR(" = _coll.data[_i]; ")));
        context_ctx_push_scope(ctx);
        {
            __auto_type is_ptr_elem = std_strlib_starts_with(elem_slop_type, SLOP_STR("(Ptr "));
            __auto_type elem_c_type = ((is_ptr_elem) ? expr_slop_type_to_c_type(ctx, elem_slop_type) : SLOP_STR("auto"));
            context_ctx_bind_var(ctx, (context_VarEntry){var_sym.name, var_name, elem_c_type, elem_slop_type, is_ptr_elem, 0, 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_bound});
        }
        context_ctx_enter_loop(ctx);
        {
            int64_t i = 2;
            while (i < len) {
                __auto_type _mv_727 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_727.has_value) {
                    __auto_type body_expr = _mv_727.value;
                    {
                        __auto_type body_c = expr_transpile_expr(ctx, body_expr);
                        result = context_ctx_str3(ctx, result, body_c, SLOP_STR("; "));
                    }
                } else if (!_mv_727.has_value) {
                }
                i = (i + 1);
            }
        }
        context_ctx_pop_scope(ctx);
        return context_ctx_str(ctx, result, expr_loop_close_c(ctx, SLOP_STR("} "), context_ctx_exit_loop(ctx)));
    }
}

slop_string expr_transpile_for_each_set_as_expr(context_TranspileContext* ctx, slop_string var_name, types_SExprSymbol var_sym, types_SExpr* coll_expr, slop_string resolved_type, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((coll_expr != NULL)), "(!= coll-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type coll_c = expr_transpile_expr(ctx, coll_expr);
        __auto_type elem_slop_type = expr_extract_set_elem_from_slop_type(arena, resolved_type);
        __auto_type elem_c_type = expr_slop_value_type_to_c_type(ctx, elem_slop_type);
        {
            __auto_type result = context_ctx_str3(ctx, SLOP_STR("({ slop_map* _coll = (slop_map*)"), expr_deref_container_c(ctx, coll_c, resolved_type), SLOP_STR("; for (size_t _i = 0; _i < _coll->len; _i++) { "));
            __auto_type if_part = SLOP_STR("{ ");
            __auto_type cast_part = context_ctx_str(ctx, elem_c_type, SLOP_STR("*)slop_map_key_at(_coll, _i)"));
            __auto_type assign_prefix = context_ctx_str4(ctx, elem_c_type, SLOP_STR(" "), var_name, SLOP_STR(" = *("));
            __auto_type assign_part = context_ctx_str3(ctx, assign_prefix, cast_part, SLOP_STR("; "));
            result = context_ctx_str3(ctx, result, if_part, assign_part);
            context_ctx_push_scope(ctx);
            context_ctx_bind_var(ctx, (context_VarEntry){var_sym.name, var_name, elem_c_type, elem_slop_type, 0, 0, 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_bound});
            context_ctx_enter_loop(ctx);
            {
                int64_t i = 2;
                while (i < len) {
                    __auto_type _mv_728 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_728.has_value) {
                        __auto_type body_expr = _mv_728.value;
                        {
                            __auto_type body_c = expr_transpile_expr(ctx, body_expr);
                            result = context_ctx_str3(ctx, result, body_c, SLOP_STR("; "));
                        }
                    } else if (!_mv_728.has_value) {
                    }
                    i = (i + 1);
                }
            }
            context_ctx_pop_scope(ctx);
            return context_ctx_str(ctx, result, expr_loop_close_c(ctx, SLOP_STR("} } "), context_ctx_exit_loop(ctx)));
        }
    }
}

slop_string expr_transpile_for_each_map_keys_as_expr(context_TranspileContext* ctx, slop_string var_name, types_SExprSymbol var_sym, types_SExpr* coll_expr, slop_string resolved_type, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((coll_expr != NULL)), "(!= coll-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type coll_c = expr_transpile_expr(ctx, coll_expr);
        __auto_type key_slop_type = expr_extract_map_key_from_slop_type(arena, resolved_type);
        __auto_type key_c_type = expr_slop_value_type_to_c_type(ctx, key_slop_type);
        {
            __auto_type result = context_ctx_str3(ctx, SLOP_STR("({ slop_map* _coll = (slop_map*)"), expr_deref_container_c(ctx, coll_c, resolved_type), SLOP_STR("; for (size_t _i = 0; _i < _coll->len; _i++) { "));
            __auto_type if_part = SLOP_STR("{ ");
            __auto_type cast_part = context_ctx_str(ctx, key_c_type, SLOP_STR("*)slop_map_key_at(_coll, _i)"));
            __auto_type assign_prefix = context_ctx_str4(ctx, key_c_type, SLOP_STR(" "), var_name, SLOP_STR(" = *("));
            __auto_type assign_part = context_ctx_str3(ctx, assign_prefix, cast_part, SLOP_STR("; "));
            result = context_ctx_str3(ctx, result, if_part, assign_part);
            context_ctx_push_scope(ctx);
            context_ctx_bind_var(ctx, (context_VarEntry){var_sym.name, var_name, key_c_type, key_slop_type, 0, 0, 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_bound});
            context_ctx_enter_loop(ctx);
            {
                int64_t i = 2;
                while (i < len) {
                    __auto_type _mv_729 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_729.has_value) {
                        __auto_type body_expr = _mv_729.value;
                        {
                            __auto_type body_c = expr_transpile_expr(ctx, body_expr);
                            result = context_ctx_str3(ctx, result, body_c, SLOP_STR("; "));
                        }
                    } else if (!_mv_729.has_value) {
                    }
                    i = (i + 1);
                }
            }
            context_ctx_pop_scope(ctx);
            return context_ctx_str(ctx, result, expr_loop_close_c(ctx, SLOP_STR("} } "), context_ctx_exit_loop(ctx)));
        }
    }
}

slop_string expr_transpile_for_each_map_kv_as_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr binding_items, slop_list_types_SExpr_ptr items, int64_t len) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_730 = ({ __auto_type _lst = binding_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_730.has_value) {
            __auto_type kv_list_expr = _mv_730.value;
            __auto_type _mv_731 = (*kv_list_expr);
            switch (_mv_731.tag) {
                case types_SExpr_lst:
                {
                    __auto_type kv_lst = _mv_731.data.lst;
                    {
                        __auto_type kv_items = kv_lst.items;
                        if (((int64_t)((kv_items).len)) < 2) {
                            return SLOP_STR("({ /* for-each: map binding needs ((k v) map) */ 0; })");
                        } else {
                            __auto_type _mv_732 = ({ __auto_type _lst = kv_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_732.has_value) {
                                __auto_type k_expr = _mv_732.value;
                                __auto_type _mv_733 = ({ __auto_type _lst = kv_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_733.has_value) {
                                    __auto_type v_expr = _mv_733.value;
                                    __auto_type _mv_734 = ({ __auto_type _lst = binding_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_734.has_value) {
                                        __auto_type map_expr = _mv_734.value;
                                        __auto_type _mv_735 = (*k_expr);
                                        switch (_mv_735.tag) {
                                            case types_SExpr_sym:
                                            {
                                                __auto_type k_sym = _mv_735.data.sym;
                                                __auto_type _mv_736 = (*v_expr);
                                                switch (_mv_736.tag) {
                                                    case types_SExpr_sym:
                                                    {
                                                        __auto_type v_sym = _mv_736.data.sym;
                                                        {
                                                            __auto_type k_name = ctype_to_c_name(arena, k_sym.name);
                                                            __auto_type v_name = ctype_to_c_name(arena, v_sym.name);
                                                            __auto_type map_c = expr_transpile_expr(ctx, map_expr);
                                                            __auto_type map_slop_type = expr_infer_expr_slop_type(ctx, map_expr);
                                                            __auto_type resolved_type = expr_resolve_type_alias(ctx, map_slop_type);
                                                            __auto_type key_slop_type = expr_extract_map_key_from_slop_type(arena, resolved_type);
                                                            __auto_type val_slop_type = expr_extract_map_value_from_slop_type(arena, resolved_type);
                                                            __auto_type key_c_type = expr_slop_value_type_to_c_type(ctx, key_slop_type);
                                                            __auto_type val_c_type = expr_slop_value_type_to_c_type(ctx, val_slop_type);
                                                            {
                                                                __auto_type result = context_ctx_str3(ctx, SLOP_STR("({ slop_map* _coll = (slop_map*)"), expr_deref_container_c(ctx, map_c, resolved_type), SLOP_STR("; for (size_t _i = 0; _i < _coll->len; _i++) { "));
                                                                __auto_type if_part = SLOP_STR("{ ");
                                                                __auto_type k_cast = context_ctx_str(ctx, key_c_type, SLOP_STR("*)slop_map_key_at(_coll, _i)"));
                                                                __auto_type k_prefix = context_ctx_str4(ctx, key_c_type, SLOP_STR(" "), k_name, SLOP_STR(" = *("));
                                                                __auto_type k_assign = context_ctx_str3(ctx, k_prefix, k_cast, SLOP_STR("; "));
                                                                __auto_type v_cast = context_ctx_str(ctx, val_c_type, SLOP_STR("*)slop_map_value_at(_coll, _i)"));
                                                                __auto_type v_prefix = context_ctx_str4(ctx, val_c_type, SLOP_STR(" "), v_name, SLOP_STR(" = *("));
                                                                __auto_type v_assign = context_ctx_str3(ctx, v_prefix, v_cast, SLOP_STR("; "));
                                                                result = context_ctx_str4(ctx, result, if_part, k_assign, v_assign);
                                                                context_ctx_push_scope(ctx);
                                                                context_ctx_bind_var(ctx, (context_VarEntry){k_sym.name, k_name, key_c_type, key_slop_type, 0, 0, 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_bound});
                                                                context_ctx_bind_var(ctx, (context_VarEntry){v_sym.name, v_name, val_c_type, val_slop_type, 0, 0, 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_bound});
                                                                context_ctx_enter_loop(ctx);
                                                                {
                                                                    int64_t i = 2;
                                                                    while (i < len) {
                                                                        __auto_type _mv_737 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                                        if (_mv_737.has_value) {
                                                                            __auto_type body_expr = _mv_737.value;
                                                                            {
                                                                                __auto_type body_c = expr_transpile_expr(ctx, body_expr);
                                                                                result = context_ctx_str3(ctx, result, body_c, SLOP_STR("; "));
                                                                            }
                                                                        } else if (!_mv_737.has_value) {
                                                                        }
                                                                        i = (i + 1);
                                                                    }
                                                                }
                                                                context_ctx_pop_scope(ctx);
                                                                return context_ctx_str(ctx, result, expr_loop_close_c(ctx, SLOP_STR("} } "), context_ctx_exit_loop(ctx)));
                                                            }
                                                        }
                                                    }
                                                    default: {
                                                        return SLOP_STR("({ /* for-each: map value must be symbol */ 0; })");
                                                    }
                                                }
                                            }
                                            default: {
                                                return SLOP_STR("({ /* for-each: map key must be symbol */ 0; })");
                                            }
                                        }
                                    } else if (!_mv_734.has_value) {
                                        return SLOP_STR("({ /* for-each: missing map expression */ 0; })");
                                    }
                                    SLOP_UNREACHABLE();
                                } else if (!_mv_733.has_value) {
                                    return SLOP_STR("({ /* for-each: missing value binding */ 0; })");
                                }
                                SLOP_UNREACHABLE();
                            } else if (!_mv_732.has_value) {
                                return SLOP_STR("({ /* for-each: missing key binding */ 0; })");
                            }
                            SLOP_UNREACHABLE();
                        }
                    }
                }
                default: {
                    return SLOP_STR("({ /* for-each: invalid map binding */ 0; })");
                }
            }
        } else if (!_mv_730.has_value) {
            return SLOP_STR("({ /* for-each: missing binding */ 0; })");
        }
        SLOP_UNREACHABLE();
    }
}

slop_string expr_transpile_with_arena_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len < 3) {
            return SLOP_STR("({ (void)0; })");
        } else {
            {
                __auto_type is_named = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type item1 = _mv.value; ({ __auto_type _mv = (*item1); uint8_t _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type s1 = _mv.data.sym; _mr = string_eq(s1.name, SLOP_STR(":as")); break; } default: { _mr = 0; break; }  } _mr; }); }) : (0); });
                __auto_type arena_name = ((is_named) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type name_expr = _mv.value; ({ __auto_type _mv = (*name_expr); slop_string _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type s2 = _mv.data.sym; _mr = s2.name; break; } default: { _mr = SLOP_STR("arena"); break; }  } _mr; }); }) : (SLOP_STR("arena")); }) : SLOP_STR("arena"));
                __auto_type size_idx = ((is_named) ? 3 : 1);
                __auto_type body_start = ((is_named) ? 4 : 2);
                __auto_type c_arena_name = ctype_to_c_name(arena, arena_name);
                __auto_type c_local = context_ctx_unique_arena_local(ctx, ((is_named) ? string_concat(arena, SLOP_STR("_arena_"), c_arena_name) : SLOP_STR("_arena")));
                if (is_named && (len < 5)) {
                    context_ctx_add_error_at(ctx, SLOP_STR("with-arena :as requires name, size and body"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                    return SLOP_STR("({ (void)0; })");
                } else {
                    context_ctx_push_scope(ctx);
                    {
                        __auto_type result_str = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)size_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type size_expr = _mv.value; ({ __auto_type size_c = expr_transpile_expr(ctx, size_expr); __auto_type result = context_ctx_str5(ctx, SLOP_STR("({ slop_arena "), c_local, SLOP_STR(" = slop_arena_new("), size_c, SLOP_STR("); ")); ({ result = context_ctx_str5(ctx, result, SLOP_STR("slop_arena* "), c_arena_name, SLOP_STR(" = &"), context_ctx_str(ctx, c_local, SLOP_STR("; "))); (void)0; }); context_ctx_bind_var(ctx, (context_VarEntry){arena_name, c_arena_name, SLOP_STR("slop_arena*"), SLOP_STR(""), 1, 0, 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_bound}); context_ctx_push_open_arena(ctx, context_ctx_str(ctx, SLOP_STR("&"), c_local)); ({ int64_t i = body_start; ({ while ((i < (len - 1))) { ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); if (_mv.has_value) { __auto_type body_expr = _mv.value; ({ __auto_type body_c = expr_transpile_expr(ctx, body_expr); ({ result = context_ctx_str3(ctx, result, body_c, SLOP_STR("; ")); (void)0; }); }); } else { ({ (void)0; }); } (void)0; }); ({ i = (i + 1); (void)0; }); } (void)0; }); }); ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)(len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); if (_mv.has_value) { __auto_type last_expr = _mv.value; ({ __auto_type last_c = expr_transpile_expr(ctx, last_expr); __auto_type free_part = context_ctx_str3(ctx, SLOP_STR("slop_arena_free("), c_arena_name, SLOP_STR("); ")); ({ result = context_ctx_str5(ctx, result, SLOP_STR("__auto_type _wa_result = "), last_c, SLOP_STR("; "), free_part); (void)0; }); ({ result = context_ctx_str(ctx, result, SLOP_STR("_wa_result; })")); (void)0; }); }); } else { ({ __auto_type free_part = context_ctx_str3(ctx, SLOP_STR("slop_arena_free("), c_arena_name, SLOP_STR("); ")); ({ result = context_ctx_str3(ctx, result, free_part, SLOP_STR("0; })")); (void)0; }); }); } (void)0; }); context_ctx_pop_open_arena(ctx); result; }); }) : (({ context_ctx_add_error_at(ctx, SLOP_STR("with-arena: missing size"), context_ctx_list_first_line(items), context_ctx_list_first_col(items)); SLOP_STR("({ (void)0; })"); })); });
                        context_ctx_pop_scope(ctx);
                        return result_str;
                    }
                }
            }
        }
    }
}

slop_string expr_transpile_lambda_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len < 2) {
            context_ctx_add_error_at(ctx, SLOP_STR("lambda needs params"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("NULL");
        } else {
            __auto_type _mv_738 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_738.has_value) {
                __auto_type second = _mv_738.value;
                __auto_type _mv_739 = (*second);
                switch (_mv_739.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type params_lst = _mv_739.data.lst;
                        return expr_transpile_lambda_with_params(ctx, items, params_lst.items);
                    }
                    case types_SExpr_sym:
                    {
                        __auto_type _ = _mv_739.data.sym;
                        context_ctx_add_error_at(ctx, SLOP_STR("named function not allowed in expression context"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                        return SLOP_STR("NULL");
                    }
                    default: {
                        context_ctx_add_error_at(ctx, SLOP_STR("invalid lambda form"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                        return SLOP_STR("NULL");
                    }
                }
            } else if (!_mv_738.has_value) {
                context_ctx_add_error_at(ctx, SLOP_STR("lambda missing params"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("NULL");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_transpile_lambda_with_params(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, slop_list_types_SExpr_ptr params) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type param_names = expr_extract_param_names(arena, params);
        __auto_type empty_pending = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type free_vars = expr_find_free_vars(ctx, param_names, items, 2, empty_pending);
        {
            __auto_type base_name = context_ctx_gensym(ctx, SLOP_STR("_lambda"));
            __auto_type lambda_name = ({ __auto_type _mv = context_ctx_get_module(ctx); _mv.has_value ? ({ __auto_type mod = _mv.value; context_ctx_str3(ctx, context_ctx_module_c_prefix(ctx, mod), SLOP_STR("_"), base_name); }) : (base_name); });
            {
                __auto_type outer_arenas = context_ctx_take_open_arenas(ctx);
                __auto_type outer_capture = context_ctx_is_capture_retval(ctx);
                __auto_type outer_post_exit = context_ctx_is_post_exit(ctx);
                __auto_type outer_post_used = context_ctx_post_exit_used(ctx);
                __auto_type outer_return_slop = context_ctx_get_current_return_slop_type(ctx);
                context_ctx_set_capture_retval(ctx, 0);
                context_ctx_set_post_exit(ctx, 0);
                context_ctx_set_current_return_slop_type(ctx, SLOP_STR(""));
                {
                    __auto_type lambda_c = (((((int64_t)((free_vars).len)) > 0)) ? expr_transpile_closure(ctx, items, params, param_names, free_vars, lambda_name) : expr_transpile_simple_lambda(ctx, items, params, lambda_name));
                    context_ctx_restore_open_arenas(ctx, outer_arenas);
                    context_ctx_set_capture_retval(ctx, outer_capture);
                    context_ctx_set_current_return_slop_type(ctx, outer_return_slop);
                    context_ctx_restore_post_exit(ctx, outer_post_exit, outer_post_used);
                    return lambda_c;
                }
            }
        }
    }
}

slop_list_string expr_extract_param_names(slop_arena* arena, slop_list_types_SExpr_ptr params) {
    {
        __auto_type names = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type count = ((int64_t)((params).len));
        int64_t i = 0;
        while (i < count) {
            __auto_type _mv_740 = ({ __auto_type _lst = params; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_740.has_value) {
                __auto_type param_expr = _mv_740.value;
                __auto_type _mv_741 = (*param_expr);
                switch (_mv_741.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type param_lst = _mv_741.data.lst;
                        {
                            __auto_type param_items = param_lst.items;
                            if (((int64_t)((param_items).len)) >= 1) {
                                __auto_type _mv_742 = ({ __auto_type _lst = param_items; size_t _idx = (size_t)expr_param_name_index(param_items); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_742.has_value) {
                                    __auto_type name_expr = _mv_742.value;
                                    __auto_type _mv_743 = (*name_expr);
                                    switch (_mv_743.tag) {
                                        case types_SExpr_sym:
                                        {
                                            __auto_type name_sym = _mv_743.data.sym;
                                            ({ __auto_type _lst_p = &(names); __auto_type _item = (name_sym.name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                            break;
                                        }
                                        default: {
                                            break;
                                        }
                                    }
                                } else if (!_mv_742.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_740.has_value) {
            }
            i = (i + 1);
        }
        return names;
    }
}

slop_string expr_infer_lambda_return_type(context_TranspileContext* ctx, types_SExpr* body) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (body == NULL) {
        return SLOP_STR("int64_t");
    } else {
        {
            __auto_type c_type = expr_infer_expr_c_type(ctx, body);
            if (string_eq(c_type, SLOP_STR(""))) {
                return SLOP_STR("int64_t");
            } else {
                return c_type;
            }
        }
    }
}

slop_string expr_transpile_simple_lambda(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, slop_list_types_SExpr_ptr params, slop_string lambda_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type body_expr = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)(((int64_t)((items).len)) - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; e; }) : (NULL); });
        __auto_type param_str = expr_build_lambda_params(ctx, params);
        __auto_type return_type = expr_infer_lambda_return_type(ctx, body_expr);
        context_ctx_push_scope(ctx);
        expr_bind_lambda_params(ctx, params);
        {
            __auto_type body_start = 2;
            __auto_type body_code = expr_transpile_lambda_body(ctx, items, body_start, return_type);
            context_ctx_pop_scope(ctx);
            {
                __auto_type fn_def = expr_build_lambda_function(ctx, lambda_name, return_type, param_str, body_code);
                context_ctx_add_deferred_lambda(ctx, fn_def);
                context_ctx_set_last_lambda_info(ctx, 1, SLOP_STR("void"), lambda_name);
                return context_ctx_str5(ctx, SLOP_STR("(slop_closure_t){(void*)"), lambda_name, SLOP_STR(", NULL}"), SLOP_STR(""), SLOP_STR(""));
            }
        }
    }
}

slop_string expr_transpile_closure(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, slop_list_types_SExpr_ptr params, slop_list_string param_names, slop_list_string free_vars, slop_string lambda_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type env_arena = ({ __auto_type spawn_arena = context_ctx_take_closure_arena(ctx); (((string_len(spawn_arena) > 0)) ? spawn_arena : expr_find_arena_ptr_expr(ctx, items)); });
        __auto_type body_expr = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)(((int64_t)((items).len)) - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type e = _mv.value; e; }) : (NULL); });
        __auto_type env_name = context_ctx_str(ctx, lambda_name, SLOP_STR("_env"));
        __auto_type env_type = context_ctx_str(ctx, env_name, SLOP_STR("_t"));
        {
            __auto_type struct_def = expr_build_closure_struct(ctx, env_type, free_vars);
            context_ctx_add_deferred_lambda(ctx, struct_def);
            {
                __auto_type param_str = expr_build_closure_params(ctx, params);
                __auto_type return_type = expr_infer_lambda_return_type(ctx, body_expr);
                __auto_type captured_accesses = expr_capture_free_var_accesses(ctx, free_vars);
                context_ctx_push_scope(ctx);
                expr_bind_closure_captures(ctx, free_vars);
                expr_bind_lambda_params(ctx, params);
                {
                    __auto_type body_start = 2;
                    __auto_type body_code = expr_transpile_lambda_body(ctx, items, body_start, return_type);
                    context_ctx_pop_scope(ctx);
                    {
                        __auto_type fn_def = expr_build_closure_function(ctx, lambda_name, env_type, return_type, param_str, body_code, free_vars);
                        context_ctx_add_deferred_lambda(ctx, fn_def);
                        context_ctx_set_last_lambda_info(ctx, 1, env_type, lambda_name);
                        return expr_build_closure_instance(ctx, lambda_name, env_name, env_type, free_vars, captured_accesses, env_arena);
                    }
                }
            }
        }
    }
}

slop_string expr_build_closure_struct(context_TranspileContext* ctx, slop_string env_type, slop_list_string free_vars) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type count = ((int64_t)((free_vars).len));
        __auto_type fields = SLOP_STR("");
        int64_t i = 0;
        while (i < count) {
            __auto_type _mv_744 = ({ __auto_type _lst = free_vars; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_744.has_value) {
                __auto_type var_name = _mv_744.value;
                {
                    __auto_type var_info = context_ctx_lookup_var(ctx, var_name);
                    __auto_type is_mut = ({ __auto_type _mv = var_info; _mv.has_value ? ({ __auto_type entry = _mv.value; entry.is_mutable; }) : (0); });
                    __auto_type var_type = ({ __auto_type _mv = var_info; _mv.has_value ? ({ __auto_type entry = _mv.value; ({ __auto_type c_type = entry.c_type; __auto_type slop_type = entry.slop_type; ((is_mut) ? ((((string_len(c_type) > 0) && !(string_eq(c_type, SLOP_STR("__auto_type"))))) ? c_type : (((string_len(slop_type) > 0)) ? expr_slop_type_to_c_type(ctx, slop_type) : SLOP_STR("int64_t"))) : (((string_len(slop_type) > 0)) ? expr_slop_type_to_c_type(ctx, slop_type) : c_type)); }); }) : (SLOP_STR("int64_t")); });
                    __auto_type c_name = ctype_to_c_name(arena, var_name);
                    __auto_type field_type = ((is_mut) ? context_ctx_str(ctx, var_type, SLOP_STR("*")) : var_type);
                    if ((std_strlib_starts_with(var_type, SLOP_STR("auto"))) || (std_strlib_starts_with(var_type, SLOP_STR("__auto_type"))) || ((string_len(var_type) == 0))) {
                        context_ctx_add_error(ctx, context_ctx_str3(ctx, SLOP_STR("cannot determine the type of '"), var_name, SLOP_STR("', which a closure captures - bind it with a declared type")));
                    }
                    fields = context_ctx_str(ctx, fields, context_ctx_str4(ctx, field_type, SLOP_STR(" "), c_name, SLOP_STR("; ")));
                }
            } else if (!_mv_744.has_value) {
            }
            i = (i + 1);
        }
        return context_ctx_str(ctx, SLOP_STR("typedef struct { "), context_ctx_str3(ctx, fields, SLOP_STR("} "), context_ctx_str(ctx, env_type, SLOP_STR(";"))));
    }
}

slop_string expr_build_closure_params(context_TranspileContext* ctx, slop_list_types_SExpr_ptr params) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return expr_build_lambda_params(ctx, params);
}

void expr_bind_closure_captures(context_TranspileContext* ctx, slop_list_string free_vars) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type count = ((int64_t)((free_vars).len));
        int64_t i = 0;
        while (i < count) {
            __auto_type _mv_745 = ({ __auto_type _lst = free_vars; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_745.has_value) {
                __auto_type var_name = _mv_745.value;
                {
                    __auto_type c_name = ctype_to_c_name(arena, var_name);
                    __auto_type var_info = context_ctx_lookup_var(ctx, var_name);
                    __auto_type is_mut = ({ __auto_type _mv = var_info; _mv.has_value ? ({ __auto_type entry = _mv.value; entry.is_mutable; }) : (0); });
                    __auto_type origin = ({ __auto_type _mv = var_info; _mv.has_value ? ({ __auto_type entry = _mv.value; entry.origin; }) : (types_BindingOrigin_origin_bound); });
                    __auto_type access_expr = ((is_mut) ? context_ctx_str3(ctx, SLOP_STR("(*_env->"), c_name, SLOP_STR(")")) : context_ctx_str3(ctx, SLOP_STR("_env->"), c_name, SLOP_STR("")));
                    __auto_type var_type = ({ __auto_type _mv = var_info; _mv.has_value ? ({ __auto_type entry = _mv.value; entry.c_type; }) : (SLOP_STR("int64_t")); });
                    __auto_type slop_type = ({ __auto_type _mv = var_info; _mv.has_value ? ({ __auto_type entry = _mv.value; entry.slop_type; }) : (SLOP_STR("")); });
                    context_ctx_bind_var(ctx, (context_VarEntry){var_name, access_expr, var_type, slop_type, 0, is_mut, 0, SLOP_STR(""), SLOP_STR(""), origin});
                }
            } else if (!_mv_745.has_value) {
            }
            i = (i + 1);
        }
    }
}

slop_list_string expr_capture_free_var_accesses(context_TranspileContext* ctx, slop_list_string free_vars) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type count = ((int64_t)((free_vars).len));
        __auto_type result = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        int64_t i = 0;
        while (i < count) {
            __auto_type _mv_746 = ({ __auto_type _lst = free_vars; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_746.has_value) {
                __auto_type var_name = _mv_746.value;
                {
                    __auto_type c_name = ctype_to_c_name(arena, var_name);
                    __auto_type var_info = context_ctx_lookup_var(ctx, var_name);
                    __auto_type base_access = ({ __auto_type _mv = var_info; _mv.has_value ? ({ __auto_type entry = _mv.value; entry.c_name; }) : (c_name); });
                    __auto_type is_mut = ({ __auto_type _mv = var_info; _mv.has_value ? ({ __auto_type entry = _mv.value; entry.is_mutable; }) : (0); });
                    __auto_type access_expr = ((is_mut) ? context_ctx_str3(ctx, SLOP_STR("&("), base_access, SLOP_STR(")")) : base_access);
                    ({ __auto_type _lst_p = &(result); __auto_type _item = (access_expr); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                }
            } else if (!_mv_746.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

slop_string expr_build_closure_function(context_TranspileContext* ctx, slop_string name, slop_string env_type, slop_string ret_type, slop_string params, slop_string body, slop_list_string free_vars) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        {
            __auto_type env_param = context_ctx_str3(ctx, env_type, SLOP_STR("* _env"), SLOP_STR(""));
            __auto_type full_params = ((string_eq(params, SLOP_STR("(void)"))) ? context_ctx_str3(ctx, SLOP_STR("("), env_param, SLOP_STR(")")) : context_ctx_str5(ctx, SLOP_STR("("), env_param, SLOP_STR(", "), expr_trim_parens(arena, params), SLOP_STR(")")));
            return context_ctx_str(ctx, SLOP_STR("static "), context_ctx_str(ctx, ret_type, context_ctx_str(ctx, SLOP_STR(" "), context_ctx_str(ctx, name, context_ctx_str(ctx, full_params, context_ctx_str(ctx, SLOP_STR(" { "), context_ctx_str(ctx, body, SLOP_STR(" }"))))))));
        }
    }
}

slop_string expr_trim_parens(slop_arena* arena, slop_string s) {
    {
        __auto_type len = ((int64_t)(string_len(s)));
        if (len < 2) {
            return s;
        } else {
            return std_strlib_substring(arena, s, ((int64_t)(1)), ((int64_t)(SLOP_RANGE(int64_t, (len - 2), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:8635:65"))));
        }
    }
}

slop_string expr_find_arena_ptr_expr(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_747 = context_ctx_lookup_var(ctx, SLOP_STR("_arena"));
    if (_mv_747.has_value) {
        __auto_type entry = _mv_747.value;
        return SLOP_STR("&_arena");
    } else if (!_mv_747.has_value) {
        __auto_type _mv_748 = context_ctx_lookup_var(ctx, SLOP_STR("arena"));
        if (_mv_748.has_value) {
            __auto_type entry = _mv_748.value;
            return entry.c_name;
        } else if (!_mv_748.has_value) {
            __auto_type _mv_749 = expr_implicit_arena_c(ctx, SLOP_STR("closure env"), SLOP_STR("(let ((arena <name>)) (fn ...))"), items);
            if (_mv_749.has_value) {
                __auto_type c_name = _mv_749.value;
                return c_name;
            } else if (!_mv_749.has_value) {
                return SLOP_STR("");
            }
            SLOP_UNREACHABLE();
        }
        SLOP_UNREACHABLE();
    }
    SLOP_UNREACHABLE();
}

slop_string expr_build_closure_instance(context_TranspileContext* ctx, slop_string lambda_name, slop_string env_name, slop_string env_type, slop_list_string free_vars, slop_list_string captured_accesses, slop_string env_arena) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        {
            __auto_type initializer = expr_build_env_initializer(ctx, free_vars, captured_accesses);
            __auto_type arena_expr = env_arena;
            {
                __auto_type alloc_decl = ((string_eq(arena_expr, SLOP_STR(""))) ? ({ context_ctx_add_warning(ctx, context_ctx_str(ctx, SLOP_STR("closure env allocated with malloc (no arena in scope): "), env_type)); context_ctx_str(ctx, env_type, context_ctx_str(ctx, SLOP_STR("* "), context_ctx_str(ctx, env_name, context_ctx_str(ctx, SLOP_STR(" = ("), context_ctx_str(ctx, env_type, context_ctx_str(ctx, SLOP_STR("*)malloc(sizeof("), context_ctx_str(ctx, env_type, SLOP_STR("));")))))))); }) : context_ctx_str(ctx, env_type, context_ctx_str(ctx, SLOP_STR("* "), context_ctx_str(ctx, env_name, context_ctx_str(ctx, SLOP_STR(" = ("), context_ctx_str(ctx, env_type, context_ctx_str(ctx, SLOP_STR("*)slop_arena_alloc("), context_ctx_str(ctx, arena_expr, context_ctx_str(ctx, SLOP_STR(", sizeof("), context_ctx_str(ctx, env_type, SLOP_STR("));")))))))))));
                __auto_type assign_stmt = context_ctx_str(ctx, SLOP_STR("*"), context_ctx_str(ctx, env_name, context_ctx_str(ctx, SLOP_STR(" = ("), context_ctx_str(ctx, env_type, context_ctx_str(ctx, SLOP_STR(")"), context_ctx_str(ctx, initializer, SLOP_STR(";")))))));
                return context_ctx_str(ctx, SLOP_STR("({ "), context_ctx_str(ctx, alloc_decl, context_ctx_str(ctx, SLOP_STR(" "), context_ctx_str(ctx, assign_stmt, context_ctx_str(ctx, SLOP_STR(" (slop_closure_t){ (void*)"), context_ctx_str(ctx, lambda_name, context_ctx_str(ctx, SLOP_STR(", (void*)"), context_ctx_str(ctx, env_name, SLOP_STR(" }; })")))))))));
            }
        }
    }
}

slop_string expr_build_env_initializer(context_TranspileContext* ctx, slop_list_string free_vars, slop_list_string captured_accesses) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type count = ((int64_t)((free_vars).len));
        __auto_type result = SLOP_STR("{ ");
        int64_t i = 0;
        while (i < count) {
            __auto_type _mv_750 = ({ __auto_type _lst = free_vars; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_750.has_value) {
                __auto_type var_name = _mv_750.value;
                {
                    __auto_type c_name = ctype_to_c_name(arena, var_name);
                    __auto_type access_expr = ({ __auto_type _mv = ({ __auto_type _lst = captured_accesses; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type acc = _mv.value; acc; }) : (c_name); });
                    if (i > 0) {
                        result = context_ctx_str(ctx, result, context_ctx_str5(ctx, SLOP_STR(", ."), c_name, SLOP_STR(" = "), access_expr, SLOP_STR("")));
                    } else {
                        result = context_ctx_str(ctx, result, context_ctx_str5(ctx, SLOP_STR("."), c_name, SLOP_STR(" = "), access_expr, SLOP_STR("")));
                    }
                }
            } else if (!_mv_750.has_value) {
            }
            i = (i + 1);
        }
        return context_ctx_str(ctx, result, SLOP_STR(" }"));
    }
}

uint8_t expr_is_param_mode(slop_list_types_SExpr_ptr items) {
    return (((int64_t)((items).len)) >= 3);
}

slop_string expr_param_mode_word(slop_list_types_SExpr_ptr items) {
    __auto_type _mv_751 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_751.has_value) {
        __auto_type first = _mv_751.value;
        __auto_type _mv_752 = (*first);
        switch (_mv_752.tag) {
            case types_SExpr_sym:
            {
                __auto_type sym = _mv_752.data.sym;
                return sym.name;
            }
            default: {
                return SLOP_STR("");
            }
        }
    } else if (!_mv_751.has_value) {
        return SLOP_STR("");
    }
    SLOP_UNREACHABLE();
}

int64_t expr_param_name_index(slop_list_types_SExpr_ptr items) {
    if (expr_is_param_mode(items)) {
        return 1;
    } else {
        return 0;
    }
}

void expr_check_param_mode(context_TranspileContext* ctx, slop_string mode, slop_string name, slop_string slop_type, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (!((string_eq(mode, SLOP_STR("in")) || (string_eq(mode, SLOP_STR("mut")) && !(expr_is_container_slop_type(ctx, slop_type)))))) {
        context_ctx_add_error_at(ctx, types_param_mode_error_message((*ctx).arena, mode, name), context_ctx_sexpr_line(at), context_ctx_sexpr_col(at));
    }
}

uint8_t expr_is_container_slop_type(context_TranspileContext* ctx, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type t = slop_type;
        int64_t steps = 0;
        while ((steps < 8) && !(std_strlib_starts_with(t, SLOP_STR("(")))) {
            {
                __auto_type resolved = expr_resolve_type_alias(ctx, t);
                if (string_eq(resolved, t)) {
                    steps = 8;
                } else {
                    t = resolved;
                }
            }
            steps = (steps + 1);
        }
        return ((std_strlib_starts_with(t, SLOP_STR("(List "))) || (std_strlib_starts_with(t, SLOP_STR("(Map "))) || (std_strlib_starts_with(t, SLOP_STR("(Set "))));
    }
}

slop_string expr_build_lambda_params(context_TranspileContext* ctx, slop_list_types_SExpr_ptr params) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type param_count = ((int64_t)((params).len));
        if (param_count == 0) {
            return SLOP_STR("(void)");
        } else {
            {
                __auto_type result = SLOP_STR("(");
                int64_t i = 0;
                while (i < param_count) {
                    __auto_type _mv_753 = ({ __auto_type _lst = params; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_753.has_value) {
                        __auto_type param_expr = _mv_753.value;
                        __auto_type _mv_754 = (*param_expr);
                        switch (_mv_754.tag) {
                            case types_SExpr_lst:
                            {
                                __auto_type param_lst = _mv_754.data.lst;
                                {
                                    __auto_type param_items = param_lst.items;
                                    if (((int64_t)((param_items).len)) >= 2) {
                                        __auto_type _mv_755 = ({ __auto_type _lst = param_items; size_t _idx = (size_t)expr_param_name_index(param_items); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_755.has_value) {
                                            __auto_type name_expr = _mv_755.value;
                                            __auto_type _mv_756 = (*name_expr);
                                            switch (_mv_756.tag) {
                                                case types_SExpr_sym:
                                                {
                                                    __auto_type name_sym = _mv_756.data.sym;
                                                    __auto_type _mv_757 = ({ __auto_type _lst = param_items; size_t _idx = (size_t)(expr_param_name_index(param_items) + 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_757.has_value) {
                                                        __auto_type type_expr = _mv_757.value;
                                                        {
                                                            __auto_type param_name = ctype_to_c_name(arena, name_sym.name);
                                                            __auto_type param_type = context_to_c_type_prefixed(ctx, type_expr);
                                                            if (i > 0) {
                                                                result = context_ctx_str(ctx, result, context_ctx_str5(ctx, SLOP_STR(", "), param_type, SLOP_STR(" "), param_name, SLOP_STR("")));
                                                            } else {
                                                                result = context_ctx_str(ctx, result, context_ctx_str4(ctx, param_type, SLOP_STR(" "), param_name, SLOP_STR("")));
                                                            }
                                                        }
                                                    } else if (!_mv_757.has_value) {
                                                    }
                                                    break;
                                                }
                                                default: {
                                                    break;
                                                }
                                            }
                                        } else if (!_mv_755.has_value) {
                                        }
                                    }
                                }
                                break;
                            }
                            default: {
                                break;
                            }
                        }
                    } else if (!_mv_753.has_value) {
                    }
                    i = (i + 1);
                }
                return context_ctx_str(ctx, result, SLOP_STR(")"));
            }
        }
    }
}

void expr_bind_lambda_params(context_TranspileContext* ctx, slop_list_types_SExpr_ptr params) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type param_count = ((int64_t)((params).len));
        int64_t i = 0;
        while (i < param_count) {
            __auto_type _mv_758 = ({ __auto_type _lst = params; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_758.has_value) {
                __auto_type param_expr = _mv_758.value;
                __auto_type _mv_759 = (*param_expr);
                switch (_mv_759.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type param_lst = _mv_759.data.lst;
                        {
                            __auto_type param_items = param_lst.items;
                            if (((int64_t)((param_items).len)) >= 2) {
                                __auto_type _mv_760 = ({ __auto_type _lst = param_items; size_t _idx = (size_t)expr_param_name_index(param_items); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_760.has_value) {
                                    __auto_type name_expr = _mv_760.value;
                                    __auto_type _mv_761 = (*name_expr);
                                    switch (_mv_761.tag) {
                                        case types_SExpr_sym:
                                        {
                                            __auto_type name_sym = _mv_761.data.sym;
                                            __auto_type _mv_762 = ({ __auto_type _lst = param_items; size_t _idx = (size_t)(expr_param_name_index(param_items) + 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                            if (_mv_762.has_value) {
                                                __auto_type type_expr = _mv_762.value;
                                                {
                                                    __auto_type param_name = name_sym.name;
                                                    __auto_type c_name = ctype_to_c_name(arena, param_name);
                                                    __auto_type c_type = context_to_c_type_prefixed(ctx, type_expr);
                                                    __auto_type is_ptr = expr_is_pointer_type_sexpr(type_expr);
                                                    __auto_type mode = ((expr_is_param_mode(param_items)) ? expr_param_mode_word(param_items) : SLOP_STR("in"));
                                                    expr_check_param_mode(ctx, mode, param_name, ctype_sexpr_to_type_string(arena, type_expr), name_expr);
                                                    context_ctx_bind_var(ctx, (context_VarEntry){param_name, c_name, c_type, SLOP_STR(""), is_ptr, string_eq(mode, SLOP_STR("mut")), 0, SLOP_STR(""), SLOP_STR(""), types_BindingOrigin_origin_param});
                                                }
                                            } else if (!_mv_762.has_value) {
                                            }
                                            break;
                                        }
                                        default: {
                                            break;
                                        }
                                    }
                                } else if (!_mv_760.has_value) {
                                }
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_758.has_value) {
            }
            i = (i + 1);
        }
    }
}

uint8_t expr_is_pointer_type_sexpr(types_SExpr* type_expr) {
    __auto_type _mv_763 = (*type_expr);
    switch (_mv_763.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_763.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 1) {
                    return 0;
                } else {
                    __auto_type _mv_764 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_764.has_value) {
                        __auto_type head = _mv_764.value;
                        __auto_type _mv_765 = (*head);
                        switch (_mv_765.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_765.data.sym;
                                return (string_eq(sym.name, SLOP_STR("Ptr")) || string_eq(sym.name, SLOP_STR("ScopedPtr")));
                            }
                            default: {
                                return 0;
                            }
                        }
                    } else if (!_mv_764.has_value) {
                        return 0;
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        default: {
            return 0;
        }
    }
}

slop_string expr_transpile_lambda_body(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, int64_t start, slop_string return_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type is_void = string_eq(return_type, SLOP_STR("void"));
        __auto_type result = SLOP_STR("");
        int64_t i = start;
        if (len <= start) {
            if (is_void) {
                return SLOP_STR("(void)0;");
            } else {
                return SLOP_STR("return 0;");
            }
        } else {
            while (i < len) {
                __auto_type _mv_766 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_766.has_value) {
                    __auto_type expr = _mv_766.value;
                    {
                        __auto_type expr_c = expr_transpile_expr(ctx, expr);
                        __auto_type is_last = (i == (len - 1));
                        if (is_last) {
                            if (is_void) {
                                result = context_ctx_str(ctx, result, context_ctx_str(ctx, expr_c, SLOP_STR(";")));
                            } else {
                                result = context_ctx_str(ctx, result, context_ctx_str(ctx, SLOP_STR("return "), context_ctx_str(ctx, expr_c, SLOP_STR(";"))));
                            }
                        } else {
                            result = context_ctx_str(ctx, result, context_ctx_str3(ctx, expr_c, SLOP_STR("; "), SLOP_STR("")));
                        }
                    }
                } else if (!_mv_766.has_value) {
                }
                i = (i + 1);
            }
            return result;
        }
    }
}

slop_string expr_build_lambda_function(context_TranspileContext* ctx, slop_string name, slop_string ret_type, slop_string params, slop_string body) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        {
            __auto_type full_params = ((string_eq(params, SLOP_STR("(void)"))) ? SLOP_STR("(void* _env)") : context_ctx_str5(ctx, SLOP_STR("(void* _env, "), expr_trim_parens(arena, params), SLOP_STR(")"), SLOP_STR(""), SLOP_STR("")));
            return context_ctx_str(ctx, SLOP_STR("static "), context_ctx_str(ctx, ret_type, context_ctx_str(ctx, SLOP_STR(" "), context_ctx_str(ctx, name, context_ctx_str(ctx, full_params, context_ctx_str(ctx, SLOP_STR(" { "), context_ctx_str(ctx, body, SLOP_STR(" }"))))))));
        }
    }
}

uint8_t expr_is_capturing_lambda(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_767 = (*expr);
    switch (_mv_767.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_767.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 2) {
                    return 0;
                } else {
                    __auto_type _mv_768 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_768.has_value) {
                        __auto_type head = _mv_768.value;
                        __auto_type _mv_769 = (*head);
                        switch (_mv_769.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_769.data.sym;
                                if (!(string_eq(sym.name, SLOP_STR("fn")))) {
                                    return 0;
                                } else {
                                    __auto_type _mv_770 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_770.has_value) {
                                        __auto_type second = _mv_770.value;
                                        __auto_type _mv_771 = (*second);
                                        switch (_mv_771.tag) {
                                            case types_SExpr_lst:
                                            {
                                                __auto_type _ = _mv_771.data.lst;
                                                return 1;
                                            }
                                            default: {
                                                return 0;
                                            }
                                        }
                                    } else if (!_mv_770.has_value) {
                                        return 0;
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            }
                            default: {
                                return 0;
                            }
                        }
                    } else if (!_mv_768.has_value) {
                        return 0;
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        default: {
            return 0;
        }
    }
}

slop_string expr_transpile_spawn_closure(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, types_SExpr* fn_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((fn_expr != NULL)), "(!= fn-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_772 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_772.has_value) {
            __auto_type arena_expr = _mv_772.value;
            {
                __auto_type arena_c = expr_transpile_expr(ctx, arena_expr);
                __auto_type has_captures = expr_lambda_has_captures(ctx, fn_expr);
                if (has_captures) {
                    {
                        __auto_type closure_c = ({ context_ctx_set_closure_arena(ctx, SLOP_STR("_spawn_a")); ({ __auto_type c = expr_transpile_expr(ctx, fn_expr); context_ctx_set_closure_arena(ctx, SLOP_STR("")); c; }); });
                        return context_ctx_str(ctx, context_ctx_str3(ctx, SLOP_STR("({ slop_arena* _spawn_a = ("), arena_c, SLOP_STR("); slop_closure_t _spawn_cl = ")), context_ctx_str(ctx, closure_c, context_ctx_str(ctx, SLOP_STR("; slop_thread_int* _spawn_th = slop_arena_alloc("), context_ctx_str(ctx, SLOP_STR("_spawn_a"), context_ctx_str(ctx, SLOP_STR(", sizeof(slop_thread_int));"), context_ctx_str(ctx, SLOP_STR(" *_spawn_th = (slop_thread_int){ .func = _spawn_cl.fn, .env = _spawn_cl.env, .done = false };"), context_ctx_str(ctx, SLOP_STR(" slop_thread_start(&_spawn_th->id, (void*)slop_thread_int_entry, (void*)_spawn_th);"), SLOP_STR(" _spawn_th; })"))))))));
                    }
                } else {
                    return expr_transpile_regular_fn_call(ctx, SLOP_STR("spawn"), items);
                }
            }
        } else if (!_mv_772.has_value) {
            context_ctx_add_error_at(ctx, SLOP_STR("spawn: missing arena argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("NULL");
        }
        SLOP_UNREACHABLE();
    }
}

slop_string expr_transpile_spawn_with_chan_closure(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items, types_SExpr* fn_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((fn_expr != NULL)), "(!= fn-expr nil)");
    {
        __auto_type _mv_9002 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_9002.has_value) {
            __auto_type arena_expr = _mv_9002.value;
            __auto_type _mv_9003 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_9003.has_value) {
                __auto_type ch_expr = _mv_9003.value;
                __auto_type arena_c = expr_transpile_expr(ctx, arena_expr);
                __auto_type ch_c = expr_transpile_expr(ctx, ch_expr);
                __auto_type closure_c = ({ context_ctx_set_closure_arena(ctx, SLOP_STR("_spawn_a")); ({ __auto_type c = expr_transpile_expr(ctx, fn_expr); context_ctx_set_closure_arena(ctx, SLOP_STR("")); c; }); });
                expr_emit_spawn_with_chan_env_header(ctx);
                return context_ctx_str5(ctx, context_ctx_str3(ctx, SLOP_STR("({ slop_arena* _spawn_a = ("), arena_c, SLOP_STR("); slop_closure_t _spawn_cl = ")), closure_c, SLOP_STR("; slop_spawn_chan_env* _spawn_th = slop_arena_alloc(_spawn_a, sizeof(slop_spawn_chan_env)); *_spawn_th = (slop_spawn_chan_env){ .func = _spawn_cl.fn, .chan = (void*)("), ch_c, SLOP_STR("), .env = _spawn_cl.env, .done = false }; slop_thread_start(&_spawn_th->id, (void*)slop_spawn_chan_env_entry, (void*)_spawn_th); (void*)_spawn_th; })"));
            } else {
                context_ctx_add_error_at(ctx, SLOP_STR("spawn-with-chan: missing channel argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
                return SLOP_STR("NULL");
            }
        } else if (!_mv_9002.has_value) {
            context_ctx_add_error_at(ctx, SLOP_STR("spawn-with-chan: missing arena argument"), context_ctx_list_first_line(items), context_ctx_list_first_col(items));
            return SLOP_STR("NULL");
        }
        SLOP_UNREACHABLE();
    }
}

void expr_emit_spawn_with_chan_env_header(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    context_ctx_emit_header(ctx, SLOP_STR("#ifndef SLOP_SPAWN_WITH_CHAN_ENV_DEFINED"));
    context_ctx_emit_header(ctx, SLOP_STR("#define SLOP_SPAWN_WITH_CHAN_ENV_DEFINED"));
    context_ctx_emit_header(ctx, SLOP_STR("/* spawn-with-chan of a capturing lambda; same layout as ThreadWithChan */"));
    context_ctx_emit_header(ctx, SLOP_STR("typedef struct slop_spawn_chan_env {"));
    context_ctx_emit_header(ctx, SLOP_STR("    void* func;"));
    context_ctx_emit_header(ctx, SLOP_STR("    void* chan;"));
    context_ctx_emit_header(ctx, SLOP_STR("    void* env;"));
    context_ctx_emit_header(ctx, SLOP_STR("    slop_thread_t id;"));
    context_ctx_emit_header(ctx, SLOP_STR("    int64_t result;"));
    context_ctx_emit_header(ctx, SLOP_STR("    bool done;"));
    context_ctx_emit_header(ctx, SLOP_STR("} slop_spawn_chan_env;"));
    context_ctx_emit_header(ctx, SLOP_STR("static inline void* slop_spawn_chan_env_entry(void* arg) {"));
    context_ctx_emit_header(ctx, SLOP_STR("    slop_spawn_chan_env* s = (slop_spawn_chan_env*)arg;"));
    context_ctx_emit_header(ctx, SLOP_STR("    s->result = ((int64_t (*)(void*, void*))s->func)(s->env, s->chan);"));
    context_ctx_emit_header(ctx, SLOP_STR("    s->done = true;"));
    context_ctx_emit_header(ctx, SLOP_STR("    return NULL;"));
    context_ctx_emit_header(ctx, SLOP_STR("}"));
    context_ctx_emit_header(ctx, SLOP_STR("#endif"));
    context_ctx_emit_header(ctx, SLOP_STR(""));
}

uint8_t expr_lambda_has_captures(context_TranspileContext* ctx, types_SExpr* fn_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((fn_expr != NULL)), "(!= fn-expr nil)");
    return (((int64_t)((expr_lambda_free_vars(ctx, fn_expr)).len)) > 0);
}

slop_list_string expr_lambda_free_vars(context_TranspileContext* ctx, types_SExpr* fn_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((fn_expr != NULL)), "(!= fn-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type none_found = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        if (!(expr_is_capturing_lambda(fn_expr))) {
            return none_found;
        } else {
            __auto_type _mv_773 = (*fn_expr);
            switch (_mv_773.tag) {
                case types_SExpr_lst:
                {
                    __auto_type lst = _mv_773.data.lst;
                    {
                        __auto_type items = lst.items;
                        if (((int64_t)((items).len)) < 2) {
                            return none_found;
                        } else {
                            __auto_type _mv_774 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_774.has_value) {
                                __auto_type params_expr = _mv_774.value;
                                __auto_type _mv_775 = (*params_expr);
                                switch (_mv_775.tag) {
                                    case types_SExpr_lst:
                                    {
                                        __auto_type params_lst = _mv_775.data.lst;
                                        {
                                            __auto_type params = params_lst.items;
                                            __auto_type param_names = expr_extract_param_names(arena, params);
                                            __auto_type empty_pending = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                                            return expr_find_free_vars(ctx, param_names, items, 2, empty_pending);
                                        }
                                    }
                                    default: {
                                        return none_found;
                                    }
                                }
                            } else if (!_mv_774.has_value) {
                                return none_found;
                            }
                            SLOP_UNREACHABLE();
                        }
                    }
                }
                default: {
                    return none_found;
                }
            }
        }
    }
}

void expr_check_thread_captures(context_TranspileContext* ctx, slop_string op, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        int64_t i = 1;
        while (i < ((int64_t)((items).len))) {
            __auto_type _mv_776 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_776.has_value) {
                __auto_type arg = _mv_776.value;
                {
                    __auto_type captured = expr_lambda_free_vars(ctx, arg);
                    int64_t j = 0;
                    while (j < ((int64_t)((captured).len))) {
                        __auto_type _mv_777 = ({ __auto_type _lst = captured; size_t _idx = (size_t)j; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_777.has_value) {
                            __auto_type name = _mv_777.value;
                            __auto_type _mv_778 = context_ctx_lookup_var(ctx, name);
                            if (_mv_778.has_value) {
                                __auto_type entry = _mv_778.value;
                                if (entry.is_mutable) {
                                    context_ctx_add_error_at(ctx, context_ctx_str5(ctx, SLOP_STR("closure passed to "), op, SLOP_STR(" captures mutable '"), name, context_ctx_str3(ctx, SLOP_STR("' by reference, and the thread can outlive it - bind an immutable copy for the thread first: (let (("), name, context_ctx_str3(ctx, SLOP_STR("-now "), name, SLOP_STR(")) ...)")))), context_ctx_sexpr_line(arg), context_ctx_sexpr_col(arg));
                                }
                            } else if (!_mv_778.has_value) {
                            }
                        } else if (!_mv_777.has_value) {
                        }
                        j = (j + 1);
                    }
                }
            } else if (!_mv_776.has_value) {
            }
            i = (i + 1);
        }
    }
}

slop_string expr_transpile_regular_fn_call(context_TranspileContext* ctx, slop_string fn_name, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type func_opt = context_ctx_lookup_func(ctx, fn_name);
        __auto_type args = SLOP_STR("");
        int64_t i = 1;
        int64_t param_idx = 0;
        while (i < len) {
            __auto_type _mv_779 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_779.has_value) {
                __auto_type arg = _mv_779.value;
                {
                    __auto_type expected_type = ({ __auto_type _mv = func_opt; _mv.has_value ? ({ __auto_type func_entry = _mv.value; ({ __auto_type _mv = ({ __auto_type _lst = func_entry.param_types; size_t _idx = (size_t)param_idx; slop_option_context_FuncParamType_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type p = _mv.value; (*p).c_type; }) : (SLOP_STR("")); }); }) : (SLOP_STR("")); });
                    __auto_type expected_slop = ({ __auto_type _mv = func_opt; _mv.has_value ? ({ __auto_type func_entry = _mv.value; ({ __auto_type _mv = ({ __auto_type _lst = func_entry.param_types; size_t _idx = (size_t)param_idx; slop_option_context_FuncParamType_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type p = _mv.value; (*p).slop_type; }) : (SLOP_STR("")); }); }) : (SLOP_STR("")); });
                    __auto_type arg_c = expr_transpile_expr_narrowed(ctx, arg, expected_type, expected_slop, expr_arg_range_context(ctx, param_idx, fn_name));
                    __auto_type final_arg = expr_typed_none_arg(ctx, expected_type, arg_c);
                    if (string_eq(args, SLOP_STR(""))) {
                        args = final_arg;
                    } else {
                        args = context_ctx_str3(ctx, args, SLOP_STR(", "), final_arg);
                    }
                    param_idx = (param_idx + 1);
                }
            } else if (!_mv_779.has_value) {
            }
            i = (i + 1);
        }
        return expr_transpile_call(ctx, fn_name, args);
    }
}

slop_string expr_infer_generic_type_binding(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        if (((int64_t)((items).len)) < 2) {
            return SLOP_STR("");
        } else {
            __auto_type _mv_780 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_780.has_value) {
                __auto_type first_arg = _mv_780.value;
                {
                    __auto_type slop_type = expr_infer_expr_slop_type(ctx, first_arg);
                    if (string_eq(slop_type, SLOP_STR(""))) {
                        {
                            __auto_type c_type = expr_infer_expr_c_type(ctx, first_arg);
                            return expr_extract_type_binding_from_c_type(arena, c_type);
                        }
                    } else {
                        return expr_extract_type_binding_from_slop_type(arena, slop_type);
                    }
                }
            } else if (!_mv_780.has_value) {
                return SLOP_STR("");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string expr_extract_type_binding_from_slop_type(slop_arena* arena, slop_string slop_type) {
    if (std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Chan "))) {
        {
            __auto_type inner_start = 11;
            __auto_type inner_end = expr_find_matching_paren(slop_type, inner_start);
            if (inner_end > inner_start) {
                {
                    __auto_type inner_type = std_strlib_substring(arena, slop_type, ((int64_t)(SLOP_RANGE(int64_t, inner_start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9134:75"))), ((int64_t)(SLOP_RANGE(int64_t, (inner_end - inner_start), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9135:59"))));
                    return expr_slop_type_to_c_identifier(arena, inner_type);
                }
            } else {
                return SLOP_STR("int");
            }
        }
    } else if (std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Thread "))) {
        {
            __auto_type inner_start = 13;
            __auto_type inner_end = expr_find_matching_paren(slop_type, inner_start);
            if (inner_end > inner_start) {
                {
                    __auto_type inner_type = std_strlib_substring(arena, slop_type, ((int64_t)(SLOP_RANGE(int64_t, inner_start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9143:75"))), ((int64_t)(SLOP_RANGE(int64_t, (inner_end - inner_start), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9144:59"))));
                    return expr_slop_type_to_c_identifier(arena, inner_type);
                }
            } else {
                return SLOP_STR("int");
            }
        }
    } else {
        return expr_slop_type_to_c_identifier(arena, slop_type);
    }
}

slop_string expr_extract_type_binding_from_c_type(slop_arena* arena, slop_string c_type) {
    if (std_strlib_starts_with(c_type, SLOP_STR("slop_chan_"))) {
        {
            __auto_type start = 10;
            __auto_type end_offset = ((std_strlib_ends_with(c_type, SLOP_STR("*"))) ? 1 : 0);
            __auto_type len = string_len(c_type);
            if (len > start) {
                return std_strlib_substring(arena, c_type, ((int64_t)(SLOP_RANGE(int64_t, start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9161:54"))), ((int64_t)(SLOP_RANGE(int64_t, ((((int64_t)(len)) - start) - end_offset), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9162:40"))));
            } else {
                return SLOP_STR("int");
            }
        }
    } else if (std_strlib_starts_with(c_type, SLOP_STR("slop_thread_"))) {
        {
            __auto_type start = 12;
            __auto_type end_offset = ((std_strlib_ends_with(c_type, SLOP_STR("*"))) ? 1 : 0);
            __auto_type len = string_len(c_type);
            if (len > start) {
                return std_strlib_substring(arena, c_type, ((int64_t)(SLOP_RANGE(int64_t, start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9169:54"))), ((int64_t)(SLOP_RANGE(int64_t, ((((int64_t)(len)) - start) - end_offset), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9170:40"))));
            } else {
                return SLOP_STR("int");
            }
        }
    } else {
        return SLOP_STR("int");
    }
}

slop_string expr_slop_type_to_c_identifier(slop_arena* arena, slop_string slop_type) {
    if (string_eq(slop_type, SLOP_STR("Int"))) {
        return SLOP_STR("int");
    } else if (string_eq(slop_type, SLOP_STR("I64"))) {
        return SLOP_STR("int");
    } else if (string_eq(slop_type, SLOP_STR("I32"))) {
        return SLOP_STR("i32");
    } else if (string_eq(slop_type, SLOP_STR("I16"))) {
        return SLOP_STR("i16");
    } else if (string_eq(slop_type, SLOP_STR("I8"))) {
        return SLOP_STR("i8");
    } else if (string_eq(slop_type, SLOP_STR("U64"))) {
        return SLOP_STR("u64");
    } else if (string_eq(slop_type, SLOP_STR("U32"))) {
        return SLOP_STR("u32");
    } else if (string_eq(slop_type, SLOP_STR("U16"))) {
        return SLOP_STR("u16");
    } else if (string_eq(slop_type, SLOP_STR("U8"))) {
        return SLOP_STR("u8");
    } else if (string_eq(slop_type, SLOP_STR("String"))) {
        return SLOP_STR("string");
    } else if (string_eq(slop_type, SLOP_STR("Bool"))) {
        return SLOP_STR("bool");
    } else if (string_eq(slop_type, SLOP_STR("Float"))) {
        return SLOP_STR("double");
    } else if (string_eq(slop_type, SLOP_STR("Unit"))) {
        return SLOP_STR("unit");
    } else {
        return ctype_to_c_name(arena, slop_type);
    }
}

int64_t expr_find_matching_paren(slop_string s, int64_t start) {
    {
        __auto_type len = ((int64_t)(string_len(s)));
        int64_t depth = 0;
        int64_t i = start;
        int64_t found = -1;
        while ((i < len) && (found < 0)) {
            {
                __auto_type c = std_strlib_char_at(s, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9204:46"))));
                if (c == 40) {
                    depth = (depth + 1);
                } else if (c == 41) {
                    if (depth == 0) {
                        found = i;
                    } else {
                        depth = (depth - 1);
                    }
                } else {
                }
            }
            i = (i + 1);
        }
        if (found < 0) {
            return len;
        } else {
            return found;
        }
    }
}

slop_list_string expr_find_free_vars(context_TranspileContext* ctx, slop_list_string param_names, slop_list_types_SExpr_ptr body_items, int64_t start, slop_list_string pending) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type all_symbols = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type free_vars = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type len = ((int64_t)((body_items).len));
        int64_t i = start;
        while (i < len) {
            __auto_type _mv_781 = ({ __auto_type _lst = body_items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_781.has_value) {
                __auto_type expr = _mv_781.value;
                expr_collect_symbols_in_expr(ctx, (&all_symbols), pending, expr);
            } else if (!_mv_781.has_value) {
            }
            i = (i + 1);
        }
        {
            __auto_type sym_count = ((int64_t)((all_symbols).len));
            int64_t j = 0;
            while (j < sym_count) {
                __auto_type _mv_782 = ({ __auto_type _lst = all_symbols; size_t _idx = (size_t)j; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_782.has_value) {
                    __auto_type sym_name = _mv_782.value;
                    if (expr_is_free_var(ctx, param_names, pending, sym_name)) {
                        if (!(expr_list_contains_string(free_vars, sym_name))) {
                            ({ __auto_type _lst_p = &(free_vars); __auto_type _item = (sym_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        }
                    }
                } else if (!_mv_782.has_value) {
                }
                j = (j + 1);
            }
        }
        return free_vars;
    }
}

void expr_collect_symbols_in_expr(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_783 = (*expr);
    switch (_mv_783.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_783.data.sym;
            {
                __auto_type name = sym.name;
                if (!(expr_is_special_keyword(name)) && !(expr_list_contains_string(pending, name))) {
                    ({ __auto_type _lst_p = &((*symbols)); __auto_type _item = (name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                }
            }
            break;
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_783.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type len = ((int64_t)((items).len));
                if (len > 0) {
                    __auto_type _mv_784 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_784.has_value) {
                        __auto_type head = _mv_784.value;
                        __auto_type _mv_785 = (*head);
                        switch (_mv_785.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type head_sym = _mv_785.data.sym;
                                {
                                    __auto_type op = head_sym.name;
                                    if (string_eq(op, SLOP_STR("let")) || string_eq(op, SLOP_STR("let*"))) {
                                        expr_collect_symbols_in_let(ctx, symbols, pending, items);
                                    } else if (string_eq(op, SLOP_STR("fn"))) {
                                        expr_collect_nested_lambda_free_vars(ctx, symbols, pending, items);
                                    } else if (string_eq(op, SLOP_STR("match"))) {
                                        expr_collect_symbols_in_match(ctx, symbols, pending, items);
                                    } else if (string_eq(op, SLOP_STR("for")) || string_eq(op, SLOP_STR("for-each"))) {
                                        expr_collect_symbols_in_for(ctx, symbols, pending, items);
                                    } else if (string_eq(op, SLOP_STR("with-arena"))) {
                                        expr_collect_symbols_in_with_arena(ctx, symbols, pending, items);
                                    } else {
                                        expr_collect_symbols_in_list(ctx, symbols, pending, items, 0);
                                    }
                                }
                                break;
                            }
                            default: {
                                expr_collect_symbols_in_list(ctx, symbols, pending, items, 0);
                                break;
                            }
                        }
                    } else if (!_mv_784.has_value) {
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

void expr_collect_symbols_in_list(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items, int64_t start) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        int64_t i = start;
        while (i < len) {
            __auto_type _mv_786 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_786.has_value) {
                __auto_type item = _mv_786.value;
                expr_collect_symbols_in_expr(ctx, symbols, pending, item);
            } else if (!_mv_786.has_value) {
            }
            i = (i + 1);
        }
    }
}

void expr_collect_symbols_in_let(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len >= 2) {
            __auto_type _mv_787 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_787.has_value) {
                __auto_type bindings_expr = _mv_787.value;
                {
                    __auto_type new_names = expr_extract_let_binding_names(arena, bindings_expr);
                    __auto_type updated_pending = expr_list_concat(arena, pending, new_names);
                    __auto_type _mv_788 = (*bindings_expr);
                    switch (_mv_788.tag) {
                        case types_SExpr_lst:
                        {
                            __auto_type bindings_lst = _mv_788.data.lst;
                            {
                                __auto_type bindings = bindings_lst.items;
                                __auto_type binding_count = ((int64_t)((bindings).len));
                                __auto_type seen = pending;
                                int64_t i = 0;
                                while (i < binding_count) {
                                    __auto_type _mv_789 = ({ __auto_type _lst = bindings; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_789.has_value) {
                                        __auto_type binding = _mv_789.value;
                                        __auto_type _mv_790 = (*binding);
                                        switch (_mv_790.tag) {
                                            case types_SExpr_lst:
                                            {
                                                __auto_type bind_lst = _mv_790.data.lst;
                                                {
                                                    __auto_type bind_items = bind_lst.items;
                                                    if (((int64_t)((bind_items).len)) >= 2) {
                                                        {
                                                            __auto_type val_idx = (((int64_t)((bind_items).len)) - 1);
                                                            __auto_type _mv_791 = ({ __auto_type _lst = bind_items; size_t _idx = (size_t)val_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                            if (_mv_791.has_value) {
                                                                __auto_type val_expr = _mv_791.value;
                                                                expr_collect_symbols_in_expr(ctx, symbols, seen, val_expr);
                                                            } else if (!_mv_791.has_value) {
                                                            }
                                                        }
                                                    }
                                                    __auto_type _mv_792 = ({ __auto_type _lst = bind_items; size_t _idx = (size_t)((expr_is_mut_binding(bind_items)) ? 1 : 0); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                    if (_mv_792.has_value) {
                                                        __auto_type name_expr = _mv_792.value;
                                                        __auto_type _mv_793 = (*name_expr);
                                                        switch (_mv_793.tag) {
                                                            case types_SExpr_sym:
                                                            {
                                                                __auto_type name_sym = _mv_793.data.sym;
                                                                {
                                                                    __auto_type one = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                                                                    ({ __auto_type _lst_p = &(one); __auto_type _item = (name_sym.name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                                    seen = expr_list_concat(arena, seen, one);
                                                                }
                                                                break;
                                                            }
                                                            default: {
                                                                break;
                                                            }
                                                        }
                                                    } else if (!_mv_792.has_value) {
                                                    }
                                                }
                                                break;
                                            }
                                            default: {
                                                break;
                                            }
                                        }
                                    } else if (!_mv_789.has_value) {
                                    }
                                    i = (i + 1);
                                }
                            }
                            break;
                        }
                        default: {
                            break;
                        }
                    }
                    expr_collect_symbols_in_list(ctx, symbols, updated_pending, items, 2);
                }
            } else if (!_mv_787.has_value) {
            }
        }
    }
}

uint8_t expr_is_mut_binding(slop_list_types_SExpr_ptr items) {
    if (((int64_t)((items).len)) < 1) {
        return 0;
    } else {
        __auto_type _mv_794 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_794.has_value) {
            __auto_type first = _mv_794.value;
            __auto_type _mv_795 = (*first);
            switch (_mv_795.tag) {
                case types_SExpr_sym:
                {
                    __auto_type sym = _mv_795.data.sym;
                    return string_eq(sym.name, SLOP_STR("mut"));
                }
                default: {
                    return 0;
                }
            }
        } else if (!_mv_794.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    }
}

slop_list_string expr_extract_let_binding_names(slop_arena* arena, types_SExpr* bindings_expr) {
    SLOP_PRE(((bindings_expr != NULL)), "(!= bindings-expr nil)");
    {
        __auto_type names = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type _mv_796 = (*bindings_expr);
        switch (_mv_796.tag) {
            case types_SExpr_lst:
            {
                __auto_type bindings_lst = _mv_796.data.lst;
                {
                    __auto_type bindings = bindings_lst.items;
                    __auto_type binding_count = ((int64_t)((bindings).len));
                    int64_t i = 0;
                    while (i < binding_count) {
                        __auto_type _mv_797 = ({ __auto_type _lst = bindings; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_797.has_value) {
                            __auto_type binding = _mv_797.value;
                            __auto_type _mv_798 = (*binding);
                            switch (_mv_798.tag) {
                                case types_SExpr_lst:
                                {
                                    __auto_type bind_lst = _mv_798.data.lst;
                                    {
                                        __auto_type bind_items = bind_lst.items;
                                        if (((int64_t)((bind_items).len)) >= 1) {
                                            {
                                                __auto_type name_idx = ((expr_is_mut_binding(bind_items)) ? 1 : 0);
                                                __auto_type _mv_799 = ({ __auto_type _lst = bind_items; size_t _idx = (size_t)name_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_799.has_value) {
                                                    __auto_type name_expr = _mv_799.value;
                                                    __auto_type _mv_800 = (*name_expr);
                                                    switch (_mv_800.tag) {
                                                        case types_SExpr_sym:
                                                        {
                                                            __auto_type sym = _mv_800.data.sym;
                                                            ({ __auto_type _lst_p = &(names); __auto_type _item = (sym.name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                            break;
                                                        }
                                                        default: {
                                                            break;
                                                        }
                                                    }
                                                } else if (!_mv_799.has_value) {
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
                        } else if (!_mv_797.has_value) {
                        }
                        i = (i + 1);
                    }
                }
                break;
            }
            default: {
                break;
            }
        }
        return names;
    }
}

void expr_collect_symbols_in_match(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((items).len));
        if (len >= 2) {
            __auto_type _mv_801 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_801.has_value) {
                __auto_type scrutinee = _mv_801.value;
                expr_collect_symbols_in_expr(ctx, symbols, pending, scrutinee);
            } else if (!_mv_801.has_value) {
            }
            {
                int64_t i = 2;
                while (i < len) {
                    __auto_type _mv_802 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_802.has_value) {
                        __auto_type clause = _mv_802.value;
                        __auto_type _mv_803 = (*clause);
                        switch (_mv_803.tag) {
                            case types_SExpr_lst:
                            {
                                __auto_type clause_lst = _mv_803.data.lst;
                                {
                                    __auto_type clause_items = clause_lst.items;
                                    __auto_type clause_pending = ({ __auto_type _mv = ({ __auto_type _lst = clause_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type pattern = _mv.value; expr_list_concat((*ctx).arena, pending, expr_pattern_binder_names((*ctx).arena, pattern)); }) : (pending); });
                                    expr_collect_symbols_in_list(ctx, symbols, clause_pending, clause_items, 1);
                                }
                                break;
                            }
                            default: {
                                break;
                            }
                        }
                    } else if (!_mv_802.has_value) {
                    }
                    i = (i + 1);
                }
            }
        }
    }
}

slop_list_string expr_pattern_binder_names(slop_arena* arena, types_SExpr* pattern) {
    {
        __auto_type names = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        expr_collect_pattern_binders(arena, (&names), pattern);
        return names;
    }
}

void expr_collect_pattern_binders(slop_arena* arena, slop_list_string* names, types_SExpr* pattern) {
    __auto_type _mv_804 = (*pattern);
    switch (_mv_804.tag) {
        case types_SExpr_sym:
        {
            __auto_type s = _mv_804.data.sym;
            {
                __auto_type name = s.name;
                if (!(((string_eq(name, SLOP_STR("_"))) || (string_eq(name, SLOP_STR("else"))) || (std_strlib_starts_with(name, SLOP_STR("'"))) || (std_strlib_starts_with(name, SLOP_STR(":")))))) {
                    ({ __auto_type _lst_p = &((*names)); __auto_type _item = (name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                }
            }
            break;
        }
        case types_SExpr_lst:
        {
            __auto_type l = _mv_804.data.lst;
            {
                __auto_type items = l.items;
                int64_t i = 1;
                if (({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type head = _mv.value; ({ __auto_type _mv = (*head); uint8_t _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type hs = _mv.data.sym; _mr = !(string_eq(hs.name, SLOP_STR("quote"))); break; } default: { _mr = 1; break; }  } _mr; }); }) : (0); })) {
                    while (i < ((int64_t)((items).len))) {
                        __auto_type _mv_805 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_805.has_value) {
                            __auto_type sub = _mv_805.value;
                            expr_collect_pattern_binders(arena, names, sub);
                        } else if (!_mv_805.has_value) {
                        }
                        i = (i + 1);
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

void expr_collect_symbols_in_for(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len >= 2) {
            __auto_type _mv_806 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_806.has_value) {
                __auto_type binding = _mv_806.value;
                __auto_type _mv_807 = (*binding);
                switch (_mv_807.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type bind_lst = _mv_807.data.lst;
                        {
                            __auto_type bind_items = bind_lst.items;
                            expr_collect_symbols_in_list(ctx, symbols, pending, bind_items, 1);
                            {
                                __auto_type loop_var_pending = expr_extract_for_loop_var_pending(arena, pending, bind_items);
                                expr_collect_symbols_in_list(ctx, symbols, loop_var_pending, items, 2);
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_806.has_value) {
            }
        }
    }
}

slop_list_string expr_extract_for_loop_var_pending(slop_arena* arena, slop_list_string pending, slop_list_types_SExpr_ptr bind_items) {
    if (((int64_t)((bind_items).len)) < 1) {
        return pending;
    } else {
        __auto_type _mv_808 = ({ __auto_type _lst = bind_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        if (_mv_808.has_value) {
            __auto_type var_expr = _mv_808.value;
            __auto_type _mv_809 = (*var_expr);
            switch (_mv_809.tag) {
                case types_SExpr_sym:
                {
                    __auto_type var_sym = _mv_809.data.sym;
                    {
                        __auto_type result = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                        __auto_type var_name = var_sym.name;
                        __auto_type plen = ((int64_t)((pending).len));
                        int64_t i = 0;
                        while (i < plen) {
                            __auto_type _mv_810 = ({ __auto_type _lst = pending; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_810.has_value) {
                                __auto_type s = _mv_810.value;
                                ({ __auto_type _lst_p = &(result); __auto_type _item = (s); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                            } else if (!_mv_810.has_value) {
                            }
                            i = (i + 1);
                        }
                        ({ __auto_type _lst_p = &(result); __auto_type _item = (var_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        return result;
                    }
                }
                default: {
                    return pending;
                }
            }
        } else if (!_mv_808.has_value) {
            return pending;
        }
        SLOP_UNREACHABLE();
    }
}

void expr_collect_symbols_in_with_arena(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len >= 3) {
            {
                __auto_type is_named = ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type item1 = _mv.value; ({ __auto_type _mv = (*item1); uint8_t _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type s1 = _mv.data.sym; _mr = string_eq(s1.name, SLOP_STR(":as")); break; } default: { _mr = 0; break; }  } _mr; }); }) : (0); });
                __auto_type arena_name = ((is_named) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type name_expr = _mv.value; ({ __auto_type _mv = (*name_expr); slop_string _mr = {0}; switch (_mv.tag) { case types_SExpr_sym: { __auto_type s2 = _mv.data.sym; _mr = s2.name; break; } default: { _mr = SLOP_STR("arena"); break; }  } _mr; }); }) : (SLOP_STR("arena")); }) : SLOP_STR("arena"));
                __auto_type size_idx = ((is_named) ? 3 : 1);
                __auto_type body_start = ((is_named) ? 4 : 2);
                __auto_type _mv_811 = ({ __auto_type _lst = items; size_t _idx = (size_t)size_idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_811.has_value) {
                    __auto_type size_expr = _mv_811.value;
                    expr_collect_symbols_in_expr(ctx, symbols, pending, size_expr);
                } else if (!_mv_811.has_value) {
                }
                {
                    __auto_type updated_pending = expr_list_concat(arena, pending, ({ __auto_type tmp = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena }); ({ __auto_type _lst_p = &(tmp); __auto_type _item = (arena_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }); tmp; }));
                    expr_collect_symbols_in_list(ctx, symbols, updated_pending, items, body_start);
                }
            }
        }
    }
}

void expr_collect_nested_lambda_free_vars(context_TranspileContext* ctx, slop_list_string* symbols, slop_list_string pending, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        if (len >= 2) {
            __auto_type _mv_812 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_812.has_value) {
                __auto_type params_expr = _mv_812.value;
                __auto_type _mv_813 = (*params_expr);
                switch (_mv_813.tag) {
                    case types_SExpr_lst:
                    {
                        __auto_type params_lst = _mv_813.data.lst;
                        {
                            __auto_type params = params_lst.items;
                            __auto_type param_names = expr_extract_param_names(arena, params);
                            __auto_type nested_pending = expr_list_concat(arena, pending, param_names);
                            expr_collect_symbols_in_list(ctx, symbols, nested_pending, items, 2);
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_812.has_value) {
            }
        }
    }
}

uint8_t expr_is_special_keyword(slop_string name) {
    return ((string_eq(name, SLOP_STR("let"))) || (string_eq(name, SLOP_STR("let*"))) || (string_eq(name, SLOP_STR("if"))) || (string_eq(name, SLOP_STR("cond"))) || (string_eq(name, SLOP_STR("match"))) || (string_eq(name, SLOP_STR("when"))) || (string_eq(name, SLOP_STR("while"))) || (string_eq(name, SLOP_STR("for"))) || (string_eq(name, SLOP_STR("for-each"))) || (string_eq(name, SLOP_STR("do"))) || (string_eq(name, SLOP_STR("set!"))) || (string_eq(name, SLOP_STR("deref"))) || (string_eq(name, SLOP_STR("cast"))) || (string_eq(name, SLOP_STR("fn"))) || (string_eq(name, SLOP_STR("true"))) || (string_eq(name, SLOP_STR("false"))) || (string_eq(name, SLOP_STR("nil"))) || (string_eq(name, SLOP_STR("none"))) || (string_eq(name, SLOP_STR("some"))) || (string_eq(name, SLOP_STR("ok"))) || (string_eq(name, SLOP_STR("error"))) || (string_eq(name, SLOP_STR("mut"))) || (string_eq(name, SLOP_STR("else"))) || (string_eq(name, SLOP_STR("and"))) || (string_eq(name, SLOP_STR("or"))) || (string_eq(name, SLOP_STR("not"))) || (string_eq(name, SLOP_STR("with-arena"))) || (string_eq(name, SLOP_STR(":as"))));
}

uint8_t expr_is_free_var(context_TranspileContext* ctx, slop_list_string param_names, slop_list_string pending, slop_string sym_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (expr_list_contains_string(param_names, sym_name)) {
        return 0;
    } else {
        if (expr_list_contains_string(pending, sym_name)) {
            return 1;
        } else {
            if (expr_is_builtin_op(sym_name)) {
                return 0;
            } else {
                __auto_type _mv_814 = context_ctx_lookup_func(ctx, sym_name);
                if (_mv_814.has_value) {
                    __auto_type _ = _mv_814.value;
                    return 0;
                } else if (!_mv_814.has_value) {
                    if (context_ctx_type_name_exists(ctx, sym_name)) {
                        return 0;
                    } else {
                        __auto_type _mv_815 = context_ctx_lookup_var(ctx, sym_name);
                        if (_mv_815.has_value) {
                            __auto_type _ = _mv_815.value;
                            return 1;
                        } else if (!_mv_815.has_value) {
                            return 0;
                        }
                        SLOP_UNREACHABLE();
                    }
                }
                SLOP_UNREACHABLE();
            }
        }
    }
}

uint8_t expr_is_builtin_op(slop_string name) {
    return ((string_eq(name, SLOP_STR("+"))) || (string_eq(name, SLOP_STR("-"))) || (string_eq(name, SLOP_STR("*"))) || (string_eq(name, SLOP_STR("/"))) || (string_eq(name, SLOP_STR("%"))) || (string_eq(name, SLOP_STR("=="))) || (string_eq(name, SLOP_STR("!="))) || (string_eq(name, SLOP_STR("<"))) || (string_eq(name, SLOP_STR(">"))) || (string_eq(name, SLOP_STR("<="))) || (string_eq(name, SLOP_STR(">="))) || (string_eq(name, SLOP_STR("@"))));
}

uint8_t expr_list_contains_string(slop_list_string lst, slop_string needle) {
    {
        __auto_type len = ((int64_t)((lst).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_816 = ({ __auto_type _lst = lst; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_816.has_value) {
                __auto_type s = _mv_816.value;
                if (string_eq(s, needle)) {
                    found = 1;
                }
            } else if (!_mv_816.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_list_string expr_list_concat(slop_arena* arena, slop_list_string a, slop_list_string b) {
    {
        __auto_type result = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type len_a = ((int64_t)((a).len));
        __auto_type len_b = ((int64_t)((b).len));
        int64_t i = 0;
        while (i < len_a) {
            __auto_type _mv_817 = ({ __auto_type _lst = a; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_817.has_value) {
                __auto_type s = _mv_817.value;
                ({ __auto_type _lst_p = &(result); __auto_type _item = (s); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
            } else if (!_mv_817.has_value) {
            }
            i = (i + 1);
        }
        i = 0;
        while (i < len_b) {
            __auto_type _mv_818 = ({ __auto_type _lst = b; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_818.has_value) {
                __auto_type s = _mv_818.value;
                ({ __auto_type _lst_p = &(result); __auto_type _item = (s); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
            } else if (!_mv_818.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

slop_string expr_extract_first_type_arg(slop_arena* arena, slop_string slop_type, int64_t start) {
    {
        __auto_type len = ((int64_t)(string_len(slop_type)));
        int64_t depth = 0;
        int64_t end_pos = start;
        uint8_t found = 0;
        while ((end_pos < len) && !(found)) {
            {
                __auto_type c = std_strlib_char_at(slop_type, ((int64_t)(SLOP_RANGE(int64_t, end_pos, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9713:54"))));
                if (c == 40) {
                    depth = (depth + 1);
                    end_pos = (end_pos + 1);
                } else if (c == 41) {
                    if (depth == 0) {
                        found = 1;
                    } else {
                        depth = (depth - 1);
                        end_pos = (end_pos + 1);
                    }
                } else if ((c == 32) && (depth == 0)) {
                    found = 1;
                } else {
                    end_pos = (end_pos + 1);
                }
            }
        }
        if (end_pos > start) {
            return std_strlib_substring(arena, slop_type, ((int64_t)(SLOP_RANGE(int64_t, start, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9729:53"))), ((int64_t)(SLOP_RANGE(int64_t, (end_pos - start), 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9729:77"))));
        } else {
            return SLOP_STR("");
        }
    }
}

slop_string expr_extract_second_type_arg(slop_arena* arena, slop_string slop_type, int64_t start) {
    {
        __auto_type first_arg = expr_extract_first_type_arg(arena, slop_type, start);
        __auto_type first_len = string_len(first_arg);
        if (first_len == 0) {
            return SLOP_STR("");
        } else {
            return expr_extract_first_type_arg(arena, slop_type, (start + (((int64_t)(first_len)) + 1)));
        }
    }
}

slop_string expr_infer_result_ok_slop_type(context_TranspileContext* ctx, types_SExpr* scrutinee) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((scrutinee != NULL)), "(!= scrutinee nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type expr_type = expr_infer_expr_slop_type(ctx, scrutinee);
        {
            __auto_type resolved = (((string_len(expr_type) > 0)) ? expr_resolve_type_alias(ctx, expr_type) : SLOP_STR(""));
            if (std_strlib_starts_with(resolved, SLOP_STR("(Result "))) {
                return expr_extract_first_type_arg(arena, resolved, 8);
            } else {
                return SLOP_STR("");
            }
        }
    }
}

slop_string expr_infer_result_err_slop_type(context_TranspileContext* ctx, types_SExpr* scrutinee) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((scrutinee != NULL)), "(!= scrutinee nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type expr_type = expr_infer_expr_slop_type(ctx, scrutinee);
        {
            __auto_type resolved = (((string_len(expr_type) > 0)) ? expr_resolve_type_alias(ctx, expr_type) : SLOP_STR(""));
            if (std_strlib_starts_with(resolved, SLOP_STR("(Result "))) {
                return expr_extract_second_type_arg(arena, resolved, 8);
            } else {
                return SLOP_STR("");
            }
        }
    }
}

slop_string expr_infer_collection_element_slop_type(context_TranspileContext* ctx, types_SExpr* coll_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((coll_expr != NULL)), "(!= coll-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_819 = (*coll_expr);
        switch (_mv_819.tag) {
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_819.data.lst;
                {
                    __auto_type items = lst.items;
                    if (((int64_t)((items).len)) < 1) {
                        return SLOP_STR("");
                    } else {
                        __auto_type _mv_820 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_820.has_value) {
                            __auto_type head = _mv_820.value;
                            __auto_type _mv_821 = (*head);
                            switch (_mv_821.tag) {
                                case types_SExpr_sym:
                                {
                                    __auto_type sym = _mv_821.data.sym;
                                    {
                                        __auto_type op = sym.name;
                                        if (string_eq(op, SLOP_STR("map-keys"))) {
                                            if (((int64_t)((items).len)) < 2) {
                                                return SLOP_STR("");
                                            } else {
                                                __auto_type _mv_822 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_822.has_value) {
                                                    __auto_type map_expr = _mv_822.value;
                                                    {
                                                        __auto_type map_slop_type = expr_infer_expr_slop_type(ctx, map_expr);
                                                        if (string_len(map_slop_type) > 0) {
                                                            {
                                                                __auto_type resolved = expr_resolve_type_alias(ctx, map_slop_type);
                                                                return expr_extract_map_key_from_slop_type(arena, resolved);
                                                            }
                                                        } else {
                                                            return SLOP_STR("");
                                                        }
                                                    }
                                                } else if (!_mv_822.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            }
                                        } else if (string_eq(op, SLOP_STR("set-elements"))) {
                                            if (((int64_t)((items).len)) < 2) {
                                                return SLOP_STR("");
                                            } else {
                                                __auto_type _mv_823 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_823.has_value) {
                                                    __auto_type set_expr = _mv_823.value;
                                                    {
                                                        __auto_type set_slop_type = expr_infer_expr_slop_type(ctx, set_expr);
                                                        if (string_len(set_slop_type) > 0) {
                                                            {
                                                                __auto_type resolved = expr_resolve_type_alias(ctx, set_slop_type);
                                                                return expr_extract_set_elem_from_slop_type(arena, resolved);
                                                            }
                                                        } else {
                                                            return SLOP_STR("");
                                                        }
                                                    }
                                                } else if (!_mv_823.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            }
                                        } else if (string_eq(op, SLOP_STR("map-values"))) {
                                            if (((int64_t)((items).len)) < 2) {
                                                return SLOP_STR("");
                                            } else {
                                                __auto_type _mv_824 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_824.has_value) {
                                                    __auto_type map_expr = _mv_824.value;
                                                    {
                                                        __auto_type map_slop_type = expr_infer_expr_slop_type(ctx, map_expr);
                                                        if (string_len(map_slop_type) > 0) {
                                                            {
                                                                __auto_type resolved = expr_resolve_type_alias(ctx, map_slop_type);
                                                                return expr_extract_map_value_from_slop_type(arena, resolved);
                                                            }
                                                        } else {
                                                            return SLOP_STR("");
                                                        }
                                                    }
                                                } else if (!_mv_824.has_value) {
                                                    return SLOP_STR("");
                                                }
                                                SLOP_UNREACHABLE();
                                            }
                                        } else {
                                            return expr_infer_elem_from_type(ctx, coll_expr);
                                        }
                                    }
                                }
                                default: {
                                    return expr_infer_elem_from_type(ctx, coll_expr);
                                }
                            }
                        } else if (!_mv_820.has_value) {
                            return SLOP_STR("");
                        }
                        SLOP_UNREACHABLE();
                    }
                }
            }
            default: {
                return expr_infer_elem_from_type(ctx, coll_expr);
            }
        }
    }
}

slop_string expr_infer_elem_from_type(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type slop_type = expr_infer_expr_slop_type(ctx, expr);
        if (string_len(slop_type) == 0) {
            return SLOP_STR("");
        } else {
            {
                __auto_type resolved_type = expr_resolve_type_alias(ctx, slop_type);
                if (std_strlib_starts_with(resolved_type, SLOP_STR("(List "))) {
                    {
                        __auto_type elem_len = ((string_len(resolved_type) - 6) - 1);
                        if (elem_len > 0) {
                            return std_strlib_substring(arena, resolved_type, 6, ((int64_t)(SLOP_RANGE(int64_t, elem_len, 1, 0, 0, 0, "(Int 0 ..) at expr.slop:9847:69"))));
                        } else {
                            return SLOP_STR("");
                        }
                    }
                } else if (expr_is_set_type(resolved_type)) {
                    return expr_extract_set_elem_from_slop_type(arena, resolved_type);
                } else if (expr_is_map_type(resolved_type)) {
                    return expr_extract_map_key_from_slop_type(arena, resolved_type);
                } else {
                    return SLOP_STR("");
                }
            }
        }
    }
}

