#include "../runtime/slop_runtime.h"
#include "slop_context.h"

context_TranspileContext* context_context_new(slop_arena* arena);
void context_ctx_reset_for_new_module(context_TranspileContext* ctx, slop_string mod_name);
void context_ctx_emit(context_TranspileContext* ctx, slop_string line);
void context_ctx_emit_header(context_TranspileContext* ctx, slop_string line);
slop_list_string context_ctx_get_output(context_TranspileContext* ctx);
slop_list_string context_ctx_get_header(context_TranspileContext* ctx);
void context_ctx_indent(context_TranspileContext* ctx);
void context_ctx_dedent(context_TranspileContext* ctx);
void context_ctx_fail(context_TranspileContext* ctx, slop_string message);
void context_ctx_warn_fallback(context_TranspileContext* ctx, types_SExpr* expr, slop_string desc);
uint8_t context_fallback_warnings_enabled(void);
void context_print_string_stdout(slop_string s);
void context_print_string_stderr(slop_string s);
void context_ctx_set_file(context_TranspileContext* ctx, slop_string filename);
void context_ctx_add_error(context_TranspileContext* ctx, slop_string message);
void context_ctx_add_error_at(context_TranspileContext* ctx, slop_string message, int64_t line, int64_t col);
uint8_t context_ctx_has_errors(context_TranspileContext* ctx);
slop_list_context_TranspileError context_ctx_get_errors(context_TranspileContext* ctx);
int64_t context_ctx_report_errors(context_TranspileContext* ctx);
void context_ctx_add_warning(context_TranspileContext* ctx, slop_string message);
void context_ctx_add_warning_at(context_TranspileContext* ctx, slop_string message, int64_t line, int64_t col);
uint8_t context_ctx_has_warnings(context_TranspileContext* ctx);
int64_t context_ctx_report_warnings(context_TranspileContext* ctx);
int64_t context_ctx_sexpr_line(types_SExpr* expr);
int64_t context_ctx_sexpr_col(types_SExpr* expr);
int64_t context_ctx_list_first_line(slop_list_types_SExpr_ptr items);
int64_t context_ctx_list_first_col(slop_list_types_SExpr_ptr items);
void context_ctx_push_scope(context_TranspileContext* ctx);
void context_ctx_pop_scope(context_TranspileContext* ctx);
void context_ctx_bind_var(context_TranspileContext* ctx, context_VarEntry entry);
slop_option_context_VarEntry context_lookup_in_scope(context_Scope* scope, slop_string name);
slop_option_context_VarEntry context_ctx_lookup_var(context_TranspileContext* ctx, slop_string name);
slop_option_context_VarEntry context_lookup_var_in_scope_chain(context_Scope* scope, slop_string name);
slop_list_context_VarEntry context_ctx_visible_arena_vars(context_TranspileContext* ctx);
uint8_t context_name_in_list(slop_list_string names, slop_string name);
void context_ctx_register_type(context_TranspileContext* ctx, context_TypeEntry entry);
slop_option_context_TypeEntry context_find_type_entry(context_TranspileContext* ctx, slop_string name, slop_string mod, uint8_t definition);
slop_option_context_TypeEntry context_ctx_find_type_binding(context_TranspileContext* ctx, slop_string name, slop_string mod);
slop_option_context_TypeEntry context_ctx_find_own_type(context_TranspileContext* ctx, slop_string name);
slop_option_string context_ctx_c_name_home(context_TranspileContext* ctx, slop_string c_name);
uint8_t context_ctx_module_defines_types(context_TranspileContext* ctx, slop_string mod);
slop_option_context_TypeEntry context_ctx_lookup_type_in_module(context_TranspileContext* ctx, slop_string name, slop_string mod);
context_TypeLookup context_ctx_resolve_type(context_TranspileContext* ctx, slop_string name);
uint8_t context_type_entries_have_c_name(slop_list_context_TypeEntry entries, slop_string c_name);
slop_option_context_TypeEntry context_ctx_resolve_type_at(context_TranspileContext* ctx, slop_string name, types_SExpr* at);
slop_option_context_TypeEntry context_ctx_lookup_type(context_TranspileContext* ctx, slop_string name);
uint8_t context_ctx_type_name_exists(context_TranspileContext* ctx, slop_string name);
void context_ctx_report_type_ambiguity(context_TranspileContext* ctx, slop_string name, slop_list_context_TypeEntry candidates, types_SExpr* at);
uint8_t context_list_has_string(slop_list_string items, slop_string s);
void context_ctx_set_pos(context_TranspileContext* ctx, types_SExpr* expr);
void context_ctx_register_func(context_TranspileContext* ctx, context_FuncEntry entry);
slop_string context_ctx_current_module_name(context_TranspileContext* ctx);
slop_option_context_FuncEntry context_ctx_lookup_func(context_TranspileContext* ctx, slop_string name);
slop_option_context_FuncEntry context_ctx_lookup_func_in_module(context_TranspileContext* ctx, slop_string name, slop_string mod);
slop_option_context_FuncEntry context_ctx_find_import_entry(context_TranspileContext* ctx, slop_string name, slop_string mod);
void context_ctx_register_field_type(context_TranspileContext* ctx, slop_string type_name, slop_string field_name, slop_string c_type, slop_string slop_type, uint8_t is_pointer);
slop_option_string context_ctx_lookup_field_type(context_TranspileContext* ctx, slop_string type_name, slop_string field_name);
slop_option_string context_ctx_lookup_field_slop_type(context_TranspileContext* ctx, slop_string type_name, slop_string field_name);
slop_option_string context_ctx_lookup_field_type_for_slop(context_TranspileContext* ctx, slop_string slop_name, slop_string field_name);
slop_option_string context_ctx_lookup_field_slop_type_for_slop(context_TranspileContext* ctx, slop_string slop_name, slop_string field_name);
slop_option_string context_ctx_lookup_field_type_by_index(context_TranspileContext* ctx, slop_string type_name, int64_t index);
slop_option_string context_ctx_lookup_field_slop_type_by_index(context_TranspileContext* ctx, slop_string type_name, int64_t index);
slop_list_context_FieldEntry context_ctx_get_fields_for_type(context_TranspileContext* ctx, slop_string type_name);
void context_ctx_mark_pointer_var(context_TranspileContext* ctx, slop_string name);
uint8_t context_ctx_is_pointer_var(context_TranspileContext* ctx, slop_string name);
void context_ctx_set_module(context_TranspileContext* ctx, slop_option_string name);
slop_option_string context_ctx_get_module(context_TranspileContext* ctx);
void context_ctx_set_prefixing(context_TranspileContext* ctx, uint8_t enabled);
uint8_t context_ctx_prefixing_enabled(context_TranspileContext* ctx);
slop_string context_ctx_prefix_type(context_TranspileContext* ctx, slop_string type_name);
void context_ctx_add_module_package(context_TranspileContext* ctx, slop_string mod_name, slop_string package);
slop_option_string context_ctx_module_package(context_TranspileContext* ctx, slop_string mod_name);
slop_list_ctype_ModulePackage context_ctx_get_module_packages(context_TranspileContext* ctx);
slop_string context_ctx_module_c_prefix(context_TranspileContext* ctx, slop_string mod_name);
slop_string context_ctx_type_id(context_TranspileContext* ctx, slop_string c_type);
uint8_t context_ctx_is_package_type(context_TranspileContext* ctx, slop_string c_type);
void context_ctx_add_include(context_TranspileContext* ctx, slop_string header);
slop_list_string context_ctx_get_includes(context_TranspileContext* ctx);
void context_ctx_mark_type_emitted(context_TranspileContext* ctx, slop_string type_name);
uint8_t context_ctx_is_type_emitted(context_TranspileContext* ctx, slop_string type_name);
void context_ctx_register_enum_variant(context_TranspileContext* ctx, slop_string variant_name, slop_string enum_name);
void context_ctx_register_enum_variant_in(context_TranspileContext* ctx, slop_string variant_name, slop_string enum_name, slop_string owner);
uint8_t context_variants_have_enum(slop_list_context_EnumVariant variants, slop_string enum_name);
slop_list_context_EnumVariant context_enum_variant_candidates(context_TranspileContext* ctx, slop_string variant_name);
uint8_t context_module_imports_type_c_name(context_TranspileContext* ctx, slop_string c_name, slop_string mod);
slop_list_context_EnumVariant context_select_variants(context_TranspileContext* ctx, slop_list_context_EnumVariant candidates, slop_string mod, context_VariantScope scope);
context_VariantLookup context_first_variant_type(slop_list_context_EnumVariant variants);
slop_string context_variant_type_slop_name(context_TranspileContext* ctx, context_EnumVariant v);
void context_report_variant_ambiguity(context_TranspileContext* ctx, slop_string variant_name, slop_list_context_EnumVariant candidates, uint8_t imported, types_SExpr* at);
context_VariantLookup context_resolve_visible_variant(context_TranspileContext* ctx, slop_string variant_name, types_SExpr* at);
slop_option_string context_ctx_resolve_any_enum_variant(context_TranspileContext* ctx, slop_string variant_name, types_SExpr* at);
slop_option_string context_ctx_resolve_enum_variant_at(context_TranspileContext* ctx, slop_string variant_name, types_SExpr* at);
slop_option_string context_ctx_lookup_enum_variant(context_TranspileContext* ctx, slop_string variant_name);
uint8_t context_ctx_enum_variant_known(context_TranspileContext* ctx, slop_string variant_name);
slop_option_string context_ctx_resolve_enum_variant_for(context_TranspileContext* ctx, slop_string variant_name, slop_string scrut_c_type, types_SExpr* at);
slop_option_string context_ctx_resolve_enum_variant_expecting(context_TranspileContext* ctx, slop_string variant_name, slop_string expected_c_type, types_SExpr* at);
slop_option_string context_ctx_resolve_callable_variant(context_TranspileContext* ctx, slop_string name, types_SExpr* at);
void context_ctx_register_union_variant(context_TranspileContext* ctx, slop_string variant_name, slop_string union_name, slop_string c_variant_name, slop_string slop_type, slop_string c_type);
slop_list_context_UnionVariantEntry context_ctx_get_union_variants(context_TranspileContext* ctx, slop_string union_name);
void context_ctx_register_result_type(context_TranspileContext* ctx, slop_string ok_type, slop_string err_type, slop_string c_name);
uint8_t context_ctx_has_result_type(context_TranspileContext* ctx, slop_string c_name);
slop_string context_ctx_result_slot_c_type(context_TranspileContext* ctx, slop_string c_name, uint8_t is_ok);
slop_list_context_ResultType context_ctx_get_result_types(context_TranspileContext* ctx);
void context_ctx_set_current_result_type(context_TranspileContext* ctx, slop_string result_type);
slop_option_string context_ctx_get_current_result_type(context_TranspileContext* ctx);
void context_ctx_clear_current_result_type(context_TranspileContext* ctx);
void context_ctx_set_current_return_type(context_TranspileContext* ctx, slop_string c_type);
slop_option_string context_ctx_get_current_return_type(context_TranspileContext* ctx);
void context_ctx_clear_current_return_type(context_TranspileContext* ctx);
void context_ctx_set_current_return_slop_type(context_TranspileContext* ctx, slop_string slop_type);
slop_string context_ctx_get_current_return_slop_type(context_TranspileContext* ctx);
slop_option_types_RangeBounds context_ctx_range_bounds_of(context_TranspileContext* ctx, slop_string slop_type);
slop_option_types_RangeBounds context_sized_int_bounds(slop_string name);
uint8_t context_range_impossible_name(slop_string name);
slop_string context_ctx_range_safe_text(context_TranspileContext* ctx, slop_string s);
slop_string context_ctx_range_where(context_TranspileContext* ctx, slop_string slop_type, types_RangeBounds bounds, int64_t line, int64_t col);
slop_string context_ctx_range_wrap(context_TranspileContext* ctx, slop_string code, slop_string c_type, slop_string slop_type, slop_string context, types_SExpr* value_expr);
void context_ctx_set_capture_retval(context_TranspileContext* ctx, uint8_t enabled);
uint8_t context_ctx_is_capture_retval(context_TranspileContext* ctx);
void context_ctx_set_const_value(context_TranspileContext* ctx, uint8_t enabled);
uint8_t context_ctx_in_const_value(context_TranspileContext* ctx);
void context_ctx_set_post_exit(context_TranspileContext* ctx, uint8_t enabled);
uint8_t context_ctx_is_post_exit(context_TranspileContext* ctx);
void context_ctx_restore_post_exit(context_TranspileContext* ctx, uint8_t enabled, uint8_t used);
uint8_t context_ctx_post_exit_used(context_TranspileContext* ctx);
void context_ctx_push_open_arena(context_TranspileContext* ctx, slop_string c_name);
void context_ctx_pop_open_arena(context_TranspileContext* ctx);
slop_list_string context_ctx_take_open_arenas(context_TranspileContext* ctx);
void context_ctx_restore_open_arenas(context_TranspileContext* ctx, slop_list_string saved);
slop_string context_ctx_unique_arena_local(context_TranspileContext* ctx, slop_string base);
void context_ctx_enter_loop(context_TranspileContext* ctx);
slop_string context_ctx_exit_loop(context_TranspileContext* ctx);
void context_ctx_emit_loop_end(context_TranspileContext* ctx, slop_string after_loop);
void context_ctx_enter_switch(context_TranspileContext* ctx);
void context_ctx_exit_switch(context_TranspileContext* ctx);
slop_string context_ctx_loop_exit(context_TranspileContext* ctx, slop_string op);
slop_string context_ctx_open_arena_frees(context_TranspileContext* ctx);
slop_string context_ctx_exit_code(context_TranspileContext* ctx, slop_string code);
void context_ctx_emit_return(context_TranspileContext* ctx, slop_string code);
void context_ctx_register_option_type(context_TranspileContext* ctx, slop_string inner_type, slop_string c_name);
uint8_t context_ctx_has_option_type(context_TranspileContext* ctx, slop_string c_name);
slop_list_context_OptionType context_ctx_get_option_types(context_TranspileContext* ctx);
void context_ctx_register_list_type(context_TranspileContext* ctx, slop_string elem_type, slop_string c_name);
uint8_t context_ctx_has_list_type(context_TranspileContext* ctx, slop_string c_name);
slop_list_context_ListType context_ctx_get_list_types(context_TranspileContext* ctx);
void context_ctx_register_chan_type(context_TranspileContext* ctx, slop_string elem_type, slop_string c_name);
uint8_t context_ctx_has_chan_type(context_TranspileContext* ctx, slop_string c_name);
slop_list_context_ChanType context_ctx_get_chan_types(context_TranspileContext* ctx);
void context_ctx_register_thread_type(context_TranspileContext* ctx, slop_string result_type, slop_string c_name);
uint8_t context_ctx_has_thread_type(context_TranspileContext* ctx, slop_string c_name);
slop_list_context_ThreadType context_ctx_get_thread_types(context_TranspileContext* ctx);
void context_ctx_register_result_type_alias(context_TranspileContext* ctx, slop_string alias_name, slop_string c_name);
slop_string context_alias_key_for_definition(context_TranspileContext* ctx, slop_string name);
slop_option_string context_find_result_type_alias(context_TranspileContext* ctx, slop_string key);
uint8_t context_type_candidates_have_alias(context_TranspileContext* ctx, slop_list_context_TypeEntry candidates, uint8_t result_alias);
slop_option_string context_ctx_lookup_result_type_alias(context_TranspileContext* ctx, slop_string alias_name);
void context_ctx_add_c_name_alias(context_TranspileContext* ctx, context_FuncCNameAlias alias);
slop_list_context_FuncCNameAlias context_ctx_get_c_name_aliases(context_TranspileContext* ctx);
slop_string context_extract_fn_c_name(slop_arena* arena, slop_list_types_SExpr_ptr items, slop_string default_name);
slop_string context_ctx_str(context_TranspileContext* ctx, slop_string a, slop_string b);
slop_string context_ctx_str3(context_TranspileContext* ctx, slop_string a, slop_string b, slop_string c);
slop_string context_ctx_str4(context_TranspileContext* ctx, slop_string a, slop_string b, slop_string c, slop_string d);
slop_string context_ctx_str5(context_TranspileContext* ctx, slop_string a, slop_string b, slop_string c, slop_string d, slop_string e);
uint8_t context_cond_paren_wrapped(slop_string s);
slop_string context_ctx_strip_cond_parens(context_TranspileContext* ctx, slop_string s);
void context_ctx_add_import(context_TranspileContext* ctx, slop_string mod_name);
slop_list_string context_ctx_get_imports(context_TranspileContext* ctx);
void context_ctx_register_inline_record(context_TranspileContext* ctx, slop_string type_name, slop_string field_body);
slop_list_context_InlineRecord context_ctx_get_inline_records(context_TranspileContext* ctx);
slop_string context_simple_hash(slop_arena* arena, slop_string s);
slop_string context_to_c_type_prefixed(context_TranspileContext* ctx, types_SExpr* type_expr);
slop_option_string context_get_array_pointer_type(context_TranspileContext* ctx, types_SExpr* expr);
uint8_t context_ends_with_star(slop_string s);
slop_string context_string_concat_ctx(context_TranspileContext* ctx, slop_string a, slop_string b);
slop_string context_to_c_type_prefixed_compound(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items);
slop_string context_build_fn_args_str_prefixed(context_TranspileContext* ctx, types_SExpr* args_expr);
slop_string context_ctx_gensym(context_TranspileContext* ctx, slop_string prefix);
void context_ctx_register_struct_key_type(context_TranspileContext* ctx, slop_string c_type);
uint8_t context_ctx_has_struct_key_type(context_TranspileContext* ctx, slop_string c_type);
slop_list_string context_ctx_get_struct_key_types(context_TranspileContext* ctx);
slop_option_string context_ctx_lookup_value_key_type(context_TranspileContext* ctx, slop_string c_type);
void context_ctx_register_value_key_type(context_TranspileContext* ctx, slop_string c_type, slop_string slop_type);
void context_ctx_register_type_alias(context_TranspileContext* ctx, slop_string name, slop_string slop_type);
uint8_t context_ctx_is_option_c_type(context_TranspileContext* ctx, slop_string c_type);
slop_option_string context_ctx_lookup_type_alias(context_TranspileContext* ctx, slop_string name);
void context_ctx_register_plain_type_alias(context_TranspileContext* ctx, slop_string name, slop_string slop_type);
slop_option_string context_ctx_lookup_plain_type_alias(context_TranspileContext* ctx, slop_string name);
slop_string context_ctx_resolve_plain_type_alias(context_TranspileContext* ctx, slop_string name);
slop_option_string context_find_type_alias(context_TranspileContext* ctx, slop_string key);
slop_option_string context_find_alias_in(slop_list_context_TypeAliasEntry aliases, slop_string key);
void context_ctx_add_deferred_lambda(context_TranspileContext* ctx, slop_string lambda_code);
slop_list_string context_ctx_get_deferred_lambdas(context_TranspileContext* ctx);
void context_ctx_clear_deferred_lambdas(context_TranspileContext* ctx);
uint8_t context_ctx_has_trampoline(context_TranspileContext* ctx, slop_string fn_c_name);
void context_ctx_add_trampoline(context_TranspileContext* ctx, slop_string fn_c_name);
void context_ctx_set_single_output_mode(context_TranspileContext* ctx, uint8_t enabled);
void context_ctx_set_skip_trampoline_generation(context_TranspileContext* ctx, uint8_t skip);
uint8_t context_ctx_skip_trampoline_generation(context_TranspileContext* ctx);
void context_ctx_set_strict_unknown_symbols(context_TranspileContext* ctx, uint8_t enabled);
uint8_t context_ctx_strict_unknown_symbols(context_TranspileContext* ctx);
void context_ctx_set_current_fn_c_name(context_TranspileContext* ctx, slop_string name);
void context_ctx_clear_current_fn_c_name(context_TranspileContext* ctx);
void context_ctx_set_closure_arena(context_TranspileContext* ctx, slop_string arena_c);
slop_string context_ctx_take_closure_arena(context_TranspileContext* ctx);
void context_ctx_set_last_lambda_info(context_TranspileContext* ctx, uint8_t is_closure, slop_string env_type, slop_string lambda_name);
context_LastLambdaInfo context_ctx_get_last_lambda_info(context_TranspileContext* ctx);
void context_ctx_clear_last_lambda_info(context_TranspileContext* ctx);
void context_ctx_start_function_buffer(context_TranspileContext* ctx);
void context_ctx_stop_function_buffer(context_TranspileContext* ctx);
void context_ctx_flush_function_buffer(context_TranspileContext* ctx);
void context_ctx_register_generic_instantiation(context_TranspileContext* ctx, slop_string fn_name, slop_string type_bindings, slop_string c_name, slop_string module_name);
uint8_t context_ctx_has_generic_instantiation(context_TranspileContext* ctx, slop_string fn_name, slop_string type_bindings);
slop_list_context_GenericFuncInstantiation context_ctx_get_generic_instantiations(context_TranspileContext* ctx);
slop_string context_mangle_generic_fn_name(context_TranspileContext* ctx, slop_string base_c_name, slop_string type_binding);

context_TranspileContext* context_context_new(slop_arena* arena) {
    {
        __auto_type ctx = ((context_TranspileContext*)(({ __auto_type _alloc = (context_TranspileContext*)slop_arena_alloc(arena, sizeof(context_TranspileContext)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        __auto_type initial_scope = ((context_Scope*)(({ __auto_type _alloc = (context_Scope*)slop_arena_alloc(arena, sizeof(context_Scope)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        slop_option_context_Scope_ptr no_parent = (slop_option_context_Scope_ptr){.has_value = false};
        slop_option_string no_module = (slop_option_string){.has_value = false};
        (*initial_scope).vars = ((slop_list_context_VarEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*initial_scope).parent = no_parent;
        (*ctx).arena = arena;
        (*ctx).output = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).header = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).indent = 0;
        (*ctx).scope = initial_scope;
        (*ctx).types = ((slop_list_context_TypeEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).funcs = ((slop_list_context_FuncEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).field_types = ((slop_list_context_FieldEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).pointer_vars = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).current_module = no_module;
        (*ctx).enable_prefixing = 0;
        (*ctx).includes = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).emitted_types = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).enum_variants = ((slop_list_context_EnumVariant){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).union_variants = ((slop_list_context_UnionVariantEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).result_types = ((slop_list_context_ResultType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).current_result_type = (slop_option_string){.has_value = false};
        (*ctx).current_return_c_type = (slop_option_string){.has_value = false};
        (*ctx).current_return_slop_type = SLOP_STR("");
        (*ctx).imported_modules = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).option_types = ((slop_list_context_OptionType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).list_types = ((slop_list_context_ListType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).chan_types = ((slop_list_context_ChanType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).thread_types = ((slop_list_context_ThreadType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).result_type_aliases = ((slop_list_context_ResultTypeAlias){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).inline_records = ((slop_list_context_InlineRecord){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).c_name_aliases = ((slop_list_context_FuncCNameAlias){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).gensym_counter = 0;
        (*ctx).capture_to_retval = 0;
        (*ctx).const_value = 0;
        (*ctx).post_exit = 0;
        (*ctx).post_exit_used = 0;
        (*ctx).open_arenas = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).loop_counter = 0;
        (*ctx).arena_block_counter = 0;
        (*ctx).loop_labels_used = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).struct_key_types = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).value_key_types = ((slop_list_context_ValueKeyType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).type_aliases = ((slop_list_context_TypeAliasEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).plain_type_aliases = ((slop_list_context_TypeAliasEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).current_file = SLOP_STR("");
        (*ctx).errors = ((slop_list_context_TranspileError){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).warnings = ((slop_list_context_TranspileError){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).deferred_lambdas = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).fn_trampolines = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).function_output = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).emit_to_function_buffer = 0;
        (*ctx).last_lambda_is_closure = 0;
        (*ctx).last_lambda_env_type = SLOP_STR("");
        (*ctx).last_lambda_name = SLOP_STR("");
        (*ctx).generic_func_instantiations = ((slop_list_context_GenericFuncInstantiation){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).single_output_mode = 0;
        (*ctx).skip_trampoline_generation = 0;
        (*ctx).strict_unknown_symbols = 0;
        (*ctx).current_fn_c_name = SLOP_STR("");
        (*ctx).closure_arena = SLOP_STR("");
        (*ctx).pos_line = 0;
        (*ctx).pos_col = 0;
        (*ctx).reported_ambiguities = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).module_packages = ((slop_list_ctype_ModulePackage){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("Int"), SLOP_STR("int64_t"), SLOP_STR("int64_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("I8"), SLOP_STR("int8_t"), SLOP_STR("int8_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("I16"), SLOP_STR("int16_t"), SLOP_STR("int16_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("I32"), SLOP_STR("int32_t"), SLOP_STR("int32_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("I64"), SLOP_STR("int64_t"), SLOP_STR("int64_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("U8"), SLOP_STR("uint8_t"), SLOP_STR("uint8_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("U16"), SLOP_STR("uint16_t"), SLOP_STR("uint16_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("U32"), SLOP_STR("uint32_t"), SLOP_STR("uint32_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("U64"), SLOP_STR("uint64_t"), SLOP_STR("uint64_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("ThreadHandle"), SLOP_STR("slop_thread_t"), SLOP_STR("slop_thread_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("Char"), SLOP_STR("char"), SLOP_STR("char"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("Float"), SLOP_STR("double"), SLOP_STR("double"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("F32"), SLOP_STR("float"), SLOP_STR("float"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("F64"), SLOP_STR("double"), SLOP_STR("double"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("Bool"), SLOP_STR("uint8_t"), SLOP_STR("uint8_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("String"), SLOP_STR("slop_string"), SLOP_STR("slop_string"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("Bytes"), SLOP_STR("slop_bytes"), SLOP_STR("slop_bytes"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("Unit"), SLOP_STR("void"), SLOP_STR("void"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("Void"), SLOP_STR("void"), SLOP_STR("void"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("Arena"), SLOP_STR("slop_arena*"), SLOP_STR("slop_arena*"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        context_ctx_register_type(ctx, (context_TypeEntry){SLOP_STR("Milliseconds"), SLOP_STR("int64_t"), SLOP_STR("int64_t"), 0, 0, 0, SLOP_STR(""), SLOP_STR("")});
        return ctx;
    }
}

void context_ctx_reset_for_new_module(context_TranspileContext* ctx, slop_string mod_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type fresh_scope = ((context_Scope*)(({ __auto_type _alloc = (context_Scope*)slop_arena_alloc(arena, sizeof(context_Scope)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        slop_option_context_Scope_ptr no_parent = (slop_option_context_Scope_ptr){.has_value = false};
        (*fresh_scope).vars = ((slop_list_context_VarEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*fresh_scope).parent = no_parent;
        (*ctx).output = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).header = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).indent = 0;
        (*ctx).scope = fresh_scope;
        (*ctx).current_result_type = (slop_option_string){.has_value = false};
        (*ctx).current_return_c_type = (slop_option_string){.has_value = false};
        (*ctx).current_return_slop_type = SLOP_STR("");
        (*ctx).includes = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).emitted_types = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).imported_modules = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).result_types = ((slop_list_context_ResultType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).option_types = ((slop_list_context_OptionType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).list_types = ((slop_list_context_ListType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).chan_types = ((slop_list_context_ChanType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).thread_types = ((slop_list_context_ThreadType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).inline_records = ((slop_list_context_InlineRecord){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).c_name_aliases = ((slop_list_context_FuncCNameAlias){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).struct_key_types = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).value_key_types = ((slop_list_context_ValueKeyType){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).warnings = ((slop_list_context_TranspileError){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).errors = ((slop_list_context_TranspileError){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).deferred_lambdas = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        if (!((*ctx).single_output_mode)) {
            (*ctx).fn_trampolines = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        }
        (*ctx).function_output = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).emit_to_function_buffer = 0;
        (*ctx).generic_func_instantiations = ((slop_list_context_GenericFuncInstantiation){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*ctx).current_module = (slop_option_string){.has_value = 1, .value = mod_name};
        (*ctx).reported_ambiguities = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
    }
}

void context_ctx_emit(context_TranspileContext* ctx, slop_string line) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type indent_level = (*ctx).indent;
        __auto_type to_fn_buffer = (*ctx).emit_to_function_buffer;
        {
            __auto_type indented = line;
            int64_t i = 0;
            while (i < indent_level) {
                indented = string_concat(arena, SLOP_STR("    "), indented);
                i = (i + 1);
            }
            if (to_fn_buffer) {
                (void)(({ __auto_type _lst_p = &((*ctx).function_output); __auto_type _item = (indented); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            } else {
                (void)(({ __auto_type _lst_p = &((*ctx).output); __auto_type _item = (indented); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            }
        }
    }
}

void context_ctx_emit_header(context_TranspileContext* ctx, slop_string line) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).header); __auto_type _item = (line); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

slop_list_string context_ctx_get_output(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).output;
}

slop_list_string context_ctx_get_header(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).header;
}

void context_ctx_indent(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).indent = ((*ctx).indent + 1);
}

void context_ctx_dedent(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE((((*ctx).indent > 0)), "(> (. (deref ctx) indent) 0)");
    (*ctx).indent = ((*ctx).indent - 1);
}

void context_ctx_fail(context_TranspileContext* ctx, slop_string message) {
    slop_eprint(((char*)(SLOP_STR("Transpiler error: ").data)));
    context_print_string_stderr(message);
    slop_eputc(10);
    exit(1);
}

void context_ctx_warn_fallback(context_TranspileContext* ctx, types_SExpr* expr, slop_string desc) {
    if (context_fallback_warnings_enabled()) {
        {
            __auto_type arena = (*ctx).arena;
            __auto_type line = context_ctx_sexpr_line(expr);
            __auto_type col = context_ctx_sexpr_col(expr);
            __auto_type mod_name = context_ctx_get_module(ctx);
            __auto_type expr_head = (((expr == NULL)) ? SLOP_STR("<?>") : ({ __auto_type _mv = (*expr); slop_string _mr = {0}; int _mm = 0; switch (_mv.tag) { case types_SExpr_sym: { __auto_type s = _mv.data.sym; _mr = s.name; _mm = 1; break; } case types_SExpr_str: { __auto_type s = _mv.data.str; _mr = SLOP_STR("<literal>"); _mm = 1; break; } case types_SExpr_num: { __auto_type n = _mv.data.num; _mr = SLOP_STR("<literal>"); _mm = 1; break; } case types_SExpr_lst: { __auto_type l = _mv.data.lst; _mr = ({ __auto_type items = l.items; ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type first = _mv.value; ({ __auto_type _mv = (*first); slop_string _mr = {0}; int _mm = 0; switch (_mv.tag) { case types_SExpr_sym: { __auto_type s = _mv.data.sym; _mr = s.name; _mm = 1; break; } case types_SExpr_str: { __auto_type s = _mv.data.str; _mr = SLOP_STR("<str>"); _mm = 1; break; } case types_SExpr_num: { __auto_type n = _mv.data.num; _mr = SLOP_STR("<num>"); _mm = 1; break; } case types_SExpr_lst: { __auto_type l2 = _mv.data.lst; _mr = SLOP_STR("<list>"); _mm = 1; break; }  } if (!_mm) { SLOP_UNREACHABLE(); } _mr; }); }) : (SLOP_STR("<empty-list>")); }); }); _mm = 1; break; }  } if (!_mm) { SLOP_UNREACHABLE(); } _mr; }));
            slop_eprint(((char*)(SLOP_STR("warning: type inference fallback in ").data)));
            __auto_type _mv_119 = mod_name;
            if (_mv_119.has_value) {
                __auto_type m = _mv_119.value;
                context_print_string_stderr(m);
            } else if (!_mv_119.has_value) {
                slop_eprint(((char*)(SLOP_STR("<unknown>").data)));
            }
            slop_eprint(((char*)(SLOP_STR(" at ").data)));
            context_print_string_stderr(int_to_string(arena, line));
            slop_eputc(58);
            context_print_string_stderr(int_to_string(arena, col));
            slop_eprint(((char*)(SLOP_STR(" (").data)));
            context_print_string_stderr(expr_head);
            slop_eprint(((char*)(SLOP_STR(") for ").data)));
            context_print_string_stderr(desc);
            slop_eputc(10);
        }
    }
}

uint8_t context_fallback_warnings_enabled(void) {
    {
        __auto_type v = getenv(((uint8_t*)(SLOP_STR("SLOP_WARN_FALLBACK").data)));
        return ((v != NULL) && (((int64_t)(v[0])) == 49));
    }
}

void context_print_string_stdout(slop_string s) {
    {
        __auto_type len = ((int64_t)(s.len));
        __auto_type data = s.data;
        int64_t i = 0;
        while (i < len) {
            putchar(((int64_t)(data[i])));
            i = (i + 1);
        }
    }
}

void context_print_string_stderr(slop_string s) {
    {
        __auto_type len = ((int64_t)(s.len));
        __auto_type data = s.data;
        int64_t i = 0;
        while (i < len) {
            slop_eputc(((int64_t)(data[i])));
            i = (i + 1);
        }
    }
}

void context_ctx_set_file(context_TranspileContext* ctx, slop_string filename) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).current_file = filename;
}

void context_ctx_add_error(context_TranspileContext* ctx, slop_string message) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).errors); __auto_type _item = ((context_TranspileError){message, 0, 0}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

void context_ctx_add_error_at(context_TranspileContext* ctx, slop_string message, int64_t line, int64_t col) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type errors = (*ctx).errors;
        __auto_type count = ((int64_t)((errors).len));
        uint8_t seen = 0;
        for (int64_t i = 0; i < count; i++) {
            __auto_type _mv_120 = ({ __auto_type _lst = errors; size_t _idx = (size_t)i; slop_option_context_TranspileError _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_120.has_value) {
                __auto_type e = _mv_120.value;
                if (((e.line == line)) && ((e.col == col)) && (string_eq(e.message, message))) {
                    seen = 1;
                }
            } else if (!_mv_120.has_value) {
            }
        }
        if (!(seen)) {
            (void)(({ __auto_type _lst_p = &((*ctx).errors); __auto_type _item = ((context_TranspileError){message, line, col}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        }
    }
}

uint8_t context_ctx_has_errors(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (((int64_t)(((*ctx).errors).len)) > 0);
}

slop_list_context_TranspileError context_ctx_get_errors(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).errors;
}

int64_t context_ctx_report_errors(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type errors = (*ctx).errors;
        __auto_type count = ((int64_t)((errors).len));
        __auto_type arena = (*ctx).arena;
        __auto_type current_file = (*ctx).current_file;
        int64_t i = 0;
        while (i < count) {
            __auto_type _mv_121 = ({ __auto_type _lst = errors; size_t _idx = (size_t)i; slop_option_context_TranspileError _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_121.has_value) {
                __auto_type err = _mv_121.value;
                ((void)(({ __auto_type line = err.line; __auto_type col = err.col; ({ (void)((((string_len(current_file) > 0)) ? ({ context_print_string_stderr(current_file); }) : ({ slop_eprint(((char*)(SLOP_STR("<unknown>").data))); }))); slop_eputc(58); context_print_string_stderr(int_to_string(arena, line)); slop_eputc(58); context_print_string_stderr(int_to_string(arena, col)); slop_eprint(((char*)(SLOP_STR(": error: ").data))); context_print_string_stderr(err.message); slop_eputc(10); }); })));
            } else if (!_mv_121.has_value) {
            }
            i = (i + 1);
        }
        return ((int64_t)(count));
    }
}

void context_ctx_add_warning(context_TranspileContext* ctx, slop_string message) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).warnings); __auto_type _item = ((context_TranspileError){message, 0, 0}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

void context_ctx_add_warning_at(context_TranspileContext* ctx, slop_string message, int64_t line, int64_t col) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).warnings); __auto_type _item = ((context_TranspileError){message, line, col}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

uint8_t context_ctx_has_warnings(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (((int64_t)(((*ctx).warnings).len)) > 0);
}

int64_t context_ctx_report_warnings(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type warns = (*ctx).warnings;
        __auto_type count = ((int64_t)((warns).len));
        __auto_type arena = (*ctx).arena;
        __auto_type current_file = (*ctx).current_file;
        int64_t i = 0;
        while (i < count) {
            __auto_type _mv_122 = ({ __auto_type _lst = warns; size_t _idx = (size_t)i; slop_option_context_TranspileError _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_122.has_value) {
                __auto_type err = _mv_122.value;
                ((void)(({ __auto_type line = err.line; __auto_type col = err.col; ({ (void)((((string_len(current_file) > 0)) ? ({ context_print_string_stderr(current_file); }) : ({ slop_eprint(((char*)(SLOP_STR("<unknown>").data))); }))); slop_eputc(58); context_print_string_stderr(int_to_string(arena, line)); slop_eputc(58); context_print_string_stderr(int_to_string(arena, col)); slop_eprint(((char*)(SLOP_STR(": warning: ").data))); context_print_string_stderr(err.message); slop_eputc(10); }); })));
            } else if (!_mv_122.has_value) {
            }
            i = (i + 1);
        }
        return ((int64_t)(count));
    }
}

int64_t context_ctx_sexpr_line(types_SExpr* expr) {
    if (expr == NULL) {
        return 0;
    } else {
        __auto_type _mv_123 = (*expr);
        switch (_mv_123.tag) {
            case types_SExpr_sym:
            {
                __auto_type s = _mv_123.data.sym;
                return ((int64_t)(s.line));
            }
            case types_SExpr_str:
            {
                __auto_type s = _mv_123.data.str;
                return ((int64_t)(s.line));
            }
            case types_SExpr_num:
            {
                __auto_type n = _mv_123.data.num;
                return ((int64_t)(n.line));
            }
            case types_SExpr_lst:
            {
                __auto_type l = _mv_123.data.lst;
                return ((int64_t)(l.line));
            }
        }
        SLOP_UNREACHABLE();
    }
}

int64_t context_ctx_sexpr_col(types_SExpr* expr) {
    if (expr == NULL) {
        return 0;
    } else {
        __auto_type _mv_124 = (*expr);
        switch (_mv_124.tag) {
            case types_SExpr_sym:
            {
                __auto_type s = _mv_124.data.sym;
                return ((int64_t)(s.col));
            }
            case types_SExpr_str:
            {
                __auto_type s = _mv_124.data.str;
                return ((int64_t)(s.col));
            }
            case types_SExpr_num:
            {
                __auto_type n = _mv_124.data.num;
                return ((int64_t)(n.col));
            }
            case types_SExpr_lst:
            {
                __auto_type l = _mv_124.data.lst;
                return ((int64_t)(l.col));
            }
        }
        SLOP_UNREACHABLE();
    }
}

int64_t context_ctx_list_first_line(slop_list_types_SExpr_ptr items) {
    __auto_type _mv_125 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_125.has_value) {
        __auto_type first_expr = _mv_125.value;
        return context_ctx_sexpr_line(first_expr);
    } else if (!_mv_125.has_value) {
        return 0;
    }
    SLOP_UNREACHABLE();
}

int64_t context_ctx_list_first_col(slop_list_types_SExpr_ptr items) {
    __auto_type _mv_126 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_126.has_value) {
        __auto_type first_expr = _mv_126.value;
        return context_ctx_sexpr_col(first_expr);
    } else if (!_mv_126.has_value) {
        return 0;
    }
    SLOP_UNREACHABLE();
}

void context_ctx_push_scope(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type new_scope = ((context_Scope*)(({ __auto_type _alloc = (context_Scope*)slop_arena_alloc(arena, sizeof(context_Scope)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        __auto_type current = (*ctx).scope;
        slop_option_context_Scope_ptr parent_opt = (slop_option_context_Scope_ptr){.has_value = 1, .value = current};
        (*new_scope).vars = ((slop_list_context_VarEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        (*new_scope).parent = parent_opt;
        (*ctx).scope = new_scope;
    }
}

void context_ctx_pop_scope(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_127 = (*(*ctx).scope).parent;
    if (_mv_127.has_value) {
        __auto_type parent_scope = _mv_127.value;
        (*ctx).scope = parent_scope;
    } else if (!_mv_127.has_value) {
    }
}

void context_ctx_bind_var(context_TranspileContext* ctx, context_VarEntry entry) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type scope = (*ctx).scope;
        (void)(({ __auto_type _lst_p = &((*scope).vars); __auto_type _item = (entry); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        if (entry.is_pointer) {
            (void)(({ __auto_type _lst_p = &((*ctx).pointer_vars); __auto_type _item = (entry.name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        }
    }
}

slop_option_context_VarEntry context_lookup_in_scope(context_Scope* scope, slop_string name) {
    if (scope == NULL) {
        return (slop_option_context_VarEntry){.has_value = false};
    } else {
        {
            __auto_type len = ((int64_t)(((*scope).vars).len));
            int64_t i = 0;
            slop_option_context_VarEntry result = (slop_option_context_VarEntry){.has_value = false};
            while ((i < len) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
                __auto_type _mv_128 = ({ __auto_type _lst = (*scope).vars; size_t _idx = (size_t)i; slop_option_context_VarEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_128.has_value) {
                    __auto_type entry = _mv_128.value;
                    if (string_eq(entry.name, name)) {
                        result = (slop_option_context_VarEntry){.has_value = 1, .value = entry};
                    }
                } else if (!_mv_128.has_value) {
                }
                i = (i + 1);
            }
            return result;
        }
    }
}

slop_option_context_VarEntry context_ctx_lookup_var(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return context_lookup_var_in_scope_chain((*ctx).scope, name);
}

slop_option_context_VarEntry context_lookup_var_in_scope_chain(context_Scope* scope, slop_string name) {
    if (scope == NULL) {
        return (slop_option_context_VarEntry){.has_value = false};
    } else {
        {
            __auto_type result = context_lookup_in_scope(scope, name);
            __auto_type _mv_129 = result;
            if (_mv_129.has_value) {
                __auto_type _ = _mv_129.value;
                return result;
            } else if (!_mv_129.has_value) {
                __auto_type _mv_130 = (*scope).parent;
                if (_mv_130.has_value) {
                    __auto_type parent_scope = _mv_130.value;
                    return context_lookup_var_in_scope_chain(parent_scope, name);
                } else if (!_mv_130.has_value) {
                    return (slop_option_context_VarEntry){.has_value = false};
                }
                SLOP_UNREACHABLE();
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_list_context_VarEntry context_ctx_visible_arena_vars(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type found = ((slop_list_context_VarEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type seen = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type scope = (*ctx).scope;
        uint8_t done = 0;
        while (!(done)) {
            if (scope == NULL) {
                done = 1;
            } else {
                {
                    __auto_type vars = (*scope).vars;
                    int64_t i = 0;
                    while (i < ((int64_t)((vars).len))) {
                        __auto_type _mv_131 = ({ __auto_type _lst = vars; size_t _idx = (size_t)i; slop_option_context_VarEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_131.has_value) {
                            __auto_type entry = _mv_131.value;
                            if (!(context_name_in_list(seen, entry.name))) {
                                ({ __auto_type _lst_p = &(seen); __auto_type _item = (entry.name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                if (string_eq(entry.c_type, SLOP_STR("slop_arena*"))) {
                                    ({ __auto_type _lst_p = &(found); __auto_type _item = (entry); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                }
                            }
                        } else if (!_mv_131.has_value) {
                        }
                        i = (i + 1);
                    }
                    __auto_type _mv_132 = (*scope).parent;
                    if (_mv_132.has_value) {
                        __auto_type parent_scope = _mv_132.value;
                        scope = parent_scope;
                    } else if (!_mv_132.has_value) {
                        done = 1;
                    }
                }
            }
        }
        return found;
    }
}

uint8_t context_name_in_list(slop_list_string names, slop_string name) {
    {
        uint8_t found = 0;
        int64_t i = 0;
        while ((i < ((int64_t)((names).len))) && !(found)) {
            __auto_type _mv_133 = ({ __auto_type _lst = names; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_133.has_value) {
                __auto_type n = _mv_133.value;
                if (string_eq(n, name)) {
                    found = 1;
                }
            } else if (!_mv_133.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

void context_ctx_register_type(context_TranspileContext* ctx, context_TypeEntry entry) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).types); __auto_type _item = (entry); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

slop_option_context_TypeEntry context_find_type_entry(context_TranspileContext* ctx, slop_string name, slop_string mod, uint8_t definition) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).types;
        int64_t i = (((int64_t)(((int64_t)((types).len)))) - 1);
        slop_option_context_TypeEntry result = (slop_option_context_TypeEntry){.has_value = false};
        while ((i >= 0) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
            __auto_type _mv_134 = ({ __auto_type _lst = types; size_t _idx = (size_t)((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at context.slop:1015:49"))); slop_option_context_TypeEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_134.has_value) {
                __auto_type entry = _mv_134.value;
                if ((string_eq(entry.name, name)) && (string_eq(entry.owner_module, mod)) && (((string_len(entry.imported_from) == 0) == definition))) {
                    result = (slop_option_context_TypeEntry){.has_value = 1, .value = entry};
                }
            } else if (!_mv_134.has_value) {
            }
            i = (i - 1);
        }
        return result;
    }
}

slop_option_context_TypeEntry context_ctx_find_type_binding(context_TranspileContext* ctx, slop_string name, slop_string mod) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_135 = context_find_type_entry(ctx, name, mod, 1);
    if (_mv_135.has_value) {
        __auto_type entry = _mv_135.value;
        return (slop_option_context_TypeEntry){.has_value = 1, .value = entry};
    } else if (!_mv_135.has_value) {
        return context_find_type_entry(ctx, name, mod, 0);
    }
    SLOP_UNREACHABLE();
}

slop_option_context_TypeEntry context_ctx_find_own_type(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return context_find_type_entry(ctx, name, context_ctx_current_module_name(ctx), 1);
}

slop_option_string context_ctx_c_name_home(context_TranspileContext* ctx, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).types;
        int64_t i = (((int64_t)(((int64_t)((types).len)))) - 1);
        slop_option_string result = (slop_option_string){.has_value = false};
        while ((i >= 0) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
            __auto_type _mv_136 = ({ __auto_type _lst = types; size_t _idx = (size_t)((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at context.slop:1050:49"))); slop_option_context_TypeEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_136.has_value) {
                __auto_type entry = _mv_136.value;
                if (string_eq(entry.c_name, c_name)) {
                    result = (slop_option_string){.has_value = 1, .value = (((string_len(entry.imported_from) == 0)) ? entry.owner_module : entry.imported_from)};
                }
            } else if (!_mv_136.has_value) {
            }
            i = (i - 1);
        }
        return result;
    }
}

uint8_t context_ctx_module_defines_types(context_TranspileContext* ctx, slop_string mod) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_137 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_context_TypeEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_137.has_value) {
                __auto_type entry = _mv_137.value;
                if (string_eq(entry.owner_module, mod) && (string_len(entry.imported_from) == 0)) {
                    found = 1;
                }
            } else if (!_mv_137.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_option_context_TypeEntry context_ctx_lookup_type_in_module(context_TranspileContext* ctx, slop_string name, slop_string mod) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_138 = context_ctx_find_type_binding(ctx, name, mod);
    if (_mv_138.has_value) {
        __auto_type entry = _mv_138.value;
        return (slop_option_context_TypeEntry){.has_value = 1, .value = entry};
    } else if (!_mv_138.has_value) {
        return context_find_type_entry(ctx, name, SLOP_STR(""), 1);
    }
    SLOP_UNREACHABLE();
}

context_TypeLookup context_ctx_resolve_type(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type cur = context_ctx_current_module_name(ctx);
        __auto_type _mv_139 = context_ctx_lookup_type_in_module(ctx, name, cur);
        if (_mv_139.has_value) {
            __auto_type entry = _mv_139.value;
            return ((context_TypeLookup){ .tag = context_TypeLookup_type_found, .data.type_found = entry });
        } else if (!_mv_139.has_value) {
            {
                __auto_type arena = (*ctx).arena;
                __auto_type types = (*ctx).types;
                __auto_type candidates = ((slop_list_context_TypeEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                int64_t i = (((int64_t)(((int64_t)((types).len)))) - 1);
                while (i >= 0) {
                    __auto_type _mv_140 = ({ __auto_type _lst = types; size_t _idx = (size_t)((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at context.slop:1103:55"))); slop_option_context_TypeEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_140.has_value) {
                        __auto_type entry = _mv_140.value;
                        if ((string_eq(entry.name, name)) && ((string_len(entry.imported_from) == 0)) && ((string_len(entry.owner_module) > 0)) && (!(string_eq(entry.owner_module, cur))) && (!(context_type_entries_have_c_name(candidates, entry.c_name)))) {
                            ({ __auto_type _lst_p = &(candidates); __auto_type _item = (entry); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        }
                    } else if (!_mv_140.has_value) {
                    }
                    i = (i - 1);
                }
                if (((int64_t)((candidates).len)) == 0) {
                    return ((context_TypeLookup){ .tag = context_TypeLookup_type_missing });
                } else if (((int64_t)((candidates).len)) == 1) {
                    __auto_type _mv_141 = ({ __auto_type _lst = candidates; size_t _idx = (size_t)0; slop_option_context_TypeEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_141.has_value) {
                        __auto_type only = _mv_141.value;
                        return ((context_TypeLookup){ .tag = context_TypeLookup_type_found, .data.type_found = only });
                    } else if (!_mv_141.has_value) {
                        return ((context_TypeLookup){ .tag = context_TypeLookup_type_missing });
                    }
                    SLOP_UNREACHABLE();
                } else {
                    return ((context_TypeLookup){ .tag = context_TypeLookup_type_ambiguous, .data.type_ambiguous = candidates });
                }
            }
        }
        SLOP_UNREACHABLE();
    }
}

uint8_t context_type_entries_have_c_name(slop_list_context_TypeEntry entries, slop_string c_name) {
    {
        __auto_type len = ((int64_t)((entries).len));
        uint8_t found = 0;
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_142 = ({ __auto_type _lst = entries; size_t _idx = (size_t)i; slop_option_context_TypeEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_142.has_value) {
                __auto_type e = _mv_142.value;
                if (string_eq(e.c_name, c_name)) {
                    found = 1;
                }
            } else if (!_mv_142.has_value) {
            }
        }
        return found;
    }
}

slop_option_context_TypeEntry context_ctx_resolve_type_at(context_TranspileContext* ctx, slop_string name, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_143 = context_ctx_resolve_type(ctx, name);
    switch (_mv_143.tag) {
        case context_TypeLookup_type_found:
        {
            __auto_type entry = _mv_143.data.type_found;
            return (slop_option_context_TypeEntry){.has_value = 1, .value = entry};
        }
        case context_TypeLookup_type_missing:
        {
            return (slop_option_context_TypeEntry){.has_value = false};
        }
        case context_TypeLookup_type_ambiguous:
        {
            __auto_type candidates = _mv_143.data.type_ambiguous;
            context_ctx_report_type_ambiguity(ctx, name, candidates, at);
            return (slop_option_context_TypeEntry){.has_value = false};
        }
    }
    SLOP_UNREACHABLE();
}

slop_option_context_TypeEntry context_ctx_lookup_type(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return context_ctx_resolve_type_at(ctx, name, NULL);
}

uint8_t context_ctx_type_name_exists(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_144 = context_ctx_resolve_type(ctx, name);
    switch (_mv_144.tag) {
        case context_TypeLookup_type_missing:
        {
            return 0;
        }
        default: {
            return 1;
        }
    }
}

void context_ctx_report_type_ambiguity(context_TranspileContext* ctx, slop_string name, slop_list_context_TypeEntry candidates, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (!(context_list_has_string((*ctx).reported_ambiguities, name))) {
        {
            __auto_type arena = (*ctx).arena;
            __auto_type line = (((at == NULL)) ? 0 : context_ctx_sexpr_line(at));
            __auto_type col = (((at == NULL)) ? 0 : context_ctx_sexpr_col(at));
            __auto_type parts = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
            __auto_type count = ((int64_t)((candidates).len));
            (void)(({ __auto_type _lst_p = &((*ctx).reported_ambiguities); __auto_type _item = (name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("type '")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("' is defined in modules ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            for (int64_t i = 0; i < count; i++) {
                __auto_type _mv_145 = ({ __auto_type _lst = candidates; size_t _idx = (size_t)((count - 1) - i); slop_option_context_TypeEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_145.has_value) {
                    __auto_type e = _mv_145.value;
                    if (i > 0) {
                        ({ __auto_type _lst_p = &(parts); __auto_type _item = ((((i == (count - 1))) ? SLOP_STR(" and ") : SLOP_STR(", "))); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    }
                    ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("'")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    ({ __auto_type _lst_p = &(parts); __auto_type _item = (e.owner_module); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("'")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                } else if (!_mv_145.has_value) {
                }
            }
            (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(" - import it from the one you mean")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
            context_ctx_add_error_at(ctx, std_strlib_string_build(arena, parts), (((line > 0)) ? line : (*ctx).pos_line), (((line > 0)) ? col : (*ctx).pos_col));
        }
    }
}

uint8_t context_list_has_string(slop_list_string items, slop_string s) {
    {
        __auto_type len = ((int64_t)((items).len));
        uint8_t found = 0;
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_146 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_146.has_value) {
                __auto_type x = _mv_146.value;
                if (string_eq(x, s)) {
                    found = 1;
                }
            } else if (!_mv_146.has_value) {
            }
        }
        return found;
    }
}

void context_ctx_set_pos(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type line = context_ctx_sexpr_line(expr);
        if (line > 0) {
            (*ctx).pos_line = line;
            (*ctx).pos_col = context_ctx_sexpr_col(expr);
        }
    }
}

void context_ctx_register_func(context_TranspileContext* ctx, context_FuncEntry entry) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).funcs); __auto_type _item = (entry); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

slop_string context_ctx_current_module_name(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_147 = (*ctx).current_module;
    if (_mv_147.has_value) {
        __auto_type mod_name = _mv_147.value;
        return mod_name;
    } else if (!_mv_147.has_value) {
        return SLOP_STR("");
    }
    SLOP_UNREACHABLE();
}

slop_option_context_FuncEntry context_ctx_lookup_func(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return context_ctx_lookup_func_in_module(ctx, name, context_ctx_current_module_name(ctx));
}

slop_option_context_FuncEntry context_ctx_lookup_func_in_module(context_TranspileContext* ctx, slop_string name, slop_string mod) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type funcs = (*ctx).funcs;
        __auto_type len = ((int64_t)((funcs).len));
        int64_t i = (len - 1);
        __auto_type skip_c_name = (*ctx).current_fn_c_name;
        __auto_type has_skip = (string_len(skip_c_name) > 0);
        slop_option_context_FuncEntry result = (slop_option_context_FuncEntry){.has_value = false};
        slop_option_context_FuncEntry self_entry = (slop_option_context_FuncEntry){.has_value = false};
        while ((i >= 0) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
            __auto_type _mv_148 = ({ __auto_type _lst = funcs; size_t _idx = (size_t)i; slop_option_context_FuncEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_148.has_value) {
                __auto_type entry = _mv_148.value;
                if ((string_eq(entry.name, name)) && (string_eq(entry.owner_module, mod)) && ((string_len(entry.imported_from) == 0))) {
                    if (has_skip && string_eq(entry.c_name, skip_c_name)) {
                        self_entry = (slop_option_context_FuncEntry){.has_value = 1, .value = entry};
                    } else {
                        result = (slop_option_context_FuncEntry){.has_value = 1, .value = entry};
                    }
                }
            } else if (!_mv_148.has_value) {
            }
            i = (i - 1);
        }
        __auto_type _mv_149 = result;
        if (_mv_149.has_value) {
            __auto_type _ = _mv_149.value;
            return result;
        } else if (!_mv_149.has_value) {
            __auto_type _mv_150 = self_entry;
            if (_mv_150.has_value) {
                __auto_type _ = _mv_150.value;
                return self_entry;
            } else if (!_mv_150.has_value) {
                return context_ctx_find_import_entry(ctx, name, mod);
            }
            SLOP_UNREACHABLE();
        }
        SLOP_UNREACHABLE();
    }
}

slop_option_context_FuncEntry context_ctx_find_import_entry(context_TranspileContext* ctx, slop_string name, slop_string mod) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type funcs = (*ctx).funcs;
        __auto_type len = ((int64_t)((funcs).len));
        int64_t i = (len - 1);
        slop_option_context_FuncEntry result = (slop_option_context_FuncEntry){.has_value = false};
        while ((i >= 0) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
            __auto_type _mv_151 = ({ __auto_type _lst = funcs; size_t _idx = (size_t)i; slop_option_context_FuncEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_151.has_value) {
                __auto_type entry = _mv_151.value;
                if ((string_eq(entry.name, name)) && (string_eq(entry.owner_module, mod)) && ((string_len(entry.imported_from) > 0))) {
                    result = (slop_option_context_FuncEntry){.has_value = 1, .value = entry};
                }
            } else if (!_mv_151.has_value) {
            }
            i = (i - 1);
        }
        return result;
    }
}

void context_ctx_register_field_type(context_TranspileContext* ctx, slop_string type_name, slop_string field_name, slop_string c_type, slop_string slop_type, uint8_t is_pointer) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).field_types); __auto_type _item = ((context_FieldEntry){type_name, field_name, c_type, slop_type, is_pointer}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

slop_option_string context_ctx_lookup_field_type(context_TranspileContext* ctx, slop_string type_name, slop_string field_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type fields = (*ctx).field_types;
        __auto_type len = ((int64_t)((fields).len));
        int64_t i = 0;
        slop_option_string result = (slop_option_string){.has_value = false};
        while ((i < len) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
            __auto_type _mv_152 = ({ __auto_type _lst = fields; size_t _idx = (size_t)i; slop_option_context_FieldEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_152.has_value) {
                __auto_type entry = _mv_152.value;
                if (string_eq(entry.type_name, type_name) && string_eq(entry.field_name, field_name)) {
                    result = (slop_option_string){.has_value = 1, .value = entry.c_type};
                }
            } else if (!_mv_152.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

slop_option_string context_ctx_lookup_field_slop_type(context_TranspileContext* ctx, slop_string type_name, slop_string field_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type fields = (*ctx).field_types;
        __auto_type len = ((int64_t)((fields).len));
        int64_t i = 0;
        slop_option_string result = (slop_option_string){.has_value = false};
        while ((i < len) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
            __auto_type _mv_153 = ({ __auto_type _lst = fields; size_t _idx = (size_t)i; slop_option_context_FieldEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_153.has_value) {
                __auto_type entry = _mv_153.value;
                if (string_eq(entry.type_name, type_name) && string_eq(entry.field_name, field_name)) {
                    result = (slop_option_string){.has_value = 1, .value = entry.slop_type};
                }
            } else if (!_mv_153.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

slop_option_string context_ctx_lookup_field_type_for_slop(context_TranspileContext* ctx, slop_string slop_name, slop_string field_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_154 = context_ctx_lookup_type(ctx, slop_name);
    if (_mv_154.has_value) {
        __auto_type entry = _mv_154.value;
        return context_ctx_lookup_field_type(ctx, entry.c_name, field_name);
    } else if (!_mv_154.has_value) {
        return (slop_option_string){.has_value = false};
    }
    SLOP_UNREACHABLE();
}

slop_option_string context_ctx_lookup_field_slop_type_for_slop(context_TranspileContext* ctx, slop_string slop_name, slop_string field_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_155 = context_ctx_lookup_type(ctx, slop_name);
    if (_mv_155.has_value) {
        __auto_type entry = _mv_155.value;
        return context_ctx_lookup_field_slop_type(ctx, entry.c_name, field_name);
    } else if (!_mv_155.has_value) {
        return (slop_option_string){.has_value = false};
    }
    SLOP_UNREACHABLE();
}

slop_option_string context_ctx_lookup_field_type_by_index(context_TranspileContext* ctx, slop_string type_name, int64_t index) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((index >= 0)), "(>= index 0)");
    {
        __auto_type fields = (*ctx).field_types;
        __auto_type len = ((int64_t)((fields).len));
        int64_t field_idx = 0;
        int64_t i = 0;
        slop_option_string result = (slop_option_string){.has_value = false};
        while ((i < len) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
            __auto_type _mv_156 = ({ __auto_type _lst = fields; size_t _idx = (size_t)i; slop_option_context_FieldEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_156.has_value) {
                __auto_type entry = _mv_156.value;
                if (string_eq(entry.type_name, type_name)) {
                    if (field_idx == index) {
                        result = (slop_option_string){.has_value = 1, .value = entry.c_type};
                    } else {
                        field_idx = (field_idx + 1);
                    }
                }
            } else if (!_mv_156.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

slop_option_string context_ctx_lookup_field_slop_type_by_index(context_TranspileContext* ctx, slop_string type_name, int64_t index) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((index >= 0)), "(>= index 0)");
    {
        __auto_type fields = (*ctx).field_types;
        __auto_type len = ((int64_t)((fields).len));
        int64_t field_idx = 0;
        int64_t i = 0;
        slop_option_string result = (slop_option_string){.has_value = false};
        while ((i < len) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
            __auto_type _mv_157 = ({ __auto_type _lst = fields; size_t _idx = (size_t)i; slop_option_context_FieldEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_157.has_value) {
                __auto_type entry = _mv_157.value;
                if (string_eq(entry.type_name, type_name)) {
                    if (field_idx == index) {
                        result = (slop_option_string){.has_value = 1, .value = entry.slop_type};
                    } else {
                        field_idx = (field_idx + 1);
                    }
                }
            } else if (!_mv_157.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

slop_list_context_FieldEntry context_ctx_get_fields_for_type(context_TranspileContext* ctx, slop_string type_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type all_fields = (*ctx).field_types;
        __auto_type result = ((slop_list_context_FieldEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type len = ((int64_t)((all_fields).len));
        int64_t i = 0;
        while (i < len) {
            __auto_type _mv_158 = ({ __auto_type _lst = all_fields; size_t _idx = (size_t)i; slop_option_context_FieldEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_158.has_value) {
                __auto_type entry = _mv_158.value;
                if (string_eq(entry.type_name, type_name)) {
                    ({ __auto_type _lst_p = &(result); __auto_type _item = (entry); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                }
            } else if (!_mv_158.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

void context_ctx_mark_pointer_var(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).pointer_vars); __auto_type _item = (name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

uint8_t context_ctx_is_pointer_var(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type vars = (*ctx).pointer_vars;
        __auto_type len = ((int64_t)((vars).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_159 = ({ __auto_type _lst = vars; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_159.has_value) {
                __auto_type v = _mv_159.value;
                if (string_eq(v, name)) {
                    found = 1;
                }
            } else if (!_mv_159.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

void context_ctx_set_module(context_TranspileContext* ctx, slop_option_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).current_module = name;
}

slop_option_string context_ctx_get_module(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).current_module;
}

void context_ctx_set_prefixing(context_TranspileContext* ctx, uint8_t enabled) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).enable_prefixing = enabled;
}

uint8_t context_ctx_prefixing_enabled(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).enable_prefixing;
}

slop_string context_ctx_prefix_type(context_TranspileContext* ctx, slop_string type_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (context_ctx_prefixing_enabled(ctx)) {
        __auto_type _mv_160 = context_ctx_get_module(ctx);
        if (_mv_160.has_value) {
            __auto_type mod_name = _mv_160.value;
            return context_ctx_str3(ctx, context_ctx_module_c_prefix(ctx, mod_name), SLOP_STR("_"), type_name);
        } else if (!_mv_160.has_value) {
            return type_name;
        }
        SLOP_UNREACHABLE();
    } else {
        return type_name;
    }
}

void context_ctx_add_module_package(context_TranspileContext* ctx, slop_string mod_name, slop_string package) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).module_packages); __auto_type _item = ((ctype_ModulePackage){mod_name, package}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

slop_option_string context_ctx_module_package(context_TranspileContext* ctx, slop_string mod_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type entries = (*ctx).module_packages;
        __auto_type len = ((int64_t)((entries).len));
        int64_t i = 0;
        slop_option_string found = (slop_option_string){.has_value = false};
        while (i < len) {
            __auto_type _mv_161 = ({ __auto_type _lst = entries; size_t _idx = (size_t)i; slop_option_ctype_ModulePackage _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_161.has_value) {
                __auto_type entry = _mv_161.value;
                if (string_eq(entry.module_name, mod_name)) {
                    found = (slop_option_string){.has_value = 1, .value = entry.package};
                    i = len;
                }
            } else if (!_mv_161.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_list_ctype_ModulePackage context_ctx_get_module_packages(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).module_packages;
}

slop_string context_ctx_module_c_prefix(context_TranspileContext* ctx, slop_string mod_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return ctype_module_c_prefix((*ctx).arena, (*ctx).module_packages, mod_name);
}

slop_string context_ctx_type_id(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return ctype_type_to_identifier((*ctx).arena, c_type, (*ctx).module_packages);
}

uint8_t context_ctx_is_package_type(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return ctype_is_package_qualified((*ctx).arena, (*ctx).module_packages, c_type);
}

void context_ctx_add_include(context_TranspileContext* ctx, slop_string header) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)(((*ctx).includes).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_162 = ({ __auto_type _lst = (*ctx).includes; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_162.has_value) {
                __auto_type h = _mv_162.value;
                if (string_eq(h, header)) {
                    found = 1;
                }
            } else if (!_mv_162.has_value) {
            }
            i = (i + 1);
        }
        if (!(found)) {
            (void)(({ __auto_type _lst_p = &((*ctx).includes); __auto_type _item = (header); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        }
    }
}

slop_list_string context_ctx_get_includes(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).includes;
}

void context_ctx_mark_type_emitted(context_TranspileContext* ctx, slop_string type_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).emitted_types); __auto_type _item = (type_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

uint8_t context_ctx_is_type_emitted(context_TranspileContext* ctx, slop_string type_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).emitted_types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_163 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_163.has_value) {
                __auto_type t = _mv_163.value;
                if (string_eq(t, type_name)) {
                    found = 1;
                }
            } else if (!_mv_163.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

void context_ctx_register_enum_variant(context_TranspileContext* ctx, slop_string variant_name, slop_string enum_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    context_ctx_register_enum_variant_in(ctx, variant_name, enum_name, context_ctx_current_module_name(ctx));
}

void context_ctx_register_enum_variant_in(context_TranspileContext* ctx, slop_string variant_name, slop_string enum_name, slop_string owner) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).enum_variants); __auto_type _item = ((context_EnumVariant){variant_name, enum_name, owner}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

uint8_t context_variants_have_enum(slop_list_context_EnumVariant variants, slop_string enum_name) {
    {
        __auto_type len = ((int64_t)((variants).len));
        uint8_t found = 0;
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_164 = ({ __auto_type _lst = variants; size_t _idx = (size_t)i; slop_option_context_EnumVariant _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_164.has_value) {
                __auto_type v = _mv_164.value;
                if (string_eq(v.enum_name, enum_name)) {
                    found = 1;
                }
            } else if (!_mv_164.has_value) {
            }
        }
        return found;
    }
}

slop_list_context_EnumVariant context_enum_variant_candidates(context_TranspileContext* ctx, slop_string variant_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type variants = (*ctx).enum_variants;
        __auto_type len = ((int64_t)((variants).len));
        __auto_type result = ((slop_list_context_EnumVariant){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_165 = ({ __auto_type _lst = variants; size_t _idx = (size_t)i; slop_option_context_EnumVariant _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_165.has_value) {
                __auto_type v = _mv_165.value;
                if (string_eq(v.variant_name, variant_name) && !(context_variants_have_enum(result, v.enum_name))) {
                    ({ __auto_type _lst_p = &(result); __auto_type _item = (v); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                }
            } else if (!_mv_165.has_value) {
            }
        }
        return result;
    }
}

uint8_t context_module_imports_type_c_name(context_TranspileContext* ctx, slop_string c_name, slop_string mod) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).types;
        __auto_type len = ((int64_t)((types).len));
        uint8_t found = 0;
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_166 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_context_TypeEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_166.has_value) {
                __auto_type t = _mv_166.value;
                if ((string_eq(t.owner_module, mod)) && ((string_len(t.imported_from) > 0)) && (string_eq(t.c_name, c_name))) {
                    found = 1;
                }
            } else if (!_mv_166.has_value) {
            }
        }
        return found;
    }
}

slop_list_context_EnumVariant context_select_variants(context_TranspileContext* ctx, slop_list_context_EnumVariant candidates, slop_string mod, context_VariantScope scope) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((candidates).len));
        __auto_type result = ((slop_list_context_EnumVariant){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_167 = ({ __auto_type _lst = candidates; size_t _idx = (size_t)i; slop_option_context_EnumVariant _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_167.has_value) {
                __auto_type v = _mv_167.value;
                {
                    __auto_type owner = v.owner_module;
                    __auto_type keep = ({ __auto_type _mv = scope; int _mi = (_mv == context_VariantScope_scope_own) ? 1 : (_mv == context_VariantScope_scope_imported) ? 2 : (_mv == context_VariantScope_scope_builtin) ? 3 : 0; if (!_mi) { SLOP_UNREACHABLE(); } _mi == 1 ? (string_eq(owner, mod)) : _mi == 2 ? ((!(string_eq(owner, mod)) && context_module_imports_type_c_name(ctx, v.enum_name, mod))) : ((string_len(owner) == 0)); });
                    if (keep) {
                        ({ __auto_type _lst_p = &(result); __auto_type _item = (v); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    }
                }
            } else if (!_mv_167.has_value) {
            }
        }
        return result;
    }
}

context_VariantLookup context_first_variant_type(slop_list_context_EnumVariant variants) {
    __auto_type _mv_168 = ({ __auto_type _lst = variants; size_t _idx = (size_t)0; slop_option_context_EnumVariant _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_168.has_value) {
        __auto_type v = _mv_168.value;
        return ((context_VariantLookup){ .tag = context_VariantLookup_variant_found, .data.variant_found = v.enum_name });
    } else if (!_mv_168.has_value) {
        return ((context_VariantLookup){ .tag = context_VariantLookup_variant_missing });
    }
    SLOP_UNREACHABLE();
}

slop_string context_variant_type_slop_name(context_TranspileContext* ctx, context_EnumVariant v) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).types;
        __auto_type len = ((int64_t)((types).len));
        __auto_type name = v.enum_name;
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_169 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_context_TypeEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_169.has_value) {
                __auto_type t = _mv_169.value;
                if ((string_eq(t.c_name, v.enum_name)) && (string_eq(t.owner_module, v.owner_module)) && ((string_len(t.imported_from) == 0))) {
                    name = t.name;
                }
            } else if (!_mv_169.has_value) {
            }
        }
        return name;
    }
}

void context_report_variant_ambiguity(context_TranspileContext* ctx, slop_string variant_name, slop_list_context_EnumVariant candidates, uint8_t imported, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type key = std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 2 * sizeof(slop_string)), .len = 2, .cap = 2, .arena = arena }; _ll.data[0] = SLOP_STR("variant "); _ll.data[1] = variant_name; _ll; }));
        if (!(context_list_has_string((*ctx).reported_ambiguities, key))) {
            {
                __auto_type line = (((at == NULL)) ? 0 : context_ctx_sexpr_line(at));
                __auto_type col = (((at == NULL)) ? 0 : context_ctx_sexpr_col(at));
                __auto_type parts = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                __auto_type count = ((int64_t)((candidates).len));
                (void)(({ __auto_type _lst_p = &((*ctx).reported_ambiguities); __auto_type _item = (key); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("variant '")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (variant_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (((imported) ? SLOP_STR("' is ambiguous: imported from both ") : SLOP_STR("' belongs to types in modules "))); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                for (int64_t i = 0; i < count; i++) {
                    __auto_type _mv_170 = ({ __auto_type _lst = candidates; size_t _idx = (size_t)i; slop_option_context_EnumVariant _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_170.has_value) {
                        __auto_type v = _mv_170.value;
                        if (i > 0) {
                            ({ __auto_type _lst_p = &(parts); __auto_type _item = ((((i == (count - 1))) ? SLOP_STR(" and ") : SLOP_STR(", "))); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        }
                        ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("'")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        ({ __auto_type _lst_p = &(parts); __auto_type _item = (v.owner_module); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("' (")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        ({ __auto_type _lst_p = &(parts); __auto_type _item = (context_variant_type_slop_name(ctx, v)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        ({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(")")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    } else if (!_mv_170.has_value) {
                    }
                }
                if (!(imported)) {
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(" - import the type you mean")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                }
                context_ctx_add_error_at(ctx, std_strlib_string_build(arena, parts), (((line > 0)) ? line : (*ctx).pos_line), (((line > 0)) ? col : (*ctx).pos_col));
            }
        }
    }
}

context_VariantLookup context_resolve_visible_variant(context_TranspileContext* ctx, slop_string variant_name, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type candidates = context_enum_variant_candidates(ctx, variant_name);
        __auto_type cur = context_ctx_current_module_name(ctx);
        __auto_type own = context_select_variants(ctx, candidates, cur, context_VariantScope_scope_own);
        if (((int64_t)((own).len)) > 0) {
            return context_first_variant_type(own);
        } else {
            {
                __auto_type imported = context_select_variants(ctx, candidates, cur, context_VariantScope_scope_imported);
                if (((int64_t)((imported).len)) == 1) {
                    return context_first_variant_type(imported);
                } else if (((int64_t)((imported).len)) > 1) {
                    context_report_variant_ambiguity(ctx, variant_name, imported, 1, at);
                    return ((context_VariantLookup){ .tag = context_VariantLookup_variant_ambiguous });
                } else {
                    return context_first_variant_type(context_select_variants(ctx, candidates, cur, context_VariantScope_scope_builtin));
                }
            }
        }
    }
}

slop_option_string context_ctx_resolve_any_enum_variant(context_TranspileContext* ctx, slop_string variant_name, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type candidates = context_enum_variant_candidates(ctx, variant_name);
        __auto_type count = ((int64_t)((candidates).len));
        if (count == 1) {
            __auto_type _mv_171 = ({ __auto_type _lst = candidates; size_t _idx = (size_t)0; slop_option_context_EnumVariant _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_171.has_value) {
                __auto_type v = _mv_171.value;
                return (slop_option_string){.has_value = 1, .value = v.enum_name};
            } else if (!_mv_171.has_value) {
                return (slop_option_string){.has_value = false};
            }
            SLOP_UNREACHABLE();
        } else if (count > 1) {
            context_report_variant_ambiguity(ctx, variant_name, candidates, 0, at);
            return (slop_option_string){.has_value = false};
        } else {
            return (slop_option_string){.has_value = false};
        }
    }
}

slop_option_string context_ctx_resolve_enum_variant_at(context_TranspileContext* ctx, slop_string variant_name, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_172 = context_resolve_visible_variant(ctx, variant_name, at);
    switch (_mv_172.tag) {
        case context_VariantLookup_variant_found:
        {
            __auto_type enum_name = _mv_172.data.variant_found;
            return (slop_option_string){.has_value = 1, .value = enum_name};
        }
        case context_VariantLookup_variant_ambiguous:
        {
            return (slop_option_string){.has_value = false};
        }
        case context_VariantLookup_variant_missing:
        {
            return context_ctx_resolve_any_enum_variant(ctx, variant_name, at);
        }
    }
    SLOP_UNREACHABLE();
}

slop_option_string context_ctx_lookup_enum_variant(context_TranspileContext* ctx, slop_string variant_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return context_ctx_resolve_enum_variant_at(ctx, variant_name, NULL);
}

uint8_t context_ctx_enum_variant_known(context_TranspileContext* ctx, slop_string variant_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (((int64_t)((context_enum_variant_candidates(ctx, variant_name)).len)) > 0);
}

slop_option_string context_ctx_resolve_enum_variant_for(context_TranspileContext* ctx, slop_string variant_name, slop_string scrut_c_type, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type scrut = ((context_ends_with_star(scrut_c_type)) ? std_strlib_substring(arena, scrut_c_type, 0, ((int64_t)(SLOP_RANGE(int64_t, (string_len(scrut_c_type) - 1), 1, 0, 0, 0, "(Int 0 ..) at context.slop:1790:69")))) : scrut_c_type);
        __auto_type candidates = context_enum_variant_candidates(ctx, variant_name);
        if (context_variants_have_enum(candidates, scrut)) {
            return (slop_option_string){.has_value = 1, .value = scrut};
        } else {
            return context_ctx_resolve_enum_variant_at(ctx, variant_name, at);
        }
    }
}

slop_option_string context_ctx_resolve_enum_variant_expecting(context_TranspileContext* ctx, slop_string variant_name, slop_string expected_c_type, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_173 = context_resolve_visible_variant(ctx, variant_name, at);
    switch (_mv_173.tag) {
        case context_VariantLookup_variant_found:
        {
            __auto_type enum_name = _mv_173.data.variant_found;
            return (slop_option_string){.has_value = 1, .value = enum_name};
        }
        case context_VariantLookup_variant_ambiguous:
        {
            return (slop_option_string){.has_value = false};
        }
        case context_VariantLookup_variant_missing:
        {
            {
                __auto_type arena = (*ctx).arena;
                __auto_type expected = ((context_ends_with_star(expected_c_type)) ? std_strlib_substring(arena, expected_c_type, 0, ((int64_t)(SLOP_RANGE(int64_t, (string_len(expected_c_type) - 1), 1, 0, 0, 0, "(Int 0 ..) at context.slop:1812:79")))) : expected_c_type);
                if (context_variants_have_enum(context_enum_variant_candidates(ctx, variant_name), expected)) {
                    return (slop_option_string){.has_value = 1, .value = expected};
                } else {
                    return context_ctx_resolve_any_enum_variant(ctx, variant_name, at);
                }
            }
        }
    }
    SLOP_UNREACHABLE();
}

slop_option_string context_ctx_resolve_callable_variant(context_TranspileContext* ctx, slop_string name, types_SExpr* at) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_174 = context_resolve_visible_variant(ctx, name, at);
    switch (_mv_174.tag) {
        case context_VariantLookup_variant_found:
        {
            __auto_type enum_name = _mv_174.data.variant_found;
            return (slop_option_string){.has_value = 1, .value = enum_name};
        }
        case context_VariantLookup_variant_ambiguous:
        {
            return (slop_option_string){.has_value = false};
        }
        case context_VariantLookup_variant_missing:
        {
            __auto_type _mv_175 = context_ctx_lookup_func(ctx, name);
            if (_mv_175.has_value) {
                __auto_type _ = _mv_175.value;
                return (slop_option_string){.has_value = false};
            } else if (!_mv_175.has_value) {
                return context_ctx_resolve_any_enum_variant(ctx, name, at);
            }
            SLOP_UNREACHABLE();
        }
    }
    SLOP_UNREACHABLE();
}

void context_ctx_register_union_variant(context_TranspileContext* ctx, slop_string variant_name, slop_string union_name, slop_string c_variant_name, slop_string slop_type, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).union_variants); __auto_type _item = ((context_UnionVariantEntry){variant_name, union_name, c_variant_name, slop_type, c_type}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

slop_list_context_UnionVariantEntry context_ctx_get_union_variants(context_TranspileContext* ctx, slop_string union_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type all_variants = (*ctx).union_variants;
        __auto_type result = ((slop_list_context_UnionVariantEntry){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type len = ((int64_t)((all_variants).len));
        int64_t i = 0;
        while (i < len) {
            __auto_type _mv_176 = ({ __auto_type _lst = all_variants; size_t _idx = (size_t)i; slop_option_context_UnionVariantEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_176.has_value) {
                __auto_type entry = _mv_176.value;
                if (string_eq(entry.union_name, union_name)) {
                    ({ __auto_type _lst_p = &(result); __auto_type _item = (entry); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                }
            } else if (!_mv_176.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

void context_ctx_register_result_type(context_TranspileContext* ctx, slop_string ok_type, slop_string err_type, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (!(context_ctx_has_result_type(ctx, c_name))) {
        (void)(({ __auto_type _lst_p = &((*ctx).result_types); __auto_type _item = ((context_ResultType){ok_type, err_type, c_name}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
    }
}

uint8_t context_ctx_has_result_type(context_TranspileContext* ctx, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).result_types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_177 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_context_ResultType _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_177.has_value) {
                __auto_type entry = _mv_177.value;
                if (string_eq(entry.c_name, c_name)) {
                    found = 1;
                }
            } else if (!_mv_177.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_string context_ctx_result_slot_c_type(context_TranspileContext* ctx, slop_string c_name, uint8_t is_ok) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).result_types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        __auto_type slot = SLOP_STR("");
        while ((i < len) && string_eq(slot, SLOP_STR(""))) {
            __auto_type _mv_178 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_context_ResultType _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_178.has_value) {
                __auto_type entry = _mv_178.value;
                if (string_eq(entry.c_name, c_name)) {
                    slot = ((is_ok) ? entry.ok_type : entry.err_type);
                }
            } else if (!_mv_178.has_value) {
            }
            i = (i + 1);
        }
        return slot;
    }
}

slop_list_context_ResultType context_ctx_get_result_types(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).result_types;
}

void context_ctx_set_current_result_type(context_TranspileContext* ctx, slop_string result_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        slop_option_string opt = (slop_option_string){.has_value = 1, .value = result_type};
        (*ctx).current_result_type = opt;
    }
}

slop_option_string context_ctx_get_current_result_type(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).current_result_type;
}

void context_ctx_clear_current_result_type(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).current_result_type = (slop_option_string){.has_value = false};
}

void context_ctx_set_current_return_type(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        slop_option_string opt = (slop_option_string){.has_value = 1, .value = c_type};
        (*ctx).current_return_c_type = opt;
    }
}

slop_option_string context_ctx_get_current_return_type(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).current_return_c_type;
}

void context_ctx_clear_current_return_type(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).current_return_c_type = (slop_option_string){.has_value = false};
}

void context_ctx_set_current_return_slop_type(context_TranspileContext* ctx, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).current_return_slop_type = slop_type;
}

slop_string context_ctx_get_current_return_slop_type(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).current_return_slop_type;
}

slop_option_types_RangeBounds context_ctx_range_bounds_of(context_TranspileContext* ctx, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type cur = slop_type;
        int64_t steps = 0;
        slop_option_types_RangeBounds result = (slop_option_types_RangeBounds){.has_value = false};
        uint8_t done = 0;
        while (!(done) && (steps < 16)) {
            if (string_len(cur) == 0) {
                done = 1;
            } else if (context_range_impossible_name(cur)) {
                done = 1;
            } else if (std_strlib_starts_with(cur, SLOP_STR("(")) && !(std_strlib_starts_with(cur, SLOP_STR("(Int ")))) {
                done = 1;
            } else if (std_strlib_starts_with(cur, SLOP_STR("("))) {
                __auto_type _mv_179 = parser_parse(arena, cur);
                if (_mv_179.is_ok) {
                    __auto_type forms = _mv_179.data.ok;
                    __auto_type _mv_180 = ({ __auto_type _lst = forms; size_t _idx = (size_t)0; struct { bool has_value; __typeof__(_lst.data[0]) value; } _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_180.has_value) {
                        __auto_type form = _mv_180.value;
                        result = types_int_range_expr_bounds(form);
                    } else if (!_mv_180.has_value) {
                    }
                } else if (!_mv_179.is_ok) {
                    __auto_type _ = _mv_179.data.err;
                }
                done = 1;
            } else {
                __auto_type _mv_181 = context_ctx_lookup_type_alias(ctx, cur);
                if (_mv_181.has_value) {
                    __auto_type def = _mv_181.value;
                    cur = def;
                    steps = (steps + 1);
                } else if (!_mv_181.has_value) {
                    done = 1;
                }
            }
        }
        return result;
    }
}

slop_option_types_RangeBounds context_sized_int_bounds(slop_string name) {
    if (string_eq(name, SLOP_STR("U8"))) {
        return (slop_option_types_RangeBounds){.has_value = 1, .value = (types_RangeBounds){1, 1, 0, 255}};
    } else if (string_eq(name, SLOP_STR("U16"))) {
        return (slop_option_types_RangeBounds){.has_value = 1, .value = (types_RangeBounds){1, 1, 0, 65535}};
    } else if (string_eq(name, SLOP_STR("U32"))) {
        return (slop_option_types_RangeBounds){.has_value = 1, .value = (types_RangeBounds){1, 1, 0, 4294967295}};
    } else if (string_eq(name, SLOP_STR("I8"))) {
        return (slop_option_types_RangeBounds){.has_value = 1, .value = (types_RangeBounds){1, 1, -128, 127}};
    } else if (string_eq(name, SLOP_STR("I16"))) {
        return (slop_option_types_RangeBounds){.has_value = 1, .value = (types_RangeBounds){1, 1, -32768, 32767}};
    } else if (string_eq(name, SLOP_STR("I32"))) {
        return (slop_option_types_RangeBounds){.has_value = 1, .value = (types_RangeBounds){1, 1, -2147483648, 2147483647}};
    } else {
        return (slop_option_types_RangeBounds){.has_value = false};
    }
}

uint8_t context_range_impossible_name(slop_string name) {
    return ((string_eq(name, SLOP_STR("Int"))) || (string_eq(name, SLOP_STR("String"))) || (string_eq(name, SLOP_STR("Bool"))) || (string_eq(name, SLOP_STR("Float"))) || (string_eq(name, SLOP_STR("Unit"))) || (string_eq(name, SLOP_STR("Arena"))) || (string_eq(name, SLOP_STR("U8"))) || (string_eq(name, SLOP_STR("U16"))) || (string_eq(name, SLOP_STR("U32"))) || (string_eq(name, SLOP_STR("U64"))) || (string_eq(name, SLOP_STR("I8"))) || (string_eq(name, SLOP_STR("I16"))) || (string_eq(name, SLOP_STR("I32"))) || (string_eq(name, SLOP_STR("I64"))) || (string_eq(name, SLOP_STR("F32"))) || (string_eq(name, SLOP_STR("F64"))) || (string_eq(name, SLOP_STR("Char"))) || (string_eq(name, SLOP_STR("T"))));
}

slop_string context_ctx_range_safe_text(context_TranspileContext* ctx, slop_string s) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)(string_len(s)));
        __auto_type buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, (len + 1)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        for (int64_t i = 0; i < len; i++) {
            {
                __auto_type c = ((int64_t)(s.data[i]));
                buf[i] = ((uint8_t)((((((c == 34)) || ((c == 92)) || ((c < 32)))) ? 95 : c)));
            }
        }
        return (slop_string){.len = ((uint64_t)(len)), .data = buf};
    }
}

slop_string context_ctx_range_where(context_TranspileContext* ctx, slop_string slop_type, types_RangeBounds bounds, int64_t line, int64_t col) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type range_text = types_range_to_string(arena, bounds);
        __auto_type label = ((std_strlib_starts_with(slop_type, SLOP_STR("("))) ? range_text : std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = slop_type; _ll.data[1] = SLOP_STR(" "); _ll.data[2] = range_text; _ll; })));
        __auto_type file = (*ctx).current_file;
        __auto_type file_len = ((int64_t)(string_len(file)));
        int64_t base_start = 0;
        for (int64_t i = 0; i < file_len; i++) {
            if (((int64_t)(file.data[i])) == 47) {
                base_start = (i + 1);
            }
        }
        {
            __auto_type base = std_strlib_substring(arena, file, SLOP_RANGE(int64_t, base_start, 1, 0, 0, 0, "(Int 0 ..) at context.slop:2072:41"), SLOP_RANGE(int64_t, (file_len - base_start), 1, 0, 0, 0, "(Int 0 ..) at context.slop:2072:52"));
            if (line > 0) {
                return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 7 * sizeof(slop_string)), .len = 7, .cap = 7, .arena = arena }; _ll.data[0] = label; _ll.data[1] = SLOP_STR(" at "); _ll.data[2] = context_ctx_range_safe_text(ctx, base); _ll.data[3] = SLOP_STR(":"); _ll.data[4] = int_to_string(arena, line); _ll.data[5] = SLOP_STR(":"); _ll.data[6] = int_to_string(arena, col); _ll; }));
            } else {
                return label;
            }
        }
    }
}

slop_string context_ctx_range_wrap(context_TranspileContext* ctx, slop_string code, slop_string c_type, slop_string slop_type, slop_string context, types_SExpr* value_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((value_expr != NULL)), "(!= value-expr nil)");
    __auto_type _mv_182 = context_ctx_range_bounds_of(ctx, slop_type);
    if (!_mv_182.has_value) {
        return code;
    } else if (_mv_182.has_value) {
        __auto_type bounds = _mv_182.value;
        {
            __auto_type arena = (*ctx).arena;
            __auto_type line = context_ctx_sexpr_line(value_expr);
            __auto_type col = context_ctx_sexpr_col(value_expr);
            __auto_type proved = ({ __auto_type _mv = ctype_get_node_resolved_type(value_expr); _mv.has_value ? ({ __auto_type t = _mv.value; ({ __auto_type _mv = types_resolved_type_range(t); _mv.has_value ? ({ __auto_type value_range = _mv.value; types_range_subsumes(bounds, value_range); }) : (({ __auto_type _mv = context_sized_int_bounds((*t).name); _mv.has_value ? ({ __auto_type width_range = _mv.value; types_range_subsumes(bounds, width_range); }) : (0); })); }); }) : (0); });
            __auto_type _mv_183 = (*value_expr);
            switch (_mv_183.tag) {
                case types_SExpr_num:
                {
                    __auto_type n = _mv_183.data.num;
                    if (n.is_float) {
                        return code;
                    } else if (types_range_contains(bounds, n.int_value)) {
                        return code;
                    } else {
                        context_ctx_add_error_at(ctx, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = context; _ll.data[1] = ((string_eq(context, SLOP_STR(""))) ? SLOP_STR("") : SLOP_STR(": ")); _ll.data[2] = int_to_string(arena, ((int64_t)(n.int_value))); _ll.data[3] = SLOP_STR(" is outside "); _ll.data[4] = context_ctx_range_where(ctx, slop_type, bounds, 0, 0); _ll; })), line, col);
                        return code;
                    }
                }
                default: {
                    if (proved) {
                        return code;
                    } else {
                        return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 15 * sizeof(slop_string)), .len = 15, .cap = 15, .arena = arena }; _ll.data[0] = SLOP_STR("SLOP_RANGE("); _ll.data[1] = ((string_eq(c_type, SLOP_STR(""))) ? SLOP_STR("int64_t") : c_type); _ll.data[2] = SLOP_STR(", "); _ll.data[3] = code; _ll.data[4] = SLOP_STR(", "); _ll.data[5] = ((bounds.has_min) ? SLOP_STR("1") : SLOP_STR("0")); _ll.data[6] = SLOP_STR(", "); _ll.data[7] = ((bounds.has_max) ? SLOP_STR("1") : SLOP_STR("0")); _ll.data[8] = SLOP_STR(", "); _ll.data[9] = ((bounds.has_min) ? int_to_string(arena, ((int64_t)(bounds.min_val))) : SLOP_STR("0")); _ll.data[10] = SLOP_STR(", "); _ll.data[11] = ((bounds.has_max) ? int_to_string(arena, ((int64_t)(bounds.max_val))) : SLOP_STR("0")); _ll.data[12] = SLOP_STR(", \""); _ll.data[13] = context_ctx_range_where(ctx, slop_type, bounds, line, col); _ll.data[14] = SLOP_STR("\")"); _ll; }));
                    }
                }
            }
        }
    }
    SLOP_UNREACHABLE();
}

void context_ctx_set_capture_retval(context_TranspileContext* ctx, uint8_t enabled) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).capture_to_retval = enabled;
}

uint8_t context_ctx_is_capture_retval(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).capture_to_retval;
}

void context_ctx_set_const_value(context_TranspileContext* ctx, uint8_t enabled) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).const_value = enabled;
}

uint8_t context_ctx_in_const_value(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).const_value;
}

void context_ctx_set_post_exit(context_TranspileContext* ctx, uint8_t enabled) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).post_exit = enabled;
    if (enabled) {
        (*ctx).post_exit_used = 0;
    }
}

uint8_t context_ctx_is_post_exit(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).post_exit;
}

void context_ctx_restore_post_exit(context_TranspileContext* ctx, uint8_t enabled, uint8_t used) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).post_exit = enabled;
    (*ctx).post_exit_used = used;
}

uint8_t context_ctx_post_exit_used(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).post_exit_used;
}

void context_ctx_push_open_arena(context_TranspileContext* ctx, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).open_arenas); __auto_type _item = (c_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

void context_ctx_pop_open_arena(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_184 = ({ __auto_type _lst_p = &((*ctx).open_arenas); slop_option_string _r = {0}; if (_lst_p->len > 0) { _lst_p->len--; _r.has_value = true; _r.value = _lst_p->data[_lst_p->len]; } _r; });
    if (_mv_184.has_value) {
        __auto_type _ = _mv_184.value;
    } else if (!_mv_184.has_value) {
    }
}

slop_list_string context_ctx_take_open_arenas(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type saved = (*ctx).open_arenas;
        (*ctx).open_arenas = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = (*ctx).arena });
        return saved;
    }
}

void context_ctx_restore_open_arenas(context_TranspileContext* ctx, slop_list_string saved) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).open_arenas = saved;
}

slop_string context_ctx_unique_arena_local(context_TranspileContext* ctx, slop_string base) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type id = ((*ctx).arena_block_counter + 1);
        (*ctx).arena_block_counter = id;
        return context_ctx_str3(ctx, base, SLOP_STR("_"), int_to_string((*ctx).arena, id));
    }
}

void context_ctx_enter_loop(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type id = ((*ctx).loop_counter + 1);
        (*ctx).loop_counter = id;
        (void)(({ __auto_type _lst_p = &((*ctx).open_arenas); __auto_type _item = (context_ctx_str3(ctx, SLOP_STR("#_slop_loop_"), int_to_string((*ctx).arena, id), SLOP_STR("_end"))); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
    }
}

slop_string context_ctx_exit_loop(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type marker = ({ __auto_type _mv = ({ __auto_type _lst_p = &((*ctx).open_arenas); slop_option_string _r = {0}; if (_lst_p->len > 0) { _lst_p->len--; _r.has_value = true; _r.value = _lst_p->data[_lst_p->len]; } _r; }); _mv.has_value ? ({ __auto_type m = _mv.value; m; }) : (SLOP_STR("")); });
        __auto_type label = ((std_strlib_starts_with(marker, SLOP_STR("#"))) ? std_strlib_substring((*ctx).arena, marker, 1, SLOP_RANGE(int64_t, (string_len(marker) - 1), 1, 0, 0, 0, "(Int 0 ..) at context.slop:2282:62")) : SLOP_STR(""));
        __auto_type used = (*ctx).loop_labels_used;
        uint8_t found = 0;
        int64_t i = 0;
        while ((i < ((int64_t)((used).len))) && !(found)) {
            __auto_type _mv_185 = ({ __auto_type _lst = used; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_185.has_value) {
                __auto_type l = _mv_185.value;
                if (string_eq(l, label)) {
                    found = 1;
                }
            } else if (!_mv_185.has_value) {
            }
            i = (i + 1);
        }
        if (found && !(string_eq(label, SLOP_STR("")))) {
            return context_ctx_str(ctx, label, SLOP_STR(": ;"));
        } else {
            return SLOP_STR("");
        }
    }
}

void context_ctx_emit_loop_end(context_TranspileContext* ctx, slop_string after_loop) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (!(string_eq(after_loop, SLOP_STR("")))) {
        context_ctx_emit(ctx, after_loop);
    }
}

void context_ctx_enter_switch(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).open_arenas); __auto_type _item = (SLOP_STR("#switch")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

void context_ctx_exit_switch(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_186 = ({ __auto_type _lst_p = &((*ctx).open_arenas); slop_option_string _r = {0}; if (_lst_p->len > 0) { _lst_p->len--; _r.has_value = true; _r.value = _lst_p->data[_lst_p->len]; } _r; });
    if (_mv_186.has_value) {
        __auto_type _ = _mv_186.value;
    } else if (!_mv_186.has_value) {
    }
}

slop_string context_ctx_loop_exit(context_TranspileContext* ctx, slop_string op) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type open = (*ctx).open_arenas;
        __auto_type frees = SLOP_STR("");
        uint8_t through_switch = 0;
        __auto_type label = SLOP_STR("");
        int64_t i = (((int64_t)((open).len)) - 1);
        while ((i >= 0) && string_eq(label, SLOP_STR(""))) {
            __auto_type _mv_187 = ({ __auto_type _lst = open; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_187.has_value) {
                __auto_type entry = _mv_187.value;
                if (string_eq(entry, SLOP_STR("#switch"))) {
                    through_switch = 1;
                } else if (std_strlib_starts_with(entry, SLOP_STR("#"))) {
                    label = std_strlib_substring((*ctx).arena, entry, 1, SLOP_RANGE(int64_t, (string_len(entry) - 1), 1, 0, 0, 0, "(Int 0 ..) at context.slop:2332:70"));
                } else {
                    frees = context_ctx_str4(ctx, frees, ((string_eq(frees, SLOP_STR(""))) ? SLOP_STR("") : SLOP_STR(" ")), SLOP_STR("slop_arena_free("), context_ctx_str(ctx, entry, SLOP_STR(");")));
                }
            } else if (!_mv_187.has_value) {
            }
            i = (i - 1);
        }
        {
            __auto_type sep = ((string_eq(frees, SLOP_STR(""))) ? SLOP_STR("") : SLOP_STR(" "));
            if (string_eq(label, SLOP_STR(""))) {
                return SLOP_STR("");
            } else if (through_switch && string_eq(op, SLOP_STR("break"))) {
                (void)(({ __auto_type _lst_p = &((*ctx).loop_labels_used); __auto_type _item = (label); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                return context_ctx_str5(ctx, frees, sep, SLOP_STR("goto "), label, SLOP_STR(";"));
            } else {
                return context_ctx_str4(ctx, frees, sep, op, SLOP_STR(";"));
            }
        }
    }
}

slop_string context_ctx_open_arena_frees(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type open = (*ctx).open_arenas;
        __auto_type frees = SLOP_STR("");
        int64_t i = (((int64_t)((open).len)) - 1);
        while (i >= 0) {
            __auto_type _mv_188 = ({ __auto_type _lst = open; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_188.has_value) {
                __auto_type c_name = _mv_188.value;
                if (!(std_strlib_starts_with(c_name, SLOP_STR("#")))) {
                    frees = context_ctx_str4(ctx, frees, ((string_eq(frees, SLOP_STR(""))) ? SLOP_STR("") : SLOP_STR(" ")), SLOP_STR("slop_arena_free("), context_ctx_str(ctx, c_name, SLOP_STR(");")));
                }
            } else if (!_mv_188.has_value) {
            }
            i = (i - 1);
        }
        return frees;
    }
}

slop_string context_ctx_exit_code(context_TranspileContext* ctx, slop_string code) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type frees = context_ctx_open_arena_frees(ctx);
        __auto_type sep = ((string_eq(frees, SLOP_STR(""))) ? SLOP_STR("") : SLOP_STR(" "));
        __auto_type ret_type = ({ __auto_type _mv = context_ctx_get_current_return_type(ctx); _mv.has_value ? ({ __auto_type t = _mv.value; t; }) : (SLOP_STR("__auto_type")); });
        if (context_ctx_is_post_exit(ctx)) {
            (*ctx).post_exit_used = 1;
            if (string_eq(code, SLOP_STR(""))) {
                return context_ctx_str4(ctx, SLOP_STR("{ "), frees, sep, SLOP_STR("goto _slop_post; }"));
            } else if (context_ctx_is_capture_retval(ctx)) {
                return context_ctx_str5(ctx, SLOP_STR("{ _retval = "), code, SLOP_STR("; "), frees, context_ctx_str(ctx, sep, SLOP_STR("goto _slop_post; }")));
            } else {
                return context_ctx_str5(ctx, SLOP_STR("{ "), code, SLOP_STR("; "), frees, context_ctx_str(ctx, sep, SLOP_STR("goto _slop_post; }")));
            }
        } else if (string_eq(frees, SLOP_STR(""))) {
            if (string_eq(code, SLOP_STR(""))) {
                return SLOP_STR("return;");
            } else {
                return context_ctx_str3(ctx, SLOP_STR("return "), code, SLOP_STR(";"));
            }
        } else if (string_eq(code, SLOP_STR("")) || string_eq(ret_type, SLOP_STR("void"))) {
            return context_ctx_str4(ctx, SLOP_STR("{ "), ((string_eq(code, SLOP_STR(""))) ? SLOP_STR("") : context_ctx_str(ctx, code, SLOP_STR("; "))), frees, SLOP_STR(" return; }"));
        } else {
            return context_ctx_str5(ctx, SLOP_STR("{ "), ret_type, SLOP_STR(" _wa_ret = "), code, context_ctx_str3(ctx, SLOP_STR("; "), frees, SLOP_STR(" return _wa_ret; }")));
        }
    }
}

void context_ctx_emit_return(context_TranspileContext* ctx, slop_string code) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type frees = context_ctx_open_arena_frees(ctx);
        __auto_type ret_type = ({ __auto_type _mv = context_ctx_get_current_return_type(ctx); _mv.has_value ? ({ __auto_type t = _mv.value; t; }) : (SLOP_STR("__auto_type")); });
        if (context_ctx_is_post_exit(ctx)) {
            (*ctx).post_exit_used = 1;
            if (!(string_eq(code, SLOP_STR("")))) {
                if (context_ctx_is_capture_retval(ctx)) {
                    context_ctx_emit(ctx, context_ctx_str3(ctx, SLOP_STR("_retval = "), code, SLOP_STR(";")));
                } else {
                    context_ctx_emit(ctx, context_ctx_str(ctx, code, SLOP_STR(";")));
                }
            }
            if (!(string_eq(frees, SLOP_STR("")))) {
                context_ctx_emit(ctx, frees);
            }
            context_ctx_emit(ctx, SLOP_STR("goto _slop_post;"));
        } else if (string_eq(frees, SLOP_STR(""))) {
            if (string_eq(code, SLOP_STR(""))) {
                context_ctx_emit(ctx, SLOP_STR("return;"));
            } else {
                context_ctx_emit(ctx, context_ctx_str3(ctx, SLOP_STR("return "), code, SLOP_STR(";")));
            }
        } else if (string_eq(code, SLOP_STR("")) || string_eq(ret_type, SLOP_STR("void"))) {
            if (!(string_eq(code, SLOP_STR("")))) {
                context_ctx_emit(ctx, context_ctx_str(ctx, code, SLOP_STR(";")));
            }
            context_ctx_emit(ctx, frees);
            context_ctx_emit(ctx, SLOP_STR("return;"));
        } else {
            context_ctx_emit(ctx, SLOP_STR("{"));
            context_ctx_indent(ctx);
            context_ctx_emit(ctx, context_ctx_str4(ctx, ret_type, SLOP_STR(" _wa_ret = "), code, SLOP_STR(";")));
            context_ctx_emit(ctx, frees);
            context_ctx_emit(ctx, SLOP_STR("return _wa_ret;"));
            context_ctx_dedent(ctx);
            context_ctx_emit(ctx, SLOP_STR("}"));
        }
    }
}

void context_ctx_register_option_type(context_TranspileContext* ctx, slop_string inner_type, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (!(context_ctx_has_option_type(ctx, c_name))) {
        (void)(({ __auto_type _lst_p = &((*ctx).option_types); __auto_type _item = ((context_OptionType){inner_type, c_name}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
    }
}

uint8_t context_ctx_has_option_type(context_TranspileContext* ctx, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).option_types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_189 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_context_OptionType _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_189.has_value) {
                __auto_type entry = _mv_189.value;
                if (string_eq(entry.c_name, c_name)) {
                    found = 1;
                }
            } else if (!_mv_189.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_list_context_OptionType context_ctx_get_option_types(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).option_types;
}

void context_ctx_register_list_type(context_TranspileContext* ctx, slop_string elem_type, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (!(context_ctx_has_list_type(ctx, c_name))) {
        (void)(({ __auto_type _lst_p = &((*ctx).list_types); __auto_type _item = ((context_ListType){elem_type, c_name}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
    }
}

uint8_t context_ctx_has_list_type(context_TranspileContext* ctx, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).list_types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_190 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_context_ListType _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_190.has_value) {
                __auto_type entry = _mv_190.value;
                if (string_eq(entry.c_name, c_name)) {
                    found = 1;
                }
            } else if (!_mv_190.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_list_context_ListType context_ctx_get_list_types(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).list_types;
}

void context_ctx_register_chan_type(context_TranspileContext* ctx, slop_string elem_type, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (!(context_ctx_has_chan_type(ctx, c_name))) {
        (void)(({ __auto_type _lst_p = &((*ctx).chan_types); __auto_type _item = ((context_ChanType){elem_type, c_name}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
    }
}

uint8_t context_ctx_has_chan_type(context_TranspileContext* ctx, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).chan_types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_191 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_context_ChanType _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_191.has_value) {
                __auto_type entry = _mv_191.value;
                if (string_eq(entry.c_name, c_name)) {
                    found = 1;
                }
            } else if (!_mv_191.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_list_context_ChanType context_ctx_get_chan_types(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).chan_types;
}

void context_ctx_register_thread_type(context_TranspileContext* ctx, slop_string result_type, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (!(context_ctx_has_thread_type(ctx, c_name))) {
        (void)(({ __auto_type _lst_p = &((*ctx).thread_types); __auto_type _item = ((context_ThreadType){result_type, c_name}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
    }
}

uint8_t context_ctx_has_thread_type(context_TranspileContext* ctx, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).thread_types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_192 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_context_ThreadType _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_192.has_value) {
                __auto_type entry = _mv_192.value;
                if (string_eq(entry.c_name, c_name)) {
                    found = 1;
                }
            } else if (!_mv_192.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_list_context_ThreadType context_ctx_get_thread_types(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).thread_types;
}

void context_ctx_register_result_type_alias(context_TranspileContext* ctx, slop_string alias_name, slop_string c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).result_type_aliases); __auto_type _item = ((context_ResultTypeAlias){context_alias_key_for_definition(ctx, alias_name), c_name}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

slop_string context_alias_key_for_definition(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_193 = context_ctx_find_own_type(ctx, name);
    if (_mv_193.has_value) {
        __auto_type entry = _mv_193.value;
        return entry.c_name;
    } else if (!_mv_193.has_value) {
        return name;
    }
    SLOP_UNREACHABLE();
}

slop_option_string context_find_result_type_alias(context_TranspileContext* ctx, slop_string key) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type aliases = (*ctx).result_type_aliases;
        __auto_type len = ((int64_t)((aliases).len));
        int64_t i = 0;
        slop_option_string result = (slop_option_string){.has_value = false};
        while ((i < len) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
            __auto_type _mv_194 = ({ __auto_type _lst = aliases; size_t _idx = (size_t)i; slop_option_context_ResultTypeAlias _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_194.has_value) {
                __auto_type entry = _mv_194.value;
                if (string_eq(entry.alias_name, key)) {
                    result = (slop_option_string){.has_value = 1, .value = entry.c_name};
                }
            } else if (!_mv_194.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

uint8_t context_type_candidates_have_alias(context_TranspileContext* ctx, slop_list_context_TypeEntry candidates, uint8_t result_alias) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type len = ((int64_t)((candidates).len));
        uint8_t found = 0;
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_195 = ({ __auto_type _lst = candidates; size_t _idx = (size_t)i; slop_option_context_TypeEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_195.has_value) {
                __auto_type e = _mv_195.value;
                {
                    __auto_type hit = ((result_alias) ? ({ __auto_type _mv = context_find_result_type_alias(ctx, e.c_name); _mv.has_value ? ({ __auto_type _ = _mv.value; 1; }) : (0); }) : ({ __auto_type _mv = context_find_type_alias(ctx, e.c_name); _mv.has_value ? ({ __auto_type _ = _mv.value; 1; }) : (0); }));
                    if (hit) {
                        found = 1;
                    }
                }
            } else if (!_mv_195.has_value) {
            }
        }
        return found;
    }
}

slop_option_string context_ctx_lookup_result_type_alias(context_TranspileContext* ctx, slop_string alias_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_196 = context_ctx_resolve_type(ctx, alias_name);
    switch (_mv_196.tag) {
        case context_TypeLookup_type_found:
        {
            __auto_type entry = _mv_196.data.type_found;
            return context_find_result_type_alias(ctx, entry.c_name);
        }
        case context_TypeLookup_type_missing:
        {
            return context_find_result_type_alias(ctx, alias_name);
        }
        case context_TypeLookup_type_ambiguous:
        {
            __auto_type candidates = _mv_196.data.type_ambiguous;
            if (context_type_candidates_have_alias(ctx, candidates, 1)) {
                context_ctx_report_type_ambiguity(ctx, alias_name, candidates, NULL);
                return (slop_option_string){.has_value = false};
            } else {
                return (slop_option_string){.has_value = false};
            }
        }
    }
    SLOP_UNREACHABLE();
}

void context_ctx_add_c_name_alias(context_TranspileContext* ctx, context_FuncCNameAlias alias) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).c_name_aliases); __auto_type _item = (alias); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

slop_list_context_FuncCNameAlias context_ctx_get_c_name_aliases(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).c_name_aliases;
}

slop_string context_extract_fn_c_name(slop_arena* arena, slop_list_types_SExpr_ptr items, slop_string default_name) {
    {
        __auto_type len = ((int64_t)((items).len));
        int64_t i = 3;
        uint8_t found_c_name = 0;
        __auto_type c_name = SLOP_STR("");
        while (i < len) {
            __auto_type _mv_197 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_197.has_value) {
                __auto_type item_expr = _mv_197.value;
                __auto_type _mv_198 = (*item_expr);
                switch (_mv_198.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type sym = _mv_198.data.sym;
                        if (string_eq(sym.name, SLOP_STR(":c-name"))) {
                            __auto_type _mv_199 = ({ __auto_type _lst = items; size_t _idx = (size_t)(i + 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_199.has_value) {
                                __auto_type c_name_expr = _mv_199.value;
                                __auto_type _mv_200 = (*c_name_expr);
                                switch (_mv_200.tag) {
                                    case types_SExpr_str:
                                    {
                                        __auto_type str = _mv_200.data.str;
                                        c_name = str.value;
                                        found_c_name = 1;
                                        break;
                                    }
                                    default: {
                                        break;
                                    }
                                }
                            } else if (!_mv_199.has_value) {
                            }
                        }
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_197.has_value) {
            }
            i = (i + 1);
        }
        if (found_c_name) {
            return c_name;
        } else {
            return default_name;
        }
    }
}

slop_string context_ctx_str(context_TranspileContext* ctx, slop_string a, slop_string b) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return string_concat((*ctx).arena, a, b);
}

slop_string context_ctx_str3(context_TranspileContext* ctx, slop_string a, slop_string b, slop_string c) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        return string_concat(arena, string_concat(arena, a, b), c);
    }
}

slop_string context_ctx_str4(context_TranspileContext* ctx, slop_string a, slop_string b, slop_string c, slop_string d) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        return string_concat(arena, string_concat(arena, string_concat(arena, a, b), c), d);
    }
}

slop_string context_ctx_str5(context_TranspileContext* ctx, slop_string a, slop_string b, slop_string c, slop_string d, slop_string e) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        return string_concat(arena, string_concat(arena, string_concat(arena, string_concat(arena, a, b), c), d), e);
    }
}

uint8_t context_cond_paren_wrapped(slop_string s) {
    {
        __auto_type len = ((int64_t)(s.len));
        if (len < 2) {
            return 0;
        } else {
            if ((std_strlib_char_at(s, 0) == 40) && !((std_strlib_char_at(s, 1) == 123))) {
                {
                    int64_t depth = 0;
                    uint8_t in_str = 0;
                    int64_t i = 0;
                    uint8_t ok = 1;
                    while (i < len) {
                        {
                            __auto_type c = std_strlib_char_at(s, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at context.slop:2741:52"))));
                            if (in_str) {
                                if (c == 92) {
                                    i = (i + 1);
                                } else if (c == 34) {
                                    in_str = 0;
                                } else {
                                }
                            } else if (c == 34) {
                                in_str = 1;
                            } else if (c == 40) {
                                depth = (depth + 1);
                            } else if (c == 41) {
                                depth = (depth - 1);
                                if ((depth == 0) && (i < (len - 1))) {
                                    ok = 0;
                                }
                            } else {
                            }
                        }
                        i = (i + 1);
                    }
                    return (ok && (depth == 0));
                }
            } else {
                return 0;
            }
        }
    }
}

slop_string context_ctx_strip_cond_parens(context_TranspileContext* ctx, slop_string s) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (context_cond_paren_wrapped(s)) {
        return std_strlib_substring((*ctx).arena, s, 1, ((int64_t)(SLOP_RANGE(int64_t, (((int64_t)(s.len)) - 2), 1, 0, 0, 0, "(Int 0 ..) at context.slop:2765:61"))));
    } else {
        return s;
    }
}

void context_ctx_add_import(context_TranspileContext* ctx, slop_string mod_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type imports = (*ctx).imported_modules;
        __auto_type len = ((int64_t)((imports).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_201 = ({ __auto_type _lst = imports; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_201.has_value) {
                __auto_type m = _mv_201.value;
                if (string_eq(m, mod_name)) {
                    found = 1;
                }
            } else if (!_mv_201.has_value) {
            }
            i = (i + 1);
        }
        if (!(found)) {
            (void)(({ __auto_type _lst_p = &((*ctx).imported_modules); __auto_type _item = (mod_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        }
    }
}

slop_list_string context_ctx_get_imports(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).imported_modules;
}

void context_ctx_register_inline_record(context_TranspileContext* ctx, slop_string type_name, slop_string field_body) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type records = (*ctx).inline_records;
        __auto_type len = ((int64_t)((records).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_202 = ({ __auto_type _lst = records; size_t _idx = (size_t)i; slop_option_context_InlineRecord _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_202.has_value) {
                __auto_type r = _mv_202.value;
                if (string_eq(r.type_name, type_name)) {
                    found = 1;
                }
            } else if (!_mv_202.has_value) {
            }
            i = (i + 1);
        }
        if (!(found)) {
            (void)(({ __auto_type _lst_p = &((*ctx).inline_records); __auto_type _item = ((context_InlineRecord){type_name, field_body}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        }
    }
}

slop_list_context_InlineRecord context_ctx_get_inline_records(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).inline_records;
}

slop_string context_simple_hash(slop_arena* arena, slop_string s) {
    {
        int64_t hash = 5381;
        __auto_type len = ((int64_t)(string_len(s)));
        int64_t i = 0;
        while (i < len) {
            {
                __auto_type c = ((int64_t)(s.data[i]));
                hash = ((hash * 33) + c);
            }
            i = (i + 1);
        }
        {
            __auto_type positive_hash = ((((hash < 0)) ? (0 - hash) : hash) % 999999999);
            return int_to_string(arena, positive_hash);
        }
    }
}

slop_string context_to_c_type_prefixed(context_TranspileContext* ctx, types_SExpr* type_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((type_expr != NULL)), "(!= type-expr nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_203 = (*type_expr);
        switch (_mv_203.tag) {
            case types_SExpr_sym:
            {
                __auto_type sym = _mv_203.data.sym;
                {
                    __auto_type name = sym.name;
                    if (ctype_is_type_variable(name)) {
                        __auto_type _mv_204 = context_ctx_lookup_type_in_module(ctx, name, context_ctx_current_module_name(ctx));
                        if (_mv_204.has_value) {
                            __auto_type entry = _mv_204.value;
                            return entry.c_name;
                        } else if (!_mv_204.has_value) {
                            return SLOP_STR("int64_t");
                        }
                        SLOP_UNREACHABLE();
                    } else {
                        {
                            __auto_type base_c_type = ctype_to_c_type(arena, type_expr);
                            if (ctype_is_builtin_c_type(base_c_type)) {
                                return base_c_type;
                            } else {
                                __auto_type _mv_205 = context_ctx_lookup_type(ctx, name);
                                if (_mv_205.has_value) {
                                    __auto_type entry = _mv_205.value;
                                    return entry.c_name;
                                } else if (!_mv_205.has_value) {
                                    return context_ctx_prefix_type(ctx, base_c_type);
                                }
                                SLOP_UNREACHABLE();
                            }
                        }
                    }
                }
            }
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_203.data.lst;
                return context_to_c_type_prefixed_compound(ctx, lst.items);
            }
            case types_SExpr_str:
            {
                __auto_type _ = _mv_203.data.str;
                return SLOP_STR("void*");
            }
            case types_SExpr_num:
            {
                __auto_type _ = _mv_203.data.num;
                return SLOP_STR("void*");
            }
        }
        SLOP_UNREACHABLE();
    }
}

slop_option_string context_get_array_pointer_type(context_TranspileContext* ctx, types_SExpr* expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_206 = (*expr);
    switch (_mv_206.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_206.data.sym;
            {
                __auto_type type_name = sym.name;
                __auto_type _mv_207 = context_ctx_lookup_type(ctx, type_name);
                if (_mv_207.has_value) {
                    __auto_type entry = _mv_207.value;
                    {
                        __auto_type c_name = entry.c_name;
                        __auto_type c_type = entry.c_type;
                        if (context_ends_with_star(c_type) && !(string_eq(c_type, context_string_concat_ctx(ctx, c_name, SLOP_STR("*"))))) {
                            return (slop_option_string){.has_value = 1, .value = c_type};
                        } else {
                            return (slop_option_string){.has_value = false};
                        }
                    }
                } else if (!_mv_207.has_value) {
                    return (slop_option_string){.has_value = false};
                }
                SLOP_UNREACHABLE();
            }
        }
        default: {
            return (slop_option_string){.has_value = false};
        }
    }
}

uint8_t context_ends_with_star(slop_string s) {
    {
        __auto_type len = string_len(s);
        if (len < 1) {
            return 0;
        } else {
            return (s.data[(((int64_t)(len)) - 1)] == 42);
        }
    }
}

slop_string context_string_concat_ctx(context_TranspileContext* ctx, slop_string a, slop_string b) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        return string_concat(arena, a, b);
    }
}

slop_string context_to_c_type_prefixed_compound(context_TranspileContext* ctx, slop_list_types_SExpr_ptr items) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type len = ((int64_t)((items).len));
        __auto_type result = SLOP_STR("void*");
        if (len >= 1) {
            __auto_type _mv_208 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_208.has_value) {
                __auto_type first_expr = _mv_208.value;
                __auto_type _mv_209 = (*first_expr);
                switch (_mv_209.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type head_sym = _mv_209.data.sym;
                        {
                            __auto_type head = head_sym.name;
                            if (string_eq(head, SLOP_STR("Ptr"))) {
                                if (len >= 2) {
                                    __auto_type _mv_210 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_210.has_value) {
                                        __auto_type inner = _mv_210.value;
                                        __auto_type _mv_211 = context_get_array_pointer_type(ctx, inner);
                                        if (_mv_211.has_value) {
                                            __auto_type ptr_type = _mv_211.value;
                                            result = ptr_type;
                                        } else if (!_mv_211.has_value) {
                                            result = context_ctx_str(ctx, context_to_c_type_prefixed(ctx, inner), SLOP_STR("*"));
                                        }
                                    } else if (!_mv_210.has_value) {
                                    }
                                } else {
                                }
                            } else if (string_eq(head, SLOP_STR("ScopedPtr"))) {
                                if (len >= 2) {
                                    __auto_type _mv_212 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_212.has_value) {
                                        __auto_type inner = _mv_212.value;
                                        result = context_ctx_str(ctx, context_to_c_type_prefixed(ctx, inner), SLOP_STR("*"));
                                    } else if (!_mv_212.has_value) {
                                    }
                                } else {
                                }
                            } else if (string_eq(head, SLOP_STR("Option"))) {
                                result = SLOP_STR("__option_type_error__");
                                if (len >= 2) {
                                    __auto_type _mv_213 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_213.has_value) {
                                        __auto_type inner = _mv_213.value;
                                        {
                                            __auto_type inner_c = context_to_c_type_prefixed(ctx, inner);
                                            __auto_type inner_id = context_ctx_type_id(ctx, inner_c);
                                            result = context_ctx_str(ctx, SLOP_STR("slop_option_"), inner_id);
                                        }
                                    } else if (!_mv_213.has_value) {
                                    }
                                }
                            } else if (string_eq(head, SLOP_STR("Result"))) {
                                {
                                    __auto_type ok_id = SLOP_STR("void");
                                    __auto_type err_id = SLOP_STR("slop_error");
                                    if (len >= 2) {
                                        __auto_type _mv_214 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_214.has_value) {
                                            __auto_type ok_expr = _mv_214.value;
                                            ok_id = context_ctx_type_id(ctx, context_to_c_type_prefixed(ctx, ok_expr));
                                        } else if (!_mv_214.has_value) {
                                        }
                                    }
                                    if (len >= 3) {
                                        __auto_type _mv_215 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_215.has_value) {
                                            __auto_type err_expr = _mv_215.value;
                                            err_id = context_ctx_type_id(ctx, context_to_c_type_prefixed(ctx, err_expr));
                                        } else if (!_mv_215.has_value) {
                                        }
                                    }
                                    result = context_ctx_str(ctx, context_ctx_str(ctx, SLOP_STR("slop_result_"), ok_id), context_ctx_str(ctx, SLOP_STR("_"), err_id));
                                }
                            } else if (string_eq(head, SLOP_STR("List"))) {
                                result = SLOP_STR("slop_list_void");
                                if (len >= 2) {
                                    __auto_type _mv_216 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_216.has_value) {
                                        __auto_type inner = _mv_216.value;
                                        {
                                            __auto_type inner_c = context_to_c_type_prefixed(ctx, inner);
                                            __auto_type inner_id = context_ctx_type_id(ctx, inner_c);
                                            result = context_ctx_str(ctx, SLOP_STR("slop_list_"), inner_id);
                                        }
                                    } else if (!_mv_216.has_value) {
                                    }
                                }
                            } else if (string_eq(head, SLOP_STR("Map"))) {
                                result = SLOP_STR("slop_map*");
                            } else if (string_eq(head, SLOP_STR("Set"))) {
                                result = SLOP_STR("slop_map*");
                            } else if (string_eq(head, SLOP_STR("Array"))) {
                                if (len >= 2) {
                                    __auto_type _mv_217 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_217.has_value) {
                                        __auto_type inner = _mv_217.value;
                                        result = context_ctx_str(ctx, context_to_c_type_prefixed(ctx, inner), SLOP_STR("*"));
                                    } else if (!_mv_217.has_value) {
                                    }
                                }
                            } else if (string_eq(head, SLOP_STR("Chan"))) {
                                result = SLOP_STR("slop_chan_void");
                                if (len >= 2) {
                                    __auto_type _mv_218 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_218.has_value) {
                                        __auto_type inner = _mv_218.value;
                                        {
                                            __auto_type inner_c = context_to_c_type_prefixed(ctx, inner);
                                            __auto_type inner_id = context_ctx_type_id(ctx, inner_c);
                                            result = context_ctx_str(ctx, SLOP_STR("slop_chan_"), inner_id);
                                        }
                                    } else if (!_mv_218.has_value) {
                                    }
                                }
                            } else if (string_eq(head, SLOP_STR("Thread"))) {
                                result = SLOP_STR("slop_thread_int");
                                if (len >= 2) {
                                    __auto_type _mv_219 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_219.has_value) {
                                        __auto_type inner = _mv_219.value;
                                        {
                                            __auto_type inner_c = context_to_c_type_prefixed(ctx, inner);
                                            if (string_eq(inner_c, SLOP_STR("void"))) {
                                                result = SLOP_STR("slop_thread_int");
                                            } else {
                                                {
                                                    __auto_type inner_id = context_ctx_type_id(ctx, inner_c);
                                                    result = context_ctx_str(ctx, SLOP_STR("slop_thread_"), inner_id);
                                                }
                                            }
                                        }
                                    } else if (!_mv_219.has_value) {
                                    }
                                }
                            } else if (string_eq(head, SLOP_STR("record"))) {
                                {
                                    __auto_type field_str = SLOP_STR("");
                                    int64_t i = 1;
                                    while (i < len) {
                                        __auto_type _mv_220 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                        if (_mv_220.has_value) {
                                            __auto_type field_expr = _mv_220.value;
                                            __auto_type _mv_221 = (*field_expr);
                                            switch (_mv_221.tag) {
                                                case types_SExpr_lst:
                                                {
                                                    __auto_type field_lst = _mv_221.data.lst;
                                                    {
                                                        __auto_type field_items = field_lst.items;
                                                        if (((int64_t)((field_items).len)) >= 2) {
                                                            __auto_type _mv_222 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                            if (_mv_222.has_value) {
                                                                __auto_type name_expr = _mv_222.value;
                                                                __auto_type _mv_223 = (*name_expr);
                                                                switch (_mv_223.tag) {
                                                                    case types_SExpr_sym:
                                                                    {
                                                                        __auto_type name_sym = _mv_223.data.sym;
                                                                        __auto_type _mv_224 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                                        if (_mv_224.has_value) {
                                                                            __auto_type type_expr = _mv_224.value;
                                                                            {
                                                                                __auto_type field_name = ctype_to_c_name(arena, name_sym.name);
                                                                                __auto_type field_type = context_to_c_type_prefixed(ctx, type_expr);
                                                                                field_str = context_ctx_str(ctx, field_str, context_ctx_str(ctx, field_type, context_ctx_str(ctx, SLOP_STR(" "), context_ctx_str(ctx, field_name, SLOP_STR("; ")))));
                                                                            }
                                                                        } else if (!_mv_224.has_value) {
                                                                        }
                                                                        break;
                                                                    }
                                                                    default: {
                                                                        break;
                                                                    }
                                                                }
                                                            } else if (!_mv_222.has_value) {
                                                            }
                                                        }
                                                    }
                                                    break;
                                                }
                                                default: {
                                                    break;
                                                }
                                            }
                                        } else if (!_mv_220.has_value) {
                                        }
                                        i = (i + 1);
                                    }
                                    {
                                        __auto_type type_name = context_ctx_str(ctx, SLOP_STR("_anon_record_"), context_simple_hash(arena, field_str));
                                        context_ctx_register_inline_record(ctx, type_name, field_str);
                                        result = type_name;
                                    }
                                }
                            } else if (string_eq(head, SLOP_STR("Fn"))) {
                                result = SLOP_STR("slop_closure_t");
                            } else if (string_eq(head, SLOP_STR("Int"))) {
                                result = ctype_range_type_to_c_type(arena, items, len);
                            } else {
                                {
                                    __auto_type base_c_type = ctype_to_c_type(arena, first_expr);
                                    if (ctype_is_builtin_c_type(base_c_type)) {
                                        result = base_c_type;
                                    } else {
                                        __auto_type _mv_225 = context_ctx_lookup_type(ctx, head);
                                        if (_mv_225.has_value) {
                                            __auto_type entry = _mv_225.value;
                                            result = entry.c_name;
                                        } else if (!_mv_225.has_value) {
                                            result = context_ctx_prefix_type(ctx, base_c_type);
                                        }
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
            } else if (!_mv_208.has_value) {
            }
        }
        return result;
    }
}

slop_string context_build_fn_args_str_prefixed(context_TranspileContext* ctx, types_SExpr* args_expr) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type _mv_226 = (*args_expr);
        switch (_mv_226.tag) {
            case types_SExpr_lst:
            {
                __auto_type args_list = _mv_226.data.lst;
                {
                    __auto_type arg_items = args_list.items;
                    __auto_type arg_count = ((int64_t)((arg_items).len));
                    if (arg_count == 0) {
                        return SLOP_STR("(void)");
                    } else {
                        {
                            __auto_type result = SLOP_STR("(");
                            int64_t i = 0;
                            while (i < arg_count) {
                                __auto_type _mv_227 = ({ __auto_type _lst = arg_items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_227.has_value) {
                                    __auto_type arg_expr = _mv_227.value;
                                    {
                                        __auto_type arg_type = context_to_c_type_prefixed(ctx, arg_expr);
                                        if (i > 0) {
                                            result = context_ctx_str(ctx, result, context_ctx_str(ctx, SLOP_STR(", "), arg_type));
                                        } else {
                                            result = context_ctx_str(ctx, result, arg_type);
                                        }
                                    }
                                } else if (!_mv_227.has_value) {
                                    /* empty list */;
                                }
                                i = (i + 1);
                            }
                            return context_ctx_str(ctx, result, SLOP_STR(")"));
                        }
                    }
                }
            }
            default: {
                return SLOP_STR("(void)");
            }
        }
    }
}

slop_string context_ctx_gensym(context_TranspileContext* ctx, slop_string prefix) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        __auto_type counter = (*ctx).gensym_counter;
        (*ctx).gensym_counter = (counter + 1);
        return context_ctx_str3(ctx, prefix, SLOP_STR("_"), int_to_string(arena, counter));
    }
}

void context_ctx_register_struct_key_type(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).struct_key_types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_228 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_228.has_value) {
                __auto_type existing = _mv_228.value;
                if (string_eq(existing, c_type)) {
                    found = 1;
                }
            } else if (!_mv_228.has_value) {
            }
            i = (i + 1);
        }
        if (!(found)) {
            (void)(({ __auto_type _lst_p = &((*ctx).struct_key_types); __auto_type _item = (c_type); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        }
    }
}

uint8_t context_ctx_has_struct_key_type(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).struct_key_types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_229 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_229.has_value) {
                __auto_type existing = _mv_229.value;
                if (string_eq(existing, c_type)) {
                    found = 1;
                }
            } else if (!_mv_229.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_list_string context_ctx_get_struct_key_types(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).struct_key_types;
}

slop_option_string context_ctx_lookup_value_key_type(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type types = (*ctx).value_key_types;
        __auto_type len = ((int64_t)((types).len));
        int64_t i = 0;
        slop_option_string found = (slop_option_string){.has_value = false};
        while (i < len) {
            __auto_type _mv_230 = ({ __auto_type _lst = types; size_t _idx = (size_t)i; slop_option_context_ValueKeyType _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_230.has_value) {
                __auto_type entry = _mv_230.value;
                if (string_eq(entry.c_type, c_type)) {
                    found = (slop_option_string){.has_value = 1, .value = entry.slop_type};
                }
            } else if (!_mv_230.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

void context_ctx_register_value_key_type(context_TranspileContext* ctx, slop_string c_type, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_231 = context_ctx_lookup_value_key_type(ctx, c_type);
    if (_mv_231.has_value) {
        __auto_type _ = _mv_231.value;
    } else if (!_mv_231.has_value) {
        ({ __auto_type _lst_p = &((*ctx).value_key_types); __auto_type _item = ((context_ValueKeyType){c_type, slop_type}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
    }
    context_ctx_register_struct_key_type(ctx, c_type);
}

void context_ctx_register_type_alias(context_TranspileContext* ctx, slop_string name, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).type_aliases); __auto_type _item = ((context_TypeAliasEntry){context_alias_key_for_definition(ctx, name), slop_type}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

uint8_t context_ctx_is_option_c_type(context_TranspileContext* ctx, slop_string c_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    if (std_strlib_starts_with(c_type, SLOP_STR("slop_option_"))) {
        return 1;
    } else {
        __auto_type _mv_232 = context_ctx_lookup_type_alias(ctx, c_type);
        if (_mv_232.has_value) {
            __auto_type slop_type = _mv_232.value;
            return std_strlib_starts_with(slop_type, SLOP_STR("(Option "));
        } else if (!_mv_232.has_value) {
            return 0;
        }
        SLOP_UNREACHABLE();
    }
}

slop_option_string context_ctx_lookup_type_alias(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    __auto_type _mv_233 = context_ctx_resolve_type(ctx, name);
    switch (_mv_233.tag) {
        case context_TypeLookup_type_found:
        {
            __auto_type entry = _mv_233.data.type_found;
            return context_find_type_alias(ctx, entry.c_name);
        }
        case context_TypeLookup_type_missing:
        {
            return context_find_type_alias(ctx, name);
        }
        case context_TypeLookup_type_ambiguous:
        {
            __auto_type candidates = _mv_233.data.type_ambiguous;
            if (context_type_candidates_have_alias(ctx, candidates, 0)) {
                context_ctx_report_type_ambiguity(ctx, name, candidates, NULL);
                return (slop_option_string){.has_value = false};
            } else {
                return (slop_option_string){.has_value = false};
            }
        }
    }
    SLOP_UNREACHABLE();
}

void context_ctx_register_plain_type_alias(context_TranspileContext* ctx, slop_string name, slop_string slop_type) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).plain_type_aliases); __auto_type _item = ((context_TypeAliasEntry){context_alias_key_for_definition(ctx, name), slop_type}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

slop_option_string context_ctx_lookup_plain_type_alias(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type aliases = (*ctx).plain_type_aliases;
        __auto_type _mv_234 = context_ctx_resolve_type(ctx, name);
        switch (_mv_234.tag) {
            case context_TypeLookup_type_found:
            {
                __auto_type entry = _mv_234.data.type_found;
                return context_find_alias_in(aliases, entry.c_name);
            }
            case context_TypeLookup_type_missing:
            {
                return context_find_alias_in(aliases, name);
            }
            case context_TypeLookup_type_ambiguous:
            {
                __auto_type _ = _mv_234.data.type_ambiguous;
                return (slop_option_string){.has_value = false};
            }
        }
        SLOP_UNREACHABLE();
    }
}

slop_string context_ctx_resolve_plain_type_alias(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type current = name;
        int64_t depth = 0;
        uint8_t done = 0;
        while (!(done) && (depth < 16)) {
            __auto_type _mv_235 = context_ctx_lookup_plain_type_alias(ctx, current);
            if (_mv_235.has_value) {
                __auto_type underlying = _mv_235.value;
                current = underlying;
            } else if (!_mv_235.has_value) {
                done = 1;
            }
            depth = (depth + 1);
        }
        return current;
    }
}

slop_option_string context_find_type_alias(context_TranspileContext* ctx, slop_string key) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return context_find_alias_in((*ctx).type_aliases, key);
}

slop_option_string context_find_alias_in(slop_list_context_TypeAliasEntry aliases, slop_string key) {
    {
        __auto_type len = ((int64_t)((aliases).len));
        int64_t i = 0;
        slop_option_string result = (slop_option_string){.has_value = false};
        while ((i < len) && ({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); })) {
            __auto_type _mv_236 = ({ __auto_type _lst = aliases; size_t _idx = (size_t)i; slop_option_context_TypeAliasEntry _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_236.has_value) {
                __auto_type entry = _mv_236.value;
                if (string_eq(entry.name, key)) {
                    result = (slop_option_string){.has_value = 1, .value = entry.slop_type};
                }
            } else if (!_mv_236.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

void context_ctx_add_deferred_lambda(context_TranspileContext* ctx, slop_string lambda_code) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).deferred_lambdas); __auto_type _item = (lambda_code); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

slop_list_string context_ctx_get_deferred_lambdas(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).deferred_lambdas;
}

void context_ctx_clear_deferred_lambdas(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena = (*ctx).arena;
        (*ctx).deferred_lambdas = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
    }
}

uint8_t context_ctx_has_trampoline(context_TranspileContext* ctx, slop_string fn_c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type trampolines = (*ctx).fn_trampolines;
        __auto_type len = ((int64_t)((trampolines).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_237 = ({ __auto_type _lst = trampolines; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_237.has_value) {
                __auto_type s = _mv_237.value;
                if (string_eq(s, fn_c_name)) {
                    found = 1;
                }
            } else if (!_mv_237.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

void context_ctx_add_trampoline(context_TranspileContext* ctx, slop_string fn_c_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).fn_trampolines); __auto_type _item = (fn_c_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

void context_ctx_set_single_output_mode(context_TranspileContext* ctx, uint8_t enabled) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).single_output_mode = enabled;
}

void context_ctx_set_skip_trampoline_generation(context_TranspileContext* ctx, uint8_t skip) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).skip_trampoline_generation = skip;
}

uint8_t context_ctx_skip_trampoline_generation(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).skip_trampoline_generation;
}

void context_ctx_set_strict_unknown_symbols(context_TranspileContext* ctx, uint8_t enabled) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).strict_unknown_symbols = enabled;
}

uint8_t context_ctx_strict_unknown_symbols(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).strict_unknown_symbols;
}

void context_ctx_set_current_fn_c_name(context_TranspileContext* ctx, slop_string name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).current_fn_c_name = name;
}

void context_ctx_clear_current_fn_c_name(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).current_fn_c_name = SLOP_STR("");
}

void context_ctx_set_closure_arena(context_TranspileContext* ctx, slop_string arena_c) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).closure_arena = arena_c;
}

slop_string context_ctx_take_closure_arena(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type arena_c = (*ctx).closure_arena;
        (*ctx).closure_arena = SLOP_STR("");
        return arena_c;
    }
}

void context_ctx_set_last_lambda_info(context_TranspileContext* ctx, uint8_t is_closure, slop_string env_type, slop_string lambda_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).last_lambda_is_closure = is_closure;
    (*ctx).last_lambda_env_type = env_type;
    (*ctx).last_lambda_name = lambda_name;
}

context_LastLambdaInfo context_ctx_get_last_lambda_info(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (context_LastLambdaInfo){(*ctx).last_lambda_is_closure, (*ctx).last_lambda_env_type, (*ctx).last_lambda_name};
}

void context_ctx_clear_last_lambda_info(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).last_lambda_is_closure = 0;
    (*ctx).last_lambda_env_type = SLOP_STR("");
    (*ctx).last_lambda_name = SLOP_STR("");
}

void context_ctx_start_function_buffer(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).emit_to_function_buffer = 1;
}

void context_ctx_stop_function_buffer(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (*ctx).emit_to_function_buffer = 0;
}

void context_ctx_flush_function_buffer(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type fn_output = (*ctx).function_output;
        __auto_type count = ((int64_t)((fn_output).len));
        int64_t i = 0;
        while (i < count) {
            __auto_type _mv_238 = ({ __auto_type _lst = fn_output; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_238.has_value) {
                __auto_type line = _mv_238.value;
                ({ __auto_type _lst_p = &((*ctx).output); __auto_type _item = (line); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
            } else if (!_mv_238.has_value) {
            }
            i = (i + 1);
        }
        {
            __auto_type arena = (*ctx).arena;
            (*ctx).function_output = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        }
    }
}

void context_ctx_register_generic_instantiation(context_TranspileContext* ctx, slop_string fn_name, slop_string type_bindings, slop_string c_name, slop_string module_name) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    (void)(({ __auto_type _lst_p = &((*ctx).generic_func_instantiations); __auto_type _item = ((context_GenericFuncInstantiation){fn_name, type_bindings, c_name, module_name}); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
}

uint8_t context_ctx_has_generic_instantiation(context_TranspileContext* ctx, slop_string fn_name, slop_string type_bindings) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    {
        __auto_type instances = (*ctx).generic_func_instantiations;
        __auto_type len = ((int64_t)((instances).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_239 = ({ __auto_type _lst = instances; size_t _idx = (size_t)i; slop_option_context_GenericFuncInstantiation _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_239.has_value) {
                __auto_type inst = _mv_239.value;
                if (string_eq(inst.fn_name, fn_name) && string_eq(inst.type_bindings, type_bindings)) {
                    found = 1;
                }
            } else if (!_mv_239.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_list_context_GenericFuncInstantiation context_ctx_get_generic_instantiations(context_TranspileContext* ctx) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return (*ctx).generic_func_instantiations;
}

slop_string context_mangle_generic_fn_name(context_TranspileContext* ctx, slop_string base_c_name, slop_string type_binding) {
    SLOP_PRE(((ctx != NULL)), "(!= ctx nil)");
    return context_ctx_str3(ctx, base_c_name, SLOP_STR("_"), type_binding);
}

