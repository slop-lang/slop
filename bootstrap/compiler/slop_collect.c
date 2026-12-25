#include "../runtime/slop_runtime.h"
#include "slop_collect.h"

void collect_collect_module(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast);
slop_option_string collect_ast_module_name(slop_list_types_SExpr_ptr ast);
void collect_collect_type_names(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast);
void collect_collect_type_bodies(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast);
void collect_register_type_name(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* expr);
void collect_resolve_type_body(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* expr);
void collect_collect_record_fields(type_env_TypeEnv* env, slop_arena* arena, types_ResolvedType* resolved, types_SExpr* record_expr);
types_SExpr* collect_get_type_arg(types_SExpr* type_expr, int64_t idx);
types_ResolvedType* collect_get_field_type(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* type_expr);
uint8_t collect_is_type_param(slop_string name, slop_list_string type_params);
types_ResolvedType* collect_get_field_type_generic(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* type_expr, slop_list_string type_params);
slop_list_string collect_find_fn_type_params(slop_arena* arena, types_SExpr* fn_form);
types_ResolvedType* collect_find_fn_return_type_generic(type_env_TypeEnv* env, types_SExpr* fn_form, slop_list_string type_params);
types_ResolvedType* collect_extract_spec_return_type_generic(type_env_TypeEnv* env, types_SExpr* spec_form, slop_list_string type_params);
slop_list_types_ResolvedType_ptr collect_collect_fn_spec_params(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* fn_form, slop_list_string type_params);
void collect_set_module_name_from_form(type_env_TypeEnv* env, types_SExpr* module_form);
void collect_register_module_type_names(type_env_TypeEnv* env, types_SExpr* module_form);
void collect_resolve_module_type_bodies(type_env_TypeEnv* env, types_SExpr* module_form);
void collect_check_range_forms(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast);
void collect_check_range_forms_in(type_env_TypeEnv* env, types_SExpr* expr);
uint8_t collect_is_unchecked_range_base(slop_string name);
uint8_t collect_is_range_type_expr(types_SExpr* type_expr);
types_ResolvedType* collect_get_range_base_type(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* type_expr);
slop_string collect_get_type_name_from_expr(types_SExpr* expr);
uint8_t collect_is_reserved_variant_name(slop_string name);
void collect_collect_union_variants(type_env_TypeEnv* env, slop_arena* arena, types_ResolvedType* resolved, types_SExpr* union_expr);
slop_list_types_ResolvedType_ptr collect_get_variant_payload_types(type_env_TypeEnv* env, types_SExpr* variant_form);
slop_option_types_ResolvedType_ptr collect_get_variant_payload_type(type_env_TypeEnv* env, types_SExpr* variant_form);
slop_string collect_checker_get_variant_name(types_SExpr* variant_form);
uint8_t collect_check_type_expr_recursive(types_SExpr* type_expr, slop_string union_name);
uint8_t collect_has_recursive_value_payload(types_SExpr* variant_form, slop_string union_name);
void collect_collect_single_union_variant(type_env_TypeEnv* env, slop_arena* arena, types_ResolvedType* resolved, types_SExpr* variant_form, int64_t variant_idx);
void collect_collect_enum_variants(type_env_TypeEnv* env, types_ResolvedType* enum_type, types_SExpr* enum_expr);
void collect_collect_constants(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast);
void collect_collect_module_constants(type_env_TypeEnv* env, types_SExpr* module_form);
void collect_collect_single_constant(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* const_form);
types_ResolvedType* collect_constant_value_type(type_env_TypeEnv* env, slop_arena* arena, slop_string const_name, types_ResolvedType* declared, types_SExpr* const_form);
types_ResolvedType* collect_get_const_type(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* type_expr);
void collect_collect_functions(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast);
void collect_collect_module_functions(type_env_TypeEnv* env, types_SExpr* module_form);
void collect_collect_ffi_functions(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* ffi_form);
void collect_collect_ffi_function(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* func_decl);
uint8_t collect_ffi_has_variadic(types_SExpr* func_decl);
slop_list_types_ParamInfo collect_collect_ffi_params(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* func_decl);
types_ResolvedType* collect_get_ffi_return_type(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* func_decl);
void collect_collect_single_function(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* fn_form);
uint8_t collect_is_reserved_builtin_name(slop_string name);
uint8_t collect_is_reserved_special_form(slop_string name);
uint8_t collect_is_reserved_special_form_rest(slop_string name);
uint8_t collect_is_reserved_collection_name(slop_string name);
uint8_t collect_is_reserved_collection_name_rest(slop_string name);
uint8_t collect_is_reserved_constructor_name(slop_string name);
uint8_t collect_is_reserved_memory_name(slop_string name);
void collect_report_reserved_name(type_env_TypeEnv* env, slop_string name, slop_string what, int64_t line, int64_t col);
uint8_t collect_is_integer_type_name(slop_string name);
void collect_validate_main_params(type_env_TypeEnv* env, types_SExpr* fn_form, slop_list_types_ParamInfo params);
slop_list_types_ParamInfo collect_collect_fn_params(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* fn_form);
slop_list_types_ParamInfo collect_collect_fn_params_generic(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* fn_form, slop_list_string type_params);
types_ResolvedType* collect_find_fn_return_type(type_env_TypeEnv* env, types_SExpr* fn_form);
types_ResolvedType* collect_checker_extract_spec_return_type(type_env_TypeEnv* env, types_SExpr* spec_form);

void collect_collect_module(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    type_env_env_set_module(env, collect_ast_module_name(ast));
    collect_check_range_forms(env, ast);
    collect_collect_type_names(env, ast);
    resolve_resolve_imports(env, ast);
    collect_collect_type_bodies(env, ast);
    type_env_env_check_variant_collisions(env);
    collect_collect_constants(env, ast);
    collect_collect_functions(env, ast);
    resolve_check_import_shadowing(env, ast);
}

slop_option_string collect_ast_module_name(slop_list_types_SExpr_ptr ast) {
    {
        __auto_type len = ((int64_t)((ast).len));
        slop_option_string result = (slop_option_string){.has_value = false};
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_1320 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1320.has_value) {
                __auto_type expr = _mv_1320.value;
                if (({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); }) && parser_is_form(expr, SLOP_STR("module"))) {
                    __auto_type _mv_1321 = parser_sexpr_list_get(expr, 1);
                    if (_mv_1321.has_value) {
                        __auto_type name_expr = _mv_1321.value;
                        {
                            __auto_type mod_name = parser_sexpr_get_symbol_name(name_expr);
                            if (!(string_eq(mod_name, SLOP_STR("")))) {
                                result = (slop_option_string){.has_value = 1, .value = mod_name};
                            }
                        }
                    } else if (!_mv_1321.has_value) {
                    }
                }
            } else if (!_mv_1320.has_value) {
            }
        }
        return result;
    }
}

void collect_collect_type_names(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type len = ((int64_t)((ast).len));
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_1322 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1322.has_value) {
                __auto_type expr = _mv_1322.value;
                if (parser_is_form(expr, SLOP_STR("type"))) {
                    collect_register_type_name(env, arena, expr);
                } else if (parser_is_form(expr, SLOP_STR("module"))) {
                    collect_register_module_type_names(env, expr);
                } else {
                }
            } else if (!_mv_1322.has_value) {
            }
        }
    }
}

void collect_collect_type_bodies(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type len = ((int64_t)((ast).len));
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_1323 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1323.has_value) {
                __auto_type expr = _mv_1323.value;
                if (parser_is_form(expr, SLOP_STR("type"))) {
                    collect_resolve_type_body(env, arena, expr);
                } else if (parser_is_form(expr, SLOP_STR("module"))) {
                    collect_resolve_module_type_bodies(env, expr);
                } else {
                }
            } else if (!_mv_1323.has_value) {
            }
        }
    }
}

void collect_register_type_name(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type mod_name = type_env_env_get_module(env);
        __auto_type _mv_1324 = (*expr);
        switch (_mv_1324.tag) {
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_1324.data.lst;
                {
                    __auto_type items = lst.items;
                    __auto_type _mv_1325 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_1325.has_value) {
                        __auto_type name_expr = _mv_1325.value;
                        __auto_type _mv_1326 = (*name_expr);
                        switch (_mv_1326.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_1326.data.sym;
                                {
                                    __auto_type type_name = sym.name;
                                    if (types_is_literal_name(type_name) || collect_is_reserved_builtin_name(type_name)) {
                                        collect_report_reserved_name(env, type_name, SLOP_STR("type"), parser_sexpr_line(name_expr), parser_sexpr_col(name_expr));
                                    }
                                    __auto_type _mv_1327 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_1327.has_value) {
                                        __auto_type type_expr = _mv_1327.value;
                                        if (parser_is_form(type_expr, SLOP_STR("enum"))) {
                                            {
                                                __auto_type resolved = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_enum, type_name, mod_name, type_name);
                                                type_env_env_register_type(env, resolved);
                                            }
                                        } else if (parser_is_form(type_expr, SLOP_STR("record"))) {
                                            {
                                                __auto_type resolved = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_record, type_name, mod_name, type_name);
                                                type_env_env_register_type(env, resolved);
                                            }
                                        } else if (parser_is_form(type_expr, SLOP_STR("union"))) {
                                            {
                                                __auto_type resolved = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_union, type_name, mod_name, type_name);
                                                type_env_env_register_type(env, resolved);
                                            }
                                        } else if (collect_is_range_type_expr(type_expr)) {
                                            {
                                                __auto_type resolved = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_range, type_name, mod_name, type_name);
                                                (*resolved).range = types_int_range_expr_bounds(type_expr);
                                                type_env_env_register_type(env, resolved);
                                            }
                                        } else if (parser_is_form(type_expr, SLOP_STR("Map"))) {
                                            {
                                                __auto_type resolved = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_map, type_name, mod_name, SLOP_STR("slop_map*"));
                                                type_env_env_register_type(env, resolved);
                                            }
                                        } else if (parser_is_form(type_expr, SLOP_STR("Set"))) {
                                            {
                                                __auto_type resolved = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, type_name, mod_name, SLOP_STR("slop_map*"));
                                                type_env_env_register_type(env, resolved);
                                            }
                                        } else if (parser_is_form(type_expr, SLOP_STR("List"))) {
                                            {
                                                __auto_type resolved = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_list, type_name, mod_name, SLOP_STR("slop_list_t*"));
                                                type_env_env_register_type(env, resolved);
                                            }
                                        } else if (parser_is_form(type_expr, SLOP_STR("Option"))) {
                                            {
                                                __auto_type resolved = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_option, type_name, mod_name, type_name);
                                                type_env_env_register_type(env, resolved);
                                            }
                                        } else {
                                            {
                                                __auto_type resolved = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, type_name, mod_name, type_name);
                                                type_env_env_register_type(env, resolved);
                                            }
                                        }
                                    } else if (!_mv_1327.has_value) {
                                        {
                                            __auto_type resolved = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, type_name, mod_name, type_name);
                                            type_env_env_register_type(env, resolved);
                                        }
                                    }
                                }
                                break;
                            }
                            default: {
                                break;
                            }
                        }
                    } else if (!_mv_1325.has_value) {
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

void collect_resolve_type_body(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1328 = (*expr);
    switch (_mv_1328.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_1328.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type _mv_1329 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1329.has_value) {
                    __auto_type name_expr = _mv_1329.value;
                    __auto_type _mv_1330 = (*name_expr);
                    switch (_mv_1330.tag) {
                        case types_SExpr_sym:
                        {
                            __auto_type sym = _mv_1330.data.sym;
                            {
                                __auto_type type_name = sym.name;
                                __auto_type _mv_1331 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_1331.has_value) {
                                    __auto_type type_expr = _mv_1331.value;
                                    if (parser_is_form(type_expr, SLOP_STR("enum"))) {
                                        __auto_type _mv_1332 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_1332.has_value) {
                                            __auto_type resolved = _mv_1332.value;
                                            collect_collect_enum_variants(env, resolved, type_expr);
                                        } else if (!_mv_1332.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("record"))) {
                                        __auto_type _mv_1333 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_1333.has_value) {
                                            __auto_type resolved = _mv_1333.value;
                                            collect_collect_record_fields(env, arena, resolved, type_expr);
                                        } else if (!_mv_1333.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("union"))) {
                                        __auto_type _mv_1334 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_1334.has_value) {
                                            __auto_type resolved = _mv_1334.value;
                                            collect_collect_union_variants(env, arena, resolved, type_expr);
                                        } else if (!_mv_1334.has_value) {
                                        }
                                    } else if (collect_is_range_type_expr(type_expr)) {
                                        __auto_type _mv_1335 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_1335.has_value) {
                                            __auto_type resolved = _mv_1335.value;
                                            {
                                                __auto_type base_type = collect_get_range_base_type(env, arena, type_expr);
                                                types_resolved_type_set_inner(resolved, base_type);
                                            }
                                        } else if (!_mv_1335.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("Map"))) {
                                        __auto_type _mv_1336 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_1336.has_value) {
                                            __auto_type resolved = _mv_1336.value;
                                            {
                                                __auto_type key_type = collect_get_field_type(env, arena, collect_get_type_arg(type_expr, 1));
                                                __auto_type val_type = collect_get_field_type(env, arena, collect_get_type_arg(type_expr, 2));
                                                types_resolved_type_set_inner(resolved, key_type);
                                                types_resolved_type_set_inner2(resolved, val_type);
                                            }
                                        } else if (!_mv_1336.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("Set"))) {
                                        __auto_type _mv_1337 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_1337.has_value) {
                                            __auto_type resolved = _mv_1337.value;
                                            {
                                                __auto_type elem_type = collect_get_field_type(env, arena, collect_get_type_arg(type_expr, 1));
                                                types_resolved_type_set_inner(resolved, elem_type);
                                            }
                                        } else if (!_mv_1337.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("List"))) {
                                        __auto_type _mv_1338 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_1338.has_value) {
                                            __auto_type resolved = _mv_1338.value;
                                            {
                                                __auto_type elem_type = collect_get_field_type(env, arena, collect_get_type_arg(type_expr, 1));
                                                types_resolved_type_set_inner(resolved, elem_type);
                                            }
                                        } else if (!_mv_1338.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("Option"))) {
                                        __auto_type _mv_1339 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_1339.has_value) {
                                            __auto_type resolved = _mv_1339.value;
                                            {
                                                __auto_type inner_type = collect_get_field_type(env, arena, collect_get_type_arg(type_expr, 1));
                                                types_resolved_type_set_inner(resolved, inner_type);
                                            }
                                        } else if (!_mv_1339.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("String"))) {
                                        __auto_type _mv_1340 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_1340.has_value) {
                                            __auto_type resolved = _mv_1340.value;
                                            types_resolved_type_set_inner(resolved, type_env_env_get_string_type(env));
                                        } else if (!_mv_1340.has_value) {
                                        }
                                    } else {
                                        {
                                            __auto_type alias_name = parser_sexpr_get_symbol_name(type_expr);
                                            if (!(string_eq(alias_name, SLOP_STR("")))) {
                                                __auto_type _mv_1341 = type_env_env_lookup_own_type(env, type_name);
                                                if (_mv_1341.has_value) {
                                                    __auto_type resolved = _mv_1341.value;
                                                    {
                                                        __auto_type base_type = collect_get_field_type(env, arena, type_expr);
                                                        types_resolved_type_set_inner(resolved, base_type);
                                                    }
                                                } else if (!_mv_1341.has_value) {
                                                }
                                            }
                                        }
                                    }
                                } else if (!_mv_1331.has_value) {
                                }
                            }
                            break;
                        }
                        default: {
                            break;
                        }
                    }
                } else if (!_mv_1329.has_value) {
                }
            }
            break;
        }
        default: {
            break;
        }
    }
}

void collect_collect_record_fields(type_env_TypeEnv* env, slop_arena* arena, types_ResolvedType* resolved, types_SExpr* record_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((resolved != NULL)), "(!= resolved nil)");
    SLOP_PRE(((record_expr != NULL)), "(!= record-expr nil)");
    __auto_type _mv_1342 = (*record_expr);
    switch (_mv_1342.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_1342.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type len = ((int64_t)((items).len));
                for (int64_t i = 1; i < len; i++) {
                    __auto_type _mv_1343 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_1343.has_value) {
                        __auto_type field_form = _mv_1343.value;
                        __auto_type _mv_1344 = (*field_form);
                        switch (_mv_1344.tag) {
                            case types_SExpr_lst:
                            {
                                __auto_type field_lst = _mv_1344.data.lst;
                                {
                                    __auto_type field_items = field_lst.items;
                                    __auto_type _mv_1345 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_1345.has_value) {
                                        __auto_type name_expr = _mv_1345.value;
                                        __auto_type _mv_1346 = (*name_expr);
                                        switch (_mv_1346.tag) {
                                            case types_SExpr_sym:
                                            {
                                                __auto_type name_sym = _mv_1346.data.sym;
                                                __auto_type _mv_1347 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_1347.has_value) {
                                                    __auto_type type_expr = _mv_1347.value;
                                                    {
                                                        __auto_type field_name = name_sym.name;
                                                        __auto_type field_type = collect_get_field_type(env, arena, type_expr);
                                                        __auto_type field = types_resolved_field_new(arena, field_name, field_type, (i - 1));
                                                        ({ __auto_type _lst_p = &((*resolved).fields); __auto_type _item = ((*field)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                    }
                                                } else if (!_mv_1347.has_value) {
                                                }
                                                break;
                                            }
                                            default: {
                                                break;
                                            }
                                        }
                                    } else if (!_mv_1345.has_value) {
                                    }
                                }
                                break;
                            }
                            default: {
                                break;
                            }
                        }
                    } else if (!_mv_1343.has_value) {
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

types_SExpr* collect_get_type_arg(types_SExpr* type_expr, int64_t idx) {
    SLOP_PRE(((type_expr != NULL)), "(!= type-expr nil)");
    __auto_type _mv_1348 = (*type_expr);
    switch (_mv_1348.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_1348.data.lst;
            __auto_type _mv_1349 = ({ __auto_type _lst = lst.items; size_t _idx = (size_t)idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1349.has_value) {
                __auto_type arg = _mv_1349.value;
                return arg;
            } else if (!_mv_1349.has_value) {
                return type_expr;
            }
            SLOP_UNREACHABLE();
        }
        default: {
            return type_expr;
        }
    }
}

types_ResolvedType* collect_get_field_type(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* type_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1350 = (*type_expr);
    switch (_mv_1350.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_1350.data.sym;
            {
                __auto_type type_name = sym.name;
                __auto_type _mv_1351 = type_env_env_lookup_type(env, type_name);
                if (_mv_1351.has_value) {
                    __auto_type t = _mv_1351.value;
                    return t;
                } else if (!_mv_1351.has_value) {
                    if (string_eq(type_name, SLOP_STR("Int"))) {
                        return type_env_env_get_int_type(env);
                    } else if (string_eq(type_name, SLOP_STR("Bool"))) {
                        return type_env_env_get_bool_type(env);
                    } else if (string_eq(type_name, SLOP_STR("String"))) {
                        return type_env_env_get_string_type(env);
                    } else if (string_eq(type_name, SLOP_STR("Unit"))) {
                        return type_env_env_get_unit_type(env);
                    } else {
                        return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, type_name, ((slop_option_string){.has_value = false}), type_name);
                    }
                }
                SLOP_UNREACHABLE();
            }
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_1350.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type _mv_1352 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1352.has_value) {
                    __auto_type head_expr = _mv_1352.value;
                    {
                        __auto_type head_name = parser_sexpr_get_symbol_name(head_expr);
                        if (string_eq(head_name, SLOP_STR("Option"))) {
                            {
                                __auto_type inner_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type(env, arena, inner_expr); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                return type_env_env_make_option_type(env, inner_type);
                            }
                        } else if (string_eq(head_name, SLOP_STR("Ptr"))) {
                            {
                                __auto_type inner_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type(env, arena, inner_expr); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                {
                                    __auto_type inner_name = (*inner_type).name;
                                    __auto_type ptr_name = string_concat(arena, SLOP_STR("Ptr_"), inner_name);
                                    __auto_type ptr_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_ptr, ptr_name, ((slop_option_string){.has_value = false}), SLOP_STR("void*"));
                                    types_resolved_type_set_inner(ptr_type, inner_type);
                                    return ptr_type;
                                }
                            }
                        } else if (string_eq(head_name, SLOP_STR("List"))) {
                            {
                                __auto_type inner_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type(env, arena, inner_expr); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                {
                                    __auto_type list_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_list, SLOP_STR("List"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_list_t*"));
                                    types_resolved_type_set_inner(list_type, inner_type);
                                    return list_type;
                                }
                            }
                        } else if (string_eq(head_name, SLOP_STR("Set"))) {
                            {
                                __auto_type inner_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type(env, arena, inner_expr); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                {
                                    __auto_type set_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, SLOP_STR("Set"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_map*"));
                                    types_resolved_type_set_inner(set_type, inner_type);
                                    return set_type;
                                }
                            }
                        } else if (string_eq(head_name, SLOP_STR("Map"))) {
                            {
                                __auto_type key_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type(env, arena, inner_expr); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                __auto_type val_type = (((((int64_t)((items).len)) >= 3)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type(env, arena, inner_expr); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                {
                                    __auto_type map_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_map, SLOP_STR("Map"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_map*"));
                                    types_resolved_type_set_inner(map_type, key_type);
                                    types_resolved_type_set_inner2(map_type, val_type);
                                    return map_type;
                                }
                            }
                        } else if (string_eq(head_name, SLOP_STR("Result"))) {
                            {
                                __auto_type ok_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type(env, arena, inner_expr); }) : (type_env_env_get_unit_type(env)); }) : type_env_env_get_unit_type(env));
                                __auto_type err_type = (((((int64_t)((items).len)) >= 3)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type(env, arena, inner_expr); }) : (type_env_env_get_unit_type(env)); }) : type_env_env_get_unit_type(env));
                                __auto_type ok_name = (*ok_type).name;
                                __auto_type err_name = (*err_type).name;
                                __auto_type result_name = string_concat(arena, SLOP_STR("Result_"), string_concat(arena, ok_name, string_concat(arena, SLOP_STR("_"), err_name)));
                                __auto_type result_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_result, result_name, ((slop_option_string){.has_value = false}), SLOP_STR("Result"));
                                types_resolved_type_set_inner(result_type, ok_type);
                                types_resolved_type_set_inner2(result_type, err_type);
                                return result_type;
                            }
                        } else {
                            return types_resolved_type_with_range(arena, types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, head_name, ((slop_option_string){.has_value = false}), head_name), types_int_range_expr_bounds(type_expr));
                        }
                    }
                } else if (!_mv_1352.has_value) {
                    return type_env_env_get_unit_type(env);
                }
                SLOP_UNREACHABLE();
            }
        }
        default: {
            return type_env_env_get_unit_type(env);
        }
    }
}

uint8_t collect_is_type_param(slop_string name, slop_list_string type_params) {
    {
        __auto_type len = ((int64_t)((type_params).len));
        uint8_t found = 0;
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_1353 = ({ __auto_type _lst = type_params; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1353.has_value) {
                __auto_type tp = _mv_1353.value;
                if (string_eq(name, tp)) {
                    found = 1;
                }
            } else if (!_mv_1353.has_value) {
            }
        }
        return found;
    }
}

types_ResolvedType* collect_get_field_type_generic(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* type_expr, slop_list_string type_params) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1354 = (*type_expr);
    switch (_mv_1354.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_1354.data.sym;
            {
                __auto_type type_name = sym.name;
                if (collect_is_type_param(type_name, type_params)) {
                    return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_typevar, type_name, ((slop_option_string){.has_value = false}), type_name);
                } else {
                    __auto_type _mv_1355 = type_env_env_lookup_type(env, type_name);
                    if (_mv_1355.has_value) {
                        __auto_type t = _mv_1355.value;
                        return t;
                    } else if (!_mv_1355.has_value) {
                        if (string_eq(type_name, SLOP_STR("Int"))) {
                            return type_env_env_get_int_type(env);
                        } else if (string_eq(type_name, SLOP_STR("Bool"))) {
                            return type_env_env_get_bool_type(env);
                        } else if (string_eq(type_name, SLOP_STR("String"))) {
                            return type_env_env_get_string_type(env);
                        } else if (string_eq(type_name, SLOP_STR("Unit"))) {
                            return type_env_env_get_unit_type(env);
                        } else {
                            return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, type_name, ((slop_option_string){.has_value = false}), type_name);
                        }
                    }
                    SLOP_UNREACHABLE();
                }
            }
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_1354.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type _mv_1356 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_1356.has_value) {
                    __auto_type head_expr = _mv_1356.value;
                    {
                        __auto_type head_name = parser_sexpr_get_symbol_name(head_expr);
                        if (string_eq(head_name, SLOP_STR("Option"))) {
                            {
                                __auto_type inner_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type_generic(env, arena, inner_expr, type_params); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                return type_env_env_make_option_type(env, inner_type);
                            }
                        } else if (string_eq(head_name, SLOP_STR("Ptr"))) {
                            {
                                __auto_type inner_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type_generic(env, arena, inner_expr, type_params); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                {
                                    __auto_type inner_name = (*inner_type).name;
                                    __auto_type ptr_name = string_concat(arena, SLOP_STR("Ptr_"), inner_name);
                                    __auto_type ptr_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_ptr, ptr_name, ((slop_option_string){.has_value = false}), SLOP_STR("void*"));
                                    types_resolved_type_set_inner(ptr_type, inner_type);
                                    return ptr_type;
                                }
                            }
                        } else if (string_eq(head_name, SLOP_STR("List"))) {
                            {
                                __auto_type inner_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type_generic(env, arena, inner_expr, type_params); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                {
                                    __auto_type list_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_list, SLOP_STR("List"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_list_t*"));
                                    types_resolved_type_set_inner(list_type, inner_type);
                                    return list_type;
                                }
                            }
                        } else if (string_eq(head_name, SLOP_STR("Chan"))) {
                            {
                                __auto_type inner_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type_generic(env, arena, inner_expr, type_params); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                {
                                    __auto_type chan_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_chan, SLOP_STR("Chan"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_chan_int*"));
                                    types_resolved_type_set_inner(chan_type, inner_type);
                                    return chan_type;
                                }
                            }
                        } else if (string_eq(head_name, SLOP_STR("Thread"))) {
                            {
                                __auto_type inner_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type_generic(env, arena, inner_expr, type_params); }) : (type_env_env_get_int_type(env)); }) : type_env_env_get_int_type(env));
                                {
                                    __auto_type thread_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_thread, SLOP_STR("Thread"), ((slop_option_string){.has_value = false}), SLOP_STR("slop_thread_int*"));
                                    types_resolved_type_set_inner(thread_type, inner_type);
                                    return thread_type;
                                }
                            }
                        } else if (string_eq(head_name, SLOP_STR("Result"))) {
                            {
                                __auto_type ok_type = (((((int64_t)((items).len)) >= 2)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type_generic(env, arena, inner_expr, type_params); }) : (type_env_env_get_unit_type(env)); }) : type_env_env_get_unit_type(env));
                                __auto_type err_type = (((((int64_t)((items).len)) >= 3)) ? ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type inner_expr = _mv.value; collect_get_field_type_generic(env, arena, inner_expr, type_params); }) : (type_env_env_get_unit_type(env)); }) : type_env_env_get_unit_type(env));
                                __auto_type ok_name = (*ok_type).name;
                                __auto_type err_name = (*err_type).name;
                                __auto_type result_name = string_concat(arena, SLOP_STR("Result_"), string_concat(arena, ok_name, string_concat(arena, SLOP_STR("_"), err_name)));
                                __auto_type result_type = types_resolved_type_new(arena, types_ResolvedTypeKind_rk_result, result_name, ((slop_option_string){.has_value = false}), SLOP_STR("Result"));
                                types_resolved_type_set_inner(result_type, ok_type);
                                types_resolved_type_set_inner2(result_type, err_type);
                                return result_type;
                            }
                        } else if (string_eq(head_name, SLOP_STR("Fn"))) {
                            return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_function, SLOP_STR("Fn"), ((slop_option_string){.has_value = false}), SLOP_STR("void*"));
                        } else {
                            return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_primitive, head_name, ((slop_option_string){.has_value = false}), head_name);
                        }
                    }
                } else if (!_mv_1356.has_value) {
                    return type_env_env_get_unit_type(env);
                }
                SLOP_UNREACHABLE();
            }
        }
        default: {
            return type_env_env_get_unit_type(env);
        }
    }
}

slop_list_string collect_find_fn_type_params(slop_arena* arena, types_SExpr* fn_form) {
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    {
        __auto_type type_params = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type len = parser_sexpr_list_len(fn_form);
        for (int64_t i = 3; i < len; i++) {
            __auto_type _mv_1357 = parser_sexpr_list_get(fn_form, i);
            if (_mv_1357.has_value) {
                __auto_type item = _mv_1357.value;
                if (parser_is_form(item, SLOP_STR("@generic"))) {
                    __auto_type _mv_1358 = parser_sexpr_list_get(item, 1);
                    if (_mv_1358.has_value) {
                        __auto_type params_expr = _mv_1358.value;
                        if (parser_sexpr_is_list(params_expr)) {
                            {
                                __auto_type num_params = parser_sexpr_list_len(params_expr);
                                for (int64_t j = 0; j < num_params; j++) {
                                    __auto_type _mv_1359 = parser_sexpr_list_get(params_expr, j);
                                    if (_mv_1359.has_value) {
                                        __auto_type param_expr = _mv_1359.value;
                                        {
                                            __auto_type param_name = parser_sexpr_get_symbol_name(param_expr);
                                            if (!(string_eq(param_name, SLOP_STR("")))) {
                                                ({ __auto_type _lst_p = &(type_params); __auto_type _item = (param_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                            }
                                        }
                                    } else if (!_mv_1359.has_value) {
                                    }
                                }
                            }
                        }
                    } else if (!_mv_1358.has_value) {
                    }
                }
            } else if (!_mv_1357.has_value) {
            }
        }
        return type_params;
    }
}

types_ResolvedType* collect_find_fn_return_type_generic(type_env_TypeEnv* env, types_SExpr* fn_form, slop_list_string type_params) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    {
        __auto_type len = parser_sexpr_list_len(fn_form);
        uint8_t found = 0;
        types_ResolvedType* found_type = type_env_env_get_unit_type(env);
        for (int64_t i = 3; i < len; i++) {
            __auto_type _mv_1360 = parser_sexpr_list_get(fn_form, i);
            if (_mv_1360.has_value) {
                __auto_type item = _mv_1360.value;
                if (parser_is_form(item, SLOP_STR("@spec"))) {
                    if (!(found)) {
                        found_type = collect_extract_spec_return_type_generic(env, item, type_params);
                        found = 1;
                    }
                }
            } else if (!_mv_1360.has_value) {
            }
        }
        return found_type;
    }
}

types_ResolvedType* collect_extract_spec_return_type_generic(type_env_TypeEnv* env, types_SExpr* spec_form, slop_list_string type_params) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type _mv_1361 = parser_sexpr_list_get(spec_form, 1);
        if (_mv_1361.has_value) {
            __auto_type spec_body = _mv_1361.value;
            if (parser_sexpr_is_list(spec_body)) {
                {
                    __auto_type len = parser_sexpr_list_len(spec_body);
                    __auto_type _mv_1362 = parser_sexpr_list_get(spec_body, (len - 1));
                    if (_mv_1362.has_value) {
                        __auto_type ret_expr = _mv_1362.value;
                        return collect_get_field_type_generic(env, arena, ret_expr, type_params);
                    } else if (!_mv_1362.has_value) {
                        return type_env_env_get_unit_type(env);
                    }
                    SLOP_UNREACHABLE();
                }
            } else {
                return type_env_env_get_unit_type(env);
            }
        } else if (!_mv_1361.has_value) {
            return type_env_env_get_unit_type(env);
        }
        SLOP_UNREACHABLE();
    }
}

slop_list_types_ResolvedType_ptr collect_collect_fn_spec_params(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* fn_form, slop_list_string type_params) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    {
        __auto_type spec_params = ((slop_list_types_ResolvedType_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type len = parser_sexpr_list_len(fn_form);
        for (int64_t i = 3; i < len; i++) {
            __auto_type _mv_1363 = parser_sexpr_list_get(fn_form, i);
            if (_mv_1363.has_value) {
                __auto_type item = _mv_1363.value;
                if (parser_is_form(item, SLOP_STR("@spec"))) {
                    __auto_type _mv_1364 = parser_sexpr_list_get(item, 1);
                    if (_mv_1364.has_value) {
                        __auto_type spec_body = _mv_1364.value;
                        if (parser_sexpr_is_list(spec_body)) {
                            __auto_type _mv_1365 = parser_sexpr_list_get(spec_body, 0);
                            if (_mv_1365.has_value) {
                                __auto_type param_types_expr = _mv_1365.value;
                                if (parser_sexpr_is_list(param_types_expr)) {
                                    {
                                        __auto_type num_ptypes = parser_sexpr_list_len(param_types_expr);
                                        for (int64_t j = 0; j < num_ptypes; j++) {
                                            __auto_type _mv_1366 = parser_sexpr_list_get(param_types_expr, j);
                                            if (_mv_1366.has_value) {
                                                __auto_type ptype_expr = _mv_1366.value;
                                                {
                                                    __auto_type pt = collect_get_field_type_generic(env, arena, ptype_expr, type_params);
                                                    ({ __auto_type _lst_p = &(spec_params); __auto_type _item = (pt); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                }
                                            } else if (!_mv_1366.has_value) {
                                            }
                                        }
                                    }
                                }
                            } else if (!_mv_1365.has_value) {
                            }
                        }
                    } else if (!_mv_1364.has_value) {
                    }
                }
            } else if (!_mv_1363.has_value) {
            }
        }
        return spec_params;
    }
}

void collect_set_module_name_from_form(type_env_TypeEnv* env, types_SExpr* module_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1367 = parser_sexpr_list_get(module_form, 1);
    if (_mv_1367.has_value) {
        __auto_type name_expr = _mv_1367.value;
        {
            __auto_type mod_name = parser_sexpr_get_symbol_name(name_expr);
            if (!(string_eq(mod_name, SLOP_STR("")))) {
                type_env_env_set_module(env, (slop_option_string){.has_value = 1, .value = mod_name});
            }
        }
    } else if (!_mv_1367.has_value) {
    }
}

void collect_register_module_type_names(type_env_TypeEnv* env, types_SExpr* module_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((module_form != NULL)), "(!= module-form nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        if (parser_sexpr_is_list(module_form)) {
            collect_set_module_name_from_form(env, module_form);
            {
                __auto_type len = parser_sexpr_list_len(module_form);
                for (int64_t i = 2; i < len; i++) {
                    __auto_type _mv_1368 = parser_sexpr_list_get(module_form, i);
                    if (_mv_1368.has_value) {
                        __auto_type item = _mv_1368.value;
                        if (parser_is_form(item, SLOP_STR("type"))) {
                            collect_register_type_name(env, arena, item);
                        }
                    } else if (!_mv_1368.has_value) {
                    }
                }
            }
        }
    }
}

void collect_resolve_module_type_bodies(type_env_TypeEnv* env, types_SExpr* module_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((module_form != NULL)), "(!= module-form nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        if (parser_sexpr_is_list(module_form)) {
            collect_set_module_name_from_form(env, module_form);
            {
                __auto_type len = parser_sexpr_list_len(module_form);
                for (int64_t i = 2; i < len; i++) {
                    __auto_type _mv_1369 = parser_sexpr_list_get(module_form, i);
                    if (_mv_1369.has_value) {
                        __auto_type item = _mv_1369.value;
                        if (parser_is_form(item, SLOP_STR("type"))) {
                            collect_resolve_type_body(env, arena, item);
                        }
                    } else if (!_mv_1369.has_value) {
                    }
                }
            }
        }
    }
}

void collect_check_range_forms(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type len = ((int64_t)((ast).len));
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_1370 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1370.has_value) {
                __auto_type expr = _mv_1370.value;
                collect_check_range_forms_in(env, expr);
            } else if (!_mv_1370.has_value) {
            }
        }
    }
}

void collect_check_range_forms_in(type_env_TypeEnv* env, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    if (parser_sexpr_is_list(expr)) {
        {
            __auto_type head = ({ __auto_type _mv = parser_sexpr_list_get(expr, 0); _mv.has_value ? ({ __auto_type h = _mv.value; parser_sexpr_get_symbol_name(h); }) : (SLOP_STR("")); });
            __auto_type line = parser_sexpr_line(expr);
            __auto_type col = parser_sexpr_col(expr);
            __auto_type arena = type_env_env_arena(env);
            if (string_eq(head, SLOP_STR("Int")) && types_range_expr_has_dots(expr)) {
                {
                    __auto_type problem = types_range_expr_problem(expr);
                    if (!(string_eq(problem, SLOP_STR("")))) {
                        type_env_env_add_error(env, problem, line, col);
                    }
                }
            } else {
                if (collect_is_unchecked_range_base(head) && types_range_expr_has_dots(expr)) {
                    type_env_env_add_warning(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("a "); _ll.data[1] = head; _ll.data[2] = SLOP_STR(" range is not enforced yet: only (Int lo .. hi) is checked"); _ll; })), line, col);
                }
                {
                    __auto_type len = parser_sexpr_list_len(expr);
                    for (int64_t i = 0; i < len; i++) {
                        __auto_type _mv_1371 = parser_sexpr_list_get(expr, i);
                        if (_mv_1371.has_value) {
                            __auto_type child = _mv_1371.value;
                            collect_check_range_forms_in(env, child);
                        } else if (!_mv_1371.has_value) {
                        }
                    }
                }
            }
        }
    }
}

uint8_t collect_is_unchecked_range_base(slop_string name) {
    return ((string_eq(name, SLOP_STR("Float"))) || (string_eq(name, SLOP_STR("F32"))) || (string_eq(name, SLOP_STR("F64"))) || (string_eq(name, SLOP_STR("I8"))) || (string_eq(name, SLOP_STR("I16"))) || (string_eq(name, SLOP_STR("I32"))) || (string_eq(name, SLOP_STR("I64"))) || (string_eq(name, SLOP_STR("U8"))) || (string_eq(name, SLOP_STR("U16"))) || (string_eq(name, SLOP_STR("U32"))) || (string_eq(name, SLOP_STR("U64"))) || (string_eq(name, SLOP_STR("String"))) || (string_eq(name, SLOP_STR("Bytes"))) || (string_eq(name, SLOP_STR("List"))));
}

uint8_t collect_is_range_type_expr(types_SExpr* type_expr) {
    if (!(parser_sexpr_is_list(type_expr))) {
        return 0;
    } else {
        if (parser_sexpr_list_len(type_expr) < 2) {
            return 0;
        } else {
            __auto_type _mv_1372 = parser_sexpr_list_get(type_expr, 0);
            if (_mv_1372.has_value) {
                __auto_type first_elem = _mv_1372.value;
                {
                    __auto_type base_name = parser_sexpr_get_symbol_name(first_elem);
                    return (string_eq(base_name, SLOP_STR("Int")) || string_eq(base_name, SLOP_STR("Float")));
                }
            } else if (!_mv_1372.has_value) {
                return 0;
            }
            SLOP_UNREACHABLE();
        }
    }
}

types_ResolvedType* collect_get_range_base_type(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* type_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1373 = parser_sexpr_list_get(type_expr, 0);
    if (_mv_1373.has_value) {
        __auto_type first_elem = _mv_1373.value;
        {
            __auto_type base_name = parser_sexpr_get_symbol_name(first_elem);
            if (string_eq(base_name, SLOP_STR("Int"))) {
                return type_env_env_get_int_type(env);
            } else if (string_eq(base_name, SLOP_STR("Float"))) {
                __auto_type _mv_1374 = type_env_env_lookup_type_builtin(env, SLOP_STR("Float"));
                if (_mv_1374.has_value) {
                    __auto_type t = _mv_1374.value;
                    return t;
                } else if (!_mv_1374.has_value) {
                    return type_env_env_get_int_type(env);
                }
                SLOP_UNREACHABLE();
            } else {
                return type_env_env_get_int_type(env);
            }
        }
    } else if (!_mv_1373.has_value) {
        return type_env_env_get_int_type(env);
    }
    SLOP_UNREACHABLE();
}

slop_string collect_get_type_name_from_expr(types_SExpr* expr) {
    __auto_type _mv_1375 = (*expr);
    switch (_mv_1375.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_1375.data.sym;
            return sym.name;
        }
        default: {
            return SLOP_STR("");
        }
    }
}

uint8_t collect_is_reserved_variant_name(slop_string name) {
    return ((string_eq(name, SLOP_STR("list"))) || (string_eq(name, SLOP_STR("ok"))) || (string_eq(name, SLOP_STR("error"))) || (string_eq(name, SLOP_STR("some"))) || (string_eq(name, SLOP_STR("none"))));
}

void collect_collect_union_variants(type_env_TypeEnv* env, slop_arena* arena, types_ResolvedType* resolved, types_SExpr* union_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((resolved != NULL)), "(!= resolved nil)");
    SLOP_PRE(((union_expr != NULL)), "(!= union-expr nil)");
    if (parser_sexpr_is_list(union_expr)) {
        {
            __auto_type len = parser_sexpr_list_len(union_expr);
            int64_t variant_idx = 0;
            for (int64_t i = 1; i < len; i++) {
                __auto_type _mv_1376 = parser_sexpr_list_get(union_expr, i);
                if (_mv_1376.has_value) {
                    __auto_type variant_form = _mv_1376.value;
                    collect_collect_single_union_variant(env, arena, resolved, variant_form, variant_idx);
                    variant_idx = (variant_idx + 1);
                } else if (!_mv_1376.has_value) {
                }
            }
        }
    }
}

slop_list_types_ResolvedType_ptr collect_get_variant_payload_types(type_env_TypeEnv* env, types_SExpr* variant_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((variant_form != NULL)), "(!= variant-form nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type result = ((slop_list_types_ResolvedType_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type vlen = parser_sexpr_list_len(variant_form);
        for (int64_t idx = 1; idx < vlen; idx++) {
            __auto_type _mv_1377 = parser_sexpr_list_get(variant_form, idx);
            if (_mv_1377.has_value) {
                __auto_type type_expr = _mv_1377.value;
                ({ __auto_type _lst_p = &(result); __auto_type _item = (collect_get_field_type(env, arena, type_expr)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
            } else if (!_mv_1377.has_value) {
            }
        }
        return result;
    }
}

slop_option_types_ResolvedType_ptr collect_get_variant_payload_type(type_env_TypeEnv* env, types_SExpr* variant_form) {
    if (parser_sexpr_list_len(variant_form) <= 1) {
        return (slop_option_types_ResolvedType_ptr){.has_value = false};
    } else {
        __auto_type _mv_1378 = parser_sexpr_list_get(variant_form, 1);
        if (_mv_1378.has_value) {
            __auto_type type_expr = _mv_1378.value;
            return (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = collect_get_field_type(env, type_env_env_arena(env), type_expr)};
        } else if (!_mv_1378.has_value) {
            return (slop_option_types_ResolvedType_ptr){.has_value = false};
        }
        SLOP_UNREACHABLE();
    }
}

slop_string collect_checker_get_variant_name(types_SExpr* variant_form) {
    if (parser_sexpr_is_list(variant_form)) {
        if (parser_sexpr_list_len(variant_form) == 0) {
            return SLOP_STR("");
        } else {
            __auto_type _mv_1379 = parser_sexpr_list_get(variant_form, 0);
            if (_mv_1379.has_value) {
                __auto_type name_expr = _mv_1379.value;
                return parser_sexpr_get_symbol_name(name_expr);
            } else if (!_mv_1379.has_value) {
                return SLOP_STR("");
            }
            SLOP_UNREACHABLE();
        }
    } else {
        __auto_type _mv_1380 = (*variant_form);
        switch (_mv_1380.tag) {
            case types_SExpr_sym:
            {
                __auto_type sym = _mv_1380.data.sym;
                return sym.name;
            }
            default: {
                return SLOP_STR("");
            }
        }
    }
}

uint8_t collect_check_type_expr_recursive(types_SExpr* type_expr, slop_string union_name) {
    SLOP_PRE(((type_expr != NULL)), "(!= type-expr nil)");
    __auto_type _mv_1381 = (*type_expr);
    switch (_mv_1381.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_1381.data.sym;
            return string_eq(sym.name, union_name);
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_1381.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 2) {
                    return 0;
                } else {
                    __auto_type _mv_1382 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_1382.has_value) {
                        __auto_type head = _mv_1382.value;
                        __auto_type _mv_1383 = (*head);
                        switch (_mv_1383.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_1383.data.sym;
                                if (string_eq(sym.name, SLOP_STR("Option"))) {
                                    __auto_type _mv_1384 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_1384.has_value) {
                                        __auto_type inner = _mv_1384.value;
                                        return string_eq(parser_sexpr_get_symbol_name(inner), union_name);
                                    } else if (!_mv_1384.has_value) {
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
                    } else if (!_mv_1382.has_value) {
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

uint8_t collect_has_recursive_value_payload(types_SExpr* variant_form, slop_string union_name) {
    SLOP_PRE(((variant_form != NULL)), "(!= variant-form nil)");
    {
        __auto_type vlen = parser_sexpr_list_len(variant_form);
        uint8_t found = 0;
        for (int64_t idx = 1; idx < vlen; idx++) {
            if (!(found)) {
                __auto_type _mv_1385 = parser_sexpr_list_get(variant_form, idx);
                if (_mv_1385.has_value) {
                    __auto_type type_expr = _mv_1385.value;
                    if (collect_check_type_expr_recursive(type_expr, union_name)) {
                        found = 1;
                    }
                } else if (!_mv_1385.has_value) {
                }
            }
        }
        return found;
    }
}

void collect_collect_single_union_variant(type_env_TypeEnv* env, slop_arena* arena, types_ResolvedType* resolved, types_SExpr* variant_form, int64_t variant_idx) {
    {
        __auto_type vname = collect_checker_get_variant_name(variant_form);
        __auto_type type_name = (*resolved).name;
        __auto_type arena = type_env_env_arena(env);
        if (!(string_eq(vname, SLOP_STR("")))) {
            if (collect_has_recursive_value_payload(variant_form, type_name)) {
                {
                    __auto_type parts = ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("recursive union variant '")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (vname); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("' in type '")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (type_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR("' would create infinite-size struct; use (Ptr ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (type_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(") or (List ")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (type_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    (void)(({ __auto_type _lst_p = &(parts); __auto_type _item = (SLOP_STR(") instead")); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                    type_env_env_add_error(env, std_strlib_string_build(arena, parts), parser_sexpr_line(variant_form), parser_sexpr_col(variant_form));
                }
            }
            if (collect_is_reserved_variant_name(vname)) {
                {
                    __auto_type msg = string_concat(arena, SLOP_STR("union variant '"), string_concat(arena, vname, string_concat(arena, SLOP_STR("' in type '"), string_concat(arena, type_name, SLOP_STR("' shadows built-in form")))));
                    type_env_env_add_warning(env, msg, parser_sexpr_line(variant_form), parser_sexpr_col(variant_form));
                }
            }
            {
                __auto_type payload_type = collect_get_variant_payload_type(env, variant_form);
                __auto_type payload_types = collect_get_variant_payload_types(env, variant_form);
                __auto_type v = types_resolved_variant_new(arena, vname, variant_idx, vname, payload_type, payload_types);
                (void)(({ __auto_type _lst_p = &((*resolved).variants); __auto_type _item = ((*v)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
                type_env_env_register_variant(env, vname, resolved);
            }
        }
    }
}

void collect_collect_enum_variants(type_env_TypeEnv* env, types_ResolvedType* enum_type, types_SExpr* enum_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((enum_type != NULL)), "(!= enum-type nil)");
    SLOP_PRE(((enum_expr != NULL)), "(!= enum-expr nil)");
    __auto_type _mv_1386 = (*enum_expr);
    switch (_mv_1386.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_1386.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type len = ((int64_t)((items).len));
                for (int64_t i = 1; i < len; i++) {
                    __auto_type _mv_1387 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_1387.has_value) {
                        __auto_type variant_expr = _mv_1387.value;
                        __auto_type _mv_1388 = (*variant_expr);
                        switch (_mv_1388.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_1388.data.sym;
                                type_env_env_register_variant(env, sym.name, enum_type);
                                break;
                            }
                            default: {
                                break;
                            }
                        }
                    } else if (!_mv_1387.has_value) {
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

void collect_collect_constants(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type len = ((int64_t)((ast).len));
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_1389 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1389.has_value) {
                __auto_type expr = _mv_1389.value;
                if (parser_is_form(expr, SLOP_STR("const"))) {
                    collect_collect_single_constant(env, arena, expr);
                } else if (parser_is_form(expr, SLOP_STR("module"))) {
                    collect_collect_module_constants(env, expr);
                } else {
                }
            } else if (!_mv_1389.has_value) {
            }
        }
    }
}

void collect_collect_module_constants(type_env_TypeEnv* env, types_SExpr* module_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((module_form != NULL)), "(!= module-form nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        if (parser_sexpr_is_list(module_form)) {
            {
                __auto_type len = parser_sexpr_list_len(module_form);
                for (int64_t i = 2; i < len; i++) {
                    __auto_type _mv_1390 = parser_sexpr_list_get(module_form, i);
                    if (_mv_1390.has_value) {
                        __auto_type item = _mv_1390.value;
                        if (parser_is_form(item, SLOP_STR("const"))) {
                            collect_collect_single_constant(env, arena, item);
                        }
                    } else if (!_mv_1390.has_value) {
                    }
                }
            }
        }
    }
}

void collect_collect_single_constant(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* const_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((const_form != NULL)), "(!= const-form nil)");
    if (parser_sexpr_is_list(const_form)) {
        if (parser_sexpr_list_len(const_form) >= 3) {
            __auto_type _mv_1391 = parser_sexpr_list_get(const_form, 1);
            if (_mv_1391.has_value) {
                __auto_type name_expr = _mv_1391.value;
                {
                    __auto_type const_name = parser_sexpr_get_symbol_name(name_expr);
                    if (!(string_eq(const_name, SLOP_STR("")))) {
                        if (types_is_literal_name(const_name)) {
                            collect_report_reserved_name(env, const_name, SLOP_STR("constant"), parser_sexpr_line(name_expr), parser_sexpr_col(name_expr));
                        }
                        __auto_type _mv_1392 = parser_sexpr_list_get(const_form, 2);
                        if (_mv_1392.has_value) {
                            __auto_type type_expr = _mv_1392.value;
                            {
                                __auto_type declared = collect_get_const_type(env, arena, type_expr);
                                __auto_type const_type = collect_constant_value_type(env, arena, const_name, declared, const_form);
                                type_env_env_register_constant(env, const_name, const_type);
                            }
                        } else if (!_mv_1392.has_value) {
                        }
                    }
                }
            } else if (!_mv_1391.has_value) {
            }
        }
    }
}

types_ResolvedType* collect_constant_value_type(type_env_TypeEnv* env, slop_arena* arena, slop_string const_name, types_ResolvedType* declared, types_SExpr* const_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((declared != NULL)), "(!= declared nil)");
    __auto_type _mv_1393 = parser_sexpr_list_get(const_form, 3);
    if (_mv_1393.has_value) {
        __auto_type value_expr = _mv_1393.value;
        __auto_type _mv_1394 = (*value_expr);
        switch (_mv_1394.tag) {
            case types_SExpr_num:
            {
                __auto_type n = _mv_1394.data.num;
                if (n.is_float) {
                    return declared;
                } else {
                    {
                        __auto_type v = n.int_value;
                        __auto_type exact = types_resolved_type_with_range(arena, declared, (slop_option_types_RangeBounds){.has_value = 1, .value = types_range_bounds_new(1, v, 1, v)});
                        type_env_env_check_range_narrowing(env, std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("constant '"); _ll.data[1] = const_name; _ll.data[2] = SLOP_STR("'"); _ll; })), declared, exact, parser_sexpr_line(value_expr), parser_sexpr_col(value_expr));
                        return exact;
                    }
                }
            }
            default: {
                return declared;
            }
        }
    } else if (!_mv_1393.has_value) {
        return declared;
    }
    SLOP_UNREACHABLE();
}

types_ResolvedType* collect_get_const_type(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* type_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    return collect_get_field_type(env, arena, type_expr);
}

void collect_collect_functions(type_env_TypeEnv* env, slop_list_types_SExpr_ptr ast) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type len = ((int64_t)((ast).len));
        for (int64_t i = 0; i < len; i++) {
            __auto_type _mv_1395 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1395.has_value) {
                __auto_type expr = _mv_1395.value;
                if (parser_is_form(expr, SLOP_STR("fn"))) {
                    collect_collect_single_function(env, arena, expr);
                } else if (parser_is_form(expr, SLOP_STR("module"))) {
                    collect_collect_module_functions(env, expr);
                } else {
                }
            } else if (!_mv_1395.has_value) {
            }
        }
    }
}

void collect_collect_module_functions(type_env_TypeEnv* env, types_SExpr* module_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((module_form != NULL)), "(!= module-form nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        if (parser_sexpr_is_list(module_form)) {
            __auto_type _mv_1396 = parser_sexpr_list_get(module_form, 1);
            if (_mv_1396.has_value) {
                __auto_type name_expr = _mv_1396.value;
                {
                    __auto_type mod_name = parser_sexpr_get_symbol_name(name_expr);
                    if (!(string_eq(mod_name, SLOP_STR("")))) {
                        type_env_env_set_module(env, (slop_option_string){.has_value = 1, .value = mod_name});
                    }
                }
            } else if (!_mv_1396.has_value) {
            }
            {
                __auto_type len = parser_sexpr_list_len(module_form);
                for (int64_t i = 2; i < len; i++) {
                    __auto_type _mv_1397 = parser_sexpr_list_get(module_form, i);
                    if (_mv_1397.has_value) {
                        __auto_type item = _mv_1397.value;
                        if (parser_is_form(item, SLOP_STR("fn"))) {
                            collect_collect_single_function(env, arena, item);
                        } else if (parser_is_form(item, SLOP_STR("ffi"))) {
                            collect_collect_ffi_functions(env, arena, item);
                        } else if (parser_is_form(item, SLOP_STR("ffi-struct"))) {
                            __auto_type _mv_1398 = parser_sexpr_list_get(item, 2);
                            if (_mv_1398.has_value) {
                                __auto_type name_expr = _mv_1398.value;
                                {
                                    __auto_type struct_name = parser_sexpr_get_symbol_name(name_expr);
                                    if (types_is_literal_name(struct_name) || collect_is_reserved_builtin_name(struct_name)) {
                                        collect_report_reserved_name(env, struct_name, SLOP_STR("foreign struct"), parser_sexpr_line(name_expr), parser_sexpr_col(name_expr));
                                    }
                                }
                            } else if (!_mv_1398.has_value) {
                            }
                        } else {
                        }
                    } else if (!_mv_1397.has_value) {
                    }
                }
            }
        }
    }
}

void collect_collect_ffi_functions(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* ffi_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((ffi_form != NULL)), "(!= ffi-form nil)");
    if (parser_sexpr_is_list(ffi_form)) {
        {
            __auto_type len = parser_sexpr_list_len(ffi_form);
            for (int64_t i = 2; i < len; i++) {
                __auto_type _mv_1399 = parser_sexpr_list_get(ffi_form, i);
                if (_mv_1399.has_value) {
                    __auto_type func_decl = _mv_1399.value;
                    collect_collect_ffi_function(env, arena, func_decl);
                } else if (!_mv_1399.has_value) {
                }
            }
        }
    }
}

void collect_collect_ffi_function(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* func_decl) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((func_decl != NULL)), "(!= func-decl nil)");
    if (parser_sexpr_is_list(func_decl)) {
        {
            __auto_type decl_len = parser_sexpr_list_len(func_decl);
            if (decl_len >= 3) {
                __auto_type _mv_1400 = parser_sexpr_list_get(func_decl, 0);
                if (_mv_1400.has_value) {
                    __auto_type name_expr = _mv_1400.value;
                    {
                        __auto_type fn_name = parser_sexpr_get_symbol_name(name_expr);
                        if (!(string_eq(fn_name, SLOP_STR("")))) {
                            {
                                __auto_type mod_opt = type_env_env_get_module(env);
                                __auto_type qualified_name = ((mod_opt.has_value) ? string_concat(arena, mod_opt.value, string_concat(arena, SLOP_STR(":"), fn_name)) : fn_name);
                                __auto_type params = collect_collect_ffi_params(env, arena, func_decl);
                                __auto_type ret_type = collect_get_ffi_return_type(env, arena, func_decl);
                                __auto_type sig = types_fn_signature_new(arena, qualified_name, fn_name, params, ret_type);
                                (*sig).module_name = mod_opt;
                                (*sig).is_variadic = collect_ffi_has_variadic(func_decl);
                                if (types_is_literal_name(fn_name) || collect_is_reserved_builtin_name(fn_name)) {
                                    collect_report_reserved_name(env, fn_name, SLOP_STR("foreign function"), parser_sexpr_line(func_decl), parser_sexpr_col(func_decl));
                                }
                                type_env_env_register_function(env, sig);
                            }
                        }
                    }
                } else if (!_mv_1400.has_value) {
                }
            } else if (decl_len == 2) {
                __auto_type _mv_1401 = parser_sexpr_list_get(func_decl, 0);
                if (_mv_1401.has_value) {
                    __auto_type name_expr = _mv_1401.value;
                    {
                        __auto_type const_name = parser_sexpr_get_symbol_name(name_expr);
                        if (!(string_eq(const_name, SLOP_STR("")))) {
                            __auto_type _mv_1402 = parser_sexpr_list_get(func_decl, 1);
                            if (_mv_1402.has_value) {
                                __auto_type type_expr = _mv_1402.value;
                                {
                                    __auto_type const_type = collect_get_field_type(env, arena, type_expr);
                                    type_env_env_register_constant(env, const_name, const_type);
                                }
                            } else if (!_mv_1402.has_value) {
                            }
                        }
                    }
                } else if (!_mv_1401.has_value) {
                }
            } else {
            }
        }
    }
}

uint8_t collect_ffi_has_variadic(types_SExpr* func_decl) {
    SLOP_PRE(((func_decl != NULL)), "(!= func-decl nil)");
    {
        __auto_type len = parser_sexpr_list_len(func_decl);
        if (len >= 4) {
            __auto_type _mv_1403 = parser_sexpr_list_get(func_decl, (len - 1));
            if (_mv_1403.has_value) {
                __auto_type last_expr = _mv_1403.value;
                return string_eq(parser_sexpr_get_symbol_name(last_expr), SLOP_STR(":variadic"));
            } else if (!_mv_1403.has_value) {
                return 0;
            }
            SLOP_UNREACHABLE();
        } else {
            return 0;
        }
    }
}

slop_list_types_ParamInfo collect_collect_ffi_params(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* func_decl) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type params = ((slop_list_types_ParamInfo){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type _mv_1404 = parser_sexpr_list_get(func_decl, 1);
        if (_mv_1404.has_value) {
            __auto_type params_expr = _mv_1404.value;
            if (parser_sexpr_is_list(params_expr)) {
                {
                    __auto_type num_params = parser_sexpr_list_len(params_expr);
                    for (int64_t j = 0; j < num_params; j++) {
                        __auto_type _mv_1405 = parser_sexpr_list_get(params_expr, j);
                        if (_mv_1405.has_value) {
                            __auto_type param_form = _mv_1405.value;
                            if (parser_sexpr_is_list(param_form)) {
                                if (parser_sexpr_list_len(param_form) >= 2) {
                                    __auto_type _mv_1406 = parser_sexpr_list_get(param_form, 0);
                                    if (_mv_1406.has_value) {
                                        __auto_type pname_expr = _mv_1406.value;
                                        {
                                            __auto_type param_name = parser_sexpr_get_symbol_name(pname_expr);
                                            if (!(string_eq(param_name, SLOP_STR("")))) {
                                                __auto_type _mv_1407 = parser_sexpr_list_get(param_form, 1);
                                                if (_mv_1407.has_value) {
                                                    __auto_type ptype_expr = _mv_1407.value;
                                                    {
                                                        __auto_type param_type = collect_get_field_type(env, arena, ptype_expr);
                                                        __auto_type info = types_param_info_new(arena, param_name, param_type);
                                                        ({ __auto_type _lst_p = &(params); __auto_type _item = ((*info)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                    }
                                                } else if (!_mv_1407.has_value) {
                                                }
                                            }
                                        }
                                    } else if (!_mv_1406.has_value) {
                                    }
                                }
                            }
                        } else if (!_mv_1405.has_value) {
                        }
                    }
                }
            }
        } else if (!_mv_1404.has_value) {
        }
        return params;
    }
}

types_ResolvedType* collect_get_ffi_return_type(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* func_decl) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_1408 = parser_sexpr_list_get(func_decl, 2);
    if (_mv_1408.has_value) {
        __auto_type ret_expr = _mv_1408.value;
        return collect_get_field_type(env, arena, ret_expr);
    } else if (!_mv_1408.has_value) {
        return type_env_env_get_unit_type(env);
    }
    SLOP_UNREACHABLE();
}

void collect_collect_single_function(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* fn_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    if (parser_sexpr_is_list(fn_form)) {
        if (parser_sexpr_list_len(fn_form) >= 3) {
            __auto_type _mv_1409 = parser_sexpr_list_get(fn_form, 1);
            if (_mv_1409.has_value) {
                __auto_type name_expr = _mv_1409.value;
                {
                    __auto_type fn_name = parser_sexpr_get_symbol_name(name_expr);
                    if (!(string_eq(fn_name, SLOP_STR("")))) {
                        {
                            __auto_type mod_opt = type_env_env_get_module(env);
                            __auto_type qualified_name = ((mod_opt.has_value) ? string_concat(arena, mod_opt.value, string_concat(arena, SLOP_STR(":"), fn_name)) : fn_name);
                            __auto_type type_params = collect_find_fn_type_params(arena, fn_form);
                            __auto_type has_generics = (((int64_t)((type_params).len)) > 0);
                            __auto_type concrete_params = collect_collect_fn_params(env, arena, fn_form);
                            __auto_type params = ((has_generics) ? collect_collect_fn_params_generic(env, arena, fn_form, type_params) : concrete_params);
                            __auto_type ret_type = ((has_generics) ? collect_find_fn_return_type_generic(env, fn_form, type_params) : collect_find_fn_return_type(env, fn_form));
                            __auto_type sig = types_fn_signature_new(arena, qualified_name, fn_name, params, ret_type);
                            (*sig).module_name = mod_opt;
                            if (has_generics) {
                                (*sig).type_params = type_params;
                            }
                            if (string_eq(fn_name, SLOP_STR("main"))) {
                                collect_validate_main_params(env, fn_form, concrete_params);
                            }
                            if (types_is_literal_name(fn_name) || collect_is_reserved_builtin_name(fn_name)) {
                                collect_report_reserved_name(env, fn_name, SLOP_STR("function"), parser_sexpr_line(fn_form), parser_sexpr_col(fn_form));
                            }
                            type_env_env_register_function(env, sig);
                        }
                    }
                }
            } else if (!_mv_1409.has_value) {
            }
        }
    }
}

uint8_t collect_is_reserved_builtin_name(slop_string name) {
    return (collect_is_reserved_special_form(name) || (collect_is_reserved_collection_name(name) || (collect_is_reserved_constructor_name(name) || collect_is_reserved_memory_name(name))));
}

uint8_t collect_is_reserved_special_form(slop_string name) {
    return (string_eq(name, SLOP_STR("!=")) || (string_eq(name, SLOP_STR("not")) || (string_eq(name, SLOP_STR("if")) || (string_eq(name, SLOP_STR("let")) || (string_eq(name, SLOP_STR("let*")) || (string_eq(name, SLOP_STR("while")) || (string_eq(name, SLOP_STR("break")) || (string_eq(name, SLOP_STR("continue")) || (string_eq(name, SLOP_STR("@")) || (string_eq(name, SLOP_STR("do")) || (string_eq(name, SLOP_STR("when")) || (string_eq(name, SLOP_STR("set!")) || collect_is_reserved_special_form_rest(name)))))))))))));
}

uint8_t collect_is_reserved_special_form_rest(slop_string name) {
    return (string_eq(name, SLOP_STR("match")) || (string_eq(name, SLOP_STR("deref")) || (string_eq(name, SLOP_STR(".")) || (string_eq(name, SLOP_STR("cast")) || (string_eq(name, SLOP_STR("c-inline")) || (string_eq(name, SLOP_STR("sizeof")) || (string_eq(name, SLOP_STR("addr")) || (string_eq(name, SLOP_STR("quote")) || (string_eq(name, SLOP_STR("cond")) || (string_eq(name, SLOP_STR("for")) || (string_eq(name, SLOP_STR("for-each")) || (string_eq(name, SLOP_STR("fn")) || (string_eq(name, SLOP_STR("with-arena")) || string_eq(name, SLOP_STR("?")))))))))))))));
}

uint8_t collect_is_reserved_collection_name(slop_string name) {
    return (string_eq(name, SLOP_STR("list")) || (string_eq(name, SLOP_STR("list-new")) || (string_eq(name, SLOP_STR("list-len")) || (string_eq(name, SLOP_STR("list-get")) || (string_eq(name, SLOP_STR("list-pop")) || (string_eq(name, SLOP_STR("list-push")) || (string_eq(name, SLOP_STR("list-set")) || (string_eq(name, SLOP_STR("map-new")) || (string_eq(name, SLOP_STR("map-put")) || (string_eq(name, SLOP_STR("map-get")) || collect_is_reserved_collection_name_rest(name)))))))))));
}

uint8_t collect_is_reserved_collection_name_rest(slop_string name) {
    return ((string_eq(name, SLOP_STR("map-has"))) || (string_eq(name, SLOP_STR("map-keys"))) || (string_eq(name, SLOP_STR("map-remove"))) || (string_eq(name, SLOP_STR("map-len"))) || (string_eq(name, SLOP_STR("set"))) || (string_eq(name, SLOP_STR("set-new"))) || (string_eq(name, SLOP_STR("set-put"))) || (string_eq(name, SLOP_STR("set-has"))) || (string_eq(name, SLOP_STR("set-remove"))) || (string_eq(name, SLOP_STR("set-elements"))) || (string_eq(name, SLOP_STR("set-len"))));
}

uint8_t collect_is_reserved_constructor_name(slop_string name) {
    return (string_eq(name, SLOP_STR("some")) || (string_eq(name, SLOP_STR("none")) || (string_eq(name, SLOP_STR("ok")) || (string_eq(name, SLOP_STR("error")) || (string_eq(name, SLOP_STR("record-new")) || (string_eq(name, SLOP_STR("union-new")) || (string_eq(name, SLOP_STR("is-none")) || string_eq(name, SLOP_STR("is-some")))))))));
}

uint8_t collect_is_reserved_memory_name(slop_string name) {
    return (string_eq(name, SLOP_STR("arena-alloc")) || (string_eq(name, SLOP_STR("arena-new")) || string_eq(name, SLOP_STR("arena-free"))));
}

void collect_report_reserved_name(type_env_TypeEnv* env, slop_string name, slop_string what, int64_t line, int64_t col) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type msg = ((types_is_literal_name(name)) ? types_literal_name_message(arena, name, what) : string_concat(arena, SLOP_STR("'"), string_concat(arena, name, string_concat(arena, SLOP_STR("' is a builtin and cannot be redefined as a "), string_concat(arena, what, SLOP_STR(" - rename it"))))));
        type_env_env_add_error(env, msg, line, col);
    }
}

uint8_t collect_is_integer_type_name(slop_string name) {
    return ((string_eq(name, SLOP_STR("Int"))) || (string_eq(name, SLOP_STR("I8"))) || (string_eq(name, SLOP_STR("I16"))) || (string_eq(name, SLOP_STR("I32"))) || (string_eq(name, SLOP_STR("I64"))) || (string_eq(name, SLOP_STR("U8"))) || (string_eq(name, SLOP_STR("U16"))) || (string_eq(name, SLOP_STR("U32"))) || (string_eq(name, SLOP_STR("U64"))));
}

void collect_validate_main_params(type_env_TypeEnv* env, types_SExpr* fn_form, slop_list_types_ParamInfo params) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    {
        __auto_type num_params = ((int64_t)((params).len));
        __auto_type line = parser_sexpr_line(fn_form);
        __auto_type col = parser_sexpr_col(fn_form);
        if (num_params == 0) {
        } else if (num_params == 2) {
            __auto_type _mv_1410 = ({ __auto_type _lst = params; size_t _idx = (size_t)0; slop_option_types_ParamInfo _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1410.has_value) {
                __auto_type p0 = _mv_1410.value;
                {
                    __auto_type t0 = p0.param_type;
                    if (t0 != NULL) {
                        {
                            __auto_type name0 = (*t0).name;
                            if (!(collect_is_integer_type_name(name0))) {
                                type_env_env_add_error(env, SLOP_STR("main's first parameter must be an integer type (e.g., Int for argc)"), line, col);
                            }
                        }
                    }
                }
            } else if (!_mv_1410.has_value) {
            }
            __auto_type _mv_1411 = ({ __auto_type _lst = params; size_t _idx = (size_t)1; slop_option_types_ParamInfo _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_1411.has_value) {
                __auto_type p1 = _mv_1411.value;
                {
                    __auto_type t1 = p1.param_type;
                    if (t1 != NULL) {
                        if (!(types_resolved_type_is_pointer(t1))) {
                            type_env_env_add_error(env, SLOP_STR("main's second parameter must be a pointer type (e.g., (Ptr (Ptr U8)) for argv)"), line, col);
                        }
                    }
                }
            } else if (!_mv_1411.has_value) {
            }
        } else {
            type_env_env_add_error(env, SLOP_STR("main function must have either no parameters or exactly two parameters (argc: Int, argv: (Ptr (Ptr U8)))"), line, col);
        }
    }
}

slop_list_types_ParamInfo collect_collect_fn_params(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* fn_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    {
        __auto_type params = ((slop_list_types_ParamInfo){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type _mv_1412 = parser_sexpr_list_get(fn_form, 2);
        if (_mv_1412.has_value) {
            __auto_type params_expr = _mv_1412.value;
            if (parser_sexpr_is_list(params_expr)) {
                {
                    __auto_type num_params = parser_sexpr_list_len(params_expr);
                    for (int64_t i = 0; i < num_params; i++) {
                        __auto_type _mv_1413 = parser_sexpr_list_get(params_expr, i);
                        if (_mv_1413.has_value) {
                            __auto_type param_form = _mv_1413.value;
                            if (parser_sexpr_is_list(param_form) && (parser_sexpr_list_len(param_form) >= 2)) {
                                __auto_type _mv_1414 = parser_sexpr_list_get(param_form, 0);
                                if (_mv_1414.has_value) {
                                    __auto_type first_expr = _mv_1414.value;
                                    {
                                        __auto_type first_name = parser_sexpr_get_symbol_name(first_expr);
                                        if (parser_sexpr_list_len(param_form) >= 3) {
                                            if (parser_sexpr_list_len(param_form) >= 3) {
                                                __auto_type _mv_1415 = parser_sexpr_list_get(param_form, 1);
                                                if (_mv_1415.has_value) {
                                                    __auto_type name_expr = _mv_1415.value;
                                                    {
                                                        __auto_type param_name = parser_sexpr_get_symbol_name(name_expr);
                                                        if (!(string_eq(param_name, SLOP_STR("")))) {
                                                            __auto_type _mv_1416 = parser_sexpr_list_get(param_form, 2);
                                                            if (_mv_1416.has_value) {
                                                                __auto_type type_expr = _mv_1416.value;
                                                                {
                                                                    __auto_type param_type = collect_get_field_type(env, arena, type_expr);
                                                                    __auto_type info = types_param_info_new(arena, param_name, param_type);
                                                                    ({ __auto_type _lst_p = &(params); __auto_type _item = ((*info)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                                }
                                                            } else if (!_mv_1416.has_value) {
                                                            }
                                                        }
                                                    }
                                                } else if (!_mv_1415.has_value) {
                                                }
                                            }
                                        } else {
                                            if (!(string_eq(first_name, SLOP_STR("")))) {
                                                __auto_type _mv_1417 = parser_sexpr_list_get(param_form, 1);
                                                if (_mv_1417.has_value) {
                                                    __auto_type type_expr = _mv_1417.value;
                                                    {
                                                        __auto_type param_type = collect_get_field_type(env, arena, type_expr);
                                                        __auto_type info = types_param_info_new(arena, first_name, param_type);
                                                        ({ __auto_type _lst_p = &(params); __auto_type _item = ((*info)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                    }
                                                } else if (!_mv_1417.has_value) {
                                                }
                                            }
                                        }
                                    }
                                } else if (!_mv_1414.has_value) {
                                }
                            }
                        } else if (!_mv_1413.has_value) {
                        }
                    }
                }
            }
        } else if (!_mv_1412.has_value) {
        }
        return params;
    }
}

slop_list_types_ParamInfo collect_collect_fn_params_generic(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* fn_form, slop_list_string type_params) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    {
        __auto_type params = ((slop_list_types_ParamInfo){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type _mv_1418 = parser_sexpr_list_get(fn_form, 2);
        if (_mv_1418.has_value) {
            __auto_type params_expr = _mv_1418.value;
            if (parser_sexpr_is_list(params_expr)) {
                {
                    __auto_type num_params = parser_sexpr_list_len(params_expr);
                    for (int64_t i = 0; i < num_params; i++) {
                        __auto_type _mv_1419 = parser_sexpr_list_get(params_expr, i);
                        if (_mv_1419.has_value) {
                            __auto_type param_form = _mv_1419.value;
                            if (parser_sexpr_is_list(param_form) && (parser_sexpr_list_len(param_form) >= 2)) {
                                __auto_type _mv_1420 = parser_sexpr_list_get(param_form, 0);
                                if (_mv_1420.has_value) {
                                    __auto_type first_expr = _mv_1420.value;
                                    {
                                        __auto_type first_name = parser_sexpr_get_symbol_name(first_expr);
                                        if (parser_sexpr_list_len(param_form) >= 3) {
                                            if (parser_sexpr_list_len(param_form) >= 3) {
                                                __auto_type _mv_1421 = parser_sexpr_list_get(param_form, 1);
                                                if (_mv_1421.has_value) {
                                                    __auto_type name_expr = _mv_1421.value;
                                                    {
                                                        __auto_type param_name = parser_sexpr_get_symbol_name(name_expr);
                                                        if (!(string_eq(param_name, SLOP_STR("")))) {
                                                            __auto_type _mv_1422 = parser_sexpr_list_get(param_form, 2);
                                                            if (_mv_1422.has_value) {
                                                                __auto_type type_expr = _mv_1422.value;
                                                                {
                                                                    __auto_type param_type = collect_get_field_type_generic(env, arena, type_expr, type_params);
                                                                    __auto_type info = types_param_info_new(arena, param_name, param_type);
                                                                    ({ __auto_type _lst_p = &(params); __auto_type _item = ((*info)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                                }
                                                            } else if (!_mv_1422.has_value) {
                                                            }
                                                        }
                                                    }
                                                } else if (!_mv_1421.has_value) {
                                                }
                                            }
                                        } else {
                                            if (!(string_eq(first_name, SLOP_STR("")))) {
                                                __auto_type _mv_1423 = parser_sexpr_list_get(param_form, 1);
                                                if (_mv_1423.has_value) {
                                                    __auto_type type_expr = _mv_1423.value;
                                                    {
                                                        __auto_type param_type = collect_get_field_type_generic(env, arena, type_expr, type_params);
                                                        __auto_type info = types_param_info_new(arena, first_name, param_type);
                                                        ({ __auto_type _lst_p = &(params); __auto_type _item = ((*info)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                    }
                                                } else if (!_mv_1423.has_value) {
                                                }
                                            }
                                        }
                                    }
                                } else if (!_mv_1420.has_value) {
                                }
                            }
                        } else if (!_mv_1419.has_value) {
                        }
                    }
                }
            }
        } else if (!_mv_1418.has_value) {
        }
        return params;
    }
}

types_ResolvedType* collect_find_fn_return_type(type_env_TypeEnv* env, types_SExpr* fn_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    {
        __auto_type len = parser_sexpr_list_len(fn_form);
        uint8_t found = 0;
        types_ResolvedType* found_type = type_env_env_get_unit_type(env);
        for (int64_t i = 3; i < len; i++) {
            __auto_type _mv_1424 = parser_sexpr_list_get(fn_form, i);
            if (_mv_1424.has_value) {
                __auto_type item = _mv_1424.value;
                if (parser_is_form(item, SLOP_STR("@spec"))) {
                    if (!(found)) {
                        found_type = collect_checker_extract_spec_return_type(env, item);
                        found = 1;
                    }
                }
            } else if (!_mv_1424.has_value) {
            }
        }
        return found_type;
    }
}

types_ResolvedType* collect_checker_extract_spec_return_type(type_env_TypeEnv* env, types_SExpr* spec_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type _mv_1425 = parser_sexpr_list_get(spec_form, 1);
        if (_mv_1425.has_value) {
            __auto_type spec_body = _mv_1425.value;
            if (parser_sexpr_is_list(spec_body)) {
                {
                    __auto_type len = parser_sexpr_list_len(spec_body);
                    __auto_type _mv_1426 = parser_sexpr_list_get(spec_body, (len - 1));
                    if (_mv_1426.has_value) {
                        __auto_type ret_expr = _mv_1426.value;
                        return collect_get_field_type(env, arena, ret_expr);
                    } else if (!_mv_1426.has_value) {
                        return type_env_env_get_unit_type(env);
                    }
                    SLOP_UNREACHABLE();
                }
            } else {
                return type_env_env_get_unit_type(env);
            }
        } else if (!_mv_1425.has_value) {
            return type_env_env_get_unit_type(env);
        }
        SLOP_UNREACHABLE();
    }
}

