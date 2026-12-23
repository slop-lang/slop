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
            __auto_type _mv_150 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_150.has_value) {
                __auto_type expr = _mv_150.value;
                if (({ __auto_type _mv = result; _mv.has_value ? ({ __auto_type _ = _mv.value; 0; }) : (1); }) && parser_is_form(expr, SLOP_STR("module"))) {
                    __auto_type _mv_151 = parser_sexpr_list_get(expr, 1);
                    if (_mv_151.has_value) {
                        __auto_type name_expr = _mv_151.value;
                        {
                            __auto_type mod_name = parser_sexpr_get_symbol_name(name_expr);
                            if (!(string_eq(mod_name, SLOP_STR("")))) {
                                result = (slop_option_string){.has_value = 1, .value = mod_name};
                            }
                        }
                    } else if (!_mv_151.has_value) {
                    }
                }
            } else if (!_mv_150.has_value) {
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
            __auto_type _mv_152 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_152.has_value) {
                __auto_type expr = _mv_152.value;
                if (parser_is_form(expr, SLOP_STR("type"))) {
                    collect_register_type_name(env, arena, expr);
                } else if (parser_is_form(expr, SLOP_STR("module"))) {
                    collect_register_module_type_names(env, expr);
                } else {
                }
            } else if (!_mv_152.has_value) {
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
            __auto_type _mv_153 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_153.has_value) {
                __auto_type expr = _mv_153.value;
                if (parser_is_form(expr, SLOP_STR("type"))) {
                    collect_resolve_type_body(env, arena, expr);
                } else if (parser_is_form(expr, SLOP_STR("module"))) {
                    collect_resolve_module_type_bodies(env, expr);
                } else {
                }
            } else if (!_mv_153.has_value) {
            }
        }
    }
}

void collect_register_type_name(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type mod_name = type_env_env_get_module(env);
        __auto_type _mv_154 = (*expr);
        switch (_mv_154.tag) {
            case types_SExpr_lst:
            {
                __auto_type lst = _mv_154.data.lst;
                {
                    __auto_type items = lst.items;
                    __auto_type _mv_155 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_155.has_value) {
                        __auto_type name_expr = _mv_155.value;
                        __auto_type _mv_156 = (*name_expr);
                        switch (_mv_156.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_156.data.sym;
                                {
                                    __auto_type type_name = sym.name;
                                    if (types_is_literal_name(type_name) || collect_is_reserved_builtin_name(type_name)) {
                                        collect_report_reserved_name(env, type_name, SLOP_STR("type"), parser_sexpr_line(name_expr), parser_sexpr_col(name_expr));
                                    }
                                    __auto_type _mv_157 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_157.has_value) {
                                        __auto_type type_expr = _mv_157.value;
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
                                    } else if (!_mv_157.has_value) {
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
                    } else if (!_mv_155.has_value) {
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
    __auto_type _mv_158 = (*expr);
    switch (_mv_158.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_158.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type _mv_159 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_159.has_value) {
                    __auto_type name_expr = _mv_159.value;
                    __auto_type _mv_160 = (*name_expr);
                    switch (_mv_160.tag) {
                        case types_SExpr_sym:
                        {
                            __auto_type sym = _mv_160.data.sym;
                            {
                                __auto_type type_name = sym.name;
                                __auto_type _mv_161 = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                if (_mv_161.has_value) {
                                    __auto_type type_expr = _mv_161.value;
                                    if (parser_is_form(type_expr, SLOP_STR("enum"))) {
                                        __auto_type _mv_162 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_162.has_value) {
                                            __auto_type resolved = _mv_162.value;
                                            collect_collect_enum_variants(env, resolved, type_expr);
                                        } else if (!_mv_162.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("record"))) {
                                        __auto_type _mv_163 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_163.has_value) {
                                            __auto_type resolved = _mv_163.value;
                                            collect_collect_record_fields(env, arena, resolved, type_expr);
                                        } else if (!_mv_163.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("union"))) {
                                        __auto_type _mv_164 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_164.has_value) {
                                            __auto_type resolved = _mv_164.value;
                                            collect_collect_union_variants(env, arena, resolved, type_expr);
                                        } else if (!_mv_164.has_value) {
                                        }
                                    } else if (collect_is_range_type_expr(type_expr)) {
                                        __auto_type _mv_165 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_165.has_value) {
                                            __auto_type resolved = _mv_165.value;
                                            {
                                                __auto_type base_type = collect_get_range_base_type(env, arena, type_expr);
                                                types_resolved_type_set_inner(resolved, base_type);
                                            }
                                        } else if (!_mv_165.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("Map"))) {
                                        __auto_type _mv_166 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_166.has_value) {
                                            __auto_type resolved = _mv_166.value;
                                            {
                                                __auto_type key_type = collect_get_field_type(env, arena, collect_get_type_arg(type_expr, 1));
                                                __auto_type val_type = collect_get_field_type(env, arena, collect_get_type_arg(type_expr, 2));
                                                types_resolved_type_set_inner(resolved, key_type);
                                                types_resolved_type_set_inner2(resolved, val_type);
                                            }
                                        } else if (!_mv_166.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("Set"))) {
                                        __auto_type _mv_167 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_167.has_value) {
                                            __auto_type resolved = _mv_167.value;
                                            {
                                                __auto_type elem_type = collect_get_field_type(env, arena, collect_get_type_arg(type_expr, 1));
                                                types_resolved_type_set_inner(resolved, elem_type);
                                            }
                                        } else if (!_mv_167.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("List"))) {
                                        __auto_type _mv_168 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_168.has_value) {
                                            __auto_type resolved = _mv_168.value;
                                            {
                                                __auto_type elem_type = collect_get_field_type(env, arena, collect_get_type_arg(type_expr, 1));
                                                types_resolved_type_set_inner(resolved, elem_type);
                                            }
                                        } else if (!_mv_168.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("Option"))) {
                                        __auto_type _mv_169 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_169.has_value) {
                                            __auto_type resolved = _mv_169.value;
                                            {
                                                __auto_type inner_type = collect_get_field_type(env, arena, collect_get_type_arg(type_expr, 1));
                                                types_resolved_type_set_inner(resolved, inner_type);
                                            }
                                        } else if (!_mv_169.has_value) {
                                        }
                                    } else if (parser_is_form(type_expr, SLOP_STR("String"))) {
                                        __auto_type _mv_170 = type_env_env_lookup_own_type(env, type_name);
                                        if (_mv_170.has_value) {
                                            __auto_type resolved = _mv_170.value;
                                            types_resolved_type_set_inner(resolved, type_env_env_get_string_type(env));
                                        } else if (!_mv_170.has_value) {
                                        }
                                    } else {
                                        {
                                            __auto_type alias_name = parser_sexpr_get_symbol_name(type_expr);
                                            if (!(string_eq(alias_name, SLOP_STR("")))) {
                                                __auto_type _mv_171 = type_env_env_lookup_own_type(env, type_name);
                                                if (_mv_171.has_value) {
                                                    __auto_type resolved = _mv_171.value;
                                                    {
                                                        __auto_type base_type = collect_get_field_type(env, arena, type_expr);
                                                        types_resolved_type_set_inner(resolved, base_type);
                                                    }
                                                } else if (!_mv_171.has_value) {
                                                }
                                            }
                                        }
                                    }
                                } else if (!_mv_161.has_value) {
                                }
                            }
                            break;
                        }
                        default: {
                            break;
                        }
                    }
                } else if (!_mv_159.has_value) {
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
    __auto_type _mv_172 = (*record_expr);
    switch (_mv_172.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_172.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type len = ((int64_t)((items).len));
                for (int64_t i = 1; i < len; i++) {
                    __auto_type _mv_173 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_173.has_value) {
                        __auto_type field_form = _mv_173.value;
                        __auto_type _mv_174 = (*field_form);
                        switch (_mv_174.tag) {
                            case types_SExpr_lst:
                            {
                                __auto_type field_lst = _mv_174.data.lst;
                                {
                                    __auto_type field_items = field_lst.items;
                                    __auto_type _mv_175 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_175.has_value) {
                                        __auto_type name_expr = _mv_175.value;
                                        __auto_type _mv_176 = (*name_expr);
                                        switch (_mv_176.tag) {
                                            case types_SExpr_sym:
                                            {
                                                __auto_type name_sym = _mv_176.data.sym;
                                                __auto_type _mv_177 = ({ __auto_type _lst = field_items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                                if (_mv_177.has_value) {
                                                    __auto_type type_expr = _mv_177.value;
                                                    {
                                                        __auto_type field_name = name_sym.name;
                                                        __auto_type field_type = collect_get_field_type(env, arena, type_expr);
                                                        __auto_type field = types_resolved_field_new(arena, field_name, field_type, (i - 1));
                                                        ({ __auto_type _lst_p = &((*resolved).fields); __auto_type _item = ((*field)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                    }
                                                } else if (!_mv_177.has_value) {
                                                }
                                                break;
                                            }
                                            default: {
                                                break;
                                            }
                                        }
                                    } else if (!_mv_175.has_value) {
                                    }
                                }
                                break;
                            }
                            default: {
                                break;
                            }
                        }
                    } else if (!_mv_173.has_value) {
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
    __auto_type _mv_178 = (*type_expr);
    switch (_mv_178.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_178.data.lst;
            __auto_type _mv_179 = ({ __auto_type _lst = lst.items; size_t _idx = (size_t)idx; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_179.has_value) {
                __auto_type arg = _mv_179.value;
                return arg;
            } else if (!_mv_179.has_value) {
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
    __auto_type _mv_180 = (*type_expr);
    switch (_mv_180.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_180.data.sym;
            {
                __auto_type type_name = sym.name;
                __auto_type _mv_181 = type_env_env_lookup_type(env, type_name);
                if (_mv_181.has_value) {
                    __auto_type t = _mv_181.value;
                    return t;
                } else if (!_mv_181.has_value) {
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
            __auto_type lst = _mv_180.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type _mv_182 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_182.has_value) {
                    __auto_type head_expr = _mv_182.value;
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
                } else if (!_mv_182.has_value) {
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
            __auto_type _mv_183 = ({ __auto_type _lst = type_params; size_t _idx = (size_t)i; slop_option_string _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_183.has_value) {
                __auto_type tp = _mv_183.value;
                if (string_eq(name, tp)) {
                    found = 1;
                }
            } else if (!_mv_183.has_value) {
            }
        }
        return found;
    }
}

types_ResolvedType* collect_get_field_type_generic(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* type_expr, slop_list_string type_params) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_184 = (*type_expr);
    switch (_mv_184.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_184.data.sym;
            {
                __auto_type type_name = sym.name;
                if (collect_is_type_param(type_name, type_params)) {
                    return types_resolved_type_new(arena, types_ResolvedTypeKind_rk_typevar, type_name, ((slop_option_string){.has_value = false}), type_name);
                } else {
                    __auto_type _mv_185 = type_env_env_lookup_type(env, type_name);
                    if (_mv_185.has_value) {
                        __auto_type t = _mv_185.value;
                        return t;
                    } else if (!_mv_185.has_value) {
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
            __auto_type lst = _mv_184.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type _mv_186 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_186.has_value) {
                    __auto_type head_expr = _mv_186.value;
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
                } else if (!_mv_186.has_value) {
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
            __auto_type _mv_187 = parser_sexpr_list_get(fn_form, i);
            if (_mv_187.has_value) {
                __auto_type item = _mv_187.value;
                if (parser_is_form(item, SLOP_STR("@generic"))) {
                    __auto_type _mv_188 = parser_sexpr_list_get(item, 1);
                    if (_mv_188.has_value) {
                        __auto_type params_expr = _mv_188.value;
                        if (parser_sexpr_is_list(params_expr)) {
                            {
                                __auto_type num_params = parser_sexpr_list_len(params_expr);
                                for (int64_t j = 0; j < num_params; j++) {
                                    __auto_type _mv_189 = parser_sexpr_list_get(params_expr, j);
                                    if (_mv_189.has_value) {
                                        __auto_type param_expr = _mv_189.value;
                                        {
                                            __auto_type param_name = parser_sexpr_get_symbol_name(param_expr);
                                            if (!(string_eq(param_name, SLOP_STR("")))) {
                                                ({ __auto_type _lst_p = &(type_params); __auto_type _item = (param_name); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                            }
                                        }
                                    } else if (!_mv_189.has_value) {
                                    }
                                }
                            }
                        }
                    } else if (!_mv_188.has_value) {
                    }
                }
            } else if (!_mv_187.has_value) {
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
            __auto_type _mv_190 = parser_sexpr_list_get(fn_form, i);
            if (_mv_190.has_value) {
                __auto_type item = _mv_190.value;
                if (parser_is_form(item, SLOP_STR("@spec"))) {
                    if (!(found)) {
                        found_type = collect_extract_spec_return_type_generic(env, item, type_params);
                        found = 1;
                    }
                }
            } else if (!_mv_190.has_value) {
            }
        }
        return found_type;
    }
}

types_ResolvedType* collect_extract_spec_return_type_generic(type_env_TypeEnv* env, types_SExpr* spec_form, slop_list_string type_params) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type _mv_191 = parser_sexpr_list_get(spec_form, 1);
        if (_mv_191.has_value) {
            __auto_type spec_body = _mv_191.value;
            if (parser_sexpr_is_list(spec_body)) {
                {
                    __auto_type len = parser_sexpr_list_len(spec_body);
                    __auto_type _mv_192 = parser_sexpr_list_get(spec_body, (len - 1));
                    if (_mv_192.has_value) {
                        __auto_type ret_expr = _mv_192.value;
                        return collect_get_field_type_generic(env, arena, ret_expr, type_params);
                    } else if (!_mv_192.has_value) {
                        return type_env_env_get_unit_type(env);
                    }
                    SLOP_UNREACHABLE();
                }
            } else {
                return type_env_env_get_unit_type(env);
            }
        } else if (!_mv_191.has_value) {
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
            __auto_type _mv_193 = parser_sexpr_list_get(fn_form, i);
            if (_mv_193.has_value) {
                __auto_type item = _mv_193.value;
                if (parser_is_form(item, SLOP_STR("@spec"))) {
                    __auto_type _mv_194 = parser_sexpr_list_get(item, 1);
                    if (_mv_194.has_value) {
                        __auto_type spec_body = _mv_194.value;
                        if (parser_sexpr_is_list(spec_body)) {
                            __auto_type _mv_195 = parser_sexpr_list_get(spec_body, 0);
                            if (_mv_195.has_value) {
                                __auto_type param_types_expr = _mv_195.value;
                                if (parser_sexpr_is_list(param_types_expr)) {
                                    {
                                        __auto_type num_ptypes = parser_sexpr_list_len(param_types_expr);
                                        for (int64_t j = 0; j < num_ptypes; j++) {
                                            __auto_type _mv_196 = parser_sexpr_list_get(param_types_expr, j);
                                            if (_mv_196.has_value) {
                                                __auto_type ptype_expr = _mv_196.value;
                                                {
                                                    __auto_type pt = collect_get_field_type_generic(env, arena, ptype_expr, type_params);
                                                    ({ __auto_type _lst_p = &(spec_params); __auto_type _item = (pt); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                }
                                            } else if (!_mv_196.has_value) {
                                            }
                                        }
                                    }
                                }
                            } else if (!_mv_195.has_value) {
                            }
                        }
                    } else if (!_mv_194.has_value) {
                    }
                }
            } else if (!_mv_193.has_value) {
            }
        }
        return spec_params;
    }
}

void collect_set_module_name_from_form(type_env_TypeEnv* env, types_SExpr* module_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_197 = parser_sexpr_list_get(module_form, 1);
    if (_mv_197.has_value) {
        __auto_type name_expr = _mv_197.value;
        {
            __auto_type mod_name = parser_sexpr_get_symbol_name(name_expr);
            if (!(string_eq(mod_name, SLOP_STR("")))) {
                type_env_env_set_module(env, (slop_option_string){.has_value = 1, .value = mod_name});
            }
        }
    } else if (!_mv_197.has_value) {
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
                    __auto_type _mv_198 = parser_sexpr_list_get(module_form, i);
                    if (_mv_198.has_value) {
                        __auto_type item = _mv_198.value;
                        if (parser_is_form(item, SLOP_STR("type"))) {
                            collect_register_type_name(env, arena, item);
                        }
                    } else if (!_mv_198.has_value) {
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
                    __auto_type _mv_199 = parser_sexpr_list_get(module_form, i);
                    if (_mv_199.has_value) {
                        __auto_type item = _mv_199.value;
                        if (parser_is_form(item, SLOP_STR("type"))) {
                            collect_resolve_type_body(env, arena, item);
                        }
                    } else if (!_mv_199.has_value) {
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
            __auto_type _mv_200 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_200.has_value) {
                __auto_type expr = _mv_200.value;
                collect_check_range_forms_in(env, expr);
            } else if (!_mv_200.has_value) {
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
                        __auto_type _mv_201 = parser_sexpr_list_get(expr, i);
                        if (_mv_201.has_value) {
                            __auto_type child = _mv_201.value;
                            collect_check_range_forms_in(env, child);
                        } else if (!_mv_201.has_value) {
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
            __auto_type _mv_202 = parser_sexpr_list_get(type_expr, 0);
            if (_mv_202.has_value) {
                __auto_type first_elem = _mv_202.value;
                {
                    __auto_type base_name = parser_sexpr_get_symbol_name(first_elem);
                    return (string_eq(base_name, SLOP_STR("Int")) || string_eq(base_name, SLOP_STR("Float")));
                }
            } else if (!_mv_202.has_value) {
                return 0;
            }
            SLOP_UNREACHABLE();
        }
    }
}

types_ResolvedType* collect_get_range_base_type(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* type_expr) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_203 = parser_sexpr_list_get(type_expr, 0);
    if (_mv_203.has_value) {
        __auto_type first_elem = _mv_203.value;
        {
            __auto_type base_name = parser_sexpr_get_symbol_name(first_elem);
            if (string_eq(base_name, SLOP_STR("Int"))) {
                return type_env_env_get_int_type(env);
            } else if (string_eq(base_name, SLOP_STR("Float"))) {
                __auto_type _mv_204 = type_env_env_lookup_type_builtin(env, SLOP_STR("Float"));
                if (_mv_204.has_value) {
                    __auto_type t = _mv_204.value;
                    return t;
                } else if (!_mv_204.has_value) {
                    return type_env_env_get_int_type(env);
                }
                SLOP_UNREACHABLE();
            } else {
                return type_env_env_get_int_type(env);
            }
        }
    } else if (!_mv_203.has_value) {
        return type_env_env_get_int_type(env);
    }
    SLOP_UNREACHABLE();
}

slop_string collect_get_type_name_from_expr(types_SExpr* expr) {
    __auto_type _mv_205 = (*expr);
    switch (_mv_205.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_205.data.sym;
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
                __auto_type _mv_206 = parser_sexpr_list_get(union_expr, i);
                if (_mv_206.has_value) {
                    __auto_type variant_form = _mv_206.value;
                    collect_collect_single_union_variant(env, arena, resolved, variant_form, variant_idx);
                    variant_idx = (variant_idx + 1);
                } else if (!_mv_206.has_value) {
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
            __auto_type _mv_207 = parser_sexpr_list_get(variant_form, idx);
            if (_mv_207.has_value) {
                __auto_type type_expr = _mv_207.value;
                ({ __auto_type _lst_p = &(result); __auto_type _item = (collect_get_field_type(env, arena, type_expr)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
            } else if (!_mv_207.has_value) {
            }
        }
        return result;
    }
}

slop_option_types_ResolvedType_ptr collect_get_variant_payload_type(type_env_TypeEnv* env, types_SExpr* variant_form) {
    if (parser_sexpr_list_len(variant_form) <= 1) {
        return (slop_option_types_ResolvedType_ptr){.has_value = false};
    } else {
        __auto_type _mv_208 = parser_sexpr_list_get(variant_form, 1);
        if (_mv_208.has_value) {
            __auto_type type_expr = _mv_208.value;
            return (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = collect_get_field_type(env, type_env_env_arena(env), type_expr)};
        } else if (!_mv_208.has_value) {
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
            __auto_type _mv_209 = parser_sexpr_list_get(variant_form, 0);
            if (_mv_209.has_value) {
                __auto_type name_expr = _mv_209.value;
                return parser_sexpr_get_symbol_name(name_expr);
            } else if (!_mv_209.has_value) {
                return SLOP_STR("");
            }
            SLOP_UNREACHABLE();
        }
    } else {
        __auto_type _mv_210 = (*variant_form);
        switch (_mv_210.tag) {
            case types_SExpr_sym:
            {
                __auto_type sym = _mv_210.data.sym;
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
    __auto_type _mv_211 = (*type_expr);
    switch (_mv_211.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_211.data.sym;
            return string_eq(sym.name, union_name);
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_211.data.lst;
            {
                __auto_type items = lst.items;
                if (((int64_t)((items).len)) < 2) {
                    return 0;
                } else {
                    __auto_type _mv_212 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_212.has_value) {
                        __auto_type head = _mv_212.value;
                        __auto_type _mv_213 = (*head);
                        switch (_mv_213.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_213.data.sym;
                                if (string_eq(sym.name, SLOP_STR("Option"))) {
                                    __auto_type _mv_214 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_214.has_value) {
                                        __auto_type inner = _mv_214.value;
                                        return string_eq(parser_sexpr_get_symbol_name(inner), union_name);
                                    } else if (!_mv_214.has_value) {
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
                    } else if (!_mv_212.has_value) {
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
                __auto_type _mv_215 = parser_sexpr_list_get(variant_form, idx);
                if (_mv_215.has_value) {
                    __auto_type type_expr = _mv_215.value;
                    if (collect_check_type_expr_recursive(type_expr, union_name)) {
                        found = 1;
                    }
                } else if (!_mv_215.has_value) {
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
    __auto_type _mv_216 = (*enum_expr);
    switch (_mv_216.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_216.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type len = ((int64_t)((items).len));
                for (int64_t i = 1; i < len; i++) {
                    __auto_type _mv_217 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_217.has_value) {
                        __auto_type variant_expr = _mv_217.value;
                        __auto_type _mv_218 = (*variant_expr);
                        switch (_mv_218.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type sym = _mv_218.data.sym;
                                type_env_env_register_variant(env, sym.name, enum_type);
                                break;
                            }
                            default: {
                                break;
                            }
                        }
                    } else if (!_mv_217.has_value) {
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
            __auto_type _mv_219 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_219.has_value) {
                __auto_type expr = _mv_219.value;
                if (parser_is_form(expr, SLOP_STR("const"))) {
                    collect_collect_single_constant(env, arena, expr);
                } else if (parser_is_form(expr, SLOP_STR("module"))) {
                    collect_collect_module_constants(env, expr);
                } else {
                }
            } else if (!_mv_219.has_value) {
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
                    __auto_type _mv_220 = parser_sexpr_list_get(module_form, i);
                    if (_mv_220.has_value) {
                        __auto_type item = _mv_220.value;
                        if (parser_is_form(item, SLOP_STR("const"))) {
                            collect_collect_single_constant(env, arena, item);
                        }
                    } else if (!_mv_220.has_value) {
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
            __auto_type _mv_221 = parser_sexpr_list_get(const_form, 1);
            if (_mv_221.has_value) {
                __auto_type name_expr = _mv_221.value;
                {
                    __auto_type const_name = parser_sexpr_get_symbol_name(name_expr);
                    if (!(string_eq(const_name, SLOP_STR("")))) {
                        if (types_is_literal_name(const_name)) {
                            collect_report_reserved_name(env, const_name, SLOP_STR("constant"), parser_sexpr_line(name_expr), parser_sexpr_col(name_expr));
                        }
                        __auto_type _mv_222 = parser_sexpr_list_get(const_form, 2);
                        if (_mv_222.has_value) {
                            __auto_type type_expr = _mv_222.value;
                            {
                                __auto_type declared = collect_get_const_type(env, arena, type_expr);
                                __auto_type const_type = collect_constant_value_type(env, arena, const_name, declared, const_form);
                                type_env_env_register_constant(env, const_name, const_type);
                            }
                        } else if (!_mv_222.has_value) {
                        }
                    }
                }
            } else if (!_mv_221.has_value) {
            }
        }
    }
}

types_ResolvedType* collect_constant_value_type(type_env_TypeEnv* env, slop_arena* arena, slop_string const_name, types_ResolvedType* declared, types_SExpr* const_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((declared != NULL)), "(!= declared nil)");
    __auto_type _mv_223 = parser_sexpr_list_get(const_form, 3);
    if (_mv_223.has_value) {
        __auto_type value_expr = _mv_223.value;
        __auto_type _mv_224 = (*value_expr);
        switch (_mv_224.tag) {
            case types_SExpr_num:
            {
                __auto_type n = _mv_224.data.num;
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
    } else if (!_mv_223.has_value) {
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
            __auto_type _mv_225 = ({ __auto_type _lst = ast; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_225.has_value) {
                __auto_type expr = _mv_225.value;
                if (parser_is_form(expr, SLOP_STR("fn"))) {
                    collect_collect_single_function(env, arena, expr);
                } else if (parser_is_form(expr, SLOP_STR("module"))) {
                    collect_collect_module_functions(env, expr);
                } else {
                }
            } else if (!_mv_225.has_value) {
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
            __auto_type _mv_226 = parser_sexpr_list_get(module_form, 1);
            if (_mv_226.has_value) {
                __auto_type name_expr = _mv_226.value;
                {
                    __auto_type mod_name = parser_sexpr_get_symbol_name(name_expr);
                    if (!(string_eq(mod_name, SLOP_STR("")))) {
                        type_env_env_set_module(env, (slop_option_string){.has_value = 1, .value = mod_name});
                    }
                }
            } else if (!_mv_226.has_value) {
            }
            {
                __auto_type len = parser_sexpr_list_len(module_form);
                for (int64_t i = 2; i < len; i++) {
                    __auto_type _mv_227 = parser_sexpr_list_get(module_form, i);
                    if (_mv_227.has_value) {
                        __auto_type item = _mv_227.value;
                        if (parser_is_form(item, SLOP_STR("fn"))) {
                            collect_collect_single_function(env, arena, item);
                        } else if (parser_is_form(item, SLOP_STR("ffi"))) {
                            collect_collect_ffi_functions(env, arena, item);
                        } else if (parser_is_form(item, SLOP_STR("ffi-struct"))) {
                            __auto_type _mv_228 = parser_sexpr_list_get(item, 2);
                            if (_mv_228.has_value) {
                                __auto_type name_expr = _mv_228.value;
                                {
                                    __auto_type struct_name = parser_sexpr_get_symbol_name(name_expr);
                                    if (types_is_literal_name(struct_name) || collect_is_reserved_builtin_name(struct_name)) {
                                        collect_report_reserved_name(env, struct_name, SLOP_STR("foreign struct"), parser_sexpr_line(name_expr), parser_sexpr_col(name_expr));
                                    }
                                }
                            } else if (!_mv_228.has_value) {
                            }
                        } else {
                        }
                    } else if (!_mv_227.has_value) {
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
                __auto_type _mv_229 = parser_sexpr_list_get(ffi_form, i);
                if (_mv_229.has_value) {
                    __auto_type func_decl = _mv_229.value;
                    collect_collect_ffi_function(env, arena, func_decl);
                } else if (!_mv_229.has_value) {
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
                __auto_type _mv_230 = parser_sexpr_list_get(func_decl, 0);
                if (_mv_230.has_value) {
                    __auto_type name_expr = _mv_230.value;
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
                } else if (!_mv_230.has_value) {
                }
            } else if (decl_len == 2) {
                __auto_type _mv_231 = parser_sexpr_list_get(func_decl, 0);
                if (_mv_231.has_value) {
                    __auto_type name_expr = _mv_231.value;
                    {
                        __auto_type const_name = parser_sexpr_get_symbol_name(name_expr);
                        if (!(string_eq(const_name, SLOP_STR("")))) {
                            __auto_type _mv_232 = parser_sexpr_list_get(func_decl, 1);
                            if (_mv_232.has_value) {
                                __auto_type type_expr = _mv_232.value;
                                {
                                    __auto_type const_type = collect_get_field_type(env, arena, type_expr);
                                    type_env_env_register_constant(env, const_name, const_type);
                                }
                            } else if (!_mv_232.has_value) {
                            }
                        }
                    }
                } else if (!_mv_231.has_value) {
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
            __auto_type _mv_233 = parser_sexpr_list_get(func_decl, (len - 1));
            if (_mv_233.has_value) {
                __auto_type last_expr = _mv_233.value;
                return string_eq(parser_sexpr_get_symbol_name(last_expr), SLOP_STR(":variadic"));
            } else if (!_mv_233.has_value) {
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
        __auto_type _mv_234 = parser_sexpr_list_get(func_decl, 1);
        if (_mv_234.has_value) {
            __auto_type params_expr = _mv_234.value;
            if (parser_sexpr_is_list(params_expr)) {
                {
                    __auto_type num_params = parser_sexpr_list_len(params_expr);
                    for (int64_t j = 0; j < num_params; j++) {
                        __auto_type _mv_235 = parser_sexpr_list_get(params_expr, j);
                        if (_mv_235.has_value) {
                            __auto_type param_form = _mv_235.value;
                            if (parser_sexpr_is_list(param_form)) {
                                if (parser_sexpr_list_len(param_form) >= 2) {
                                    __auto_type _mv_236 = parser_sexpr_list_get(param_form, 0);
                                    if (_mv_236.has_value) {
                                        __auto_type pname_expr = _mv_236.value;
                                        {
                                            __auto_type param_name = parser_sexpr_get_symbol_name(pname_expr);
                                            if (!(string_eq(param_name, SLOP_STR("")))) {
                                                __auto_type _mv_237 = parser_sexpr_list_get(param_form, 1);
                                                if (_mv_237.has_value) {
                                                    __auto_type ptype_expr = _mv_237.value;
                                                    {
                                                        __auto_type param_type = collect_get_field_type(env, arena, ptype_expr);
                                                        __auto_type info = types_param_info_new(arena, param_name, param_type);
                                                        ({ __auto_type _lst_p = &(params); __auto_type _item = ((*info)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                    }
                                                } else if (!_mv_237.has_value) {
                                                }
                                            }
                                        }
                                    } else if (!_mv_236.has_value) {
                                    }
                                }
                            }
                        } else if (!_mv_235.has_value) {
                        }
                    }
                }
            }
        } else if (!_mv_234.has_value) {
        }
        return params;
    }
}

types_ResolvedType* collect_get_ffi_return_type(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* func_decl) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    __auto_type _mv_238 = parser_sexpr_list_get(func_decl, 2);
    if (_mv_238.has_value) {
        __auto_type ret_expr = _mv_238.value;
        return collect_get_field_type(env, arena, ret_expr);
    } else if (!_mv_238.has_value) {
        return type_env_env_get_unit_type(env);
    }
    SLOP_UNREACHABLE();
}

void collect_collect_single_function(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* fn_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    if (parser_sexpr_is_list(fn_form)) {
        if (parser_sexpr_list_len(fn_form) >= 3) {
            __auto_type _mv_239 = parser_sexpr_list_get(fn_form, 1);
            if (_mv_239.has_value) {
                __auto_type name_expr = _mv_239.value;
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
            } else if (!_mv_239.has_value) {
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
            __auto_type _mv_240 = ({ __auto_type _lst = params; size_t _idx = (size_t)0; slop_option_types_ParamInfo _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_240.has_value) {
                __auto_type p0 = _mv_240.value;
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
            } else if (!_mv_240.has_value) {
            }
            __auto_type _mv_241 = ({ __auto_type _lst = params; size_t _idx = (size_t)1; slop_option_types_ParamInfo _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_241.has_value) {
                __auto_type p1 = _mv_241.value;
                {
                    __auto_type t1 = p1.param_type;
                    if (t1 != NULL) {
                        if (!(types_resolved_type_is_pointer(t1))) {
                            type_env_env_add_error(env, SLOP_STR("main's second parameter must be a pointer type (e.g., (Ptr (Ptr U8)) for argv)"), line, col);
                        }
                    }
                }
            } else if (!_mv_241.has_value) {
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
        __auto_type _mv_242 = parser_sexpr_list_get(fn_form, 2);
        if (_mv_242.has_value) {
            __auto_type params_expr = _mv_242.value;
            if (parser_sexpr_is_list(params_expr)) {
                {
                    __auto_type num_params = parser_sexpr_list_len(params_expr);
                    for (int64_t i = 0; i < num_params; i++) {
                        __auto_type _mv_243 = parser_sexpr_list_get(params_expr, i);
                        if (_mv_243.has_value) {
                            __auto_type param_form = _mv_243.value;
                            if (parser_sexpr_is_list(param_form) && (parser_sexpr_list_len(param_form) >= 2)) {
                                __auto_type _mv_244 = parser_sexpr_list_get(param_form, 0);
                                if (_mv_244.has_value) {
                                    __auto_type first_expr = _mv_244.value;
                                    {
                                        __auto_type first_name = parser_sexpr_get_symbol_name(first_expr);
                                        if (parser_sexpr_list_len(param_form) >= 3) {
                                            if (parser_sexpr_list_len(param_form) >= 3) {
                                                __auto_type _mv_245 = parser_sexpr_list_get(param_form, 1);
                                                if (_mv_245.has_value) {
                                                    __auto_type name_expr = _mv_245.value;
                                                    {
                                                        __auto_type param_name = parser_sexpr_get_symbol_name(name_expr);
                                                        if (!(string_eq(param_name, SLOP_STR("")))) {
                                                            __auto_type _mv_246 = parser_sexpr_list_get(param_form, 2);
                                                            if (_mv_246.has_value) {
                                                                __auto_type type_expr = _mv_246.value;
                                                                {
                                                                    __auto_type param_type = collect_get_field_type(env, arena, type_expr);
                                                                    __auto_type info = types_param_info_new(arena, param_name, param_type);
                                                                    ({ __auto_type _lst_p = &(params); __auto_type _item = ((*info)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                                }
                                                            } else if (!_mv_246.has_value) {
                                                            }
                                                        }
                                                    }
                                                } else if (!_mv_245.has_value) {
                                                }
                                            }
                                        } else {
                                            if (!(string_eq(first_name, SLOP_STR("")))) {
                                                __auto_type _mv_247 = parser_sexpr_list_get(param_form, 1);
                                                if (_mv_247.has_value) {
                                                    __auto_type type_expr = _mv_247.value;
                                                    {
                                                        __auto_type param_type = collect_get_field_type(env, arena, type_expr);
                                                        __auto_type info = types_param_info_new(arena, first_name, param_type);
                                                        ({ __auto_type _lst_p = &(params); __auto_type _item = ((*info)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                    }
                                                } else if (!_mv_247.has_value) {
                                                }
                                            }
                                        }
                                    }
                                } else if (!_mv_244.has_value) {
                                }
                            }
                        } else if (!_mv_243.has_value) {
                        }
                    }
                }
            }
        } else if (!_mv_242.has_value) {
        }
        return params;
    }
}

slop_list_types_ParamInfo collect_collect_fn_params_generic(type_env_TypeEnv* env, slop_arena* arena, types_SExpr* fn_form, slop_list_string type_params) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    SLOP_PRE(((fn_form != NULL)), "(!= fn-form nil)");
    {
        __auto_type params = ((slop_list_types_ParamInfo){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        __auto_type _mv_248 = parser_sexpr_list_get(fn_form, 2);
        if (_mv_248.has_value) {
            __auto_type params_expr = _mv_248.value;
            if (parser_sexpr_is_list(params_expr)) {
                {
                    __auto_type num_params = parser_sexpr_list_len(params_expr);
                    for (int64_t i = 0; i < num_params; i++) {
                        __auto_type _mv_249 = parser_sexpr_list_get(params_expr, i);
                        if (_mv_249.has_value) {
                            __auto_type param_form = _mv_249.value;
                            if (parser_sexpr_is_list(param_form) && (parser_sexpr_list_len(param_form) >= 2)) {
                                __auto_type _mv_250 = parser_sexpr_list_get(param_form, 0);
                                if (_mv_250.has_value) {
                                    __auto_type first_expr = _mv_250.value;
                                    {
                                        __auto_type first_name = parser_sexpr_get_symbol_name(first_expr);
                                        if (parser_sexpr_list_len(param_form) >= 3) {
                                            if (parser_sexpr_list_len(param_form) >= 3) {
                                                __auto_type _mv_251 = parser_sexpr_list_get(param_form, 1);
                                                if (_mv_251.has_value) {
                                                    __auto_type name_expr = _mv_251.value;
                                                    {
                                                        __auto_type param_name = parser_sexpr_get_symbol_name(name_expr);
                                                        if (!(string_eq(param_name, SLOP_STR("")))) {
                                                            __auto_type _mv_252 = parser_sexpr_list_get(param_form, 2);
                                                            if (_mv_252.has_value) {
                                                                __auto_type type_expr = _mv_252.value;
                                                                {
                                                                    __auto_type param_type = collect_get_field_type_generic(env, arena, type_expr, type_params);
                                                                    __auto_type info = types_param_info_new(arena, param_name, param_type);
                                                                    ({ __auto_type _lst_p = &(params); __auto_type _item = ((*info)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                                }
                                                            } else if (!_mv_252.has_value) {
                                                            }
                                                        }
                                                    }
                                                } else if (!_mv_251.has_value) {
                                                }
                                            }
                                        } else {
                                            if (!(string_eq(first_name, SLOP_STR("")))) {
                                                __auto_type _mv_253 = parser_sexpr_list_get(param_form, 1);
                                                if (_mv_253.has_value) {
                                                    __auto_type type_expr = _mv_253.value;
                                                    {
                                                        __auto_type param_type = collect_get_field_type_generic(env, arena, type_expr, type_params);
                                                        __auto_type info = types_param_info_new(arena, first_name, param_type);
                                                        ({ __auto_type _lst_p = &(params); __auto_type _item = ((*info)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                                    }
                                                } else if (!_mv_253.has_value) {
                                                }
                                            }
                                        }
                                    }
                                } else if (!_mv_250.has_value) {
                                }
                            }
                        } else if (!_mv_249.has_value) {
                        }
                    }
                }
            }
        } else if (!_mv_248.has_value) {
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
            __auto_type _mv_254 = parser_sexpr_list_get(fn_form, i);
            if (_mv_254.has_value) {
                __auto_type item = _mv_254.value;
                if (parser_is_form(item, SLOP_STR("@spec"))) {
                    if (!(found)) {
                        found_type = collect_checker_extract_spec_return_type(env, item);
                        found = 1;
                    }
                }
            } else if (!_mv_254.has_value) {
            }
        }
        return found_type;
    }
}

types_ResolvedType* collect_checker_extract_spec_return_type(type_env_TypeEnv* env, types_SExpr* spec_form) {
    SLOP_PRE(((env != NULL)), "(!= env nil)");
    {
        __auto_type arena = type_env_env_arena(env);
        __auto_type _mv_255 = parser_sexpr_list_get(spec_form, 1);
        if (_mv_255.has_value) {
            __auto_type spec_body = _mv_255.value;
            if (parser_sexpr_is_list(spec_body)) {
                {
                    __auto_type len = parser_sexpr_list_len(spec_body);
                    __auto_type _mv_256 = parser_sexpr_list_get(spec_body, (len - 1));
                    if (_mv_256.has_value) {
                        __auto_type ret_expr = _mv_256.value;
                        return collect_get_field_type(env, arena, ret_expr);
                    } else if (!_mv_256.has_value) {
                        return type_env_env_get_unit_type(env);
                    }
                    SLOP_UNREACHABLE();
                }
            } else {
                return type_env_env_get_unit_type(env);
            }
        } else if (!_mv_255.has_value) {
            return type_env_env_get_unit_type(env);
        }
        SLOP_UNREACHABLE();
    }
}

