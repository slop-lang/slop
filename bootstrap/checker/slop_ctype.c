#include "../runtime/slop_runtime.h"
#include "slop_ctype.h"

uint8_t ctype_is_c_keyword(slop_string name);
uint8_t ctype_is_builtin_type(slop_string name);
uint8_t ctype_is_builtin_c_type(slop_string c_name);
uint8_t ctype_is_int_type(slop_string name);
uint8_t ctype_is_float_type(slop_string name);
uint8_t ctype_is_bool_type(slop_string name);
uint8_t ctype_is_numeric_type(slop_string name);
slop_option_string ctype_builtin_type_c(slop_arena* arena, slop_string name);
slop_string ctype_to_c_name(slop_arena* arena, slop_string name);
slop_string ctype_module_c_prefix(slop_arena* arena, slop_list_ctype_ModulePackage packages, slop_string mod_name);
uint8_t ctype_is_package_qualified(slop_arena* arena, slop_list_ctype_ModulePackage packages, slop_string c_name);
slop_option_ctype_ModulePackage ctype_parse_module_package(slop_arena* arena, slop_string spec);
slop_string ctype_type_to_identifier(slop_arena* arena, slop_string c_type, slop_list_ctype_ModulePackage packages);
uint8_t ctype_is_container_c_type(slop_string c_type);
slop_string ctype_unwrap_ptr_container_type(slop_arena* arena, slop_string slop_type);
uint8_t ctype_is_type_variable(slop_string name);
slop_string ctype_to_c_type(slop_arena* arena, types_SExpr* expr);
slop_string ctype_to_c_type_compound(slop_arena* arena, slop_list_types_SExpr_ptr items);
slop_string ctype_build_fn_args_str(slop_arena* arena, types_SExpr* args_expr);
slop_string ctype_sexpr_to_type_string(slop_arena* arena, types_SExpr* expr);
slop_string ctype_param_slop_type_string(slop_arena* arena, types_SExpr* param);
uint8_t ctype_is_length_range_base(slop_string name);
slop_string ctype_range_type_to_c_type(slop_arena* arena, slop_list_types_SExpr_ptr items, int64_t len);
slop_option_types_ResolvedType_ptr ctype_get_node_resolved_type(types_SExpr* expr);
slop_string ctype_resolved_type_to_c(slop_arena* arena, types_ResolvedType* rt, slop_list_ctype_ModulePackage packages);

uint8_t ctype_is_c_keyword(slop_string name) {
    return ((string_eq(name, SLOP_STR("auto"))) || (string_eq(name, SLOP_STR("break"))) || (string_eq(name, SLOP_STR("case"))) || (string_eq(name, SLOP_STR("char"))) || (string_eq(name, SLOP_STR("const"))) || (string_eq(name, SLOP_STR("continue"))) || (string_eq(name, SLOP_STR("default"))) || (string_eq(name, SLOP_STR("do"))) || (string_eq(name, SLOP_STR("double"))) || (string_eq(name, SLOP_STR("else"))) || (string_eq(name, SLOP_STR("enum"))) || (string_eq(name, SLOP_STR("extern"))) || (string_eq(name, SLOP_STR("float"))) || (string_eq(name, SLOP_STR("for"))) || (string_eq(name, SLOP_STR("goto"))) || (string_eq(name, SLOP_STR("if"))) || (string_eq(name, SLOP_STR("int"))) || (string_eq(name, SLOP_STR("long"))) || (string_eq(name, SLOP_STR("register"))) || (string_eq(name, SLOP_STR("return"))) || (string_eq(name, SLOP_STR("short"))) || (string_eq(name, SLOP_STR("signed"))) || (string_eq(name, SLOP_STR("sizeof"))) || (string_eq(name, SLOP_STR("static"))) || (string_eq(name, SLOP_STR("struct"))) || (string_eq(name, SLOP_STR("switch"))) || (string_eq(name, SLOP_STR("typedef"))) || (string_eq(name, SLOP_STR("union"))) || (string_eq(name, SLOP_STR("unsigned"))) || (string_eq(name, SLOP_STR("void"))) || (string_eq(name, SLOP_STR("volatile"))) || (string_eq(name, SLOP_STR("while"))) || (string_eq(name, SLOP_STR("inline"))) || (string_eq(name, SLOP_STR("restrict"))) || (string_eq(name, SLOP_STR("none"))));
}

uint8_t ctype_is_builtin_type(slop_string name) {
    return ((string_eq(name, SLOP_STR("Int"))) || (string_eq(name, SLOP_STR("I8"))) || (string_eq(name, SLOP_STR("I16"))) || (string_eq(name, SLOP_STR("I32"))) || (string_eq(name, SLOP_STR("I64"))) || (string_eq(name, SLOP_STR("U8"))) || (string_eq(name, SLOP_STR("U16"))) || (string_eq(name, SLOP_STR("U32"))) || (string_eq(name, SLOP_STR("U64"))) || (string_eq(name, SLOP_STR("Char"))) || (string_eq(name, SLOP_STR("Float"))) || (string_eq(name, SLOP_STR("F32"))) || (string_eq(name, SLOP_STR("F64"))) || (string_eq(name, SLOP_STR("Bool"))) || (string_eq(name, SLOP_STR("String"))) || (string_eq(name, SLOP_STR("Bytes"))) || (string_eq(name, SLOP_STR("Unit"))) || (string_eq(name, SLOP_STR("Void"))) || (string_eq(name, SLOP_STR("Arena"))) || (string_eq(name, SLOP_STR("Milliseconds"))) || (string_eq(name, SLOP_STR("ThreadHandle"))));
}

uint8_t ctype_is_builtin_c_type(slop_string c_name) {
    return ((string_eq(c_name, SLOP_STR("int64_t"))) || (string_eq(c_name, SLOP_STR("int32_t"))) || (string_eq(c_name, SLOP_STR("int16_t"))) || (string_eq(c_name, SLOP_STR("int8_t"))) || (string_eq(c_name, SLOP_STR("uint64_t"))) || (string_eq(c_name, SLOP_STR("uint32_t"))) || (string_eq(c_name, SLOP_STR("uint16_t"))) || (string_eq(c_name, SLOP_STR("uint8_t"))) || (string_eq(c_name, SLOP_STR("double"))) || (string_eq(c_name, SLOP_STR("float"))) || (string_eq(c_name, SLOP_STR("bool"))) || (string_eq(c_name, SLOP_STR("char"))) || (string_eq(c_name, SLOP_STR("void"))) || (string_eq(c_name, SLOP_STR("slop_string"))) || (string_eq(c_name, SLOP_STR("slop_bytes"))) || (string_eq(c_name, SLOP_STR("slop_arena"))) || (string_eq(c_name, SLOP_STR("slop_arena*"))) || (string_eq(c_name, SLOP_STR("slop_thread_t"))));
}

uint8_t ctype_is_int_type(slop_string name) {
    return ((string_eq(name, SLOP_STR("Int"))) || (string_eq(name, SLOP_STR("I8"))) || (string_eq(name, SLOP_STR("I16"))) || (string_eq(name, SLOP_STR("I32"))) || (string_eq(name, SLOP_STR("I64"))) || (string_eq(name, SLOP_STR("U8"))) || (string_eq(name, SLOP_STR("U16"))) || (string_eq(name, SLOP_STR("U32"))) || (string_eq(name, SLOP_STR("U64"))) || (string_eq(name, SLOP_STR("int64_t"))) || (string_eq(name, SLOP_STR("int32_t"))) || (string_eq(name, SLOP_STR("int16_t"))) || (string_eq(name, SLOP_STR("int8_t"))) || (string_eq(name, SLOP_STR("uint64_t"))) || (string_eq(name, SLOP_STR("uint32_t"))) || (string_eq(name, SLOP_STR("uint16_t"))) || (string_eq(name, SLOP_STR("uint8_t"))));
}

uint8_t ctype_is_float_type(slop_string name) {
    return ((string_eq(name, SLOP_STR("Float"))) || (string_eq(name, SLOP_STR("F32"))) || (string_eq(name, SLOP_STR("F64"))) || (string_eq(name, SLOP_STR("double"))) || (string_eq(name, SLOP_STR("float"))));
}

uint8_t ctype_is_bool_type(slop_string name) {
    return (string_eq(name, SLOP_STR("Bool")) || string_eq(name, SLOP_STR("bool")));
}

uint8_t ctype_is_numeric_type(slop_string name) {
    return (ctype_is_int_type(name) || ctype_is_float_type(name));
}

slop_option_string ctype_builtin_type_c(slop_arena* arena, slop_string name) {
    if (string_eq(name, SLOP_STR("Int"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("int64_t")};
    } else if (string_eq(name, SLOP_STR("I8"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("int8_t")};
    } else if (string_eq(name, SLOP_STR("I16"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("int16_t")};
    } else if (string_eq(name, SLOP_STR("I32"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("int32_t")};
    } else if (string_eq(name, SLOP_STR("I64"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("int64_t")};
    } else if (string_eq(name, SLOP_STR("U8"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("uint8_t")};
    } else if (string_eq(name, SLOP_STR("U16"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("uint16_t")};
    } else if (string_eq(name, SLOP_STR("U32"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("uint32_t")};
    } else if (string_eq(name, SLOP_STR("U64"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("uint64_t")};
    } else if (string_eq(name, SLOP_STR("Char"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("char")};
    } else if (string_eq(name, SLOP_STR("Float"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("double")};
    } else if (string_eq(name, SLOP_STR("F32"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("float")};
    } else if (string_eq(name, SLOP_STR("F64"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("double")};
    } else if (string_eq(name, SLOP_STR("Bool"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("uint8_t")};
    } else if (string_eq(name, SLOP_STR("String"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("slop_string")};
    } else if (string_eq(name, SLOP_STR("Bytes"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("slop_bytes")};
    } else if (string_eq(name, SLOP_STR("Unit"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("void")};
    } else if (string_eq(name, SLOP_STR("Void"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("void")};
    } else if (string_eq(name, SLOP_STR("Arena"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("slop_arena*")};
    } else if (string_eq(name, SLOP_STR("Milliseconds"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("int64_t")};
    } else if (string_eq(name, SLOP_STR("ThreadHandle"))) {
        return (slop_option_string){.has_value = 1, .value = SLOP_STR("slop_thread_t")};
    } else {
        return (slop_option_string){.has_value = false};
    }
}

slop_string ctype_to_c_name(slop_arena* arena, slop_string name) {
    {
        __auto_type result = std_strlib_replace_all(arena, name, SLOP_STR("-"), SLOP_STR("_"));
        result = std_strlib_replace_all(arena, result, SLOP_STR("/"), SLOP_STR("_"));
        result = std_strlib_replace_all(arena, result, SLOP_STR("?"), SLOP_STR("_p"));
        result = std_strlib_replace_all(arena, result, SLOP_STR("!"), SLOP_STR("_x"));
        result = std_strlib_replace_all(arena, result, SLOP_STR("$"), SLOP_STR("_"));
        if (ctype_is_c_keyword(result)) {
            return string_concat(arena, SLOP_STR("slop_"), result);
        } else {
            return result;
        }
    }
}

slop_string ctype_module_c_prefix(slop_arena* arena, slop_list_ctype_ModulePackage packages, slop_string mod_name) {
    {
        __auto_type c_mod_name = ctype_to_c_name(arena, mod_name);
        __auto_type len = ((int64_t)((packages).len));
        int64_t i = 0;
        __auto_type result = c_mod_name;
        while (i < len) {
            __auto_type _mv_257 = ({ __auto_type _lst = packages; size_t _idx = (size_t)i; slop_option_ctype_ModulePackage _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_257.has_value) {
                __auto_type entry = _mv_257.value;
                if (string_eq(entry.module_name, mod_name)) {
                    {
                        __auto_type c_package = ctype_to_c_name(arena, entry.package);
                        if (!(string_eq(c_package, c_mod_name))) {
                            result = string_concat(arena, c_package, string_concat(arena, SLOP_STR("_"), c_mod_name));
                        }
                    }
                    i = len;
                }
            } else if (!_mv_257.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

uint8_t ctype_is_package_qualified(slop_arena* arena, slop_list_ctype_ModulePackage packages, slop_string c_name) {
    {
        __auto_type len = ((int64_t)((packages).len));
        int64_t i = 0;
        uint8_t found = 0;
        while (i < len) {
            __auto_type _mv_258 = ({ __auto_type _lst = packages; size_t _idx = (size_t)i; slop_option_ctype_ModulePackage _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_258.has_value) {
                __auto_type entry = _mv_258.value;
                {
                    __auto_type prefix = string_concat(arena, ctype_module_c_prefix(arena, packages, entry.module_name), SLOP_STR("_"));
                    if (std_strlib_starts_with(c_name, prefix)) {
                        found = 1;
                        i = len;
                    }
                }
            } else if (!_mv_258.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_option_ctype_ModulePackage ctype_parse_module_package(slop_arena* arena, slop_string spec) {
    __auto_type _mv_259 = std_strlib_index_of(spec, SLOP_STR("="));
    if (_mv_259.has_value) {
        __auto_type eq_pos = _mv_259.value;
        {
            __auto_type len = ((int64_t)(spec.len));
            __auto_type mod_name = std_strlib_substring(arena, spec, 0, eq_pos);
            __auto_type package = std_strlib_substring(arena, spec, (eq_pos + 1), SLOP_RANGE(int64_t, (len - (eq_pos + 1)), 1, 0, 0, 0, "(Int 0 ..) at ctype.slop:304:59"));
            if ((((int64_t)(mod_name.len)) == 0) || (((int64_t)(package.len)) == 0)) {
                return (slop_option_ctype_ModulePackage){.has_value = false};
            } else {
                return (slop_option_ctype_ModulePackage){.has_value = 1, .value = (ctype_ModulePackage){mod_name, package}};
            }
        }
    } else if (!_mv_259.has_value) {
        return (slop_option_ctype_ModulePackage){.has_value = false};
    }
    SLOP_UNREACHABLE();
}

slop_string ctype_type_to_identifier(slop_arena* arena, slop_string c_type, slop_list_ctype_ModulePackage packages) {
    {
        __auto_type result = std_strlib_replace(arena, c_type, SLOP_STR("*"), SLOP_STR("_ptr"));
        result = std_strlib_replace(arena, result, SLOP_STR(" "), SLOP_STR("_"));
        if (std_strlib_starts_with(result, SLOP_STR("slop_")) && !(ctype_is_package_qualified(arena, packages, result))) {
            {
                __auto_type len_minus_5 = ((int64_t)(SLOP_RANGE(int64_t, (string_len(result) - 5), 1, 0, 0, 0, "(Int 0 ..) at ctype.slop:332:45")));
                result = std_strlib_substring(arena, result, 5, SLOP_RANGE(int64_t, len_minus_5, 1, 0, 0, 0, "(Int 0 ..) at ctype.slop:333:50"));
            }
        }
        if (string_eq(result, SLOP_STR("int64_t"))) {
            result = SLOP_STR("int");
        }
        if (string_eq(result, SLOP_STR("uint8_t"))) {
            result = SLOP_STR("u8");
        }
        if (string_eq(result, SLOP_STR("int8_t"))) {
            result = SLOP_STR("i8");
        }
        if (string_eq(result, SLOP_STR("uint16_t"))) {
            result = SLOP_STR("u16");
        }
        if (string_eq(result, SLOP_STR("int16_t"))) {
            result = SLOP_STR("i16");
        }
        if (string_eq(result, SLOP_STR("uint32_t"))) {
            result = SLOP_STR("u32");
        }
        if (string_eq(result, SLOP_STR("int32_t"))) {
            result = SLOP_STR("i32");
        }
        if (string_eq(result, SLOP_STR("uint64_t"))) {
            result = SLOP_STR("u64");
        }
        if (string_eq(result, SLOP_STR("float"))) {
            result = SLOP_STR("f32");
        }
        if (string_eq(result, SLOP_STR("double"))) {
            result = SLOP_STR("float");
        }
        return result;
    }
}

uint8_t ctype_is_container_c_type(slop_string c_type) {
    return (!(std_strlib_ends_with(c_type, SLOP_STR("*"))) && ((std_strlib_starts_with(c_type, SLOP_STR("slop_option_"))) || (std_strlib_starts_with(c_type, SLOP_STR("slop_list_"))) || (std_strlib_starts_with(c_type, SLOP_STR("slop_result_")))));
}

slop_string ctype_unwrap_ptr_container_type(slop_arena* arena, slop_string slop_type) {
    slop_string _retval = {0};
    if (std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Map ")) || std_strlib_starts_with(slop_type, SLOP_STR("(Ptr (Set "))) {
        {
            __auto_type inner_len = ((int64_t)(SLOP_RANGE(int64_t, (string_len(slop_type) - 6), 1, 0, 0, 0, "(Int 0 ..) at ctype.slop:410:41")));
            _retval = std_strlib_substring(arena, slop_type, 5, SLOP_RANGE(int64_t, inner_len, 1, 0, 0, 0, "(Int 0 ..) at ctype.slop:411:38"));
            goto _slop_post;
        }
    } else {
        _retval = slop_type;
        goto _slop_post;
    }
    _slop_post: ;
    SLOP_POST(((string_len(_retval) <= string_len(slop_type))), "(<= (string-len $result) (string-len slop-type))");
    return _retval;
}

uint8_t ctype_is_type_variable(slop_string name) {
    if (((int64_t)(name.len)) == 1) {
        {
            __auto_type ch = std_strlib_char_at(name, 0);
            return ((ch >= 65) && (ch <= 90));
        }
    } else {
        return 0;
    }
}

slop_string ctype_to_c_type(slop_arena* arena, types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_260 = (*expr);
    switch (_mv_260.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_260.data.sym;
            {
                __auto_type name = sym.name;
                __auto_type _mv_261 = ctype_builtin_type_c(arena, name);
                if (_mv_261.has_value) {
                    __auto_type c_type = _mv_261.value;
                    return c_type;
                } else if (!_mv_261.has_value) {
                    if (ctype_is_type_variable(name)) {
                        return SLOP_STR("int64_t");
                    } else {
                        return ctype_to_c_name(arena, name);
                    }
                }
                SLOP_UNREACHABLE();
            }
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_260.data.lst;
            return ctype_to_c_type_compound(arena, lst.items);
        }
        case types_SExpr_str:
        {
            __auto_type _ = _mv_260.data.str;
            return SLOP_STR("void*");
        }
        case types_SExpr_num:
        {
            __auto_type _ = _mv_260.data.num;
            return SLOP_STR("void*");
        }
    }
    SLOP_UNREACHABLE();
}

slop_string ctype_to_c_type_compound(slop_arena* arena, slop_list_types_SExpr_ptr items) {
    {
        __auto_type len = ((int64_t)((items).len));
        if (len < 1) {
            return SLOP_STR("void*");
        } else {
            __auto_type _mv_262 = ({ __auto_type _lst = items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_262.has_value) {
                __auto_type first_expr = _mv_262.value;
                __auto_type _mv_263 = (*first_expr);
                switch (_mv_263.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type head_sym = _mv_263.data.sym;
                        {
                            __auto_type head = head_sym.name;
                            if (string_eq(head, SLOP_STR("Ptr"))) {
                                if (len < 2) {
                                    return SLOP_STR("void*");
                                } else {
                                    __auto_type _mv_264 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_264.has_value) {
                                        __auto_type inner = _mv_264.value;
                                        return string_concat(arena, ctype_to_c_type(arena, inner), SLOP_STR("*"));
                                    } else if (!_mv_264.has_value) {
                                        return SLOP_STR("void*");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            } else if (string_eq(head, SLOP_STR("ScopedPtr"))) {
                                if (len < 2) {
                                    return SLOP_STR("void*");
                                } else {
                                    __auto_type _mv_265 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_265.has_value) {
                                        __auto_type inner = _mv_265.value;
                                        return string_concat(arena, ctype_to_c_type(arena, inner), SLOP_STR("*"));
                                    } else if (!_mv_265.has_value) {
                                        return SLOP_STR("void*");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            } else if (string_eq(head, SLOP_STR("Option"))) {
                                if (len < 2) {
                                    return SLOP_STR("/* TRANSPILER_ERROR: Option requires inner type */");
                                } else {
                                    __auto_type _mv_266 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_266.has_value) {
                                        __auto_type inner = _mv_266.value;
                                        {
                                            __auto_type inner_c = ctype_to_c_type(arena, inner);
                                            __auto_type inner_id = ctype_type_to_identifier(arena, inner_c, ({ slop_list_ctype_ModulePackage _ll = (slop_list_ctype_ModulePackage){ .data = (ctype_ModulePackage*)slop_arena_alloc(arena, 0 * sizeof(ctype_ModulePackage)), .len = 0, .cap = 0, .arena = arena }; _ll; }));
                                            return string_concat(arena, SLOP_STR("slop_option_"), inner_id);
                                        }
                                    } else if (!_mv_266.has_value) {
                                        return SLOP_STR("/* TRANSPILER_ERROR: Option requires inner type */");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            } else if (string_eq(head, SLOP_STR("Result"))) {
                                {
                                    __auto_type ok_id = (((len < 2)) ? SLOP_STR("void") : ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type ok_expr = _mv.value; ctype_type_to_identifier(arena, ctype_to_c_type(arena, ok_expr), ({ slop_list_ctype_ModulePackage _ll = (slop_list_ctype_ModulePackage){ .data = (ctype_ModulePackage*)slop_arena_alloc(arena, 0 * sizeof(ctype_ModulePackage)), .len = 0, .cap = 0, .arena = arena }; _ll; })); }) : (SLOP_STR("void")); }));
                                    __auto_type err_id = (((len < 3)) ? SLOP_STR("slop_error") : ({ __auto_type _mv = ({ __auto_type _lst = items; size_t _idx = (size_t)2; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; }); _mv.has_value ? ({ __auto_type err_expr = _mv.value; ctype_type_to_identifier(arena, ctype_to_c_type(arena, err_expr), ({ slop_list_ctype_ModulePackage _ll = (slop_list_ctype_ModulePackage){ .data = (ctype_ModulePackage*)slop_arena_alloc(arena, 0 * sizeof(ctype_ModulePackage)), .len = 0, .cap = 0, .arena = arena }; _ll; })); }) : (SLOP_STR("slop_error")); }));
                                    return string_concat(arena, string_concat(arena, SLOP_STR("slop_result_"), ok_id), string_concat(arena, SLOP_STR("_"), err_id));
                                }
                            } else if (string_eq(head, SLOP_STR("List"))) {
                                if (len < 2) {
                                    return SLOP_STR("slop_list_void");
                                } else {
                                    __auto_type _mv_267 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_267.has_value) {
                                        __auto_type inner = _mv_267.value;
                                        {
                                            __auto_type inner_c = ctype_to_c_type(arena, inner);
                                            __auto_type inner_id = ctype_type_to_identifier(arena, inner_c, ({ slop_list_ctype_ModulePackage _ll = (slop_list_ctype_ModulePackage){ .data = (ctype_ModulePackage*)slop_arena_alloc(arena, 0 * sizeof(ctype_ModulePackage)), .len = 0, .cap = 0, .arena = arena }; _ll; }));
                                            return string_concat(arena, SLOP_STR("slop_list_"), inner_id);
                                        }
                                    } else if (!_mv_267.has_value) {
                                        return SLOP_STR("slop_list_void");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            } else if (string_eq(head, SLOP_STR("Map"))) {
                                return SLOP_STR("slop_map*");
                            } else if (string_eq(head, SLOP_STR("Set"))) {
                                return SLOP_STR("slop_map*");
                            } else if (string_eq(head, SLOP_STR("Array"))) {
                                if (len < 2) {
                                    return SLOP_STR("void*");
                                } else {
                                    __auto_type _mv_268 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_268.has_value) {
                                        __auto_type inner = _mv_268.value;
                                        return string_concat(arena, ctype_to_c_type(arena, inner), SLOP_STR("*"));
                                    } else if (!_mv_268.has_value) {
                                        return SLOP_STR("void*");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            } else if (string_eq(head, SLOP_STR("Chan"))) {
                                if (len < 2) {
                                    return SLOP_STR("slop_chan_void");
                                } else {
                                    __auto_type _mv_269 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_269.has_value) {
                                        __auto_type inner = _mv_269.value;
                                        {
                                            __auto_type inner_c = ctype_to_c_type(arena, inner);
                                            __auto_type inner_id = ctype_type_to_identifier(arena, inner_c, ({ slop_list_ctype_ModulePackage _ll = (slop_list_ctype_ModulePackage){ .data = (ctype_ModulePackage*)slop_arena_alloc(arena, 0 * sizeof(ctype_ModulePackage)), .len = 0, .cap = 0, .arena = arena }; _ll; }));
                                            return string_concat(arena, SLOP_STR("slop_chan_"), inner_id);
                                        }
                                    } else if (!_mv_269.has_value) {
                                        return SLOP_STR("slop_chan_void");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            } else if (string_eq(head, SLOP_STR("Thread"))) {
                                if (len < 2) {
                                    return SLOP_STR("slop_thread_void");
                                } else {
                                    __auto_type _mv_270 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_270.has_value) {
                                        __auto_type inner = _mv_270.value;
                                        {
                                            __auto_type inner_c = ctype_to_c_type(arena, inner);
                                            __auto_type inner_id = ctype_type_to_identifier(arena, inner_c, ({ slop_list_ctype_ModulePackage _ll = (slop_list_ctype_ModulePackage){ .data = (ctype_ModulePackage*)slop_arena_alloc(arena, 0 * sizeof(ctype_ModulePackage)), .len = 0, .cap = 0, .arena = arena }; _ll; }));
                                            return string_concat(arena, SLOP_STR("slop_thread_"), inner_id);
                                        }
                                    } else if (!_mv_270.has_value) {
                                        return SLOP_STR("slop_thread_void");
                                    }
                                    SLOP_UNREACHABLE();
                                }
                            } else if (string_eq(head, SLOP_STR("Fn"))) {
                                return SLOP_STR("slop_closure_t");
                            } else if (string_eq(head, SLOP_STR("Int"))) {
                                return ctype_range_type_to_c_type(arena, items, len);
                            } else {
                                __auto_type _mv_271 = ctype_builtin_type_c(arena, head);
                                if (_mv_271.has_value) {
                                    __auto_type c_type = _mv_271.value;
                                    return c_type;
                                } else if (!_mv_271.has_value) {
                                    return ctype_to_c_name(arena, head);
                                }
                                SLOP_UNREACHABLE();
                            }
                        }
                    }
                    default: {
                        return SLOP_STR("void*");
                    }
                }
            } else if (!_mv_262.has_value) {
                return SLOP_STR("void*");
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_string ctype_build_fn_args_str(slop_arena* arena, types_SExpr* args_expr) {
    __auto_type _mv_272 = (*args_expr);
    switch (_mv_272.tag) {
        case types_SExpr_lst:
        {
            __auto_type args_list = _mv_272.data.lst;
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
                            __auto_type _mv_273 = ({ __auto_type _lst = arg_items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_273.has_value) {
                                __auto_type arg_expr = _mv_273.value;
                                {
                                    __auto_type arg_type = ctype_to_c_type(arena, arg_expr);
                                    if (i > 0) {
                                        result = string_concat(arena, result, string_concat(arena, SLOP_STR(", "), arg_type));
                                    } else {
                                        result = string_concat(arena, result, arg_type);
                                    }
                                }
                            } else if (!_mv_273.has_value) {
                                /* empty list */;
                            }
                            i = (i + 1);
                        }
                        return string_concat(arena, result, SLOP_STR(")"));
                    }
                }
            }
        }
        default: {
            return SLOP_STR("(void)");
        }
    }
}

slop_string ctype_sexpr_to_type_string(slop_arena* arena, types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_274 = (*expr);
    switch (_mv_274.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_274.data.sym;
            return sym.name;
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_274.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type len = ((int64_t)((items).len));
                __auto_type result = SLOP_STR("(");
                int64_t i = 0;
                while (i < len) {
                    __auto_type _mv_275 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_275.has_value) {
                        __auto_type item_expr = _mv_275.value;
                        {
                            __auto_type item_str = ctype_sexpr_to_type_string(arena, item_expr);
                            if (i > 0) {
                                result = string_concat(arena, result, string_concat(arena, SLOP_STR(" "), item_str));
                            } else {
                                result = string_concat(arena, result, item_str);
                            }
                        }
                    } else if (!_mv_275.has_value) {
                    }
                    i = (i + 1);
                }
                return string_concat(arena, result, SLOP_STR(")"));
            }
        }
        case types_SExpr_num:
        {
            __auto_type n = _mv_274.data.num;
            return n.raw;
        }
        default: {
            return SLOP_STR("");
        }
    }
}

slop_string ctype_param_slop_type_string(slop_arena* arena, types_SExpr* param) {
    SLOP_PRE(((param != NULL)), "(!= param nil)");
    __auto_type _mv_276 = (*param);
    switch (_mv_276.tag) {
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_276.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type len = ((int64_t)((items).len));
                if (len >= 2) {
                    __auto_type _mv_277 = ({ __auto_type _lst = items; size_t _idx = (size_t)(len - 1); slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_277.has_value) {
                        __auto_type type_expr = _mv_277.value;
                        return ctype_sexpr_to_type_string(arena, type_expr);
                    } else if (!_mv_277.has_value) {
                        return SLOP_STR("");
                    }
                    SLOP_UNREACHABLE();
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

uint8_t ctype_is_length_range_base(slop_string name) {
    return (string_eq(name, SLOP_STR("String")) || string_eq(name, SLOP_STR("Bytes")));
}

slop_string ctype_range_type_to_c_type(slop_arena* arena, slop_list_types_SExpr_ptr items, int64_t len) {
    if (len < 4) {
        return SLOP_STR("int64_t");
    } else {
        {
            int64_t min_val = ((int64_t)(0));
            int64_t max_val = ((int64_t)(0));
            uint8_t has_min = 0;
            uint8_t has_max = 0;
            __auto_type _mv_278 = ({ __auto_type _lst = items; size_t _idx = (size_t)1; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_278.has_value) {
                __auto_type min_expr = _mv_278.value;
                __auto_type _mv_279 = (*min_expr);
                switch (_mv_279.tag) {
                    case types_SExpr_num:
                    {
                        __auto_type n = _mv_279.data.num;
                        has_min = 1;
                        min_val = ((int64_t)(n.int_value));
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_278.has_value) {
            }
            __auto_type _mv_280 = ({ __auto_type _lst = items; size_t _idx = (size_t)3; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_280.has_value) {
                __auto_type max_expr = _mv_280.value;
                __auto_type _mv_281 = (*max_expr);
                switch (_mv_281.tag) {
                    case types_SExpr_num:
                    {
                        __auto_type n = _mv_281.data.num;
                        has_max = 1;
                        max_val = ((int64_t)(n.int_value));
                        break;
                    }
                    default: {
                        break;
                    }
                }
            } else if (!_mv_280.has_value) {
            }
            if (has_min && has_max) {
                if ((min_val >= 0) && (max_val <= 255)) {
                    return SLOP_STR("uint8_t");
                } else if ((min_val >= 0) && (max_val <= 65535)) {
                    return SLOP_STR("uint16_t");
                } else if ((min_val >= (0 - 128)) && (max_val <= 127)) {
                    return SLOP_STR("int8_t");
                } else if ((min_val >= (0 - 32768)) && (max_val <= 32767)) {
                    return SLOP_STR("int16_t");
                } else {
                    return SLOP_STR("int64_t");
                }
            } else {
                return SLOP_STR("int64_t");
            }
        }
    }
}

slop_option_types_ResolvedType_ptr ctype_get_node_resolved_type(types_SExpr* expr) {
    SLOP_PRE(((expr != NULL)), "(!= expr nil)");
    __auto_type _mv_282 = (*expr);
    switch (_mv_282.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_282.data.sym;
            return sym.resolved_type;
        }
        case types_SExpr_str:
        {
            __auto_type str = _mv_282.data.str;
            return str.resolved_type;
        }
        case types_SExpr_num:
        {
            __auto_type num = _mv_282.data.num;
            return num.resolved_type;
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_282.data.lst;
            return lst.resolved_type;
        }
    }
    SLOP_UNREACHABLE();
}

slop_string ctype_resolved_type_to_c(slop_arena* arena, types_ResolvedType* rt, slop_list_ctype_ModulePackage packages) {
    SLOP_PRE(((rt != NULL)), "(!= rt nil)");
    {
        __auto_type kind = (*rt).kind;
        __auto_type name = (*rt).name;
        if (kind == types_ResolvedTypeKind_rk_primitive) {
            __auto_type _mv_283 = ctype_builtin_type_c(arena, name);
            if (_mv_283.has_value) {
                __auto_type c = _mv_283.value;
                return c;
            } else if (!_mv_283.has_value) {
                return ctype_to_c_name(arena, name);
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_range) {
            return (*rt).c_name;
        } else if ((kind == types_ResolvedTypeKind_rk_record) || ((kind == types_ResolvedTypeKind_rk_union) || (kind == types_ResolvedTypeKind_rk_enum))) {
            {
                __auto_type c_name = ctype_to_c_name(arena, name);
                __auto_type _mv_284 = (*rt).module_name;
                if (_mv_284.has_value) {
                    __auto_type mod_name = _mv_284.value;
                    return string_concat(arena, string_concat(arena, ctype_module_c_prefix(arena, packages, mod_name), SLOP_STR("_")), c_name);
                } else if (!_mv_284.has_value) {
                    return c_name;
                }
                SLOP_UNREACHABLE();
            }
        } else if (kind == types_ResolvedTypeKind_rk_ptr) {
            __auto_type _mv_285 = (*rt).inner_type;
            if (_mv_285.has_value) {
                __auto_type inner = _mv_285.value;
                {
                    __auto_type inner_kind = (*inner).kind;
                    if ((inner_kind == types_ResolvedTypeKind_rk_chan) || (inner_kind == types_ResolvedTypeKind_rk_thread)) {
                        return ctype_resolved_type_to_c(arena, inner, packages);
                    } else {
                        return string_concat(arena, ctype_resolved_type_to_c(arena, inner, packages), SLOP_STR("*"));
                    }
                }
            } else if (!_mv_285.has_value) {
                return SLOP_STR("void*");
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_option) {
            __auto_type _mv_286 = (*rt).inner_type;
            if (_mv_286.has_value) {
                __auto_type inner = _mv_286.value;
                {
                    __auto_type inner_c = ctype_resolved_type_to_c(arena, inner, packages);
                    return string_concat(arena, SLOP_STR("slop_option_"), ctype_type_to_identifier(arena, inner_c, packages));
                }
            } else if (!_mv_286.has_value) {
                return SLOP_STR("/* TRANSPILER_ERROR: Option requires inner type */");
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_list) {
            __auto_type _mv_287 = (*rt).inner_type;
            if (_mv_287.has_value) {
                __auto_type inner = _mv_287.value;
                {
                    __auto_type inner_c = ctype_resolved_type_to_c(arena, inner, packages);
                    return string_concat(arena, SLOP_STR("slop_list_"), ctype_type_to_identifier(arena, inner_c, packages));
                }
            } else if (!_mv_287.has_value) {
                return SLOP_STR("slop_list_void");
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_result) {
            {
                __auto_type ok_id = ({ __auto_type _mv = (*rt).inner_type; _mv.has_value ? ({ __auto_type ok_t = _mv.value; ctype_type_to_identifier(arena, ctype_resolved_type_to_c(arena, ok_t, packages), packages); }) : (SLOP_STR("void")); });
                __auto_type err_id = ({ __auto_type _mv = (*rt).inner_type2; _mv.has_value ? ({ __auto_type err_t = _mv.value; ctype_type_to_identifier(arena, ctype_resolved_type_to_c(arena, err_t, packages), packages); }) : (SLOP_STR("slop_error")); });
                return string_concat(arena, string_concat(arena, SLOP_STR("slop_result_"), ok_id), string_concat(arena, SLOP_STR("_"), err_id));
            }
        } else if (kind == types_ResolvedTypeKind_rk_map) {
            return SLOP_STR("slop_map*");
        } else if (kind == types_ResolvedTypeKind_rk_set) {
            return SLOP_STR("slop_map*");
        } else if (kind == types_ResolvedTypeKind_rk_function) {
            return SLOP_STR("void*");
        } else if (kind == types_ResolvedTypeKind_rk_array) {
            __auto_type _mv_288 = (*rt).inner_type;
            if (_mv_288.has_value) {
                __auto_type inner = _mv_288.value;
                return string_concat(arena, ctype_resolved_type_to_c(arena, inner, packages), SLOP_STR("*"));
            } else if (!_mv_288.has_value) {
                return SLOP_STR("void*");
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_chan) {
            __auto_type _mv_289 = (*rt).inner_type;
            if (_mv_289.has_value) {
                __auto_type inner = _mv_289.value;
                {
                    __auto_type inner_c = ctype_resolved_type_to_c(arena, inner, packages);
                    __auto_type inner_id = ctype_type_to_identifier(arena, inner_c, packages);
                    return string_concat(arena, string_concat(arena, SLOP_STR("slop_chan_"), inner_id), SLOP_STR("*"));
                }
            } else if (!_mv_289.has_value) {
                return SLOP_STR("slop_chan_int*");
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_thread) {
            __auto_type _mv_290 = (*rt).inner_type;
            if (_mv_290.has_value) {
                __auto_type inner = _mv_290.value;
                {
                    __auto_type inner_c = ctype_resolved_type_to_c(arena, inner, packages);
                    __auto_type inner_id = ctype_type_to_identifier(arena, inner_c, packages);
                    return string_concat(arena, string_concat(arena, SLOP_STR("slop_thread_"), inner_id), SLOP_STR("*"));
                }
            } else if (!_mv_290.has_value) {
                return SLOP_STR("slop_thread_int*");
            }
            SLOP_UNREACHABLE();
        } else if (kind == types_ResolvedTypeKind_rk_typevar) {
            return SLOP_STR("__typevar_error__");
        } else {
            return (*rt).c_name;
        }
    }
}

