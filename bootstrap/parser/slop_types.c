#include "../runtime/slop_runtime.h"
#include "slop_types.h"

types_RangeBounds types_range_bounds_new(uint8_t has_min, int64_t min_val, uint8_t has_max, int64_t max_val);
types_RangeBounds types_range_bounds_unbounded(void);
uint8_t types_range_contains(types_RangeBounds bounds, int64_t value);
int64_t types_min(int64_t a, int64_t b);
int64_t types_max(int64_t a, int64_t b);
types_RangeBounds types_range_intersect(types_RangeBounds a, types_RangeBounds b);
types_RangeBounds types_range_union(types_RangeBounds a, types_RangeBounds b);
uint8_t types_range_expr_has_dots(types_SExpr* expr);
types_RangeBounds types_range_bounds_of_expr(types_SExpr* expr);
slop_string types_range_expr_problem(types_SExpr* expr);
slop_option_types_RangeBounds types_int_range_expr_bounds(types_SExpr* expr);
uint8_t types_range_subsumes(types_RangeBounds outer, types_RangeBounds inner);
uint8_t types_range_disjoint(types_RangeBounds a, types_RangeBounds b);
uint8_t types_range_is_constant(types_RangeBounds r);
int64_t types_i64_max(void);
int64_t types_i64_min(void);
uint8_t types_add_overflows(int64_t a, int64_t b);
uint8_t types_sub_overflows(int64_t a, int64_t b);
uint8_t types_mul_overflows(int64_t a, int64_t b);
types_RangeBounds types_range_add(types_RangeBounds a, types_RangeBounds b);
types_RangeBounds types_range_sub(types_RangeBounds a, types_RangeBounds b);
types_RangeBounds types_range_mul(types_RangeBounds a, types_RangeBounds b);
slop_string types_range_to_string(slop_arena* arena, types_RangeBounds r);
slop_string types_range_describe_values(slop_arena* arena, types_RangeBounds r);
types_ResolvedVariant* types_resolved_variant_new(slop_arena* arena, slop_string name, int64_t index, slop_string tag_constant, slop_option_types_ResolvedType_ptr payload, slop_list_types_ResolvedType_ptr payload_types);
types_ResolvedField* types_resolved_field_new(slop_arena* arena, slop_string name, types_ResolvedType* field_type, int64_t offset);
types_ResolvedType* types_resolved_type_new(slop_arena* arena, types_ResolvedTypeKind kind, slop_string name, slop_option_string module_name, slop_string c_name);
types_ResolvedType* types_resolved_type_with_range(slop_arena* arena, types_ResolvedType* t, slop_option_types_RangeBounds bounds);
slop_option_types_RangeBounds types_resolved_type_range(types_ResolvedType* t);
void types_resolved_type_set_inner(types_ResolvedType* t, types_ResolvedType* inner);
void types_resolved_type_set_inner2(types_ResolvedType* t, types_ResolvedType* inner);
types_ParamInfo* types_param_info_new(slop_arena* arena, slop_string name, types_ResolvedType* param_type);
types_FnSignature* types_fn_signature_new(slop_arena* arena, slop_string name, slop_string c_name, slop_list_types_ParamInfo params, types_ResolvedType* return_type);
types_TypeError types_type_error_new(types_TypeErrorKind kind, slop_string message, int64_t line, int64_t col);
types_Diagnostic types_diagnostic_new(types_DiagnosticLevel level, slop_string message, int64_t line, int64_t col);
uint8_t types_is_primitive_kind(types_ResolvedTypeKind kind);
uint8_t types_is_container_kind(types_ResolvedTypeKind kind);
uint8_t types_resolved_type_is_pointer(types_ResolvedType* t);
uint8_t types_resolved_type_is_union(types_ResolvedType* t);
uint8_t types_resolved_type_is_record(types_ResolvedType* t);
uint8_t types_resolved_type_is_function(types_ResolvedType* t);
slop_option_int types_resolved_type_get_variant_index(types_ResolvedType* t, slop_string name);
slop_option_types_ResolvedType_ptr types_resolved_type_get_variant_payload(types_ResolvedType* t, slop_string name);
slop_list_types_ResolvedType_ptr types_resolved_type_get_variant_payloads(slop_arena* arena, types_ResolvedType* t, slop_string name);
uint8_t types_resolved_type_has_field(types_ResolvedType* t, slop_string name);
slop_option_types_ResolvedType_ptr types_resolved_type_get_field_type(types_ResolvedType* t, slop_string name);
slop_string types_resolved_type_to_slop_string(slop_arena* arena, types_ResolvedType* t);
slop_string types_mutation_error_message(slop_arena* arena, types_MutationKind kind, types_BindingOrigin origin, slop_string name, uint8_t via_field);
slop_string types_if_operand_count_message(slop_arena* arena, int64_t operands);
slop_string types_comparison_operand_count_message(slop_arena* arena, slop_string op, int64_t operands);
slop_string types_union_type_constructor_message(slop_arena* arena, slop_string type_name);
slop_string types_param_mode_error_message(slop_arena* arena, slop_string mode, slop_string name);
uint8_t types_is_literal_name(slop_string name);
slop_string types_literal_name_message(slop_arena* arena, slop_string name, slop_string what);

types_RangeBounds types_range_bounds_new(uint8_t has_min, int64_t min_val, uint8_t has_max, int64_t max_val) {
    return (types_RangeBounds){has_min, has_max, min_val, max_val};
}

types_RangeBounds types_range_bounds_unbounded(void) {
    return (types_RangeBounds){0, 0, 0, 0};
}

uint8_t types_range_contains(types_RangeBounds bounds, int64_t value) {
    return ((!(bounds.has_min) || (value >= bounds.min_val)) && (!(bounds.has_max) || (value <= bounds.max_val)));
}

int64_t types_min(int64_t a, int64_t b) {
    if (a < b) {
        return a;
    } else {
        return b;
    }
}

int64_t types_max(int64_t a, int64_t b) {
    if (a > b) {
        return a;
    } else {
        return b;
    }
}

types_RangeBounds types_range_intersect(types_RangeBounds a, types_RangeBounds b) {
    {
        __auto_type new_has_min = (a.has_min || b.has_min);
        __auto_type new_has_max = (a.has_max || b.has_max);
        __auto_type new_min_val = ((a.has_min) ? ((b.has_min) ? ((a.min_val) > (b.min_val) ? (a.min_val) : (b.min_val)) : a.min_val) : b.min_val);
        __auto_type new_max_val = ((a.has_max) ? ((b.has_max) ? ((a.max_val) < (b.max_val) ? (a.max_val) : (b.max_val)) : a.max_val) : b.max_val);
        return (types_RangeBounds){new_has_min, new_has_max, new_min_val, new_max_val};
    }
}

types_RangeBounds types_range_union(types_RangeBounds a, types_RangeBounds b) {
    {
        __auto_type new_has_min = (a.has_min && b.has_min);
        __auto_type new_has_max = (a.has_max && b.has_max);
        __auto_type new_min_val = (((a.has_min && b.has_min)) ? ((a.min_val) < (b.min_val) ? (a.min_val) : (b.min_val)) : a.min_val);
        __auto_type new_max_val = (((a.has_max && b.has_max)) ? ((a.max_val) > (b.max_val) ? (a.max_val) : (b.max_val)) : a.max_val);
        return (types_RangeBounds){new_has_min, new_has_max, new_min_val, new_max_val};
    }
}

uint8_t types_range_expr_has_dots(types_SExpr* expr) {
    __auto_type _mv_7 = (*expr);
    switch (_mv_7.tag) {
        case types_SExpr_lst:
        {
            __auto_type l = _mv_7.data.lst;
            {
                __auto_type items = l.items;
                __auto_type len = ((int64_t)((items).len));
                uint8_t found = 0;
                for (int64_t i = 1; i < len; i++) {
                    __auto_type _mv_8 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                    if (_mv_8.has_value) {
                        __auto_type item = _mv_8.value;
                        __auto_type _mv_9 = (*item);
                        switch (_mv_9.tag) {
                            case types_SExpr_sym:
                            {
                                __auto_type s = _mv_9.data.sym;
                                if (string_eq(s.name, SLOP_STR(".."))) {
                                    found = 1;
                                }
                                break;
                            }
                            default: {
                                break;
                            }
                        }
                    } else if (!_mv_8.has_value) {
                    }
                }
                return found;
            }
        }
        default: {
            return 0;
        }
    }
}

types_RangeBounds types_range_bounds_of_expr(types_SExpr* expr) {
    {
        __auto_type b = types_range_bounds_unbounded();
        uint8_t seen_dots = 0;
        __auto_type _mv_10 = (*expr);
        switch (_mv_10.tag) {
            case types_SExpr_lst:
            {
                __auto_type l = _mv_10.data.lst;
                {
                    __auto_type items = l.items;
                    __auto_type len = ((int64_t)((items).len));
                    for (int64_t i = 1; i < len; i++) {
                        __auto_type _mv_11 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_11.has_value) {
                            __auto_type item = _mv_11.value;
                            __auto_type _mv_12 = (*item);
                            switch (_mv_12.tag) {
                                case types_SExpr_num:
                                {
                                    __auto_type n = _mv_12.data.num;
                                    if (!(n.is_float)) {
                                        if (seen_dots) {
                                            b = (types_RangeBounds){b.has_min, 1, b.min_val, n.int_value};
                                        } else {
                                            b = (types_RangeBounds){1, b.has_max, n.int_value, b.max_val};
                                        }
                                    }
                                    break;
                                }
                                case types_SExpr_sym:
                                {
                                    __auto_type s = _mv_12.data.sym;
                                    if (string_eq(s.name, SLOP_STR(".."))) {
                                        seen_dots = 1;
                                    }
                                    break;
                                }
                                default: {
                                    break;
                                }
                            }
                        } else if (!_mv_11.has_value) {
                        }
                    }
                }
                break;
            }
            default: {
                break;
            }
        }
        return b;
    }
}

slop_string types_range_expr_problem(types_SExpr* expr) {
    {
        __auto_type problem = SLOP_STR("");
        int64_t dots = 0;
        int64_t before = 0;
        int64_t after = 0;
        __auto_type _mv_13 = (*expr);
        switch (_mv_13.tag) {
            case types_SExpr_lst:
            {
                __auto_type l = _mv_13.data.lst;
                {
                    __auto_type items = l.items;
                    __auto_type len = ((int64_t)((items).len));
                    for (int64_t i = 1; i < len; i++) {
                        __auto_type _mv_14 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_14.has_value) {
                            __auto_type item = _mv_14.value;
                            __auto_type _mv_15 = (*item);
                            switch (_mv_15.tag) {
                                case types_SExpr_sym:
                                {
                                    __auto_type s = _mv_15.data.sym;
                                    if (string_eq(s.name, SLOP_STR(".."))) {
                                        dots = (dots + 1);
                                    } else {
                                        problem = SLOP_STR("range bounds must be integer literals");
                                    }
                                    break;
                                }
                                case types_SExpr_num:
                                {
                                    __auto_type n = _mv_15.data.num;
                                    if (n.is_float) {
                                        problem = SLOP_STR("range bounds must be integer literals");
                                    } else if (dots == 0) {
                                        before = (before + 1);
                                    } else {
                                        after = (after + 1);
                                    }
                                    break;
                                }
                                default: {
                                    problem = SLOP_STR("range bounds must be integer literals");
                                    break;
                                }
                            }
                        } else if (!_mv_14.has_value) {
                        }
                    }
                }
                break;
            }
            default: {
                break;
            }
        }
        if (!(string_eq(problem, SLOP_STR("")))) {
            return problem;
        } else if (dots != 1) {
            return SLOP_STR("a range type is written (Int lo .. hi), with a single ..");
        } else if ((before > 1) || (after > 1)) {
            return SLOP_STR("a range type has at most one bound on each side of ..");
        } else {
            {
                __auto_type b = types_range_bounds_of_expr(expr);
                if ((b.has_min) && (b.has_max) && ((b.min_val > b.max_val))) {
                    return SLOP_STR("this range admits no value: its lower bound is above its upper bound");
                } else {
                    return SLOP_STR("");
                }
            }
        }
    }
}

slop_option_types_RangeBounds types_int_range_expr_bounds(types_SExpr* expr) {
    __auto_type _mv_16 = (*expr);
    switch (_mv_16.tag) {
        case types_SExpr_lst:
        {
            __auto_type l = _mv_16.data.lst;
            __auto_type _mv_17 = ({ __auto_type _lst = l.items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_17.has_value) {
                __auto_type head = _mv_17.value;
                __auto_type _mv_18 = (*head);
                switch (_mv_18.tag) {
                    case types_SExpr_sym:
                    {
                        __auto_type s = _mv_18.data.sym;
                        if ((string_eq(s.name, SLOP_STR("Int"))) && (types_range_expr_has_dots(expr)) && (string_eq(types_range_expr_problem(expr), SLOP_STR("")))) {
                            return (slop_option_types_RangeBounds){.has_value = 1, .value = types_range_bounds_of_expr(expr)};
                        } else {
                            return (slop_option_types_RangeBounds){.has_value = false};
                        }
                    }
                    default: {
                        return (slop_option_types_RangeBounds){.has_value = false};
                    }
                }
            } else if (!_mv_17.has_value) {
                return (slop_option_types_RangeBounds){.has_value = false};
            }
            SLOP_UNREACHABLE();
        }
        default: {
            return (slop_option_types_RangeBounds){.has_value = false};
        }
    }
}

uint8_t types_range_subsumes(types_RangeBounds outer, types_RangeBounds inner) {
    return ((!(outer.has_min) || (inner.has_min && (inner.min_val >= outer.min_val))) && (!(outer.has_max) || (inner.has_max && (inner.max_val <= outer.max_val))));
}

uint8_t types_range_disjoint(types_RangeBounds a, types_RangeBounds b) {
    return (((a.has_max) && (b.has_min) && ((a.max_val < b.min_val))) || ((b.has_max) && (a.has_min) && ((b.max_val < a.min_val))));
}

uint8_t types_range_is_constant(types_RangeBounds r) {
    return ((r.has_min) && (r.has_max) && ((r.min_val == r.max_val)));
}

int64_t types_i64_max(void) {
    return ((int64_t)(9223372036854775807));
}

int64_t types_i64_min(void) {
    return ((int64_t)(((0 - 9223372036854775807) - 1)));
}

uint8_t types_add_overflows(int64_t a, int64_t b) {
    if (b > 0) {
        return (a > (types_i64_max() - b));
    } else {
        return (a < (types_i64_min() - b));
    }
}

uint8_t types_sub_overflows(int64_t a, int64_t b) {
    if (b > 0) {
        return (a < (types_i64_min() + b));
    } else if (b < 0) {
        return (a > (types_i64_max() + b));
    } else {
        return 0;
    }
}

uint8_t types_mul_overflows(int64_t a, int64_t b) {
    if ((a == 0) || (b == 0)) {
        return 0;
    } else if ((a == types_i64_min()) || (b == types_i64_min())) {
        return 1;
    } else {
        {
            __auto_type abs_a = (((a < 0)) ? ((int64_t)((0 - a))) : a);
            __auto_type abs_b = (((b < 0)) ? ((int64_t)((0 - b))) : b);
            return (abs_a > (types_i64_max() / abs_b));
        }
    }
}

types_RangeBounds types_range_add(types_RangeBounds a, types_RangeBounds b) {
    {
        __auto_type has_lo = ((a.has_min) && (b.has_min) && (!(types_add_overflows(a.min_val, b.min_val))));
        __auto_type has_hi = ((a.has_max) && (b.has_max) && (!(types_add_overflows(a.max_val, b.max_val))));
        return (types_RangeBounds){has_lo, has_hi, ((has_lo) ? (a.min_val + b.min_val) : 0), ((has_hi) ? (a.max_val + b.max_val) : 0)};
    }
}

types_RangeBounds types_range_sub(types_RangeBounds a, types_RangeBounds b) {
    {
        __auto_type has_lo = ((a.has_min) && (b.has_max) && (!(types_sub_overflows(a.min_val, b.max_val))));
        __auto_type has_hi = ((a.has_max) && (b.has_min) && (!(types_sub_overflows(a.max_val, b.min_val))));
        return (types_RangeBounds){has_lo, has_hi, ((has_lo) ? (a.min_val - b.max_val) : 0), ((has_hi) ? (a.max_val - b.min_val) : 0)};
    }
}

types_RangeBounds types_range_mul(types_RangeBounds a, types_RangeBounds b) {
    {
        __auto_type a_lo = a.min_val;
        __auto_type a_hi = a.max_val;
        __auto_type b_lo = b.min_val;
        __auto_type b_hi = b.max_val;
        if ((a.has_min) && (a.has_max) && (b.has_min) && (b.has_max) && (!(types_mul_overflows(a_lo, b_lo))) && (!(types_mul_overflows(a_lo, b_hi))) && (!(types_mul_overflows(a_hi, b_lo))) && (!(types_mul_overflows(a_hi, b_hi)))) {
            {
                __auto_type p1 = (a_lo * b_lo);
                __auto_type p2 = (a_lo * b_hi);
                __auto_type p3 = (a_hi * b_lo);
                __auto_type p4 = (a_hi * b_hi);
                return (types_RangeBounds){1, 1, ({ __auto_type _mm_19 = (((p1) < (p2) ? (p1) : (p2))); __auto_type _mm_20 = (((p3) < (p4) ? (p3) : (p4))); (_mm_19 < _mm_20 ? _mm_19 : _mm_20); }), ({ __auto_type _mm_21 = (((p1) > (p2) ? (p1) : (p2))); __auto_type _mm_22 = (((p3) > (p4) ? (p3) : (p4))); (_mm_21 > _mm_22 ? _mm_21 : _mm_22); })};
            }
        } else if ((a.has_min) && (b.has_min) && ((a_lo >= 0)) && ((b_lo >= 0)) && (!(types_mul_overflows(a_lo, b_lo)))) {
            return (types_RangeBounds){1, 0, (a_lo * b_lo), 0};
        } else {
            return types_range_bounds_unbounded();
        }
    }
}

slop_string types_range_to_string(slop_arena* arena, types_RangeBounds r) {
    return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 7 * sizeof(slop_string)), .len = 7, .cap = 7, .arena = arena }; _ll.data[0] = SLOP_STR("(Int"); _ll.data[1] = ((r.has_min) ? SLOP_STR(" ") : SLOP_STR("")); _ll.data[2] = ((r.has_min) ? int_to_string(arena, ((int64_t)(r.min_val))) : SLOP_STR("")); _ll.data[3] = SLOP_STR(" .."); _ll.data[4] = ((r.has_max) ? SLOP_STR(" ") : SLOP_STR("")); _ll.data[5] = ((r.has_max) ? int_to_string(arena, ((int64_t)(r.max_val))) : SLOP_STR("")); _ll.data[6] = SLOP_STR(")"); _ll; }));
}

slop_string types_range_describe_values(slop_arena* arena, types_RangeBounds r) {
    if (r.has_min && r.has_max) {
        return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("in ["); _ll.data[1] = int_to_string(arena, ((int64_t)(r.min_val))); _ll.data[2] = SLOP_STR(" .. "); _ll.data[3] = int_to_string(arena, ((int64_t)(r.max_val))); _ll.data[4] = SLOP_STR("]"); _ll; }));
    } else if (r.has_min) {
        return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 2 * sizeof(slop_string)), .len = 2, .cap = 2, .arena = arena }; _ll.data[0] = SLOP_STR("at least "); _ll.data[1] = int_to_string(arena, ((int64_t)(r.min_val))); _ll; }));
    } else if (r.has_max) {
        return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 2 * sizeof(slop_string)), .len = 2, .cap = 2, .arena = arena }; _ll.data[0] = SLOP_STR("at most "); _ll.data[1] = int_to_string(arena, ((int64_t)(r.max_val))); _ll; }));
    } else {
        return SLOP_STR("unbounded");
    }
}

types_ResolvedVariant* types_resolved_variant_new(slop_arena* arena, slop_string name, int64_t index, slop_string tag_constant, slop_option_types_ResolvedType_ptr payload, slop_list_types_ResolvedType_ptr payload_types) {
    {
        __auto_type v = ((types_ResolvedVariant*)(({ __auto_type _alloc = (types_ResolvedVariant*)slop_arena_alloc(arena, sizeof(types_ResolvedVariant)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        (*v) = (types_ResolvedVariant){name, index, tag_constant, payload, payload_types};
        return v;
    }
}

types_ResolvedField* types_resolved_field_new(slop_arena* arena, slop_string name, types_ResolvedType* field_type, int64_t offset) {
    SLOP_PRE(((field_type != NULL)), "(!= field-type nil)");
    {
        __auto_type f = ((types_ResolvedField*)(({ __auto_type _alloc = (types_ResolvedField*)slop_arena_alloc(arena, sizeof(types_ResolvedField)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        (*f) = (types_ResolvedField){name, field_type, offset};
        return f;
    }
}

types_ResolvedType* types_resolved_type_new(slop_arena* arena, types_ResolvedTypeKind kind, slop_string name, slop_option_string module_name, slop_string c_name) {
    {
        __auto_type t = ((types_ResolvedType*)(({ __auto_type _alloc = (types_ResolvedType*)slop_arena_alloc(arena, sizeof(types_ResolvedType)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        (*t) = (types_ResolvedType){kind, name, module_name, c_name, ((slop_list_types_ResolvedVariant){ .data = NULL, .len = 0, .cap = 0, .arena = arena }), ((slop_list_types_ResolvedField){ .data = NULL, .len = 0, .cap = 0, .arena = arena }), ((slop_option_types_ResolvedType_ptr){.has_value = false}), ((slop_option_types_ResolvedType_ptr){.has_value = false}), ((slop_option_types_RangeBounds){.has_value = false}), 0, 0};
        return t;
    }
}

types_ResolvedType* types_resolved_type_with_range(slop_arena* arena, types_ResolvedType* t, slop_option_types_RangeBounds bounds) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type copy = ((types_ResolvedType*)(({ __auto_type _alloc = (types_ResolvedType*)slop_arena_alloc(arena, sizeof(types_ResolvedType)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        (*copy) = (*t);
        (*copy).range = bounds;
        return copy;
    }
}

slop_option_types_RangeBounds types_resolved_type_range(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type cur = t;
        int64_t steps = 0;
        slop_option_types_RangeBounds found = (slop_option_types_RangeBounds){.has_value = false};
        uint8_t done = 0;
        while (!(done) && (steps < 64)) {
            __auto_type _mv_23 = (*cur).range;
            if (_mv_23.has_value) {
                __auto_type b = _mv_23.value;
                found = (slop_option_types_RangeBounds){.has_value = 1, .value = b};
                done = 1;
            } else if (!_mv_23.has_value) {
                {
                    __auto_type c_name = (*cur).c_name;
                    __auto_type c_len = string_len(c_name);
                    if (((*cur).kind == types_ResolvedTypeKind_rk_primitive) && !(((c_len > 0) && (c_name.data[(c_len - 1)] == 42)))) {
                        __auto_type _mv_24 = (*cur).inner_type;
                        if (_mv_24.has_value) {
                            __auto_type next = _mv_24.value;
                            cur = next;
                            steps = (steps + 1);
                        } else if (!_mv_24.has_value) {
                            done = 1;
                        }
                    } else {
                        done = 1;
                    }
                }
            }
        }
        return found;
    }
}

void types_resolved_type_set_inner(types_ResolvedType* t, types_ResolvedType* inner) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        slop_option_types_ResolvedType_ptr inner_opt = (((inner != NULL)) ? (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = inner} : (slop_option_types_ResolvedType_ptr){.has_value = false});
        (*t).inner_type = inner_opt;
    }
}

void types_resolved_type_set_inner2(types_ResolvedType* t, types_ResolvedType* inner) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        slop_option_types_ResolvedType_ptr inner_opt = (((inner != NULL)) ? (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = inner} : (slop_option_types_ResolvedType_ptr){.has_value = false});
        (*t).inner_type2 = inner_opt;
    }
}

types_ParamInfo* types_param_info_new(slop_arena* arena, slop_string name, types_ResolvedType* param_type) {
    SLOP_PRE(((param_type != NULL)), "(!= param-type nil)");
    {
        __auto_type p = ((types_ParamInfo*)(({ __auto_type _alloc = (types_ParamInfo*)slop_arena_alloc(arena, sizeof(types_ParamInfo)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        (*p) = (types_ParamInfo){name, param_type};
        return p;
    }
}

types_FnSignature* types_fn_signature_new(slop_arena* arena, slop_string name, slop_string c_name, slop_list_types_ParamInfo params, types_ResolvedType* return_type) {
    SLOP_PRE(((return_type != NULL)), "(!= return-type nil)");
    {
        __auto_type sig = ((types_FnSignature*)(({ __auto_type _alloc = (types_FnSignature*)slop_arena_alloc(arena, sizeof(types_FnSignature)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        (*sig) = (types_FnSignature){name, c_name, params, return_type, 0, 0, ((slop_option_string){.has_value = false}), ((slop_list_string){ .data = NULL, .len = 0, .cap = 0, .arena = arena }), 0};
        return sig;
    }
}

types_TypeError types_type_error_new(types_TypeErrorKind kind, slop_string message, int64_t line, int64_t col) {
    return (types_TypeError){kind, message, line, col};
}

types_Diagnostic types_diagnostic_new(types_DiagnosticLevel level, slop_string message, int64_t line, int64_t col) {
    return (types_Diagnostic){level, message, line, col};
}

uint8_t types_is_primitive_kind(types_ResolvedTypeKind kind) {
    uint8_t _retval = {0};
    _retval = (kind == types_ResolvedTypeKind_rk_primitive);
    goto _slop_post;
    _slop_post: ;
    SLOP_POST(((_retval == (kind == types_ResolvedTypeKind_rk_primitive))), "(== $result (== kind (quote rk-primitive)))");
    return _retval;
}

uint8_t types_is_container_kind(types_ResolvedTypeKind kind) {
    uint8_t _retval = {0};
    _retval = (((kind == types_ResolvedTypeKind_rk_list)) || ((kind == types_ResolvedTypeKind_rk_ptr)) || ((kind == types_ResolvedTypeKind_rk_option)) || ((kind == types_ResolvedTypeKind_rk_result)) || ((kind == types_ResolvedTypeKind_rk_map)) || ((kind == types_ResolvedTypeKind_rk_array)));
    goto _slop_post;
    _slop_post: ;
    SLOP_POST(((_retval == (((kind == types_ResolvedTypeKind_rk_list)) || ((kind == types_ResolvedTypeKind_rk_ptr)) || ((kind == types_ResolvedTypeKind_rk_option)) || ((kind == types_ResolvedTypeKind_rk_result)) || ((kind == types_ResolvedTypeKind_rk_map)) || ((kind == types_ResolvedTypeKind_rk_array))))), "(== $result (or (== kind (quote rk-list)) (== kind (quote rk-ptr)) (== kind (quote rk-option)) (== kind (quote rk-result)) (== kind (quote rk-map)) (== kind (quote rk-array))))");
    return _retval;
}

uint8_t types_resolved_type_is_pointer(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    uint8_t _retval = {0};
    _retval = ((*t).kind == types_ResolvedTypeKind_rk_ptr);
    goto _slop_post;
    _slop_post: ;
    SLOP_POST(((_retval == ((*t).kind == types_ResolvedTypeKind_rk_ptr))), "(== $result (== (. (deref t) kind) (quote rk-ptr)))");
    return _retval;
}

uint8_t types_resolved_type_is_union(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    uint8_t _retval = {0};
    _retval = ((*t).kind == types_ResolvedTypeKind_rk_union);
    goto _slop_post;
    _slop_post: ;
    SLOP_POST(((_retval == ((*t).kind == types_ResolvedTypeKind_rk_union))), "(== $result (== (. (deref t) kind) (quote rk-union)))");
    return _retval;
}

uint8_t types_resolved_type_is_record(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    uint8_t _retval = {0};
    _retval = ((*t).kind == types_ResolvedTypeKind_rk_record);
    goto _slop_post;
    _slop_post: ;
    SLOP_POST(((_retval == ((*t).kind == types_ResolvedTypeKind_rk_record))), "(== $result (== (. (deref t) kind) (quote rk-record)))");
    return _retval;
}

uint8_t types_resolved_type_is_function(types_ResolvedType* t) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    uint8_t _retval = {0};
    _retval = ((*t).kind == types_ResolvedTypeKind_rk_function);
    goto _slop_post;
    _slop_post: ;
    SLOP_POST(((_retval == ((*t).kind == types_ResolvedTypeKind_rk_function))), "(== $result (== (. (deref t) kind) (quote rk-function)))");
    return _retval;
}

slop_option_int types_resolved_type_get_variant_index(types_ResolvedType* t, slop_string name) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    SLOP_PRE((((*t).kind == types_ResolvedTypeKind_rk_union)), "(== (. (deref t) kind) (quote rk-union))");
    {
        __auto_type variants = (*t).variants;
        __auto_type len = ((int64_t)((variants).len));
        int64_t i = 0;
        uint8_t done = 0;
        slop_option_int found = (slop_option_int){.has_value = false};
        while ((i < len) && !(done)) {
            __auto_type _mv_25 = ({ __auto_type _lst = variants; size_t _idx = (size_t)i; slop_option_types_ResolvedVariant _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_25.has_value) {
                __auto_type v = _mv_25.value;
                if (string_eq(v.name, name)) {
                    done = 1;
                    found = (slop_option_int){.has_value = 1, .value = v.index};
                }
            } else if (!_mv_25.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_option_types_ResolvedType_ptr types_resolved_type_get_variant_payload(types_ResolvedType* t, slop_string name) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    if ((*t).kind == types_ResolvedTypeKind_rk_union) {
        {
            __auto_type variants = (*t).variants;
            __auto_type len = ((int64_t)((variants).len));
            int64_t i = 0;
            uint8_t done = 0;
            slop_option_types_ResolvedType_ptr found = (slop_option_types_ResolvedType_ptr){.has_value = false};
            while ((i < len) && !(done)) {
                __auto_type _mv_26 = ({ __auto_type _lst = variants; size_t _idx = (size_t)i; slop_option_types_ResolvedVariant _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_26.has_value) {
                    __auto_type v = _mv_26.value;
                    if (string_eq(v.name, name)) {
                        done = 1;
                        found = v.payload_type;
                    }
                } else if (!_mv_26.has_value) {
                }
                i = (i + 1);
            }
            return found;
        }
    } else {
        return (slop_option_types_ResolvedType_ptr){.has_value = false};
    }
}

slop_list_types_ResolvedType_ptr types_resolved_type_get_variant_payloads(slop_arena* arena, types_ResolvedType* t, slop_string name) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    if ((*t).kind == types_ResolvedTypeKind_rk_union) {
        {
            __auto_type variants = (*t).variants;
            __auto_type len = ((int64_t)((variants).len));
            int64_t i = 0;
            uint8_t done = 0;
            slop_list_types_ResolvedType_ptr found = ((slop_list_types_ResolvedType_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
            while ((i < len) && !(done)) {
                __auto_type _mv_27 = ({ __auto_type _lst = variants; size_t _idx = (size_t)i; slop_option_types_ResolvedVariant _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_27.has_value) {
                    __auto_type v = _mv_27.value;
                    if (string_eq(v.name, name)) {
                        done = 1;
                        found = v.payload_types;
                    }
                } else if (!_mv_27.has_value) {
                }
                i = (i + 1);
            }
            return found;
        }
    } else {
        return ((slop_list_types_ResolvedType_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
    }
}

uint8_t types_resolved_type_has_field(types_ResolvedType* t, slop_string name) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    SLOP_PRE((((*t).kind == types_ResolvedTypeKind_rk_record)), "(== (. (deref t) kind) (quote rk-record))");
    {
        __auto_type fields = (*t).fields;
        __auto_type len = ((int64_t)((fields).len));
        int64_t i = 0;
        uint8_t found = 0;
        while ((i < len) && !(found)) {
            __auto_type _mv_28 = ({ __auto_type _lst = fields; size_t _idx = (size_t)i; slop_option_types_ResolvedField _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_28.has_value) {
                __auto_type f = _mv_28.value;
                if (string_eq(f.name, name)) {
                    found = 1;
                }
            } else if (!_mv_28.has_value) {
            }
            i = (i + 1);
        }
        return found;
    }
}

slop_option_types_ResolvedType_ptr types_resolved_type_get_field_type(types_ResolvedType* t, slop_string name) {
    SLOP_PRE(((t != NULL)), "(!= t nil)");
    {
        __auto_type fields = (*t).fields;
        __auto_type len = ((int64_t)((fields).len));
        int64_t i = 0;
        uint8_t found = 0;
        slop_option_types_ResolvedType_ptr result = (slop_option_types_ResolvedType_ptr){.has_value = false};
        while ((i < len) && !(found)) {
            __auto_type _mv_29 = ({ __auto_type _lst = fields; size_t _idx = (size_t)i; slop_option_types_ResolvedField _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_29.has_value) {
                __auto_type f = _mv_29.value;
                if (string_eq(f.name, name)) {
                    found = 1;
                    result = (slop_option_types_ResolvedType_ptr){.has_value = 1, .value = f.field_type};
                }
            } else if (!_mv_29.has_value) {
            }
            i = (i + 1);
        }
        return result;
    }
}

slop_string types_resolved_type_to_slop_string(slop_arena* arena, types_ResolvedType* t) {
    if (t == NULL) {
        return SLOP_STR("Unknown");
    } else {
        {
            __auto_type kind = (*t).kind;
            __auto_type name = (*t).name;
            __auto_type _mv_30 = kind;
            if (_mv_30 == types_ResolvedTypeKind_rk_primitive) {
                return name;
            } else if (_mv_30 == types_ResolvedTypeKind_rk_record) {
                return name;
            } else if (_mv_30 == types_ResolvedTypeKind_rk_enum) {
                return name;
            } else if (_mv_30 == types_ResolvedTypeKind_rk_union) {
                return name;
            } else if (_mv_30 == types_ResolvedTypeKind_rk_function) {
                return name;
            } else if (_mv_30 == types_ResolvedTypeKind_rk_range) {
                return name;
            } else if (_mv_30 == types_ResolvedTypeKind_rk_option) {
                __auto_type _mv_31 = (*t).inner_type;
                if (_mv_31.has_value) {
                    __auto_type inner = _mv_31.value;
                    return string_concat(arena, SLOP_STR("(Option "), string_concat(arena, types_resolved_type_to_slop_string(arena, inner), SLOP_STR(")")));
                } else if (!_mv_31.has_value) {
                    return SLOP_STR("Option");
                }
                SLOP_UNREACHABLE();
            } else if (_mv_30 == types_ResolvedTypeKind_rk_ptr) {
                __auto_type _mv_32 = (*t).inner_type;
                if (_mv_32.has_value) {
                    __auto_type inner = _mv_32.value;
                    return string_concat(arena, SLOP_STR("(Ptr "), string_concat(arena, types_resolved_type_to_slop_string(arena, inner), SLOP_STR(")")));
                } else if (!_mv_32.has_value) {
                    return SLOP_STR("Ptr");
                }
                SLOP_UNREACHABLE();
            } else if (_mv_30 == types_ResolvedTypeKind_rk_list) {
                __auto_type _mv_33 = (*t).inner_type;
                if (_mv_33.has_value) {
                    __auto_type inner = _mv_33.value;
                    return string_concat(arena, SLOP_STR("(List "), string_concat(arena, types_resolved_type_to_slop_string(arena, inner), SLOP_STR(")")));
                } else if (!_mv_33.has_value) {
                    return SLOP_STR("List");
                }
                SLOP_UNREACHABLE();
            } else if (_mv_30 == types_ResolvedTypeKind_rk_map) {
                __auto_type _mv_34 = (*t).inner_type;
                if (_mv_34.has_value) {
                    __auto_type key_type = _mv_34.value;
                    __auto_type _mv_35 = (*t).inner_type2;
                    if (_mv_35.has_value) {
                        __auto_type val_type = _mv_35.value;
                        return string_concat(arena, SLOP_STR("(Map "), string_concat(arena, types_resolved_type_to_slop_string(arena, key_type), string_concat(arena, SLOP_STR(" "), string_concat(arena, types_resolved_type_to_slop_string(arena, val_type), SLOP_STR(")")))));
                    } else if (!_mv_35.has_value) {
                        return string_concat(arena, SLOP_STR("(Map "), string_concat(arena, types_resolved_type_to_slop_string(arena, key_type), SLOP_STR(")")));
                    }
                    SLOP_UNREACHABLE();
                } else if (!_mv_34.has_value) {
                    return SLOP_STR("Map");
                }
                SLOP_UNREACHABLE();
            } else if (_mv_30 == types_ResolvedTypeKind_rk_result) {
                __auto_type _mv_36 = (*t).inner_type;
                if (_mv_36.has_value) {
                    __auto_type ok_type = _mv_36.value;
                    __auto_type _mv_37 = (*t).inner_type2;
                    if (_mv_37.has_value) {
                        __auto_type err_type = _mv_37.value;
                        return string_concat(arena, SLOP_STR("(Result "), string_concat(arena, types_resolved_type_to_slop_string(arena, ok_type), string_concat(arena, SLOP_STR(" "), string_concat(arena, types_resolved_type_to_slop_string(arena, err_type), SLOP_STR(")")))));
                    } else if (!_mv_37.has_value) {
                        return string_concat(arena, SLOP_STR("(Result "), string_concat(arena, types_resolved_type_to_slop_string(arena, ok_type), SLOP_STR(")")));
                    }
                    SLOP_UNREACHABLE();
                } else if (!_mv_36.has_value) {
                    return SLOP_STR("Result");
                }
                SLOP_UNREACHABLE();
            } else if (_mv_30 == types_ResolvedTypeKind_rk_array) {
                __auto_type _mv_38 = (*t).inner_type;
                if (_mv_38.has_value) {
                    __auto_type inner = _mv_38.value;
                    return string_concat(arena, SLOP_STR("(Array "), string_concat(arena, types_resolved_type_to_slop_string(arena, inner), SLOP_STR(")")));
                } else if (!_mv_38.has_value) {
                    return SLOP_STR("Array");
                }
                SLOP_UNREACHABLE();
            } else if (_mv_30 == types_ResolvedTypeKind_rk_typevar) {
                return name;
            } else {
                return name;
            }
        }
    }
}

slop_string types_mutation_error_message(slop_arena* arena, types_MutationKind kind, types_BindingOrigin origin, slop_string name, uint8_t via_field) {
    {
        __auto_type q = std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("'"); _ll.data[1] = name; _ll.data[2] = SLOP_STR("'"); _ll; }));
        __auto_type _mv_39 = origin;
        if (_mv_39 == types_BindingOrigin_origin_param) {
            __auto_type _mv_40 = kind;
            if (_mv_40 == types_MutationKind_mut_assign) {
                return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("cannot assign to parameter "); _ll.data[1] = q; _ll.data[2] = SLOP_STR(" - it is read-only; declare it (mut "); _ll.data[3] = name; _ll.data[4] = SLOP_STR(" T) to modify a local copy, or pass a (Ptr T) to change the caller's value"); _ll; }));
            } else if (_mv_40 == types_MutationKind_mut_field) {
                return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("cannot change a field of parameter "); _ll.data[1] = q; _ll.data[2] = SLOP_STR(" - it is read-only; declare it (mut "); _ll.data[3] = name; _ll.data[4] = SLOP_STR(" T) to modify a local copy, or pass a (Ptr T) to change the caller's value"); _ll; }));
            } else {
                {
                    __auto_type verb = (((kind == types_MutationKind_mut_push)) ? SLOP_STR("push to") : SLOP_STR("pop from"));
                    if (via_field) {
                        return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 7 * sizeof(slop_string)), .len = 7, .cap = 7, .arena = arena }; _ll.data[0] = SLOP_STR("cannot "); _ll.data[1] = verb; _ll.data[2] = SLOP_STR(" a field of parameter "); _ll.data[3] = q; _ll.data[4] = SLOP_STR(" - it is read-only, and a change to a copy is lost to the caller; declare it (mut "); _ll.data[5] = name; _ll.data[6] = SLOP_STR(" T) and return it, or pass a (Ptr T)"); _ll; }));
                    } else {
                        return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 7 * sizeof(slop_string)), .len = 7, .cap = 7, .arena = arena }; _ll.data[0] = SLOP_STR("cannot "); _ll.data[1] = verb; _ll.data[2] = SLOP_STR(" parameter "); _ll.data[3] = q; _ll.data[4] = SLOP_STR(" - it is read-only, and a change to a copy is lost to the caller; pass a (Ptr (List T)) and use (deref "); _ll.data[5] = name; _ll.data[6] = SLOP_STR("), or return the new list"); _ll; }));
                    }
                }
            }
        } else if (_mv_39 == types_BindingOrigin_origin_local) {
            if (kind == types_MutationKind_mut_assign) {
                return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("cannot assign to "); _ll.data[1] = q; _ll.data[2] = SLOP_STR(" - it is immutable; declare it (let ((mut "); _ll.data[3] = name; _ll.data[4] = SLOP_STR(" ...)))"); _ll; }));
            } else {
                return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("cannot change a field of "); _ll.data[1] = q; _ll.data[2] = SLOP_STR(" - it is immutable; declare it (let ((mut "); _ll.data[3] = name; _ll.data[4] = SLOP_STR(" ...)))"); _ll; }));
            }
        } else if (_mv_39 == types_BindingOrigin_origin_bound) {
            __auto_type _mv_41 = kind;
            if (_mv_41 == types_MutationKind_mut_assign) {
                return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("cannot assign to "); _ll.data[1] = q; _ll.data[2] = SLOP_STR(" - names bound by for, for-each, match and with-arena are immutable; copy it into (let ((mut "); _ll.data[3] = name; _ll.data[4] = SLOP_STR(" ...)))"); _ll; }));
            } else if (_mv_41 == types_MutationKind_mut_field) {
                return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("cannot change a field of "); _ll.data[1] = q; _ll.data[2] = SLOP_STR(" - names bound by for, for-each, match and with-arena are immutable; copy it into (let ((mut "); _ll.data[3] = name; _ll.data[4] = SLOP_STR(" ...)))"); _ll; }));
            } else {
                {
                    __auto_type verb = (((kind == types_MutationKind_mut_push)) ? SLOP_STR("push to") : SLOP_STR("pop from"));
                    return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 7 * sizeof(slop_string)), .len = 7, .cap = 7, .arena = arena }; _ll.data[0] = SLOP_STR("cannot "); _ll.data[1] = verb; _ll.data[2] = ((via_field) ? SLOP_STR(" a field of ") : SLOP_STR(" ")); _ll.data[3] = q; _ll.data[4] = SLOP_STR(" - a for-each or match binding is a copy, so the change would be lost; change a (let ((mut "); _ll.data[5] = name; _ll.data[6] = SLOP_STR(" ...))) copy and write it back (list-set, map-put), or hold the element as a (Ptr T)"); _ll; }));
                }
            }
        } else if (_mv_39 == types_BindingOrigin_origin_const) {
            return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 2 * sizeof(slop_string)), .len = 2, .cap = 2, .arena = arena }; _ll.data[0] = (((kind == types_MutationKind_mut_assign)) ? SLOP_STR("cannot assign to constant ") : SLOP_STR("cannot change a field of constant ")); _ll.data[1] = q; _ll; }));
        }
        SLOP_UNREACHABLE();
    }
}

slop_string types_if_operand_count_message(slop_arena* arena, int64_t operands) {
    return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("'if' takes a condition, a then branch and an optional else branch, but has "); _ll.data[1] = int_to_string(arena, operands); _ll.data[2] = SLOP_STR(" operands; group several forms with (do ...)"); _ll; }));
}

slop_string types_comparison_operand_count_message(slop_arena* arena, slop_string op, int64_t operands) {
    return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("'"); _ll.data[1] = op; _ll.data[2] = SLOP_STR("' compares two operands, but has "); _ll.data[3] = int_to_string(arena, operands); _ll.data[4] = SLOP_STR("; chain comparisons with (and ...)"); _ll; }));
}

slop_string types_union_type_constructor_message(slop_arena* arena, slop_string type_name) {
    return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 7 * sizeof(slop_string)), .len = 7, .cap = 7, .arena = arena }; _ll.data[0] = SLOP_STR("'"); _ll.data[1] = type_name; _ll.data[2] = SLOP_STR("' is a union; construct it with (union-new "); _ll.data[3] = type_name; _ll.data[4] = SLOP_STR(" variant value ...) or ("); _ll.data[5] = type_name; _ll.data[6] = SLOP_STR(" (variant value ...))"); _ll; }));
}

slop_string types_param_mode_error_message(slop_arena* arena, slop_string mode, slop_string name) {
    if (string_eq(mode, SLOP_STR("mut"))) {
        return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("'mut' is not allowed on parameter '"); _ll.data[1] = name; _ll.data[2] = SLOP_STR("' - a copy of a List, Map or Set shares the caller's storage; use (Ptr (List T)) to change the caller's list"); _ll; }));
    } else if (string_eq(mode, SLOP_STR("out"))) {
        return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("'out' parameter '"); _ll.data[1] = name; _ll.data[2] = SLOP_STR("' is not supported - use a (Ptr T) parameter and pass (addr x)"); _ll; }));
    } else {
        return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 3 * sizeof(slop_string)), .len = 3, .cap = 3, .arena = arena }; _ll.data[0] = SLOP_STR("unknown parameter mode '"); _ll.data[1] = mode; _ll.data[2] = SLOP_STR("' - write (name Type) or (mut name Type)"); _ll; }));
    }
}

uint8_t types_is_literal_name(slop_string name) {
    return ((string_eq(name, SLOP_STR("true"))) || (string_eq(name, SLOP_STR("false"))) || (string_eq(name, SLOP_STR("nil"))) || (string_eq(name, SLOP_STR("none"))) || (string_eq(name, SLOP_STR("unit"))));
}

slop_string types_literal_name_message(slop_arena* arena, slop_string name, slop_string what) {
    return std_strlib_string_build(arena, ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 5 * sizeof(slop_string)), .len = 5, .cap = 5, .arena = arena }; _ll.data[0] = SLOP_STR("'"); _ll.data[1] = name; _ll.data[2] = SLOP_STR("' is a literal and cannot name a "); _ll.data[3] = what; _ll.data[4] = SLOP_STR(" - rename it"); _ll; }));
}

