#ifndef SLOP_infer_H
#define SLOP_infer_H

#include "../runtime/slop_runtime.h"
#ifndef SLOP_RUNTIME_ABI
#error "this module was generated for SLOP runtime ABI 2026-1 (SLOP_RUNTIME_ABI 202601), but slop_runtime.h predates runtime ABI versioning: use the slop_runtime.h of the SLOP release that generated this code"
#elif SLOP_RUNTIME_ABI != 202601
#error "this module was generated for SLOP runtime ABI 2026-1 (SLOP_RUNTIME_ABI 202601), which this slop_runtime.h does not provide (SLOP_RUNTIME_ABI differs): regenerate the C with the SLOP release that matches the runtime, or use the slop_runtime.h of the release that generated it"
#endif
#include <stdint.h>
#include <stdbool.h>
#include "slop_parser.h"
#include "slop_types.h"
#include "slop_type_env.h"
#include "slop_strlib.h"
#include "slop_ctype.h"
#include "slop_collect.h"

typedef struct infer_MutPath infer_MutPath;

typedef enum {
    infer_ArithClass_arith_permissive,
    infer_ArithClass_arith_integer,
    infer_ArithClass_arith_floating,
    infer_ArithClass_arith_pointer,
    infer_ArithClass_arith_other
} infer_ArithClass;

typedef enum {
    infer_StepKind_step_value,
    infer_StepKind_step_pointer,
    infer_StepKind_step_unknown
} infer_StepKind;

typedef enum {
    infer_LiteralPatternKind_lpk_none,
    infer_LiteralPatternKind_lpk_string,
    infer_LiteralPatternKind_lpk_number,
    infer_LiteralPatternKind_lpk_boolean
} infer_LiteralPatternKind;

typedef enum {
    infer_PatternValueClass_pvc_unknown,
    infer_PatternValueClass_pvc_string,
    infer_PatternValueClass_pvc_scalar,
    infer_PatternValueClass_pvc_aggregate
} infer_PatternValueClass;

#ifndef SLOP_LIST_TYPES_SEXPR_PTR_DEFINED
#define SLOP_LIST_TYPES_SEXPR_PTR_DEFINED
#define SLOP_LIST_TYPES_SEXPR_PTR_IMPL_DEFINED
SLOP_LIST_DEFINE(types_SExpr*, slop_list_types_SExpr_ptr)
#endif

#ifndef SLOP_LIST_TYPES_RESOLVEDTYPE_PTR_DEFINED
#define SLOP_LIST_TYPES_RESOLVEDTYPE_PTR_DEFINED
#define SLOP_LIST_TYPES_RESOLVEDTYPE_PTR_IMPL_DEFINED
SLOP_LIST_DEFINE(types_ResolvedType*, slop_list_types_ResolvedType_ptr)
#endif

#ifndef SLOP_OPTION_TYPES_SEXPR_PTR_DEFINED
#define SLOP_OPTION_TYPES_SEXPR_PTR_DEFINED
SLOP_OPTION_DEFINE(types_SExpr*, slop_option_types_SExpr_ptr)
#endif

#ifndef SLOP_OPTION_TYPES_RESOLVEDTYPE_PTR_DEFINED
#define SLOP_OPTION_TYPES_RESOLVEDTYPE_PTR_DEFINED
SLOP_OPTION_DEFINE(types_ResolvedType*, slop_option_types_ResolvedType_ptr)
#endif

struct infer_MutPath {
    slop_string root;
    uint8_t has_root;
    int64_t depth;
    uint8_t through;
    uint8_t known;
    slop_option_types_ResolvedType_ptr cur_type;
};
typedef struct infer_MutPath infer_MutPath;

#ifndef SLOP_OPTION_INFER_MUTPATH_DEFINED
#define SLOP_OPTION_INFER_MUTPATH_DEFINED
SLOP_OPTION_DEFINE(infer_MutPath, slop_option_infer_MutPath)
#endif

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
void infer_bind_later_pattern_fields(type_env_TypeEnv* env, types_SExpr* pattern, slop_list_types_ResolvedType_ptr payload_types);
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

#ifndef SLOP_OPTION_TYPES_SEXPR_PTR_DEFINED
#define SLOP_OPTION_TYPES_SEXPR_PTR_DEFINED
SLOP_OPTION_DEFINE(types_SExpr*, slop_option_types_SExpr_ptr)
#endif

#ifndef SLOP_OPTION_TYPES_RESOLVEDTYPE_PTR_DEFINED
#define SLOP_OPTION_TYPES_RESOLVEDTYPE_PTR_DEFINED
SLOP_OPTION_DEFINE(types_ResolvedType*, slop_option_types_ResolvedType_ptr)
#endif

#ifndef SLOP_OPTION_INFER_MUTPATH_DEFINED
#define SLOP_OPTION_INFER_MUTPATH_DEFINED
SLOP_OPTION_DEFINE(infer_MutPath, slop_option_infer_MutPath)
#endif

#ifndef SLOP_OPTION_TYPES_RANGEBOUNDS_DEFINED
#define SLOP_OPTION_TYPES_RANGEBOUNDS_DEFINED
SLOP_OPTION_DEFINE(types_RangeBounds, slop_option_types_RangeBounds)
#endif


#endif
