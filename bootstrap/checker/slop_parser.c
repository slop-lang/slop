#include "../runtime/slop_runtime.h"
#include "slop_parser.h"

#define parser_PREC_OR (1)
#define parser_PREC_AND (2)
#define parser_PREC_COMPARE (3)
#define parser_PREC_ADD (4)
#define parser_PREC_MUL (5)
#define parser_PREC_UNARY (6)

uint8_t parser_number_text_is_float(slop_string s);
slop_string parser_string_copy(slop_arena* arena, slop_string s);
parser_LexerState parser_lexer_new(slop_string source);
uint8_t parser_lexer_at_end(parser_LexerState* state);
std_strlib_Byte parser_lexer_peek(parser_LexerState* state);
std_strlib_Byte parser_lexer_peek_at(parser_LexerState* state, int64_t offset);
std_strlib_Byte parser_lexer_peek_next(parser_LexerState* state);
void parser_lexer_advance(parser_LexerState* state);
void parser_lexer_skip_whitespace(parser_LexerState* state);
void parser_lexer_skip_comment(parser_LexerState* state);
void parser_lexer_skip_whitespace_and_comments(parser_LexerState* state);
slop_result_parser_Token_parser_ParseError parser_lexer_read_string(slop_arena* arena, parser_LexerState* state);
slop_result_parser_Token_parser_ParseError parser_lexer_read_number(slop_arena* arena, parser_LexerState* state);
parser_Token parser_lexer_read_symbol(slop_arena* arena, parser_LexerState* state);
parser_Token parser_lexer_read_operator(slop_arena* arena, parser_LexerState* state);
slop_result_parser_Token_parser_ParseError parser_lexer_next_token(slop_arena* arena, parser_LexerState* state);
slop_result_list_parser_Token_parser_ParseError parser_tokenize(slop_arena* arena, slop_string source);
parser_ParserState parser_parser_new(slop_list_parser_Token tokens);
uint8_t parser_parser_at_end(parser_ParserState* state);
parser_Token parser_parser_peek(parser_ParserState* state);
void parser_parser_advance(parser_ParserState* state);
slop_result_parser_Token_parser_ParseError parser_parser_expect(parser_ParserState* state, parser_TokenType expected);
slop_result_types_SExpr_ptr_parser_ParseError parser_parse_expr(slop_arena* arena, parser_ParserState* state);
slop_result_types_SExpr_ptr_parser_ParseError parser_parse_list(slop_arena* arena, parser_ParserState* state);
int64_t parser_get_precedence(slop_string op);
slop_result_types_SExpr_ptr_parser_ParseError parser_parse_infix_paren_group(slop_arena* arena, parser_ParserState* state);
slop_result_types_SExpr_ptr_parser_ParseError parser_parse_infix_primary(slop_arena* arena, parser_ParserState* state);
slop_result_types_SExpr_ptr_parser_ParseError parser_parse_infix_prec(slop_arena* arena, parser_ParserState* state, int64_t min_prec);
slop_result_types_SExpr_ptr_parser_ParseError parser_parse_infix(slop_arena* arena, parser_ParserState* state);
slop_result_list_types_SExpr_ptr_parser_ParseError parser_parse(slop_arena* arena, slop_string source);
int64_t parser_sexpr_line(types_SExpr* expr);
int64_t parser_sexpr_col(types_SExpr* expr);
uint8_t parser_sexpr_is_symbol_with_name(types_SExpr* expr, slop_string name);
uint8_t parser_is_form(types_SExpr* expr, slop_string keyword);
int64_t parser_sexpr_list_len(types_SExpr* expr);
slop_option_types_SExpr_ptr parser_sexpr_list_get(types_SExpr* expr, int64_t index);
uint8_t parser_sexpr_is_list(types_SExpr* expr);
slop_string parser_sexpr_get_symbol_name(types_SExpr* expr);
slop_string parser_sexpr_symbol_name(types_SExpr* expr);
uint8_t parser_sexpr_is_symbol(types_SExpr* expr);
uint8_t parser_sexpr_is_number(types_SExpr* expr);
uint8_t parser_sexpr_is_string(types_SExpr* expr);
slop_string parser_sexpr_number_string(types_SExpr* expr);
slop_string parser_sexpr_string_value(types_SExpr* expr);
slop_list_types_SExpr_ptr parser_find_holes(slop_arena* arena, types_SExpr* expr);
slop_string parser_float_literal_text(slop_arena* arena, types_SExprNumber num);
slop_string parser_json_number_text(slop_arena* arena, slop_string text);
slop_string parser_pretty_print(slop_arena* arena, types_SExpr* expr);
slop_string parser_json_escape_string(slop_arena* arena, slop_string s);
void parser_json_write_tail(slop_string line_str, slop_string col_str);
void parser_json_write_list(slop_arena* arena, slop_list_types_SExpr_ptr items);
void parser_json_write(slop_arena* arena, types_SExpr* expr);

uint8_t parser_number_text_is_float(slop_string s) {
    {
        int64_t i = 0;
        __auto_type slen = ((int64_t)(s.len));
        uint8_t found = 0;
        while ((i < slen) && !(found)) {
            {
                __auto_type c = std_strlib_char_at(s, ((int64_t)(SLOP_RANGE(int64_t, i, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:65:46"))));
                if (((c == ((std_strlib_Byte)(46)))) || ((c == ((std_strlib_Byte)(101)))) || ((c == ((std_strlib_Byte)(69))))) {
                    found = 1;
                } else {
                    i = (i + 1);
                }
            }
        }
        return found;
    }
}

slop_string parser_string_copy(slop_arena* arena, slop_string s) {
    {
        __auto_type buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, (s.len + 1)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        int64_t i = 0;
        __auto_type slen = ((int64_t)(s.len));
        while (i < slen) {
            buf[i] = s.data[i];
            i = (i + 1);
        }
        buf[slen] = 0;
        return (slop_string){.len = s.len, .data = buf};
    }
}

parser_LexerState parser_lexer_new(slop_string source) {
    return (parser_LexerState){source, 0, 1, 1};
}

uint8_t parser_lexer_at_end(parser_LexerState* state) {
    return ((*state).pos >= ((int64_t)((*state).source.len)));
}

std_strlib_Byte parser_lexer_peek(parser_LexerState* state) {
    if (parser_lexer_at_end(state)) {
        return ((std_strlib_Byte)(0));
    } else {
        return std_strlib_char_at((*state).source, (*state).pos);
    }
}

std_strlib_Byte parser_lexer_peek_at(parser_LexerState* state, int64_t offset) {
    {
        __auto_type at = ((*state).pos + offset);
        if (at >= ((int64_t)((*state).source.len))) {
            return ((std_strlib_Byte)(0));
        } else {
            return std_strlib_char_at((*state).source, ((int64_t)(SLOP_RANGE(int64_t, at, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:164:60"))));
        }
    }
}

std_strlib_Byte parser_lexer_peek_next(parser_LexerState* state) {
    {
        __auto_type next_pos = ((*state).pos + 1);
        if (next_pos >= ((int64_t)((*state).source.len))) {
            return ((std_strlib_Byte)(0));
        } else {
            return std_strlib_char_at((*state).source, SLOP_RANGE(int64_t, next_pos, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:173:43"));
        }
    }
}

void parser_lexer_advance(parser_LexerState* state) {
    SLOP_PRE((!(parser_lexer_at_end(state))), "(not (lexer-at-end state))");
    {
        __auto_type c = parser_lexer_peek(state);
        (*state).pos = ((*state).pos + 1);
        if (c == 10) {
            (*state).line = ((*state).line + 1);
            (*state).col = 1;
        } else {
            (*state).col = ((*state).col + 1);
        }
    }
}

void parser_lexer_skip_whitespace(parser_LexerState* state) {
    while (!(parser_lexer_at_end(state)) && std_strlib_is_space(parser_lexer_peek(state))) {
        parser_lexer_advance(state);
    }
}

void parser_lexer_skip_comment(parser_LexerState* state) {
    SLOP_PRE(((parser_lexer_peek(state) == 59)), "(== (lexer-peek state) 59)");
    while (!(parser_lexer_at_end(state)) && (parser_lexer_peek(state) != 10)) {
        parser_lexer_advance(state);
    }
}

void parser_lexer_skip_whitespace_and_comments(parser_LexerState* state) {
    {
        uint8_t slop_continue = 1;
        while (slop_continue) {
            {
                __auto_type c = parser_lexer_peek(state);
                if (std_strlib_is_space(c)) {
                    parser_lexer_skip_whitespace(state);
                } else if (c == 59) {
                    parser_lexer_skip_comment(state);
                } else {
                    slop_continue = 0;
                }
            }
        }
    }
}

slop_result_parser_Token_parser_ParseError parser_lexer_read_string(slop_arena* arena, parser_LexerState* state) {
    SLOP_PRE(((parser_lexer_peek(state) == 34)), "(== (lexer-peek state) 34)");
    {
        __auto_type start_line = (*state).line;
        __auto_type start_col = (*state).col;
        __auto_type buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, 4096); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        int64_t buf_pos = 0;
        parser_lexer_advance(state);
        {
            uint8_t done = 0;
            uint8_t has_error = 0;
            while ((!(done)) && (!(has_error)) && (!(parser_lexer_at_end(state)))) {
                {
                    __auto_type c = parser_lexer_peek(state);
                    if (c == 34) {
                        parser_lexer_advance(state);
                        done = 1;
                    } else if (c == 92) {
                        parser_lexer_advance(state);
                        if (parser_lexer_at_end(state)) {
                            has_error = 1;
                        } else {
                            {
                                __auto_type next = parser_lexer_peek(state);
                                parser_lexer_advance(state);
                                if (next == 110) {
                                    buf[buf_pos] = ((uint8_t)(10));
                                    buf_pos = (buf_pos + 1);
                                } else if (next == 116) {
                                    buf[buf_pos] = ((uint8_t)(9));
                                    buf_pos = (buf_pos + 1);
                                } else if (next == 114) {
                                    buf[buf_pos] = ((uint8_t)(13));
                                    buf_pos = (buf_pos + 1);
                                } else if (next == 34) {
                                    buf[buf_pos] = ((uint8_t)(34));
                                    buf_pos = (buf_pos + 1);
                                } else if (next == 92) {
                                    buf[buf_pos] = ((uint8_t)(92));
                                    buf_pos = (buf_pos + 1);
                                } else {
                                    buf[buf_pos] = ((uint8_t)(92));
                                    buf_pos = (buf_pos + 1);
                                    buf[buf_pos] = ((uint8_t)(next));
                                    buf_pos = (buf_pos + 1);
                                }
                            }
                        }
                    } else if ((c == 13) && (parser_lexer_peek_next(state) == 10)) {
                        parser_lexer_advance(state);
                    } else {
                        buf[buf_pos] = ((uint8_t)(c));
                        buf_pos = (buf_pos + 1);
                        parser_lexer_advance(state);
                    }
                }
            }
            if (!(done) && !(has_error)) {
                return ((slop_result_parser_Token_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){SLOP_STR("Unterminated string"), SLOP_RANGE(int64_t, start_line, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:285:52"), SLOP_RANGE(int64_t, start_col, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:285:63")} });
            } else {
                if (has_error) {
                    return ((slop_result_parser_Token_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){SLOP_STR("Invalid escape sequence"), SLOP_RANGE(int64_t, start_line, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:287:58"), SLOP_RANGE(int64_t, start_col, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:287:69")} });
                } else {
                    return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = (parser_Token){parser_TokenType_tok_string, (slop_string){.len = ((uint64_t)(buf_pos)), .data = buf}, SLOP_RANGE(int64_t, start_line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:290:24"), SLOP_RANGE(int64_t, start_col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:290:35")} });
                }
            }
        }
    }
}

slop_result_parser_Token_parser_ParseError parser_lexer_read_number(slop_arena* arena, parser_LexerState* state) {
    SLOP_PRE(((std_strlib_is_digit(parser_lexer_peek(state)) || ((parser_lexer_peek(state) == 45) && std_strlib_is_digit(parser_lexer_peek_next(state))))), "(or (is-digit (lexer-peek state)) (and (== (lexer-peek state) 45) (is-digit (lexer-peek-next state))))");
    {
        __auto_type start_line = (*state).line;
        __auto_type start_col = (*state).col;
        __auto_type cap = 64;
        __auto_type buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, cap); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        int64_t buf_pos = 0;
        uint8_t too_long = 0;
        if (parser_lexer_peek(state) == 45) {
            buf[buf_pos] = ((uint8_t)(45));
            buf_pos = (buf_pos + 1);
            parser_lexer_advance(state);
        }
        while (!(parser_lexer_at_end(state)) && std_strlib_is_digit(parser_lexer_peek(state))) {
            if (buf_pos < (cap - 1)) {
                buf[buf_pos] = ((uint8_t)(parser_lexer_peek(state)));
                buf_pos = (buf_pos + 1);
            } else {
                too_long = 1;
            }
            parser_lexer_advance(state);
        }
        if ((!(parser_lexer_at_end(state))) && ((parser_lexer_peek(state) == 46)) && (std_strlib_is_digit(parser_lexer_peek_next(state)))) {
            buf[buf_pos] = ((uint8_t)(46));
            buf_pos = (buf_pos + 1);
            parser_lexer_advance(state);
            while (!(parser_lexer_at_end(state)) && std_strlib_is_digit(parser_lexer_peek(state))) {
                if (buf_pos < (cap - 1)) {
                    buf[buf_pos] = ((uint8_t)(parser_lexer_peek(state)));
                    buf_pos = (buf_pos + 1);
                } else {
                    too_long = 1;
                }
                parser_lexer_advance(state);
            }
        }
        if ((!(parser_lexer_at_end(state))) && (((parser_lexer_peek(state) == 101) || (parser_lexer_peek(state) == 69))) && ((std_strlib_is_digit(parser_lexer_peek_next(state)) || (((parser_lexer_peek_next(state) == 43) || (parser_lexer_peek_next(state) == 45)) && std_strlib_is_digit(parser_lexer_peek_at(state, 2)))))) {
            {
                uint8_t in_exponent = 1;
                int64_t k = 0;
                while (in_exponent) {
                    {
                        __auto_type c = parser_lexer_peek(state);
                        if (buf_pos < (cap - 1)) {
                            buf[buf_pos] = ((uint8_t)(c));
                            buf_pos = (buf_pos + 1);
                        } else {
                            too_long = 1;
                        }
                        parser_lexer_advance(state);
                        k = (k + 1);
                        in_exponent = (!(parser_lexer_at_end(state)) && (std_strlib_is_digit(parser_lexer_peek(state)) || ((k == 1) && ((parser_lexer_peek(state) == 43) || (parser_lexer_peek(state) == 45)))));
                    }
                }
            }
        }
        buf[buf_pos] = ((uint8_t)(0));
        {
            __auto_type text = (slop_string){.len = ((uint64_t)(buf_pos)), .data = buf};
            if (too_long) {
                return ((slop_result_parser_Token_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){string_concat(arena, SLOP_STR("number literal is too long: "), text), SLOP_RANGE(int64_t, start_line, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:363:90"), SLOP_RANGE(int64_t, start_col, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:363:101")} });
            } else if ((!(parser_lexer_at_end(state))) && (std_strlib_char_is_symbol_char(parser_lexer_peek(state))) && (!(((parser_lexer_peek(state) == 46) && (parser_lexer_peek_next(state) == 46))))) {
                {
                    __auto_type next = (slop_string){.len = 1, .data = ((*state).source.data + (*state).pos)};
                    return ((slop_result_parser_Token_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){string_concat(arena, SLOP_STR("invalid number literal: '"), string_concat(arena, text, string_concat(arena, SLOP_STR("' is followed by '"), string_concat(arena, next, SLOP_STR("'; put a space or a delimiter after a number"))))), SLOP_RANGE(int64_t, start_line, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:375:34"), SLOP_RANGE(int64_t, start_col, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:375:45")} });
                }
            } else {
                return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = (parser_Token){parser_TokenType_tok_number, text, SLOP_RANGE(int64_t, start_line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:377:41"), SLOP_RANGE(int64_t, start_col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:377:52")} });
            }
        }
    }
}

parser_Token parser_lexer_read_symbol(slop_arena* arena, parser_LexerState* state) {
    SLOP_PRE((std_strlib_char_is_symbol_start(parser_lexer_peek(state))), "(char-is-symbol-start (lexer-peek state))");
    {
        __auto_type start_line = (*state).line;
        __auto_type start_col = (*state).col;
        __auto_type buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, 256); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        int64_t buf_pos = 0;
        while (!(parser_lexer_at_end(state)) && std_strlib_char_is_symbol_char(parser_lexer_peek(state))) {
            buf[buf_pos] = ((uint8_t)(parser_lexer_peek(state)));
            buf_pos = (buf_pos + 1);
            parser_lexer_advance(state);
        }
        return (parser_Token){parser_TokenType_tok_symbol, (slop_string){.len = ((uint64_t)(buf_pos)), .data = buf}, SLOP_RANGE(int64_t, start_line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:396:14"), SLOP_RANGE(int64_t, start_col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:396:25")};
    }
}

parser_Token parser_lexer_read_operator(slop_arena* arena, parser_LexerState* state) {
    SLOP_PRE((std_strlib_char_is_operator(parser_lexer_peek(state))), "(char-is-operator (lexer-peek state))");
    {
        __auto_type start_line = (*state).line;
        __auto_type start_col = (*state).col;
        __auto_type buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, 16); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        int64_t buf_pos = 0;
        while (!(parser_lexer_at_end(state)) && std_strlib_char_is_operator(parser_lexer_peek(state))) {
            buf[buf_pos] = ((uint8_t)(parser_lexer_peek(state)));
            buf_pos = (buf_pos + 1);
            parser_lexer_advance(state);
        }
        return (parser_Token){parser_TokenType_tok_operator, (slop_string){.len = ((uint64_t)(buf_pos)), .data = buf}, SLOP_RANGE(int64_t, start_line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:415:14"), SLOP_RANGE(int64_t, start_col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:415:25")};
    }
}

slop_result_parser_Token_parser_ParseError parser_lexer_next_token(slop_arena* arena, parser_LexerState* state) {
    parser_lexer_skip_whitespace_and_comments(state);
    {
        __auto_type line = (*state).line;
        __auto_type col = (*state).col;
        __auto_type c = parser_lexer_peek(state);
        if (c == 0) {
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = (parser_Token){parser_TokenType_tok_eof, SLOP_STR(""), SLOP_RANGE(int64_t, line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:429:36"), SLOP_RANGE(int64_t, col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:429:41")} });
        } else if (c == 40) {
            parser_lexer_advance(state);
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = (parser_Token){parser_TokenType_tok_lparen, SLOP_STR("("), SLOP_RANGE(int64_t, line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:433:44"), SLOP_RANGE(int64_t, col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:433:49")} });
        } else if (c == 41) {
            parser_lexer_advance(state);
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = (parser_Token){parser_TokenType_tok_rparen, SLOP_STR(")"), SLOP_RANGE(int64_t, line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:436:44"), SLOP_RANGE(int64_t, col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:436:49")} });
        } else if (c == 123) {
            parser_lexer_advance(state);
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = (parser_Token){parser_TokenType_tok_lbrace, SLOP_STR("{"), SLOP_RANGE(int64_t, line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:439:44"), SLOP_RANGE(int64_t, col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:439:49")} });
        } else if (c == 125) {
            parser_lexer_advance(state);
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = (parser_Token){parser_TokenType_tok_rbrace, SLOP_STR("}"), SLOP_RANGE(int64_t, line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:442:44"), SLOP_RANGE(int64_t, col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:442:49")} });
        } else if (c == 39) {
            parser_lexer_advance(state);
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = (parser_Token){parser_TokenType_tok_quote, SLOP_STR("'"), SLOP_RANGE(int64_t, line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:445:43"), SLOP_RANGE(int64_t, col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:445:48")} });
        } else if (c == 58) {
            parser_lexer_advance(state);
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = (parser_Token){parser_TokenType_tok_colon, SLOP_STR(":"), SLOP_RANGE(int64_t, line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:448:43"), SLOP_RANGE(int64_t, col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:448:48")} });
        } else if (c == 34) {
            return parser_lexer_read_string(arena, state);
        } else if (std_strlib_is_digit(c) || ((c == 45) && std_strlib_is_digit(parser_lexer_peek_next(state)))) {
            return parser_lexer_read_number(arena, state);
        } else if (std_strlib_char_is_symbol_start(c)) {
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = parser_lexer_read_symbol(arena, state) });
        } else if (c == 46) {
            if (parser_lexer_peek_next(state) == 46) {
                parser_lexer_advance(state);
                parser_lexer_advance(state);
                return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = (parser_Token){parser_TokenType_tok_range, SLOP_STR(".."), SLOP_RANGE(int64_t, line, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:464:46"), SLOP_RANGE(int64_t, col, 1, 0, 1, 0, "(Int 1 ..) at parser.slop:464:51")} });
            } else {
                return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = parser_lexer_read_operator(arena, state) });
            }
        } else if (std_strlib_char_is_operator(c)) {
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = parser_lexer_read_operator(arena, state) });
        } else {
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){SLOP_STR("Unexpected character"), SLOP_RANGE(int64_t, line, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:471:55"), SLOP_RANGE(int64_t, col, 1, 0, 0, 0, "(Int 0 ..) at parser.slop:471:60")} });
        }
    }
}

slop_result_list_parser_Token_parser_ParseError parser_tokenize(slop_arena* arena, slop_string source) {
    {
        __auto_type state = parser_lexer_new(source);
        __auto_type tokens = ((slop_list_parser_Token){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        uint8_t done = 0;
        uint8_t has_error = 0;
        __auto_type error_val = (parser_ParseError){SLOP_STR(""), 0, 0};
        while (!(done) && !(has_error)) {
            __auto_type _mv_91 = parser_lexer_next_token(arena, (&state));
            if (_mv_91.is_ok) {
                __auto_type tok = _mv_91.data.ok;
                ({ __auto_type _lst_p = &(tokens); __auto_type _item = (tok); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                if (tok.kind == parser_TokenType_tok_eof) {
                    done = 1;
                }
            } else if (!_mv_91.is_ok) {
                __auto_type e = _mv_91.data.err;
                has_error = 1;
                error_val = e;
            }
        }
        if (has_error) {
            return ((slop_result_list_parser_Token_parser_ParseError){ .is_ok = false, .data.err = error_val });
        } else {
            return ((slop_result_list_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = tokens });
        }
    }
}

parser_ParserState parser_parser_new(slop_list_parser_Token tokens) {
    return (parser_ParserState){tokens, 0, 0};
}

uint8_t parser_parser_at_end(parser_ParserState* state) {
    return ((*state).pos >= ((int64_t)(((*state).tokens).len)));
}

parser_Token parser_parser_peek(parser_ParserState* state) {
    __auto_type _mv_92 = ({ __auto_type _lst = (*state).tokens; size_t _idx = (size_t)(*state).pos; slop_option_parser_Token _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
    if (_mv_92.has_value) {
        __auto_type tok = _mv_92.value;
        return tok;
    } else if (!_mv_92.has_value) {
        return (parser_Token){parser_TokenType_tok_eof, SLOP_STR(""), 1, 1};
    }
    SLOP_UNREACHABLE();
}

void parser_parser_advance(parser_ParserState* state) {
    SLOP_PRE((!(parser_parser_at_end(state))), "(not (parser-at-end state))");
    (*state).pos = ((*state).pos + 1);
}

slop_result_parser_Token_parser_ParseError parser_parser_expect(parser_ParserState* state, parser_TokenType expected) {
    {
        __auto_type tok = parser_parser_peek(state);
        if (tok.kind == expected) {
            parser_parser_advance(state);
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = true, .data.ok = tok });
        } else {
            return ((slop_result_parser_Token_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){SLOP_STR("Unexpected token"), tok.line, tok.col} });
        }
    }
}

slop_result_types_SExpr_ptr_parser_ParseError parser_parse_expr(slop_arena* arena, parser_ParserState* state) {
    {
        __auto_type tok = parser_parser_peek(state);
        if (tok.kind == parser_TokenType_tok_lparen) {
            return parser_parse_list(arena, state);
        } else if (tok.kind == parser_TokenType_tok_lbrace) {
            return parser_parse_infix(arena, state);
        } else if (tok.kind == parser_TokenType_tok_number) {
            parser_parser_advance(state);
            {
                __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                __auto_type is_float = parser_number_text_is_float(tok.value);
                if (is_float) {
                    (*node) = ((types_SExpr){ .tag = types_SExpr_num, .data.num = (types_SExprNumber){0, strtod(((char*)(tok.value.data)), ((char**)(0))), 1, tok.value, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                } else {
                    (*node) = ((types_SExpr){ .tag = types_SExpr_num, .data.num = (types_SExprNumber){strtoll(((char*)(tok.value.data)), ((char**)(0)), 10), 0.0, 0, tok.value, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                }
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
            }
        } else if (tok.kind == parser_TokenType_tok_string) {
            parser_parser_advance(state);
            {
                __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                (*node) = ((types_SExpr){ .tag = types_SExpr_str, .data.str = (types_SExprString){tok.value, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
            }
        } else if (tok.kind == parser_TokenType_tok_quote) {
            parser_parser_advance(state);
            __auto_type _mv_93 = parser_parse_expr(arena, state);
            if (_mv_93.is_ok) {
                __auto_type quoted_expr = _mv_93.data.ok;
                {
                    __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                    __auto_type quote_sym = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                    __auto_type items = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                    (*quote_sym) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){SLOP_STR("quote"), tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                    ({ __auto_type _lst_p = &(items); __auto_type _item = (quote_sym); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    ({ __auto_type _lst_p = &(items); __auto_type _item = (quoted_expr); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    (*node) = ((types_SExpr){ .tag = types_SExpr_lst, .data.lst = (types_SExprList){items, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                    return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
                }
            } else if (!_mv_93.is_ok) {
                __auto_type e = _mv_93.data.err;
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = e });
            }
            SLOP_UNREACHABLE();
        } else if (tok.kind == parser_TokenType_tok_symbol) {
            parser_parser_advance(state);
            {
                __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                (*node) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){tok.value, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
            }
        } else if (tok.kind == parser_TokenType_tok_operator) {
            parser_parser_advance(state);
            {
                __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                (*node) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){tok.value, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
            }
        } else if (tok.kind == parser_TokenType_tok_colon) {
            parser_parser_advance(state);
            {
                __auto_type next_tok = parser_parser_peek(state);
                if (next_tok.kind == parser_TokenType_tok_symbol) {
                    parser_parser_advance(state);
                    {
                        __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                        __auto_type kw_buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, 256); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                        kw_buf[0] = ((uint8_t)(58));
                        {
                            int64_t i = 0;
                            __auto_type slen = ((int64_t)(next_tok.value.len));
                            while (i < slen) {
                                kw_buf[(i + 1)] = next_tok.value.data[i];
                                i = (i + 1);
                            }
                            (*node) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){(slop_string){.len = ((uint64_t)((slen + 1))), .data = kw_buf}, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                            return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
                        }
                    }
                } else {
                    return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){SLOP_STR("Expected symbol after :"), tok.line, tok.col} });
                }
            }
        } else if (tok.kind == parser_TokenType_tok_range) {
            parser_parser_advance(state);
            {
                __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                (*node) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){SLOP_STR(".."), tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
            }
        } else {
            return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){SLOP_STR("Unexpected token"), tok.line, tok.col} });
        }
    }
}

slop_result_types_SExpr_ptr_parser_ParseError parser_parse_list(slop_arena* arena, parser_ParserState* state) {
    SLOP_PRE(((parser_parser_peek(state).kind == parser_TokenType_tok_lparen)), "(== (. (parser-peek state) kind) (quote tok-lparen))");
    {
        __auto_type start_tok = parser_parser_peek(state);
        parser_parser_advance(state);
        {
            __auto_type items = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
            uint8_t done = 0;
            uint8_t has_error = 0;
            __auto_type error_val = (parser_ParseError){SLOP_STR(""), 0, 0};
            while (!(done) && !(has_error)) {
                {
                    __auto_type tok = parser_parser_peek(state);
                    if (tok.kind == parser_TokenType_tok_rparen) {
                        parser_parser_advance(state);
                        done = 1;
                    } else if (tok.kind == parser_TokenType_tok_eof) {
                        has_error = 1;
                        error_val = (parser_ParseError){SLOP_STR("Unterminated list"), start_tok.line, start_tok.col};
                    } else {
                        __auto_type _mv_94 = parser_parse_expr(arena, state);
                        if (_mv_94.is_ok) {
                            __auto_type expr = _mv_94.data.ok;
                            ({ __auto_type _lst_p = &(items); __auto_type _item = (expr); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        } else if (!_mv_94.is_ok) {
                            __auto_type e = _mv_94.data.err;
                            has_error = 1;
                            error_val = e;
                        }
                    }
                }
            }
            if (has_error) {
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = error_val });
            } else {
                {
                    __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                    (*node) = ((types_SExpr){ .tag = types_SExpr_lst, .data.lst = (types_SExprList){items, start_tok.line, start_tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                    return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
                }
            }
        }
    }
}

int64_t parser_get_precedence(slop_string op) {
    if (string_eq(op, SLOP_STR("or"))) {
        return parser_PREC_OR;
    } else if (string_eq(op, SLOP_STR("and"))) {
        return parser_PREC_AND;
    } else if (string_eq(op, SLOP_STR("=="))) {
        return parser_PREC_COMPARE;
    } else if (string_eq(op, SLOP_STR("!="))) {
        return parser_PREC_COMPARE;
    } else if (string_eq(op, SLOP_STR("<"))) {
        return parser_PREC_COMPARE;
    } else if (string_eq(op, SLOP_STR(">"))) {
        return parser_PREC_COMPARE;
    } else if (string_eq(op, SLOP_STR("<="))) {
        return parser_PREC_COMPARE;
    } else if (string_eq(op, SLOP_STR(">="))) {
        return parser_PREC_COMPARE;
    } else if (string_eq(op, SLOP_STR("+"))) {
        return parser_PREC_ADD;
    } else if (string_eq(op, SLOP_STR("-"))) {
        return parser_PREC_ADD;
    } else if (string_eq(op, SLOP_STR("*"))) {
        return parser_PREC_MUL;
    } else if (string_eq(op, SLOP_STR("/"))) {
        return parser_PREC_MUL;
    } else if (string_eq(op, SLOP_STR("%"))) {
        return parser_PREC_MUL;
    } else {
        return 0;
    }
}

slop_result_types_SExpr_ptr_parser_ParseError parser_parse_infix_paren_group(slop_arena* arena, parser_ParserState* state) {
    parser_parser_advance(state);
    __auto_type _mv_95 = parser_parse_infix_prec(arena, state, 0);
    if (!_mv_95.is_ok) {
        __auto_type e = _mv_95.data.err;
        return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = e });
    } else if (_mv_95.is_ok) {
        __auto_type expr = _mv_95.data.ok;
        __auto_type _mv_96 = parser_parser_expect(state, parser_TokenType_tok_rparen);
        if (!_mv_96.is_ok) {
            __auto_type e = _mv_96.data.err;
            return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = e });
        } else if (_mv_96.is_ok) {
            __auto_type _ = _mv_96.data.ok;
            return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = expr });
        }
        SLOP_UNREACHABLE();
    }
    SLOP_UNREACHABLE();
}

slop_result_types_SExpr_ptr_parser_ParseError parser_parse_infix_primary(slop_arena* arena, parser_ParserState* state) {
    {
        __auto_type tok = parser_parser_peek(state);
        if (tok.kind == parser_TokenType_tok_number) {
            parser_parser_advance(state);
            {
                __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                if (parser_number_text_is_float(tok.value)) {
                    (*node) = ((types_SExpr){ .tag = types_SExpr_num, .data.num = (types_SExprNumber){0, strtod(((char*)(tok.value.data)), ((char**)(0))), 1, tok.value, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                } else {
                    (*node) = ((types_SExpr){ .tag = types_SExpr_num, .data.num = (types_SExprNumber){strtoll(((char*)(tok.value.data)), ((char**)(0)), 10), 0.0, 0, tok.value, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                }
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
            }
        } else if (tok.kind == parser_TokenType_tok_symbol) {
            if (string_eq(tok.value, SLOP_STR("not"))) {
                parser_parser_advance(state);
                __auto_type _mv_97 = parser_parse_infix_primary(arena, state);
                if (!_mv_97.is_ok) {
                    __auto_type e = _mv_97.data.err;
                    return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = e });
                } else if (_mv_97.is_ok) {
                    __auto_type operand = _mv_97.data.ok;
                    {
                        __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                        __auto_type not_sym = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                        __auto_type items = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                        (*not_sym) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){SLOP_STR("not"), tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                        ({ __auto_type _lst_p = &(items); __auto_type _item = (not_sym); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        ({ __auto_type _lst_p = &(items); __auto_type _item = (operand); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        (*node) = ((types_SExpr){ .tag = types_SExpr_lst, .data.lst = (types_SExprList){items, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                        return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
                    }
                }
                SLOP_UNREACHABLE();
            } else {
                parser_parser_advance(state);
                {
                    __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                    (*node) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){tok.value, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                    return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
                }
            }
        } else if ((tok.kind == parser_TokenType_tok_operator) && string_eq(tok.value, SLOP_STR("-"))) {
            parser_parser_advance(state);
            __auto_type _mv_98 = parser_parse_infix_primary(arena, state);
            if (!_mv_98.is_ok) {
                __auto_type e = _mv_98.data.err;
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = e });
            } else if (_mv_98.is_ok) {
                __auto_type operand = _mv_98.data.ok;
                {
                    __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                    __auto_type minus_sym = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                    __auto_type zero_node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                    __auto_type items = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                    (*minus_sym) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){SLOP_STR("-"), tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                    (*zero_node) = ((types_SExpr){ .tag = types_SExpr_num, .data.num = (types_SExprNumber){0, 0.0, 0, SLOP_STR("0"), tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                    ({ __auto_type _lst_p = &(items); __auto_type _item = (minus_sym); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    ({ __auto_type _lst_p = &(items); __auto_type _item = (zero_node); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    ({ __auto_type _lst_p = &(items); __auto_type _item = (operand); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    (*node) = ((types_SExpr){ .tag = types_SExpr_lst, .data.lst = (types_SExprList){items, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                    return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
                }
            }
            SLOP_UNREACHABLE();
        } else if (tok.kind == parser_TokenType_tok_operator) {
            return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){SLOP_STR("Unexpected operator in expression"), tok.line, tok.col} });
        } else if (tok.kind == parser_TokenType_tok_lparen) {
            {
                __auto_type saved_pos = (*state).pos;
                parser_parser_advance(state);
                __auto_type _mv_99 = parser_parse_infix_primary(arena, state);
                if (!_mv_99.is_ok) {
                    __auto_type _ = _mv_99.data.err;
                    (*state).pos = saved_pos;
                    return parser_parse_list(arena, state);
                } else if (_mv_99.is_ok) {
                    __auto_type _ = _mv_99.data.ok;
                    {
                        __auto_type next_tok = parser_parser_peek(state);
                        if ((next_tok.kind == parser_TokenType_tok_operator) || ((next_tok.kind == parser_TokenType_tok_symbol) && (string_eq(next_tok.value, SLOP_STR("and")) || string_eq(next_tok.value, SLOP_STR("or"))))) {
                            (*state).pos = saved_pos;
                            return parser_parse_infix_paren_group(arena, state);
                        } else {
                            (*state).pos = saved_pos;
                            return parser_parse_list(arena, state);
                        }
                    }
                }
                SLOP_UNREACHABLE();
            }
        } else if (tok.kind == parser_TokenType_tok_quote) {
            parser_parser_advance(state);
            __auto_type _mv_100 = parser_parse_infix_primary(arena, state);
            if (!_mv_100.is_ok) {
                __auto_type e = _mv_100.data.err;
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = e });
            } else if (_mv_100.is_ok) {
                __auto_type quoted_expr = _mv_100.data.ok;
                {
                    __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                    __auto_type quote_sym = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                    __auto_type items = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                    (*quote_sym) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){SLOP_STR("quote"), tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                    ({ __auto_type _lst_p = &(items); __auto_type _item = (quote_sym); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    ({ __auto_type _lst_p = &(items); __auto_type _item = (quoted_expr); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                    (*node) = ((types_SExpr){ .tag = types_SExpr_lst, .data.lst = (types_SExprList){items, tok.line, tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                    return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = node });
                }
            }
            SLOP_UNREACHABLE();
        } else {
            return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){SLOP_STR("Expected expression in infix"), tok.line, tok.col} });
        }
    }
}

slop_result_types_SExpr_ptr_parser_ParseError parser_parse_infix_prec(slop_arena* arena, parser_ParserState* state, int64_t min_prec) {
    __auto_type _mv_101 = parser_parse_infix_primary(arena, state);
    if (!_mv_101.is_ok) {
        __auto_type e = _mv_101.data.err;
        return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = e });
    } else if (_mv_101.is_ok) {
        __auto_type left = _mv_101.data.ok;
        {
            __auto_type result = left;
            uint8_t done = 0;
            uint8_t has_error = 0;
            __auto_type error_val = (parser_ParseError){SLOP_STR(""), 0, 0};
            while (!(done) && !(has_error)) {
                {
                    __auto_type tok = parser_parser_peek(state);
                    if ((tok.kind == parser_TokenType_tok_operator) || ((tok.kind == parser_TokenType_tok_symbol) && (string_eq(tok.value, SLOP_STR("and")) || string_eq(tok.value, SLOP_STR("or"))))) {
                        {
                            __auto_type op_prec = parser_get_precedence(tok.value);
                            if (op_prec < min_prec) {
                                done = 1;
                            } else {
                                {
                                    __auto_type op_tok = tok;
                                    parser_parser_advance(state);
                                    __auto_type _mv_102 = parser_parse_infix_prec(arena, state, (op_prec + 1));
                                    if (!_mv_102.is_ok) {
                                        __auto_type e = _mv_102.data.err;
                                        has_error = 1;
                                        error_val = e;
                                    } else if (_mv_102.is_ok) {
                                        __auto_type right = _mv_102.data.ok;
                                        {
                                            __auto_type node = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                                            __auto_type op_sym = ((types_SExpr*)(({ __auto_type _alloc = (types_SExpr*)slop_arena_alloc(arena, sizeof(types_SExpr)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                                            __auto_type items = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
                                            (*op_sym) = ((types_SExpr){ .tag = types_SExpr_sym, .data.sym = (types_SExprSymbol){op_tok.value, op_tok.line, op_tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                                            ({ __auto_type _lst_p = &(items); __auto_type _item = (op_sym); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                            ({ __auto_type _lst_p = &(items); __auto_type _item = (result); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                            ({ __auto_type _lst_p = &(items); __auto_type _item = (right); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                            (*node) = ((types_SExpr){ .tag = types_SExpr_lst, .data.lst = (types_SExprList){items, op_tok.line, op_tok.col, ((slop_option_types_ResolvedType_ptr){.has_value = false})} });
                                            result = node;
                                        }
                                    }
                                }
                            }
                        }
                    } else {
                        done = 1;
                    }
                }
            }
            if (has_error) {
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = error_val });
            } else {
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = result });
            }
        }
    }
    SLOP_UNREACHABLE();
}

slop_result_types_SExpr_ptr_parser_ParseError parser_parse_infix(slop_arena* arena, parser_ParserState* state) {
    SLOP_PRE(((parser_parser_peek(state).kind == parser_TokenType_tok_lbrace)), "(== (. (parser-peek state) kind) (quote tok-lbrace))");
    {
        __auto_type start_tok = parser_parser_peek(state);
        parser_parser_advance(state);
        (*state).in_infix = 1;
        {
            __auto_type result = parser_parse_infix_prec(arena, state, 0);
            (*state).in_infix = 0;
            __auto_type _mv_103 = result;
            if (!_mv_103.is_ok) {
                __auto_type e = _mv_103.data.err;
                return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = e });
            } else if (_mv_103.is_ok) {
                __auto_type expr = _mv_103.data.ok;
                {
                    __auto_type tok = parser_parser_peek(state);
                    if (tok.kind == parser_TokenType_tok_rbrace) {
                        parser_parser_advance(state);
                        return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = expr });
                    } else {
                        return ((slop_result_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = (parser_ParseError){SLOP_STR("Expected '}' to close infix expression"), tok.line, tok.col} });
                    }
                }
            }
            SLOP_UNREACHABLE();
        }
    }
}

slop_result_list_types_SExpr_ptr_parser_ParseError parser_parse(slop_arena* arena, slop_string source) {
    __auto_type _mv_104 = parser_tokenize(arena, source);
    if (_mv_104.is_ok) {
        __auto_type tokens = _mv_104.data.ok;
        {
            __auto_type state = parser_parser_new(tokens);
            __auto_type result = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
            uint8_t done = 0;
            uint8_t has_error = 0;
            __auto_type error_val = (parser_ParseError){SLOP_STR(""), 0, 0};
            while (!(done) && !(has_error)) {
                {
                    __auto_type tok = parser_parser_peek((&state));
                    if (tok.kind == parser_TokenType_tok_eof) {
                        done = 1;
                    } else {
                        __auto_type _mv_105 = parser_parse_expr(arena, (&state));
                        if (_mv_105.is_ok) {
                            __auto_type expr = _mv_105.data.ok;
                            ({ __auto_type _lst_p = &(result); __auto_type _item = (expr); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                        } else if (!_mv_105.is_ok) {
                            __auto_type e = _mv_105.data.err;
                            has_error = 1;
                            error_val = e;
                        }
                    }
                }
            }
            if (has_error) {
                return ((slop_result_list_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = error_val });
            } else {
                return ((slop_result_list_types_SExpr_ptr_parser_ParseError){ .is_ok = true, .data.ok = result });
            }
        }
    } else if (!_mv_104.is_ok) {
        __auto_type e = _mv_104.data.err;
        return ((slop_result_list_types_SExpr_ptr_parser_ParseError){ .is_ok = false, .data.err = e });
    }
    SLOP_UNREACHABLE();
}

int64_t parser_sexpr_line(types_SExpr* expr) {
    __auto_type _mv_106 = (*expr);
    switch (_mv_106.tag) {
        case types_SExpr_sym:
        {
            __auto_type s = _mv_106.data.sym;
            return s.line;
        }
        case types_SExpr_str:
        {
            __auto_type s = _mv_106.data.str;
            return s.line;
        }
        case types_SExpr_num:
        {
            __auto_type n = _mv_106.data.num;
            return n.line;
        }
        case types_SExpr_lst:
        {
            __auto_type l = _mv_106.data.lst;
            return l.line;
        }
    }
    SLOP_UNREACHABLE();
}

int64_t parser_sexpr_col(types_SExpr* expr) {
    __auto_type _mv_107 = (*expr);
    switch (_mv_107.tag) {
        case types_SExpr_sym:
        {
            __auto_type s = _mv_107.data.sym;
            return s.col;
        }
        case types_SExpr_str:
        {
            __auto_type s = _mv_107.data.str;
            return s.col;
        }
        case types_SExpr_num:
        {
            __auto_type n = _mv_107.data.num;
            return n.col;
        }
        case types_SExpr_lst:
        {
            __auto_type l = _mv_107.data.lst;
            return l.col;
        }
    }
    SLOP_UNREACHABLE();
}

uint8_t parser_sexpr_is_symbol_with_name(types_SExpr* expr, slop_string name) {
    __auto_type _mv_108 = (*expr);
    switch (_mv_108.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_108.data.sym;
            return string_eq(sym.name, name);
        }
        default: {
            return 0;
        }
    }
}

uint8_t parser_is_form(types_SExpr* expr, slop_string keyword) {
    __auto_type _mv_109 = (*expr);
    switch (_mv_109.tag) {
        case types_SExpr_lst:
        {
            __auto_type l = _mv_109.data.lst;
            if (((int64_t)((l.items).len)) == 0) {
                return 0;
            } else {
                __auto_type _mv_110 = ({ __auto_type _lst = l.items; size_t _idx = (size_t)0; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                if (_mv_110.has_value) {
                    __auto_type first = _mv_110.value;
                    return parser_sexpr_is_symbol_with_name(first, keyword);
                } else if (!_mv_110.has_value) {
                    return 0;
                }
                SLOP_UNREACHABLE();
            }
        }
        default: {
            return 0;
        }
    }
}

int64_t parser_sexpr_list_len(types_SExpr* expr) {
    __auto_type _mv_111 = (*expr);
    switch (_mv_111.tag) {
        case types_SExpr_lst:
        {
            __auto_type l = _mv_111.data.lst;
            return ((int64_t)((l.items).len));
        }
        default: {
            return 0;
        }
    }
}

slop_option_types_SExpr_ptr parser_sexpr_list_get(types_SExpr* expr, int64_t index) {
    __auto_type _mv_112 = (*expr);
    switch (_mv_112.tag) {
        case types_SExpr_lst:
        {
            __auto_type l = _mv_112.data.lst;
            return ({ __auto_type _lst = l.items; size_t _idx = (size_t)index; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
        }
        default: {
            return (slop_option_types_SExpr_ptr){.has_value = false};
        }
    }
}

uint8_t parser_sexpr_is_list(types_SExpr* expr) {
    __auto_type _mv_113 = (*expr);
    switch (_mv_113.tag) {
        case types_SExpr_lst:
        {
            __auto_type l = _mv_113.data.lst;
            return 1;
        }
        default: {
            return 0;
        }
    }
}

slop_string parser_sexpr_get_symbol_name(types_SExpr* expr) {
    __auto_type _mv_114 = (*expr);
    switch (_mv_114.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_114.data.sym;
            return sym.name;
        }
        default: {
            return SLOP_STR("");
        }
    }
}

slop_string parser_sexpr_symbol_name(types_SExpr* expr) {
    return parser_sexpr_get_symbol_name(expr);
}

uint8_t parser_sexpr_is_symbol(types_SExpr* expr) {
    __auto_type _mv_115 = (*expr);
    switch (_mv_115.tag) {
        case types_SExpr_sym:
        {
            __auto_type s = _mv_115.data.sym;
            return 1;
        }
        default: {
            return 0;
        }
    }
}

uint8_t parser_sexpr_is_number(types_SExpr* expr) {
    __auto_type _mv_116 = (*expr);
    switch (_mv_116.tag) {
        case types_SExpr_num:
        {
            __auto_type n = _mv_116.data.num;
            return 1;
        }
        default: {
            return 0;
        }
    }
}

uint8_t parser_sexpr_is_string(types_SExpr* expr) {
    __auto_type _mv_117 = (*expr);
    switch (_mv_117.tag) {
        case types_SExpr_str:
        {
            __auto_type s = _mv_117.data.str;
            return 1;
        }
        default: {
            return 0;
        }
    }
}

slop_string parser_sexpr_number_string(types_SExpr* expr) {
    __auto_type _mv_118 = (*expr);
    switch (_mv_118.tag) {
        case types_SExpr_num:
        {
            __auto_type n = _mv_118.data.num;
            return n.raw;
        }
        default: {
            return SLOP_STR("");
        }
    }
}

slop_string parser_sexpr_string_value(types_SExpr* expr) {
    __auto_type _mv_119 = (*expr);
    switch (_mv_119.tag) {
        case types_SExpr_str:
        {
            __auto_type s = _mv_119.data.str;
            return s.value;
        }
        default: {
            return SLOP_STR("");
        }
    }
}

slop_list_types_SExpr_ptr parser_find_holes(slop_arena* arena, types_SExpr* expr) {
    {
        __auto_type result = ((slop_list_types_SExpr_ptr){ .data = NULL, .len = 0, .cap = 0, .arena = arena });
        if (parser_is_form(expr, SLOP_STR("hole"))) {
            (void)(({ __auto_type _lst_p = &(result); __auto_type _item = (expr); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; }));
        }
        __auto_type _mv_120 = (*expr);
        switch (_mv_120.tag) {
            case types_SExpr_lst:
            {
                __auto_type l = _mv_120.data.lst;
                {
                    __auto_type items = l.items;
                    __auto_type len = ((int64_t)((items).len));
                    int64_t i = 0;
                    while (i < len) {
                        __auto_type _mv_121 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                        if (_mv_121.has_value) {
                            __auto_type child = _mv_121.value;
                            {
                                __auto_type child_holes = parser_find_holes(arena, child);
                                __auto_type child_len = ((int64_t)((child_holes).len));
                                int64_t j = 0;
                                while (j < child_len) {
                                    __auto_type _mv_122 = ({ __auto_type _lst = child_holes; size_t _idx = (size_t)j; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                                    if (_mv_122.has_value) {
                                        __auto_type h = _mv_122.value;
                                        ({ __auto_type _lst_p = &(result); __auto_type _item = (h); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                                    } else if (!_mv_122.has_value) {
                                    }
                                    j = (j + 1);
                                }
                            }
                        } else if (!_mv_121.has_value) {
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
        return result;
    }
}

slop_string parser_float_literal_text(slop_arena* arena, types_SExprNumber num) {
    if (num.raw.len > 0) {
        return num.raw;
    } else {
        return std_strlib_float_to_string(arena, num.float_value, 15);
    }
}

slop_string parser_json_number_text(slop_arena* arena, slop_string text) {
    {
        __auto_type slen = ((int64_t)(text.len));
        __auto_type data = text.data;
        __auto_type buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, (slen + 1)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        int64_t i = 0;
        int64_t out = 0;
        if ((i < slen) && (data[i] == 45)) {
            buf[out] = 45;
            out = (out + 1);
            i = (i + 1);
        }
        while ((((i + 1) < slen)) && ((data[i] == 48)) && (std_strlib_is_digit(SLOP_RANGE(std_strlib_Byte, data[(i + 1)], 1, 1, 0, 255, "Byte (Int 0 .. 255) at parser.slop:1221:29")))) {
            i = (i + 1);
        }
        while (i < slen) {
            buf[out] = data[i];
            out = (out + 1);
            i = (i + 1);
        }
        buf[out] = 0;
        return (slop_string){.len = ((uint64_t)(out)), .data = buf};
    }
}

slop_string parser_pretty_print(slop_arena* arena, types_SExpr* expr) {
    __auto_type _mv_123 = (*expr);
    switch (_mv_123.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_123.data.sym;
            return parser_string_copy(arena, sym.name);
        }
        case types_SExpr_str:
        {
            __auto_type str = _mv_123.data.str;
            {
                __auto_type val = str.value;
                __auto_type slen = ((int64_t)(val.len));
                __auto_type buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, ((slen * 2) + 3)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
                int64_t i = 0;
                int64_t out = 1;
                buf[0] = 34;
                while (i < slen) {
                    {
                        __auto_type c = val.data[i];
                        if (c == 10) {
                            buf[out] = 92;
                            buf[(out + 1)] = 110;
                            out = (out + 2);
                        } else if (c == 9) {
                            buf[out] = 92;
                            buf[(out + 1)] = 116;
                            out = (out + 2);
                        } else if (c == 13) {
                            buf[out] = 92;
                            buf[(out + 1)] = 114;
                            out = (out + 2);
                        } else if (c == 34) {
                            buf[out] = 92;
                            buf[(out + 1)] = 34;
                            out = (out + 2);
                        } else if (c == 92) {
                            buf[out] = 92;
                            buf[(out + 1)] = 92;
                            out = (out + 2);
                        } else {
                            buf[out] = c;
                            out = (out + 1);
                        }
                    }
                    i = (i + 1);
                }
                buf[out] = 34;
                buf[(out + 1)] = 0;
                return (slop_string){.len = ((uint64_t)((out + 1))), .data = buf};
            }
        }
        case types_SExpr_num:
        {
            __auto_type num = _mv_123.data.num;
            if (num.is_float) {
                return parser_float_literal_text(arena, num);
            } else {
                return int_to_string(arena, num.int_value);
            }
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_123.data.lst;
            {
                __auto_type items = lst.items;
                __auto_type len = ((int64_t)((items).len));
                if (len == 0) {
                    return parser_string_copy(arena, SLOP_STR("()"));
                } else {
                    {
                        __auto_type parts = ({ slop_list_string _ll = (slop_list_string){ .data = (slop_string*)slop_arena_alloc(arena, 0 * sizeof(slop_string)), .len = 0, .cap = 0, .arena = arena }; _ll; });
                        int64_t i = 0;
                        while (i < len) {
                            __auto_type _mv_124 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
                            if (_mv_124.has_value) {
                                __auto_type child = _mv_124.value;
                                ({ __auto_type _lst_p = &(parts); __auto_type _item = (parser_pretty_print(arena, child)); if (_lst_p->len >= _lst_p->cap) { _lst_p->data = (__typeof__(_lst_p->data))slop_list_grow_raw(_lst_p->arena, _lst_p->data, &_lst_p->cap, _lst_p->len, sizeof(*_lst_p->data)); } _lst_p->data[_lst_p->len++] = _item; (void)0; });
                            } else if (!_mv_124.has_value) {
                            }
                            i = (i + 1);
                        }
                        return string_concat(arena, string_concat(arena, SLOP_STR("("), std_strlib_join(arena, parts, SLOP_STR(" "))), SLOP_STR(")"));
                    }
                }
            }
        }
    }
    SLOP_UNREACHABLE();
}

slop_string parser_json_escape_string(slop_arena* arena, slop_string s) {
    {
        __auto_type slen = ((int64_t)(s.len));
        __auto_type buf = ((uint8_t*)(({ __auto_type _alloc = (uint8_t*)slop_arena_alloc(arena, ((slen * 6) + 3)); if (_alloc == NULL) { fprintf(stderr, "SLOP: arena alloc failed at %s:%d\n", __FILE__, __LINE__); abort(); } _alloc; })));
        int64_t i = 0;
        int64_t out = 1;
        buf[0] = 34;
        while (i < slen) {
            {
                __auto_type c = ((uint8_t)(s.data[i]));
                if (c == 34) {
                    buf[out] = 92;
                    buf[(out + 1)] = 34;
                    out = (out + 2);
                } else if (c == 92) {
                    buf[out] = 92;
                    buf[(out + 1)] = 92;
                    out = (out + 2);
                } else if (c == 10) {
                    buf[out] = 92;
                    buf[(out + 1)] = 110;
                    out = (out + 2);
                } else if (c == 13) {
                    buf[out] = 92;
                    buf[(out + 1)] = 114;
                    out = (out + 2);
                } else if (c == 9) {
                    buf[out] = 92;
                    buf[(out + 1)] = 116;
                    out = (out + 2);
                } else if (c < 32) {
                    {
                        __auto_type lo = (c % 16);
                        buf[out] = 92;
                        buf[(out + 1)] = 117;
                        buf[(out + 2)] = 48;
                        buf[(out + 3)] = 48;
                        buf[(out + 4)] = ((uint8_t)((48 + (c / 16))));
                        buf[(out + 5)] = ((uint8_t)((((lo < 10)) ? (48 + lo) : (87 + lo))));
                        out = (out + 6);
                    }
                } else {
                    buf[out] = c;
                    out = (out + 1);
                }
            }
            i = (i + 1);
        }
        buf[out] = 34;
        return (slop_string){.len = ((uint64_t)((out + 1))), .data = buf};
    }
}

void parser_json_write_tail(slop_string line_str, slop_string col_str) {
    printf("%s", ",\"line\":");
    (void)(({ slop_string _ps_125 = (line_str); printf("%.*s", (int)_ps_125.len, _ps_125.data); }));
    printf("%s", ",\"col\":");
    (void)(({ slop_string _ps_126 = (col_str); printf("%.*s", (int)_ps_126.len, _ps_126.data); }));
    printf("%s", "}");
}

void parser_json_write_list(slop_arena* arena, slop_list_types_SExpr_ptr items) {
    {
        __auto_type len = ((int64_t)((items).len));
        int64_t i = 0;
        printf("%s", "[");
        while (i < len) {
            __auto_type _mv_127 = ({ __auto_type _lst = items; size_t _idx = (size_t)i; slop_option_types_SExpr_ptr _r = {0}; if (_idx < _lst.len) { _r.has_value = true; _r.value = _lst.data[_idx]; } else { _r.has_value = false; } _r; });
            if (_mv_127.has_value) {
                __auto_type child = _mv_127.value;
                if (i > 0) {
                    printf("%s", ",");
                }
                parser_json_write(arena, child);
            } else if (!_mv_127.has_value) {
            }
            i = (i + 1);
        }
        printf("%s", "]");
    }
}

void parser_json_write(slop_arena* arena, types_SExpr* expr) {
    __auto_type _mv_128 = (*expr);
    switch (_mv_128.tag) {
        case types_SExpr_sym:
        {
            __auto_type sym = _mv_128.data.sym;
            printf("%s", "{\"type\":\"Symbol\",\"name\":");
            ({ slop_string _ps_129 = (parser_json_escape_string(arena, sym.name)); printf("%.*s", (int)_ps_129.len, _ps_129.data); });
            parser_json_write_tail(int_to_string(arena, sym.line), int_to_string(arena, sym.col));
            break;
        }
        case types_SExpr_str:
        {
            __auto_type str = _mv_128.data.str;
            printf("%s", "{\"type\":\"String\",\"value\":");
            ({ slop_string _ps_130 = (parser_json_escape_string(arena, str.value)); printf("%.*s", (int)_ps_130.len, _ps_130.data); });
            parser_json_write_tail(int_to_string(arena, str.line), int_to_string(arena, str.col));
            break;
        }
        case types_SExpr_num:
        {
            __auto_type num = _mv_128.data.num;
            {
                __auto_type val_str = ((num.is_float) ? parser_json_number_text(arena, parser_float_literal_text(arena, num)) : int_to_string(arena, num.int_value));
                __auto_type float_str = ((num.is_float) ? SLOP_STR("true") : SLOP_STR("false"));
                printf("%s", "{\"type\":\"Number\",\"value\":");
                ({ slop_string _ps_131 = (val_str); printf("%.*s", (int)_ps_131.len, _ps_131.data); });
                printf("%s", ",\"is_float\":");
                ({ slop_string _ps_132 = (float_str); printf("%.*s", (int)_ps_132.len, _ps_132.data); });
                printf("%s", ",\"raw\":");
                ({ slop_string _ps_133 = (parser_json_escape_string(arena, num.raw)); printf("%.*s", (int)_ps_133.len, _ps_133.data); });
                parser_json_write_tail(int_to_string(arena, num.line), int_to_string(arena, num.col));
            }
            break;
        }
        case types_SExpr_lst:
        {
            __auto_type lst = _mv_128.data.lst;
            printf("%s", "{\"type\":\"List\",\"items\":");
            parser_json_write_list(arena, lst.items);
            parser_json_write_tail(int_to_string(arena, lst.line), int_to_string(arena, lst.col));
            break;
        }
    }
}

