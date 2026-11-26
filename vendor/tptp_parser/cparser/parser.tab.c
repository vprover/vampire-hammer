/* A Bison parser, made by GNU Bison 3.8.2.  */

/* Bison implementation for Yacc-like parsers in C

   Copyright (C) 1984, 1989-1990, 2000-2015, 2018-2021 Free Software Foundation,
   Inc.

   This program is free software: you can redistribute it and/or modify
   it under the terms of the GNU General Public License as published by
   the Free Software Foundation, either version 3 of the License, or
   (at your option) any later version.

   This program is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.

   You should have received a copy of the GNU General Public License
   along with this program.  If not, see <https://www.gnu.org/licenses/>.  */

/* As a special exception, you may create a larger work that contains
   part or all of the Bison parser skeleton and distribute that work
   under terms of your choice, so long as that work isn't itself a
   parser generator using the skeleton or a modified version thereof
   as a parser skeleton.  Alternatively, if you modify or redistribute
   the parser skeleton itself, you may (at your option) remove this
   special exception, which will cause the skeleton and the resulting
   Bison output files to be licensed under the GNU General Public
   License without this special exception.

   This special exception was added by the Free Software Foundation in
   version 2.2 of Bison.  */

/* C LALR(1) parser skeleton written by Richard Stallman, by
   simplifying the original so-called "semantic" parser.  */

/* DO NOT RELY ON FEATURES THAT ARE NOT DOCUMENTED in the manual,
   especially those whose name start with YY_ or yy_.  They are
   private implementation details that can be changed or removed.  */

/* All symbols defined below should begin with yy or YY, to avoid
   infringing on user name space.  This should be done even for local
   variables, as they might otherwise be expanded by user macros.
   There are some unavoidable exceptions within include files to
   define necessary library symbols; they are noted "INFRINGES ON
   USER NAME SPACE" below.  */

/* Identify Bison output, and Bison version.  */
#define YYBISON 30802

/* Bison version string.  */
#define YYBISON_VERSION "3.8.2"

/* Skeleton name.  */
#define YYSKELETON_NAME "yacc.c"

/* Pure parsers.  */
#define YYPURE 2

/* Push parsers.  */
#define YYPUSH 0

/* Pull parsers.  */
#define YYPULL 1




/* First part of user prologue.  */
#line 1 "parser.y"

/* Lean compiles nullary constructors of enumeration types to `uint8_t`
 * globals. Keep such a value in a semantic value as a small integer: the
 * constructors that consume it read its low byte, and the destructor must not
 * treat it as a heap object. */
#define TPTP_ENUM(x) ((lean_object *)(uintptr_t)(x))
#define TPTP_ENUM_MAX 255

#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <lean/lean.h>

#include "extern_defs.h"

#define YYMAXDEPTH 1000000

/* Lean's C conversion accepts a minus sign but not TPTP's optional plus. */
static lean_object *parse_integer(const char *text) {
  return lean_cstr_to_int(text + (text[0] == '+'));
}

lean_object * parse_rational(const char *s_input) {
  char *s = strdup(s_input);

  char *slash_pos = strchr(s, '/');

  lean_object * n;
  lean_object * d;

  if (slash_pos) {
    slash_pos[0] = '\0';
    n = parse_integer(s);
    d = lean_cstr_to_nat(slash_pos + 1);
  } else {
    n = parse_integer(s);
    d = lean_usize_to_nat(1);
  }

  free(s);

  return Tptp_mk_Rational_mk(n, d);
}

lean_object * parse_real(const char *s_input) {
  char *s = strdup(s_input);
  char *exponent_pos = strpbrk(s, "eE");
  /* Read the exponent before removing the decimal point: moving the
   * mantissa shifts the old exponent pointer into the exponent itself. */
  lean_object *decimal_exponent = exponent_pos
    ? parse_integer(exponent_pos + 1) : lean_isize_to_int(0);
  if (exponent_pos) *exponent_pos = '\0';

  char *dot_pos = strchr(s, '.');
  if (dot_pos) {
    size_t fractional_digits = strlen(dot_pos + 1);
    memmove(dot_pos, dot_pos + 1, fractional_digits + 1);
    lean_object *offset = lean_nat_to_int(lean_usize_to_nat(fractional_digits));
    lean_object *adjusted = lean_int_sub(decimal_exponent, offset);
    lean_dec(decimal_exponent);
    lean_dec(offset);
    decimal_exponent = adjusted;
  }
  lean_object *mantisse = parse_integer(s);
  free(s);
  return Tptp_mk_Real_mk(mantisse, decimal_exponent);
}


#line 143 "parser.tab.c"

# ifndef YY_CAST
#  ifdef __cplusplus
#   define YY_CAST(Type, Val) static_cast<Type> (Val)
#   define YY_REINTERPRET_CAST(Type, Val) reinterpret_cast<Type> (Val)
#  else
#   define YY_CAST(Type, Val) ((Type) (Val))
#   define YY_REINTERPRET_CAST(Type, Val) ((Type) (Val))
#  endif
# endif
# ifndef YY_NULLPTR
#  if defined __cplusplus
#   if 201103L <= __cplusplus
#    define YY_NULLPTR nullptr
#   else
#    define YY_NULLPTR 0
#   endif
#  else
#   define YY_NULLPTR ((void*)0)
#  endif
# endif

#include "parser.tab.h"
/* Symbol kind.  */
enum yysymbol_kind_t
{
  YYSYMBOL_YYEMPTY = -2,
  YYSYMBOL_YYEOF = 0,                      /* "end of file"  */
  YYSYMBOL_YYerror = 1,                    /* error  */
  YYSYMBOL_YYUNDEF = 2,                    /* "invalid token"  */
  YYSYMBOL_SINGLE_QUOTED = 3,              /* SINGLE_QUOTED  */
  YYSYMBOL_BACK_QUOTED = 4,                /* BACK_QUOTED  */
  YYSYMBOL_DISTINCT_OBJECT = 5,            /* DISTINCT_OBJECT  */
  YYSYMBOL_DOLLAR_WORD = 6,                /* DOLLAR_WORD  */
  YYSYMBOL_DOLLAR_DOLLAR_WORD = 7,         /* DOLLAR_DOLLAR_WORD  */
  YYSYMBOL_UPPER_WORD = 8,                 /* UPPER_WORD  */
  YYSYMBOL_LOWER_WORD = 9,                 /* LOWER_WORD  */
  YYSYMBOL_REAL = 10,                      /* REAL  */
  YYSYMBOL_RATIONAL = 11,                  /* RATIONAL  */
  YYSYMBOL_INTEGER = 12,                   /* INTEGER  */
  YYSYMBOL_EXCLAMATION = 13,               /* "!"  */
  YYSYMBOL_DOUBLE_EXCLAMATION = 14,        /* "!!"  */
  YYSYMBOL_EXCLAMATION_EQUALS = 15,        /* "!="  */
  YYSYMBOL_EXCLAMATION_ARROW = 16,         /* "!>"  */
  YYSYMBOL_DOLLAR_CNF_PARENOPEN = 17,      /* "$cnf("  */
  YYSYMBOL_DOLLAR_FOF_PARENOPEN = 18,      /* "$fof("  */
  YYSYMBOL_DOLLAR_FOT_PARENOPEN = 19,      /* "$fot("  */
  YYSYMBOL_DOLLAR_LET_PARENOPEN = 20,      /* "$let("  */
  YYSYMBOL_DOLLAR_TFF_PARENOPEN = 21,      /* "$tff("  */
  YYSYMBOL_DOLLAR_THF_PARENOPEN = 22,      /* "$thf("  */
  YYSYMBOL_AMPERSAND = 23,                 /* "&"  */
  YYSYMBOL_PARENOPEN = 24,                 /* "("  */
  YYSYMBOL_PARENOPEN_DOT_PARENCLOSE = 25,  /* "(.)"  */
  YYSYMBOL_PARENCLOSE = 26,                /* ")"  */
  YYSYMBOL_PLOSE_DOT = 27,                 /* ")."  */
  YYSYMBOL_PARENCLOSE_BRACECLOSE = 28,     /* ")}"  */
  YYSYMBOL_COMMA = 29,                     /* ","  */
  YYSYMBOL_HYPEN = 30,                     /* "-"  */
  YYSYMBOL_DOUBLE_HYPHEN_ARROW = 31,       /* "-->"  */
  YYSYMBOL_DOT = 32,                       /* "."  */
  YYSYMBOL_COLON = 33,                     /* ":"  */
  YYSYMBOL_COLOR_EQUALS = 34,              /* ":="  */
  YYSYMBOL_DOUBLE_LESS_SIGN = 35,          /* "<<"  */
  YYSYMBOL_LESS_SIGN_EQUALS = 36,          /* "<="  */
  YYSYMBOL_LESS_SIGN_EQUALS_ARROW = 37,    /* "<=>"  */
  YYSYMBOL_LESS_SIGN_TILDE_ARROW = 38,     /* "<~>"  */
  YYSYMBOL_EQUALS = 39,                    /* "="  */
  YYSYMBOL_DOUBLE_EQUALS = 40,             /* "=="  */
  YYSYMBOL_EQUALS_ARROW = 41,              /* "=>"  */
  YYSYMBOL_QUESTION = 42,                  /* "?"  */
  YYSYMBOL_QUESTION_STAR = 43,             /* "?*"  */
  YYSYMBOL_DOUBLE_QUESTION = 44,           /* "??"  */
  YYSYMBOL_AT = 45,                        /* "@"  */
  YYSYMBOL_AT_PLUS = 46,                   /* "@+"  */
  YYSYMBOL_AT_MINUS = 47,                  /* "@-"  */
  YYSYMBOL_AT_EQUALS = 48,                 /* "@="  */
  YYSYMBOL_DOUBLE_AT_PLUS = 49,            /* "@@+"  */
  YYSYMBOL_DOUBLE_AT_MINUS = 50,           /* "@@-"  */
  YYSYMBOL_BRACKOPEN = 51,                 /* "["  */
  YYSYMBOL_BRACKOPEN_DOT_BRACKCLOSE = 52,  /* "[.]"  */
  YYSYMBOL_BRACKOPEN_BRACKCLOSE = 53,      /* "[]"  */
  YYSYMBOL_BRACKCLOSE = 54,                /* "]"  */
  YYSYMBOL_CARET = 55,                     /* "^"  */
  YYSYMBOL_CNF_PARENOPEN = 56,             /* "cnf("  */
  YYSYMBOL_CREATOR_PARENOPEN = 57,         /* "creator("  */
  YYSYMBOL_FILE_PARENOPEN = 58,            /* "file("  */
  YYSYMBOL_FOF_PARENOPEN = 59,             /* "fof("  */
  YYSYMBOL_INCLUDE_PARENOPEN = 60,         /* "include("  */
  YYSYMBOL_INFERENCE_PARENOPEN = 61,       /* "inference("  */
  YYSYMBOL_INTRODUCED_PARENOPEN = 62,      /* "introduced("  */
  YYSYMBOL_TCF_PARENOPEN = 63,             /* "tcf("  */
  YYSYMBOL_TFF_PARENOPEN = 64,             /* "tff("  */
  YYSYMBOL_THEORY_PARENOPEN = 65,          /* "theory("  */
  YYSYMBOL_THF_PARENOPEN = 66,             /* "thf("  */
  YYSYMBOL_TPI_PARENOPEN = 67,             /* "tpi("  */
  YYSYMBOL_UNKNOWN = 68,                   /* "unknown"  */
  YYSYMBOL_BRACEOPEN = 69,                 /* "{"  */
  YYSYMBOL_BRACEOPEN_DOT_BRACECLOSE = 70,  /* "{.}"  */
  YYSYMBOL_BRACECLOSE = 71,                /* "}"  */
  YYSYMBOL_TILDE = 72,                     /* "~"  */
  YYSYMBOL_TILDE_AMPERSAND = 73,           /* "~&"  */
  YYSYMBOL_VLINE = 74,                     /* "|"  */
  YYSYMBOL_ARROW = 75,                     /* ">"  */
  YYSYMBOL_LESS_SIGN = 76,                 /* "<"  */
  YYSYMBOL_STAR = 77,                      /* "*"  */
  YYSYMBOL_PLUS = 78,                      /* "+"  */
  YYSYMBOL_HASH = 79,                      /* "#"  */
  YYSYMBOL_YYACCEPT = 80,                  /* $accept  */
  YYSYMBOL_start = 81,                     /* start  */
  YYSYMBOL_tptp_file = 82,                 /* tptp_file  */
  YYSYMBOL_tptp_input_list = 83,           /* tptp_input_list  */
  YYSYMBOL_tptp_input = 84,                /* tptp_input  */
  YYSYMBOL_annotated_formula = 85,         /* annotated_formula  */
  YYSYMBOL_tpi_annotated = 86,             /* tpi_annotated  */
  YYSYMBOL_tpi_formula = 87,               /* tpi_formula  */
  YYSYMBOL_thf_annotated = 88,             /* thf_annotated  */
  YYSYMBOL_tff_annotated = 89,             /* tff_annotated  */
  YYSYMBOL_tcf_annotated = 90,             /* tcf_annotated  */
  YYSYMBOL_fof_annotated = 91,             /* fof_annotated  */
  YYSYMBOL_cnf_annotated = 92,             /* cnf_annotated  */
  YYSYMBOL_annotations = 93,               /* annotations  */
  YYSYMBOL_formula_role = 94,              /* formula_role  */
  YYSYMBOL_thf_formula = 95,               /* thf_formula  */
  YYSYMBOL_thf_logic_formula = 96,         /* thf_logic_formula  */
  YYSYMBOL_thf_binary_formula = 97,        /* thf_binary_formula  */
  YYSYMBOL_thf_binary_nonassoc = 98,       /* thf_binary_nonassoc  */
  YYSYMBOL_thf_binary_assoc = 99,          /* thf_binary_assoc  */
  YYSYMBOL_thf_or_formula = 100,           /* thf_or_formula  */
  YYSYMBOL_thf_and_formula = 101,          /* thf_and_formula  */
  YYSYMBOL_thf_apply_formula = 102,        /* thf_apply_formula  */
  YYSYMBOL_thf_unit_formula = 103,         /* thf_unit_formula  */
  YYSYMBOL_thf_preunit_formula = 104,      /* thf_preunit_formula  */
  YYSYMBOL_thf_unitary_formula = 105,      /* thf_unitary_formula  */
  YYSYMBOL_thf_quantified_formula = 106,   /* thf_quantified_formula  */
  YYSYMBOL_thf_quantification = 107,       /* thf_quantification  */
  YYSYMBOL_thf_variable_list = 108,        /* thf_variable_list  */
  YYSYMBOL_thf_typed_variable = 109,       /* thf_typed_variable  */
  YYSYMBOL_thf_unary_formula = 110,        /* thf_unary_formula  */
  YYSYMBOL_thf_prefix_unary = 111,         /* thf_prefix_unary  */
  YYSYMBOL_thf_infix_unary = 112,          /* thf_infix_unary  */
  YYSYMBOL_thf_atomic_formula = 113,       /* thf_atomic_formula  */
  YYSYMBOL_thf_plain_atomic = 114,         /* thf_plain_atomic  */
  YYSYMBOL_thf_defined_atomic = 115,       /* thf_defined_atomic  */
  YYSYMBOL_thf_defined_term = 116,         /* thf_defined_term  */
  YYSYMBOL_thf_defined_infix = 117,        /* thf_defined_infix  */
  YYSYMBOL_thf_system_atomic = 118,        /* thf_system_atomic  */
  YYSYMBOL_thf_let = 119,                  /* thf_let  */
  YYSYMBOL_thf_let_types = 120,            /* thf_let_types  */
  YYSYMBOL_thf_atom_typing_list = 121,     /* thf_atom_typing_list  */
  YYSYMBOL_thf_let_defns = 122,            /* thf_let_defns  */
  YYSYMBOL_thf_let_defn = 123,             /* thf_let_defn  */
  YYSYMBOL_thf_let_defn_list = 124,        /* thf_let_defn_list  */
  YYSYMBOL_thf_unitary_term = 125,         /* thf_unitary_term  */
  YYSYMBOL_thf_conn_term = 126,            /* thf_conn_term  */
  YYSYMBOL_thf_tuple = 127,                /* thf_tuple  */
  YYSYMBOL_thf_fof_function = 128,         /* thf_fof_function  */
  YYSYMBOL_thf_arguments = 129,            /* thf_arguments  */
  YYSYMBOL_thf_formula_list = 130,         /* thf_formula_list  */
  YYSYMBOL_comma_thf_logic_formula_list = 131, /* comma_thf_logic_formula_list  */
  YYSYMBOL_comma_thf_logic_formula = 132,  /* comma_thf_logic_formula  */
  YYSYMBOL_thf_atom_typing = 133,          /* thf_atom_typing  */
  YYSYMBOL_thf_top_level_type = 134,       /* thf_top_level_type  */
  YYSYMBOL_thf_unitary_type = 135,         /* thf_unitary_type  */
  YYSYMBOL_thf_apply_type = 136,           /* thf_apply_type  */
  YYSYMBOL_thf_binary_type = 137,          /* thf_binary_type  */
  YYSYMBOL_thf_mapping_type = 138,         /* thf_mapping_type  */
  YYSYMBOL_thf_xprod_type = 139,           /* thf_xprod_type  */
  YYSYMBOL_thf_union_type = 140,           /* thf_union_type  */
  YYSYMBOL_thf_subtype = 141,              /* thf_subtype  */
  YYSYMBOL_thf_definition = 142,           /* thf_definition  */
  YYSYMBOL_thf_sequent = 143,              /* thf_sequent  */
  YYSYMBOL_tff_formula = 144,              /* tff_formula  */
  YYSYMBOL_tff_logic_formula = 145,        /* tff_logic_formula  */
  YYSYMBOL_tff_binary_formula = 146,       /* tff_binary_formula  */
  YYSYMBOL_tff_binary_nonassoc = 147,      /* tff_binary_nonassoc  */
  YYSYMBOL_tff_binary_assoc = 148,         /* tff_binary_assoc  */
  YYSYMBOL_tff_or_formula = 149,           /* tff_or_formula  */
  YYSYMBOL_tff_and_formula = 150,          /* tff_and_formula  */
  YYSYMBOL_tff_unit_formula = 151,         /* tff_unit_formula  */
  YYSYMBOL_tff_preunit_formula = 152,      /* tff_preunit_formula  */
  YYSYMBOL_tff_unitary_formula = 153,      /* tff_unitary_formula  */
  YYSYMBOL_txf_unitary_formula = 154,      /* txf_unitary_formula  */
  YYSYMBOL_tff_quantified_formula = 155,   /* tff_quantified_formula  */
  YYSYMBOL_tff_variable_list = 156,        /* tff_variable_list  */
  YYSYMBOL_tff_variable = 157,             /* tff_variable  */
  YYSYMBOL_tff_typed_variable = 158,       /* tff_typed_variable  */
  YYSYMBOL_tff_unary_formula = 159,        /* tff_unary_formula  */
  YYSYMBOL_tff_prefix_unary = 160,         /* tff_prefix_unary  */
  YYSYMBOL_tff_infix_unary = 161,          /* tff_infix_unary  */
  YYSYMBOL_tff_atomic_formula = 162,       /* tff_atomic_formula  */
  YYSYMBOL_tff_plain_atomic = 163,         /* tff_plain_atomic  */
  YYSYMBOL_tff_defined_atomic = 164,       /* tff_defined_atomic  */
  YYSYMBOL_tff_defined_plain = 165,        /* tff_defined_plain  */
  YYSYMBOL_tff_defined_infix = 166,        /* tff_defined_infix  */
  YYSYMBOL_tff_system_atomic = 167,        /* tff_system_atomic  */
  YYSYMBOL_txf_let = 168,                  /* txf_let  */
  YYSYMBOL_txf_let_types = 169,            /* txf_let_types  */
  YYSYMBOL_tff_atom_typing_list = 170,     /* tff_atom_typing_list  */
  YYSYMBOL_txf_let_defns = 171,            /* txf_let_defns  */
  YYSYMBOL_txf_let_defn = 172,             /* txf_let_defn  */
  YYSYMBOL_txf_let_LHS = 173,              /* txf_let_LHS  */
  YYSYMBOL_txf_let_defn_list = 174,        /* txf_let_defn_list  */
  YYSYMBOL_nxf_atom = 175,                 /* nxf_atom  */
  YYSYMBOL_tff_term = 176,                 /* tff_term  */
  YYSYMBOL_tff_unitary_term = 177,         /* tff_unitary_term  */
  YYSYMBOL_txf_tuple = 178,                /* txf_tuple  */
  YYSYMBOL_tff_arguments = 179,            /* tff_arguments  */
  YYSYMBOL_comma_tff_term_list = 180,      /* comma_tff_term_list  */
  YYSYMBOL_comma_tff_term = 181,           /* comma_tff_term  */
  YYSYMBOL_tff_atom_typing = 182,          /* tff_atom_typing  */
  YYSYMBOL_tff_top_level_type = 183,       /* tff_top_level_type  */
  YYSYMBOL_tff_non_atomic_type = 184,      /* tff_non_atomic_type  */
  YYSYMBOL_tf1_quantified_type = 185,      /* tf1_quantified_type  */
  YYSYMBOL_tff_monotype = 186,             /* tff_monotype  */
  YYSYMBOL_tff_unitary_type = 187,         /* tff_unitary_type  */
  YYSYMBOL_tff_atomic_type = 188,          /* tff_atomic_type  */
  YYSYMBOL_tff_type_arguments = 189,       /* tff_type_arguments  */
  YYSYMBOL_tff_mapping_type = 190,         /* tff_mapping_type  */
  YYSYMBOL_tff_xprod_type = 191,           /* tff_xprod_type  */
  YYSYMBOL_txf_tuple_type = 192,           /* txf_tuple_type  */
  YYSYMBOL_tff_type_list = 193,            /* tff_type_list  */
  YYSYMBOL_tff_subtype = 194,              /* tff_subtype  */
  YYSYMBOL_txf_definition = 195,           /* txf_definition  */
  YYSYMBOL_txf_sequent = 196,              /* txf_sequent  */
  YYSYMBOL_nhf_long_connective = 197,      /* nhf_long_connective  */
  YYSYMBOL_nhf_parameter_list = 198,       /* nhf_parameter_list  */
  YYSYMBOL_nhf_parameter = 199,            /* nhf_parameter  */
  YYSYMBOL_nhf_key_pair = 200,             /* nhf_key_pair  */
  YYSYMBOL_nxf_long_connective = 201,      /* nxf_long_connective  */
  YYSYMBOL_nxf_parameter_list = 202,       /* nxf_parameter_list  */
  YYSYMBOL_nxf_parameter = 203,            /* nxf_parameter  */
  YYSYMBOL_nxf_key_pair = 204,             /* nxf_key_pair  */
  YYSYMBOL_ntf_connective_name = 205,      /* ntf_connective_name  */
  YYSYMBOL_ntf_index = 206,                /* ntf_index  */
  YYSYMBOL_ntf_short_connective = 207,     /* ntf_short_connective  */
  YYSYMBOL_tcf_formula = 208,              /* tcf_formula  */
  YYSYMBOL_tcf_logic_formula = 209,        /* tcf_logic_formula  */
  YYSYMBOL_tcf_quantified_formula = 210,   /* tcf_quantified_formula  */
  YYSYMBOL_fof_formula = 211,              /* fof_formula  */
  YYSYMBOL_fof_logic_formula = 212,        /* fof_logic_formula  */
  YYSYMBOL_fof_binary_formula = 213,       /* fof_binary_formula  */
  YYSYMBOL_fof_binary_nonassoc = 214,      /* fof_binary_nonassoc  */
  YYSYMBOL_fof_binary_assoc = 215,         /* fof_binary_assoc  */
  YYSYMBOL_fof_or_formula = 216,           /* fof_or_formula  */
  YYSYMBOL_fof_and_formula = 217,          /* fof_and_formula  */
  YYSYMBOL_fof_unary_formula = 218,        /* fof_unary_formula  */
  YYSYMBOL_fof_infix_unary = 219,          /* fof_infix_unary  */
  YYSYMBOL_fof_unit_formula = 220,         /* fof_unit_formula  */
  YYSYMBOL_fof_unitary_formula = 221,      /* fof_unitary_formula  */
  YYSYMBOL_fof_quantified_formula = 222,   /* fof_quantified_formula  */
  YYSYMBOL_fof_variable_list = 223,        /* fof_variable_list  */
  YYSYMBOL_fof_atomic_formula = 224,       /* fof_atomic_formula  */
  YYSYMBOL_fof_plain_atomic_formula = 225, /* fof_plain_atomic_formula  */
  YYSYMBOL_fof_defined_atomic_formula = 226, /* fof_defined_atomic_formula  */
  YYSYMBOL_fof_defined_plain_formula = 227, /* fof_defined_plain_formula  */
  YYSYMBOL_fof_defined_infix_formula = 228, /* fof_defined_infix_formula  */
  YYSYMBOL_fof_system_atomic_formula = 229, /* fof_system_atomic_formula  */
  YYSYMBOL_fof_plain_term = 230,           /* fof_plain_term  */
  YYSYMBOL_fof_defined_term = 231,         /* fof_defined_term  */
  YYSYMBOL_fof_defined_atomic_term = 232,  /* fof_defined_atomic_term  */
  YYSYMBOL_fof_defined_plain_term = 233,   /* fof_defined_plain_term  */
  YYSYMBOL_fof_system_term = 234,          /* fof_system_term  */
  YYSYMBOL_fof_arguments = 235,            /* fof_arguments  */
  YYSYMBOL_fof_term = 236,                 /* fof_term  */
  YYSYMBOL_fof_function_term = 237,        /* fof_function_term  */
  YYSYMBOL_fof_sequent = 238,              /* fof_sequent  */
  YYSYMBOL_fof_formula_tuple = 239,        /* fof_formula_tuple  */
  YYSYMBOL_fof_formula_tuple_list = 240,   /* fof_formula_tuple_list  */
  YYSYMBOL_comma_fof_logic_formula_list = 241, /* comma_fof_logic_formula_list  */
  YYSYMBOL_comma_fof_logic_formula = 242,  /* comma_fof_logic_formula  */
  YYSYMBOL_cnf_formula = 243,              /* cnf_formula  */
  YYSYMBOL_cnf_disjunction = 244,          /* cnf_disjunction  */
  YYSYMBOL_cnf_literal = 245,              /* cnf_literal  */
  YYSYMBOL_thf_quantifier = 246,           /* thf_quantifier  */
  YYSYMBOL_thf_unary_connective = 247,     /* thf_unary_connective  */
  YYSYMBOL_th0_quantifier = 248,           /* th0_quantifier  */
  YYSYMBOL_type_quantifier = 249,          /* type_quantifier  */
  YYSYMBOL_subtype_sign = 250,             /* subtype_sign  */
  YYSYMBOL_tff_unary_connective = 251,     /* tff_unary_connective  */
  YYSYMBOL_tff_quantifier = 252,           /* tff_quantifier  */
  YYSYMBOL_fof_quantifier = 253,           /* fof_quantifier  */
  YYSYMBOL_nonassoc_connective = 254,      /* nonassoc_connective  */
  YYSYMBOL_assoc_connective = 255,         /* assoc_connective  */
  YYSYMBOL_unary_connective = 256,         /* unary_connective  */
  YYSYMBOL_gentzen_arrow = 257,            /* gentzen_arrow  */
  YYSYMBOL_assignment = 258,               /* assignment  */
  YYSYMBOL_identical = 259,                /* identical  */
  YYSYMBOL_type_constant = 260,            /* type_constant  */
  YYSYMBOL_type_functor = 261,             /* type_functor  */
  YYSYMBOL_defined_type = 262,             /* defined_type  */
  YYSYMBOL_atom = 263,                     /* atom  */
  YYSYMBOL_untyped_atom = 264,             /* untyped_atom  */
  YYSYMBOL_defined_infix_pred = 265,       /* defined_infix_pred  */
  YYSYMBOL_infix_equality = 266,           /* infix_equality  */
  YYSYMBOL_infix_inequality = 267,         /* infix_inequality  */
  YYSYMBOL_constant = 268,                 /* constant  */
  YYSYMBOL_functor = 269,                  /* functor  */
  YYSYMBOL_defined_constant = 270,         /* defined_constant  */
  YYSYMBOL_defined_functor = 271,          /* defined_functor  */
  YYSYMBOL_system_constant = 272,          /* system_constant  */
  YYSYMBOL_system_functor = 273,           /* system_functor  */
  YYSYMBOL_def_or_sys_constant = 274,      /* def_or_sys_constant  */
  YYSYMBOL_th1_defined_term = 275,         /* th1_defined_term  */
  YYSYMBOL_distinct_object = 276,          /* distinct_object  */
  YYSYMBOL_defined_term = 277,             /* defined_term  */
  YYSYMBOL_upper_word = 278,               /* upper_word  */
  YYSYMBOL_variable = 279,                 /* variable  */
  YYSYMBOL_source = 280,                   /* source  */
  YYSYMBOL_sources = 281,                  /* sources  */
  YYSYMBOL_dag_source = 282,               /* dag_source  */
  YYSYMBOL_inference_record = 283,         /* inference_record  */
  YYSYMBOL_inference_rule = 284,           /* inference_rule  */
  YYSYMBOL_internal_source = 285,          /* internal_source  */
  YYSYMBOL_intro_type = 286,               /* intro_type  */
  YYSYMBOL_external_source = 287,          /* external_source  */
  YYSYMBOL_file_source = 288,              /* file_source  */
  YYSYMBOL_file_info = 289,                /* file_info  */
  YYSYMBOL_theory = 290,                   /* theory  */
  YYSYMBOL_theory_name = 291,              /* theory_name  */
  YYSYMBOL_creator_source = 292,           /* creator_source  */
  YYSYMBOL_creator_name = 293,             /* creator_name  */
  YYSYMBOL_parents = 294,                  /* parents  */
  YYSYMBOL_parent_list = 295,              /* parent_list  */
  YYSYMBOL_comma_parent_info_list = 296,   /* comma_parent_info_list  */
  YYSYMBOL_comma_parent_info = 297,        /* comma_parent_info  */
  YYSYMBOL_parent_info = 298,              /* parent_info  */
  YYSYMBOL_parent_details = 299,           /* parent_details  */
  YYSYMBOL_optional_info = 300,            /* optional_info  */
  YYSYMBOL_useful_info = 301,              /* useful_info  */
  YYSYMBOL_include = 302,                  /* include  */
  YYSYMBOL_include_optionals = 303,        /* include_optionals  */
  YYSYMBOL_formula_selection = 304,        /* formula_selection  */
  YYSYMBOL_name_list = 305,                /* name_list  */
  YYSYMBOL_space_name = 306,               /* space_name  */
  YYSYMBOL_general_term = 307,             /* general_term  */
  YYSYMBOL_general_data = 308,             /* general_data  */
  YYSYMBOL_general_function = 309,         /* general_function  */
  YYSYMBOL_formula_data = 310,             /* formula_data  */
  YYSYMBOL_general_list = 311,             /* general_list  */
  YYSYMBOL_general_terms = 312,            /* general_terms  */
  YYSYMBOL_comma_general_term_list = 313,  /* comma_general_term_list  */
  YYSYMBOL_comma_general_term = 314,       /* comma_general_term  */
  YYSYMBOL_name = 315,                     /* name  */
  YYSYMBOL_lower_word = 316,               /* lower_word  */
  YYSYMBOL_single_quoted = 317,            /* single_quoted  */
  YYSYMBOL_back_quoted = 318,              /* back_quoted  */
  YYSYMBOL_atomic_word = 319,              /* atomic_word  */
  YYSYMBOL_dollar_word = 320,              /* dollar_word  */
  YYSYMBOL_dollar_dollar_word = 321,       /* dollar_dollar_word  */
  YYSYMBOL_atomic_defined_word = 322,      /* atomic_defined_word  */
  YYSYMBOL_atomic_system_word = 323,       /* atomic_system_word  */
  YYSYMBOL_integer = 324,                  /* integer  */
  YYSYMBOL_rational = 325,                 /* rational  */
  YYSYMBOL_real = 326,                     /* real  */
  YYSYMBOL_number = 327,                   /* number  */
  YYSYMBOL_file_name = 328                 /* file_name  */
};
typedef enum yysymbol_kind_t yysymbol_kind_t;




#ifdef short
# undef short
#endif

/* On compilers that do not define __PTRDIFF_MAX__ etc., make sure
   <limits.h> and (if available) <stdint.h> are included
   so that the code can choose integer types of a good width.  */

#ifndef __PTRDIFF_MAX__
# include <limits.h> /* INFRINGES ON USER NAME SPACE */
# if defined __STDC_VERSION__ && 199901 <= __STDC_VERSION__
#  include <stdint.h> /* INFRINGES ON USER NAME SPACE */
#  define YY_STDINT_H
# endif
#endif

/* Narrow types that promote to a signed type and that can represent a
   signed or unsigned integer of at least N bits.  In tables they can
   save space and decrease cache pressure.  Promoting to a signed type
   helps avoid bugs in integer arithmetic.  */

#ifdef __INT_LEAST8_MAX__
typedef __INT_LEAST8_TYPE__ yytype_int8;
#elif defined YY_STDINT_H
typedef int_least8_t yytype_int8;
#else
typedef signed char yytype_int8;
#endif

#ifdef __INT_LEAST16_MAX__
typedef __INT_LEAST16_TYPE__ yytype_int16;
#elif defined YY_STDINT_H
typedef int_least16_t yytype_int16;
#else
typedef short yytype_int16;
#endif

/* Work around bug in HP-UX 11.23, which defines these macros
   incorrectly for preprocessor constants.  This workaround can likely
   be removed in 2023, as HPE has promised support for HP-UX 11.23
   (aka HP-UX 11i v2) only through the end of 2022; see Table 2 of
   <https://h20195.www2.hpe.com/V2/getpdf.aspx/4AA4-7673ENW.pdf>.  */
#ifdef __hpux
# undef UINT_LEAST8_MAX
# undef UINT_LEAST16_MAX
# define UINT_LEAST8_MAX 255
# define UINT_LEAST16_MAX 65535
#endif

#if defined __UINT_LEAST8_MAX__ && __UINT_LEAST8_MAX__ <= __INT_MAX__
typedef __UINT_LEAST8_TYPE__ yytype_uint8;
#elif (!defined __UINT_LEAST8_MAX__ && defined YY_STDINT_H \
       && UINT_LEAST8_MAX <= INT_MAX)
typedef uint_least8_t yytype_uint8;
#elif !defined __UINT_LEAST8_MAX__ && UCHAR_MAX <= INT_MAX
typedef unsigned char yytype_uint8;
#else
typedef short yytype_uint8;
#endif

#if defined __UINT_LEAST16_MAX__ && __UINT_LEAST16_MAX__ <= __INT_MAX__
typedef __UINT_LEAST16_TYPE__ yytype_uint16;
#elif (!defined __UINT_LEAST16_MAX__ && defined YY_STDINT_H \
       && UINT_LEAST16_MAX <= INT_MAX)
typedef uint_least16_t yytype_uint16;
#elif !defined __UINT_LEAST16_MAX__ && USHRT_MAX <= INT_MAX
typedef unsigned short yytype_uint16;
#else
typedef int yytype_uint16;
#endif

#ifndef YYPTRDIFF_T
# if defined __PTRDIFF_TYPE__ && defined __PTRDIFF_MAX__
#  define YYPTRDIFF_T __PTRDIFF_TYPE__
#  define YYPTRDIFF_MAXIMUM __PTRDIFF_MAX__
# elif defined PTRDIFF_MAX
#  ifndef ptrdiff_t
#   include <stddef.h> /* INFRINGES ON USER NAME SPACE */
#  endif
#  define YYPTRDIFF_T ptrdiff_t
#  define YYPTRDIFF_MAXIMUM PTRDIFF_MAX
# else
#  define YYPTRDIFF_T long
#  define YYPTRDIFF_MAXIMUM LONG_MAX
# endif
#endif

#ifndef YYSIZE_T
# ifdef __SIZE_TYPE__
#  define YYSIZE_T __SIZE_TYPE__
# elif defined size_t
#  define YYSIZE_T size_t
# elif defined __STDC_VERSION__ && 199901 <= __STDC_VERSION__
#  include <stddef.h> /* INFRINGES ON USER NAME SPACE */
#  define YYSIZE_T size_t
# else
#  define YYSIZE_T unsigned
# endif
#endif

#define YYSIZE_MAXIMUM                                  \
  YY_CAST (YYPTRDIFF_T,                                 \
           (YYPTRDIFF_MAXIMUM < YY_CAST (YYSIZE_T, -1)  \
            ? YYPTRDIFF_MAXIMUM                         \
            : YY_CAST (YYSIZE_T, -1)))

#define YYSIZEOF(X) YY_CAST (YYPTRDIFF_T, sizeof (X))


/* Stored state numbers (used for stacks). */
typedef yytype_int16 yy_state_t;

/* State numbers in computations.  */
typedef int yy_state_fast_t;

#ifndef YY_
# if defined YYENABLE_NLS && YYENABLE_NLS
#  if ENABLE_NLS
#   include <libintl.h> /* INFRINGES ON USER NAME SPACE */
#   define YY_(Msgid) dgettext ("bison-runtime", Msgid)
#  endif
# endif
# ifndef YY_
#  define YY_(Msgid) Msgid
# endif
#endif


#ifndef YY_ATTRIBUTE_PURE
# if defined __GNUC__ && 2 < __GNUC__ + (96 <= __GNUC_MINOR__)
#  define YY_ATTRIBUTE_PURE __attribute__ ((__pure__))
# else
#  define YY_ATTRIBUTE_PURE
# endif
#endif

#ifndef YY_ATTRIBUTE_UNUSED
# if defined __GNUC__ && 2 < __GNUC__ + (7 <= __GNUC_MINOR__)
#  define YY_ATTRIBUTE_UNUSED __attribute__ ((__unused__))
# else
#  define YY_ATTRIBUTE_UNUSED
# endif
#endif

/* Suppress unused-variable warnings by "using" E.  */
#if ! defined lint || defined __GNUC__
# define YY_USE(E) ((void) (E))
#else
# define YY_USE(E) /* empty */
#endif

/* Suppress an incorrect diagnostic about yylval being uninitialized.  */
#if defined __GNUC__ && ! defined __ICC && 406 <= __GNUC__ * 100 + __GNUC_MINOR__
# if __GNUC__ * 100 + __GNUC_MINOR__ < 407
#  define YY_IGNORE_MAYBE_UNINITIALIZED_BEGIN                           \
    _Pragma ("GCC diagnostic push")                                     \
    _Pragma ("GCC diagnostic ignored \"-Wuninitialized\"")
# else
#  define YY_IGNORE_MAYBE_UNINITIALIZED_BEGIN                           \
    _Pragma ("GCC diagnostic push")                                     \
    _Pragma ("GCC diagnostic ignored \"-Wuninitialized\"")              \
    _Pragma ("GCC diagnostic ignored \"-Wmaybe-uninitialized\"")
# endif
# define YY_IGNORE_MAYBE_UNINITIALIZED_END      \
    _Pragma ("GCC diagnostic pop")
#else
# define YY_INITIAL_VALUE(Value) Value
#endif
#ifndef YY_IGNORE_MAYBE_UNINITIALIZED_BEGIN
# define YY_IGNORE_MAYBE_UNINITIALIZED_BEGIN
# define YY_IGNORE_MAYBE_UNINITIALIZED_END
#endif
#ifndef YY_INITIAL_VALUE
# define YY_INITIAL_VALUE(Value) /* Nothing. */
#endif

#if defined __cplusplus && defined __GNUC__ && ! defined __ICC && 6 <= __GNUC__
# define YY_IGNORE_USELESS_CAST_BEGIN                          \
    _Pragma ("GCC diagnostic push")                            \
    _Pragma ("GCC diagnostic ignored \"-Wuseless-cast\"")
# define YY_IGNORE_USELESS_CAST_END            \
    _Pragma ("GCC diagnostic pop")
#endif
#ifndef YY_IGNORE_USELESS_CAST_BEGIN
# define YY_IGNORE_USELESS_CAST_BEGIN
# define YY_IGNORE_USELESS_CAST_END
#endif


#define YY_ASSERT(E) ((void) (0 && (E)))

#if !defined yyoverflow

/* The parser invokes alloca or malloc; define the necessary symbols.  */

# ifdef YYSTACK_USE_ALLOCA
#  if YYSTACK_USE_ALLOCA
#   ifdef __GNUC__
#    define YYSTACK_ALLOC __builtin_alloca
#   elif defined __BUILTIN_VA_ARG_INCR
#    include <alloca.h> /* INFRINGES ON USER NAME SPACE */
#   elif defined _AIX
#    define YYSTACK_ALLOC __alloca
#   elif defined _MSC_VER
#    include <malloc.h> /* INFRINGES ON USER NAME SPACE */
#    define alloca _alloca
#   else
#    define YYSTACK_ALLOC alloca
#    if ! defined _ALLOCA_H && ! defined EXIT_SUCCESS
#     include <stdlib.h> /* INFRINGES ON USER NAME SPACE */
      /* Use EXIT_SUCCESS as a witness for stdlib.h.  */
#     ifndef EXIT_SUCCESS
#      define EXIT_SUCCESS 0
#     endif
#    endif
#   endif
#  endif
# endif

# ifdef YYSTACK_ALLOC
   /* Pacify GCC's 'empty if-body' warning.  */
#  define YYSTACK_FREE(Ptr) do { /* empty */; } while (0)
#  ifndef YYSTACK_ALLOC_MAXIMUM
    /* The OS might guarantee only one guard page at the bottom of the stack,
       and a page size can be as small as 4096 bytes.  So we cannot safely
       invoke alloca (N) if N exceeds 4096.  Use a slightly smaller number
       to allow for a few compiler-allocated temporary stack slots.  */
#   define YYSTACK_ALLOC_MAXIMUM 4032 /* reasonable circa 2006 */
#  endif
# else
#  define YYSTACK_ALLOC YYMALLOC
#  define YYSTACK_FREE YYFREE
#  ifndef YYSTACK_ALLOC_MAXIMUM
#   define YYSTACK_ALLOC_MAXIMUM YYSIZE_MAXIMUM
#  endif
#  if (defined __cplusplus && ! defined EXIT_SUCCESS \
       && ! ((defined YYMALLOC || defined malloc) \
             && (defined YYFREE || defined free)))
#   include <stdlib.h> /* INFRINGES ON USER NAME SPACE */
#   ifndef EXIT_SUCCESS
#    define EXIT_SUCCESS 0
#   endif
#  endif
#  ifndef YYMALLOC
#   define YYMALLOC malloc
#   if ! defined malloc && ! defined EXIT_SUCCESS
void *malloc (YYSIZE_T); /* INFRINGES ON USER NAME SPACE */
#   endif
#  endif
#  ifndef YYFREE
#   define YYFREE free
#   if ! defined free && ! defined EXIT_SUCCESS
void free (void *); /* INFRINGES ON USER NAME SPACE */
#   endif
#  endif
# endif
#endif /* !defined yyoverflow */

#if (! defined yyoverflow \
     && (! defined __cplusplus \
         || (defined YYSTYPE_IS_TRIVIAL && YYSTYPE_IS_TRIVIAL)))

/* A type that is properly aligned for any stack member.  */
union yyalloc
{
  yy_state_t yyss_alloc;
  YYSTYPE yyvs_alloc;
};

/* The size of the maximum gap between one aligned stack and the next.  */
# define YYSTACK_GAP_MAXIMUM (YYSIZEOF (union yyalloc) - 1)

/* The size of an array large to enough to hold all stacks, each with
   N elements.  */
# define YYSTACK_BYTES(N) \
     ((N) * (YYSIZEOF (yy_state_t) + YYSIZEOF (YYSTYPE)) \
      + YYSTACK_GAP_MAXIMUM)

# define YYCOPY_NEEDED 1

/* Relocate STACK from its old location to the new one.  The
   local variables YYSIZE and YYSTACKSIZE give the old and new number of
   elements in the stack, and YYPTR gives the new location of the
   stack.  Advance YYPTR to a properly aligned location for the next
   stack.  */
# define YYSTACK_RELOCATE(Stack_alloc, Stack)                           \
    do                                                                  \
      {                                                                 \
        YYPTRDIFF_T yynewbytes;                                         \
        YYCOPY (&yyptr->Stack_alloc, Stack, yysize);                    \
        Stack = &yyptr->Stack_alloc;                                    \
        yynewbytes = yystacksize * YYSIZEOF (*Stack) + YYSTACK_GAP_MAXIMUM; \
        yyptr += yynewbytes / YYSIZEOF (*yyptr);                        \
      }                                                                 \
    while (0)

#endif

#if defined YYCOPY_NEEDED && YYCOPY_NEEDED
/* Copy COUNT objects from SRC to DST.  The source and destination do
   not overlap.  */
# ifndef YYCOPY
#  if defined __GNUC__ && 1 < __GNUC__
#   define YYCOPY(Dst, Src, Count) \
      __builtin_memcpy (Dst, Src, YY_CAST (YYSIZE_T, (Count)) * sizeof (*(Src)))
#  else
#   define YYCOPY(Dst, Src, Count)              \
      do                                        \
        {                                       \
          YYPTRDIFF_T yyi;                      \
          for (yyi = 0; yyi < (Count); yyi++)   \
            (Dst)[yyi] = (Src)[yyi];            \
        }                                       \
      while (0)
#  endif
# endif
#endif /* !YYCOPY_NEEDED */

/* YYFINAL -- State number of the termination state.  */
#define YYFINAL  4
/* YYLAST -- Last index in YYTABLE.  */
#define YYLAST   3407

/* YYNTOKENS -- Number of terminals.  */
#define YYNTOKENS  80
/* YYNNTS -- Number of nonterminals.  */
#define YYNNTS  249
/* YYNRULES -- Number of rules.  */
#define YYNRULES  473
/* YYNSTATES -- Number of states.  */
#define YYNSTATES  813

/* YYMAXUTOK -- Last valid token kind.  */
#define YYMAXUTOK   334


/* YYTRANSLATE(TOKEN-NUM) -- Symbol number corresponding to TOKEN-NUM
   as returned by yylex, with out-of-bounds checking.  */
#define YYTRANSLATE(YYX)                                \
  (0 <= (YYX) && (YYX) <= YYMAXUTOK                     \
   ? YY_CAST (yysymbol_kind_t, yytranslate[YYX])        \
   : YYSYMBOL_YYUNDEF)

/* YYTRANSLATE[TOKEN-NUM] -- Symbol number corresponding to TOKEN-NUM
   as returned by yylex.  */
static const yytype_int8 yytranslate[] =
{
       0,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     1,     2,     3,     4,
       5,     6,     7,     8,     9,    10,    11,    12,    13,    14,
      15,    16,    17,    18,    19,    20,    21,    22,    23,    24,
      25,    26,    27,    28,    29,    30,    31,    32,    33,    34,
      35,    36,    37,    38,    39,    40,    41,    42,    43,    44,
      45,    46,    47,    48,    49,    50,    51,    52,    53,    54,
      55,    56,    57,    58,    59,    60,    61,    62,    63,    64,
      65,    66,    67,    68,    69,    70,    71,    72,    73,    74,
      75,    76,    77,    78,    79
};

#if YYDEBUG
/* YYRLINE[YYN] -- Source line where rule number YYN was defined.  */
static const yytype_int16 yyrline[] =
{
       0,   449,   449,   453,   457,   458,   462,   463,   467,   468,
     469,   470,   471,   472,   476,   480,   484,   488,   492,   496,
     500,   504,   505,   509,   510,   514,   515,   516,   520,   521,
     522,   523,   524,   525,   529,   530,   531,   535,   539,   540,
     541,   545,   546,   550,   551,   557,   565,   566,   570,   571,
     572,   577,   582,   588,   589,   593,   594,   595,   596,   600,
     604,   608,   609,   613,   617,   618,   622,   626,   630,   631,
     632,   633,   637,   638,   642,   643,   644,   645,   646,   650,
     651,   655,   659,   663,   667,   668,   672,   673,   677,   678,
     682,   686,   687,   691,   692,   693,   697,   698,   699,   700,
     701,   705,   706,   710,   711,   712,   716,   720,   724,   725,
     729,   733,   734,   738,   739,   740,   744,   748,   752,   753,
     754,   758,   759,   763,   764,   768,   769,   773,   777,   781,
     785,   786,   787,   791,   792,   793,   794,   795,   796,   800,
     801,   805,   809,   810,   814,   815,   819,   820,   824,   825,
     826,   831,   836,   842,   843,   847,   848,   849,   850,   854,
     858,   862,   863,   867,   868,   872,   876,   877,   881,   885,
     889,   890,   891,   895,   896,   900,   904,   905,   906,   907,
     911,   915,   916,   920,   924,   925,   929,   930,   934,   935,
     939,   943,   944,   948,   949,   953,   957,   958,   959,   963,
     964,   965,   966,   967,   971,   972,   976,   980,   981,   985,
     989,   990,   994,   995,   999,  1000,  1001,  1005,  1009,  1010,
    1011,  1015,  1016,  1020,  1021,  1022,  1023,  1024,  1025,  1029,
    1030,  1034,  1038,  1039,  1043,  1047,  1048,  1052,  1056,  1060,
    1064,  1065,  1069,  1070,  1074,  1075,  1079,  1083,  1084,  1088,
    1089,  1093,  1094,  1098,  1102,  1106,  1110,  1111,  1112,  1113,
    1117,  1118,  1122,  1123,  1127,  1131,  1132,  1136,  1137,  1138,
    1142,  1143,  1147,  1151,  1152,  1156,  1157,  1161,  1162,  1166,
    1167,  1171,  1175,  1176,  1180,  1181,  1182,  1186,  1190,  1191,
    1195,  1196,  1197,  1201,  1205,  1206,  1210,  1214,  1218,  1222,
    1223,  1227,  1228,  1232,  1236,  1237,  1241,  1242,  1246,  1247,
    1251,  1252,  1256,  1257,  1258,  1262,  1263,  1267,  1268,  1272,
    1276,  1277,  1281,  1285,  1286,  1290,  1291,  1295,  1296,  1297,
    1298,  1302,  1303,  1304,  1308,  1309,  1313,  1314,  1315,  1319,
    1320,  1324,  1328,  1329,  1333,  1334,  1338,  1339,  1343,  1344,
    1345,  1346,  1347,  1348,  1352,  1353,  1357,  1361,  1365,  1369,
    1373,  1377,  1381,  1385,  1386,  1390,  1391,  1395,  1399,  1403,
    1407,  1411,  1415,  1419,  1423,  1427,  1431,  1432,  1436,  1437,
    1438,  1439,  1440,  1444,  1448,  1449,  1453,  1457,  1462,  1463,
    1464,  1465,  1466,  1470,  1471,  1475,  1476,  1480,  1484,  1488,
    1492,  1496,  1497,  1498,  1502,  1506,  1507,  1511,  1515,  1519,
    1523,  1527,  1528,  1532,  1536,  1537,  1541,  1545,  1549,  1550,
    1554,  1555,  1559,  1563,  1567,  1568,  1569,  1573,  1574,  1578,
    1579,  1583,  1587,  1588,  1589,  1593,  1594,  1595,  1596,  1597,
    1598,  1602,  1609,  1613,  1614,  1615,  1616,  1617,  1621,  1622,
    1626,  1630,  1631,  1635,  1639,  1640,  1644,  1645,  1649,  1653,
    1657,  1658,  1659,  1663,  1667,  1671,  1675,  1679,  1683,  1687,
    1691,  1692,  1693,  1697
};
#endif

/** Accessing symbol of state STATE.  */
#define YY_ACCESSING_SYMBOL(State) YY_CAST (yysymbol_kind_t, yystos[State])

#if YYDEBUG || 0
/* The user-facing name of the symbol whose (internal) number is
   YYSYMBOL.  No bounds checking.  */
static const char *yysymbol_name (yysymbol_kind_t yysymbol) YY_ATTRIBUTE_UNUSED;

/* YYTNAME[SYMBOL-NUM] -- String name of the symbol SYMBOL-NUM.
   First, the terminals, then, starting at YYNTOKENS, nonterminals.  */
static const char *const yytname[] =
{
  "\"end of file\"", "error", "\"invalid token\"", "SINGLE_QUOTED",
  "BACK_QUOTED", "DISTINCT_OBJECT", "DOLLAR_WORD", "DOLLAR_DOLLAR_WORD",
  "UPPER_WORD", "LOWER_WORD", "REAL", "RATIONAL", "INTEGER", "\"!\"",
  "\"!!\"", "\"!=\"", "\"!>\"", "\"$cnf(\"", "\"$fof(\"", "\"$fot(\"",
  "\"$let(\"", "\"$tff(\"", "\"$thf(\"", "\"&\"", "\"(\"", "\"(.)\"",
  "\")\"", "\").\"", "\")}\"", "\",\"", "\"-\"", "\"-->\"", "\".\"",
  "\":\"", "\":=\"", "\"<<\"", "\"<=\"", "\"<=>\"", "\"<~>\"", "\"=\"",
  "\"==\"", "\"=>\"", "\"?\"", "\"?*\"", "\"??\"", "\"@\"", "\"@+\"",
  "\"@-\"", "\"@=\"", "\"@@+\"", "\"@@-\"", "\"[\"", "\"[.]\"", "\"[]\"",
  "\"]\"", "\"^\"", "\"cnf(\"", "\"creator(\"", "\"file(\"", "\"fof(\"",
  "\"include(\"", "\"inference(\"", "\"introduced(\"", "\"tcf(\"",
  "\"tff(\"", "\"theory(\"", "\"thf(\"", "\"tpi(\"", "\"unknown\"",
  "\"{\"", "\"{.}\"", "\"}\"", "\"~\"", "\"~&\"", "\"|\"", "\">\"",
  "\"<\"", "\"*\"", "\"+\"", "\"#\"", "$accept", "start", "tptp_file",
  "tptp_input_list", "tptp_input", "annotated_formula", "tpi_annotated",
  "tpi_formula", "thf_annotated", "tff_annotated", "tcf_annotated",
  "fof_annotated", "cnf_annotated", "annotations", "formula_role",
  "thf_formula", "thf_logic_formula", "thf_binary_formula",
  "thf_binary_nonassoc", "thf_binary_assoc", "thf_or_formula",
  "thf_and_formula", "thf_apply_formula", "thf_unit_formula",
  "thf_preunit_formula", "thf_unitary_formula", "thf_quantified_formula",
  "thf_quantification", "thf_variable_list", "thf_typed_variable",
  "thf_unary_formula", "thf_prefix_unary", "thf_infix_unary",
  "thf_atomic_formula", "thf_plain_atomic", "thf_defined_atomic",
  "thf_defined_term", "thf_defined_infix", "thf_system_atomic", "thf_let",
  "thf_let_types", "thf_atom_typing_list", "thf_let_defns", "thf_let_defn",
  "thf_let_defn_list", "thf_unitary_term", "thf_conn_term", "thf_tuple",
  "thf_fof_function", "thf_arguments", "thf_formula_list",
  "comma_thf_logic_formula_list", "comma_thf_logic_formula",
  "thf_atom_typing", "thf_top_level_type", "thf_unitary_type",
  "thf_apply_type", "thf_binary_type", "thf_mapping_type",
  "thf_xprod_type", "thf_union_type", "thf_subtype", "thf_definition",
  "thf_sequent", "tff_formula", "tff_logic_formula", "tff_binary_formula",
  "tff_binary_nonassoc", "tff_binary_assoc", "tff_or_formula",
  "tff_and_formula", "tff_unit_formula", "tff_preunit_formula",
  "tff_unitary_formula", "txf_unitary_formula", "tff_quantified_formula",
  "tff_variable_list", "tff_variable", "tff_typed_variable",
  "tff_unary_formula", "tff_prefix_unary", "tff_infix_unary",
  "tff_atomic_formula", "tff_plain_atomic", "tff_defined_atomic",
  "tff_defined_plain", "tff_defined_infix", "tff_system_atomic", "txf_let",
  "txf_let_types", "tff_atom_typing_list", "txf_let_defns", "txf_let_defn",
  "txf_let_LHS", "txf_let_defn_list", "nxf_atom", "tff_term",
  "tff_unitary_term", "txf_tuple", "tff_arguments", "comma_tff_term_list",
  "comma_tff_term", "tff_atom_typing", "tff_top_level_type",
  "tff_non_atomic_type", "tf1_quantified_type", "tff_monotype",
  "tff_unitary_type", "tff_atomic_type", "tff_type_arguments",
  "tff_mapping_type", "tff_xprod_type", "txf_tuple_type", "tff_type_list",
  "tff_subtype", "txf_definition", "txf_sequent", "nhf_long_connective",
  "nhf_parameter_list", "nhf_parameter", "nhf_key_pair",
  "nxf_long_connective", "nxf_parameter_list", "nxf_parameter",
  "nxf_key_pair", "ntf_connective_name", "ntf_index",
  "ntf_short_connective", "tcf_formula", "tcf_logic_formula",
  "tcf_quantified_formula", "fof_formula", "fof_logic_formula",
  "fof_binary_formula", "fof_binary_nonassoc", "fof_binary_assoc",
  "fof_or_formula", "fof_and_formula", "fof_unary_formula",
  "fof_infix_unary", "fof_unit_formula", "fof_unitary_formula",
  "fof_quantified_formula", "fof_variable_list", "fof_atomic_formula",
  "fof_plain_atomic_formula", "fof_defined_atomic_formula",
  "fof_defined_plain_formula", "fof_defined_infix_formula",
  "fof_system_atomic_formula", "fof_plain_term", "fof_defined_term",
  "fof_defined_atomic_term", "fof_defined_plain_term", "fof_system_term",
  "fof_arguments", "fof_term", "fof_function_term", "fof_sequent",
  "fof_formula_tuple", "fof_formula_tuple_list",
  "comma_fof_logic_formula_list", "comma_fof_logic_formula", "cnf_formula",
  "cnf_disjunction", "cnf_literal", "thf_quantifier",
  "thf_unary_connective", "th0_quantifier", "type_quantifier",
  "subtype_sign", "tff_unary_connective", "tff_quantifier",
  "fof_quantifier", "nonassoc_connective", "assoc_connective",
  "unary_connective", "gentzen_arrow", "assignment", "identical",
  "type_constant", "type_functor", "defined_type", "atom", "untyped_atom",
  "defined_infix_pred", "infix_equality", "infix_inequality", "constant",
  "functor", "defined_constant", "defined_functor", "system_constant",
  "system_functor", "def_or_sys_constant", "th1_defined_term",
  "distinct_object", "defined_term", "upper_word", "variable", "source",
  "sources", "dag_source", "inference_record", "inference_rule",
  "internal_source", "intro_type", "external_source", "file_source",
  "file_info", "theory", "theory_name", "creator_source", "creator_name",
  "parents", "parent_list", "comma_parent_info_list", "comma_parent_info",
  "parent_info", "parent_details", "optional_info", "useful_info",
  "include", "include_optionals", "formula_selection", "name_list",
  "space_name", "general_term", "general_data", "general_function",
  "formula_data", "general_list", "general_terms",
  "comma_general_term_list", "comma_general_term", "name", "lower_word",
  "single_quoted", "back_quoted", "atomic_word", "dollar_word",
  "dollar_dollar_word", "atomic_defined_word", "atomic_system_word",
  "integer", "rational", "real", "number", "file_name", YY_NULLPTR
};

static const char *
yysymbol_name (yysymbol_kind_t yysymbol)
{
  return yytname[yysymbol];
}
#endif

#define YYPACT_NINF (-554)

#define yypact_value_is_default(Yyn) \
  ((Yyn) == YYPACT_NINF)

#define YYTABLE_NINF (-367)

#define yytable_value_is_error(Yyn) \
  0

/* YYPACT[STATE-NUM] -- Index in YYTABLE of the portion describing
   STATE-NUM.  */
static const yytype_int16 yypact[] =
{
    -554,   109,  -554,  1379,  -554,   311,   311,   371,   311,   311,
     311,   311,  -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,
    -554,  -554,  -554,  -554,  -554,  -554,   118,  -554,  -554,  -554,
    -554,  -554,   129,  -554,   132,   159,   168,   209,   223,    86,
      86,   125,   231,    86,    86,    86,    86,   244,   255,   267,
     311,  -554,   277,  -554,   297,   312,   315,   322,  1629,  3224,
     817,   304,   348,   311,  1251,  1471,  2413,   817,  -554,  -554,
    -554,  -554,  -554,  -554,  1629,   485,  -554,  -554,  -554,  -554,
    -554,  -554,  -554,   175,  -554,  -554,   201,   210,   228,  -554,
     352,   313,  -554,  -554,   367,  -554,   373,  -554,   383,  -554,
    -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,
    -554,  -554,  1629,   817,  1170,  1471,  2413,  3224,  -554,  -554,
    -554,  -554,  -554,  -554,   381,  -554,  -554,  -554,   407,  -554,
    -554,   817,  -554,  1052,  -554,  -554,   352,  -554,  -554,  -554,
    -554,   330,   425,   452,  -554,  1243,   492,  -554,  -554,  -554,
     430,   415,  1052,  -554,   311,  -554,  -554,   416,  1639,  -554,
     352,  -554,  -554,  -554,   438,   441,   444,   868,  1471,  -554,
    2144,  -554,  -554,   204,  -554,   450,  -554,   352,  -554,  -554,
    -554,  -554,   429,   481,  1320,   145,  -554,  -554,   534,  -554,
    -554,   189,  -554,  -554,  -554,   822,  -554,  -554,  -554,   228,
     430,  -554,  -554,  -554,  -554,   462,  -554,  2144,   457,  -554,
    -554,   124,   160,   493,  -554,   512,   236,   517,  -554,   241,
    -554,  -554,  1136,  2880,  -554,  -554,  -554,  -554,  -554,  -554,
    -554,  -554,  2751,  -554,  -554,   204,   352,  -554,  -554,  -554,
    -554,   468,   521,   503,  1196,  1275,  -554,  1675,   968,  -554,
    -554,   285,  -554,  -554,  -554,  1087,  -554,  -554,   228,   430,
    -554,  -554,    68,  -554,  -554,   472,   476,  -554,  -554,  -554,
    -554,  -554,   504,  1675,  -554,  -554,  -554,  -554,   303,   513,
     160,   547,  -554,   548,   236,   553,  -554,  -554,   283,   352,
    -554,   552,  1170,  -554,   543,  -554,  1170,  -554,  1170,  1021,
     560,   723,  1170,  1170,  1170,   564,   565,  -554,  -554,  -554,
     567,   571,   577,  -554,   535,  3224,  3224,   581,   588,  1052,
    -554,   544,   586,  1052,  1052,  1052,  -554,  -554,  -554,  -554,
     546,  -554,  1052,  1052,  -554,    77,   616,  -554,  -554,  -554,
    -554,   616,   601,   603,  1863,   672,   672,   600,  -554,  -554,
    -554,  -554,  -554,   605,  2144,  -554,  -554,   306,   579,  -554,
    -554,   328,    94,  -554,  -554,  -554,   559,   611,  2144,  2144,
    2144,  2144,  2144,  -554,  2144,  2226,  2226,   171,   615,  -554,
    -554,  -554,  -554,   369,  -554,  -554,   616,  -554,   466,  2144,
    2144,  2144,   770,   770,   612,  -554,   609,  -554,   546,  -554,
     617,   620,   621,  1675,  -554,  -554,   513,  -554,  3067,  -554,
     594,  -554,  -554,   107,   624,  1675,  1675,  1675,  1675,  1675,
    1675,  1675,  -554,  -554,  -554,   378,  -554,  -554,  2751,  2512,
    2512,   385,  2007,  2007,  2007,  2007,  2007,   616,  -554,  -554,
    -554,  -554,  -554,  2751,   466,  1675,  2751,  2751,  2751,   632,
    -554,   634,  -554,  -554,  1021,   371,   371,   371,   371,   371,
    -554,   633,  -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,
    -554,  -554,   639,   637,   642,   643,  -554,  -554,  -554,  -554,
    -554,   641,  -554,  -554,   647,  -554,  -554,   648,  -554,  -554,
    -554,  -554,  -554,  -554,  -554,  -554,  -554,   626,   649,   644,
     659,  -554,   662,  -554,  -554,  1863,  1863,  -554,  -554,  -554,
     622,   625,  -554,  -554,   654,  -554,   682,  -554,  -554,  -554,
    -554,   658,   684,   572,   379,   689,  -554,   456,  -554,  -554,
    -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,
    2144,  -554,  -554,  -554,  -554,  -554,  2144,   665,  -554,  -554,
    -554,   694,   695,   696,   670,   708,  3147,   391,  -554,  -554,
     721,  -554,  1794,  -554,  -554,  -554,  -554,  -554,  -554,  -554,
    -554,  -554,  -554,  3067,  -554,  -554,  -554,  -554,  -554,  3067,
    -554,  -554,   679,  -554,  -554,  -554,  -554,  -554,  -554,   701,
     732,   733,   503,   722,   738,  -554,   679,  -554,  -554,  -554,
    -554,   756,  -554,   758,   759,  -554,  -554,   760,   739,   763,
    -554,   768,   771,  -554,   772,  -554,   633,  -554,   394,  -554,
    -554,  1170,  -554,  -554,  3224,  -554,  -554,  1052,  -554,   766,
     616,   773,   616,  1042,   777,   380,   778,    87,   779,   753,
    1042,   616,  1042,  -554,   672,  2144,  -554,   782,  -554,   783,
    -554,  2144,  -554,  2226,   775,  -554,   788,   789,  -554,  -554,
     805,   806,   802,  -554,  -554,  -554,  -554,   770,  2751,   783,
     807,  -554,  2751,  -554,  2461,   775,  -554,   825,   826,  -554,
    -554,   828,   832,   829,   616,  2751,  -554,  -554,  -554,  1021,
    -554,   394,   311,   841,   394,   394,   843,  -554,  -554,  -554,
    -554,  -554,  1052,  -554,  1365,  -554,  1042,  -554,  -554,  1042,
    -554,  -554,  1042,  1863,  -554,  -554,   827,   851,   856,  -554,
     849,   858,   836,   587,  2144,  -554,  2144,  -554,  -554,  -554,
     456,  -554,  -554,  2144,  -554,   783,   865,   845,  2751,  2751,
    -554,  -554,  -554,  -554,  1794,  -554,  -554,  -554,  -554,  -554,
    -554,   871,  -554,  -554,   872,   873,  -554,  -554,  -554,   778,
    -554,  -554,  -554,   870,  1042,  -554,   810,  -554,   878,  -554,
    -554,  -554,  2751,  -554,  -554,   880,  -554,   434,   434,   434,
    2094,  -554,  -554,  -554,  -554,  -554,  1021,  -554,   888,   892,
     901,  1095,  -554,  -554,  -554,   895,   879,  -554,  -554,  -554,
    -554,  1095,   916,  3224,  -554,  -554,   914,   869,  -554,  -554,
    1021,  -554,  -554
};

/* YYDEFACT[STATE-NUM] -- Default reduction number in state STATE-NUM.
   Performed when YYTABLE does not specify something else to do.  Zero
   means the default is an error.  */
static const yytype_int16 yydefact[] =
{
       4,     0,     2,     3,     1,     0,     0,     0,     0,     0,
       0,     0,     5,     6,    13,     8,     9,    10,    11,    12,
       7,   458,   459,   457,   467,   456,     0,   460,   461,   462,
     454,   455,     0,   473,   424,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,    23,     0,
       0,   428,   425,   423,     0,     0,     0,     0,     0,     0,
       0,     0,   429,     0,     0,     0,     0,     0,   383,   463,
     464,   386,   469,   468,     0,     0,   330,   327,   290,   291,
     294,   295,   292,   293,   313,   302,   296,   298,     0,   310,
      22,   323,   325,   299,   370,   304,   372,   306,   374,   385,
     301,   387,   311,   371,   465,   466,   373,   375,   470,   471,
     472,   384,     0,     0,     0,     0,     0,     0,   448,   441,
     372,   439,   437,    24,   432,   436,   440,   434,   435,   438,
     346,     0,   347,     0,   317,   356,    22,   265,   267,   270,
     271,   273,   274,   283,   280,     0,   282,   284,   285,   266,
       0,     0,     0,   427,     0,   426,   431,     0,     0,   261,
      22,   260,   262,   263,     0,   299,   306,     0,     0,   259,
       0,   256,   204,     0,   258,     0,   345,    22,   130,   135,
     139,   140,   142,   143,     0,   148,   157,   155,   149,   166,
     167,   156,   170,   171,   175,   150,   172,   179,   178,     0,
     201,   131,   132,   137,   138,     0,   343,     0,     0,   344,
     342,     0,   173,   370,   176,   372,   181,   374,   200,   159,
     378,   339,     0,     0,   368,   340,   379,   337,   338,   382,
     380,   381,     0,   101,   336,     0,    22,    25,    30,    34,
      35,    38,    39,    40,     0,    48,    55,     0,    49,    64,
      65,    56,    68,    69,    75,    50,    70,    78,     0,    73,
      71,    26,     0,    36,   118,   119,   120,    27,    32,    33,
      77,   335,     0,     0,   332,   333,   331,   334,     0,     0,
      72,   370,    74,   372,    82,   374,    80,    79,    57,    22,
      15,     0,     0,   328,     0,   369,     0,   367,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   312,   303,   314,
       0,     0,     0,   451,     0,     0,     0,     0,     0,     0,
     320,     0,     0,     0,     0,     0,   350,   348,   351,   349,
       0,   353,     0,     0,   357,     0,     0,   283,   279,   282,
     430,     0,     0,     0,     0,     0,     0,     0,   184,   365,
     370,   366,   374,     0,     0,   196,   207,   198,     0,   173,
     181,   197,     0,   376,   377,   254,     0,     0,     0,     0,
       0,     0,     0,   359,     0,     0,     0,     0,     0,   168,
     153,   154,   152,   156,   151,   201,     0,   341,     0,     0,
       0,     0,     0,     0,     0,    84,     0,   355,   356,   354,
       0,     0,     0,   100,    96,    97,    98,    99,     0,   108,
       0,    72,    82,     0,     0,     0,     0,     0,     0,     0,
       0,     0,    59,    48,    49,    56,    50,    73,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,    66,    53,
      54,    52,    51,     0,     0,     0,     0,     0,     0,     0,
     324,     0,   297,   281,     0,     0,     0,     0,     0,     0,
     388,   421,   389,   396,   390,   391,   401,   402,   403,   395,
      20,   326,     0,   308,     0,     0,   446,   445,   447,   444,
     443,   450,   449,   433,     0,   286,   316,   319,   318,    19,
     276,   278,   277,   352,   275,   272,   315,     0,   288,     0,
     161,   163,   164,   211,    18,     0,     0,   210,   213,   215,
       0,   212,   214,   228,     0,   223,   360,   224,   225,   361,
     362,     0,   186,     0,   158,   206,   205,     0,   247,   257,
      17,   145,   148,   149,   150,   147,   146,   144,   141,   238,
       0,   199,   180,   202,   169,   239,     0,     0,   237,   363,
     364,     0,     0,     0,     0,    86,     0,    58,    76,   112,
     107,   102,     0,   240,    16,    42,    44,    47,    43,    46,
      41,    37,   128,     0,    93,    81,    94,    67,   129,     0,
     116,    56,   121,   122,    57,   123,   125,   124,   126,     0,
      61,     0,   117,     0,   116,   111,   113,   115,   114,   127,
      45,     0,   106,     0,     0,    14,   329,   393,     0,     0,
     410,   406,     0,   398,     0,   400,   421,   408,     0,    21,
     300,     0,   305,   307,     0,   452,   442,     0,   321,     0,
       0,     0,     0,     0,     0,     0,   221,     0,   235,     0,
       0,     0,     0,   185,     0,     0,   191,     0,   188,     0,
     192,     0,   208,     0,     0,   253,     0,   249,   252,   251,
       0,     0,     0,   174,   177,   182,    85,     0,     0,     0,
       0,    88,     0,   109,     0,     0,   246,     0,   242,   245,
     244,     0,     0,     0,     0,     0,   103,   104,   105,     0,
     392,     0,     0,     0,     0,     0,     0,   420,   422,   309,
     453,   322,     0,   289,     0,   162,     0,   165,   216,     0,
     227,   222,     0,     0,   234,   231,     0,   229,     0,   187,
     170,   193,     0,   198,     0,   358,     0,   209,   255,   248,
       0,   203,   195,     0,    87,   108,    91,     0,     0,     0,
     110,   100,    98,   241,     0,    95,    58,    60,    62,    63,
     394,     0,   405,   404,     0,     0,   407,   287,   264,     0,
     232,   233,   236,     0,     0,   226,     0,   189,     0,   190,
     250,   160,     0,    89,    90,     0,   243,     0,     0,     0,
       0,   230,   194,   183,    92,    83,     0,   411,     0,     0,
       0,     0,   220,   217,   218,   419,     0,   414,   409,   397,
     399,     0,     0,     0,   417,   412,   413,     0,   219,   418,
       0,   415,   416
};

/* YYPGOTO[NTERM-NUM].  */
static const yytype_int16 yypgoto[] =
{
    -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,
    -554,  -554,  -554,    43,   974,   831,   -23,  -554,  -554,  -554,
    -554,  -554,  -373,   326,  -554,    95,  -554,  -554,   261,  -554,
     563,  -196,  -182,   505,  -554,  -554,  -554,   149,  -554,  -554,
    -554,   286,  -554,   398,   187,  -141,  -554,   -36,  -554,   -93,
    -200,  -554,  -554,  -187,   284,  -333,  -554,  -554,  -404,  -554,
    -554,  -554,  -509,  -554,   860,    -8,  -554,  -554,  -554,  -554,
    -554,  -249,  -554,  -186,  -554,  -554,  -346,  -554,  -554,    30,
     780,   791,    57,  -464,  -554,  -554,  -124,  -554,  -554,  -554,
     333,  -554,   463,  -554,   224,  -554,  -280,  -313,    -1,  -256,
    -554,  -554,   -27,   645,   494,   220,  -554,  -483,   246,   237,
     212,  -554,  -554,   292,  -554,  -476,  -554,  -554,   263,  -554,
    -554,  -554,   279,  -554,  -554,   786,  -494,   602,  -554,   308,
    -554,    49,  -104,  -554,  -554,  -554,  -554,  -554,  -106,   -14,
     -91,   -16,  -554,   386,   -33,  -554,  -554,  -554,  -554,  -554,
       1,  -554,  -554,    61,   139,  -255,   117,  -554,   896,   688,
    -554,  -554,  -554,    79,  -554,   728,  -554,  -115,  -554,  -297,
     754,  -554,   737,    37,   -21,  -554,  1461,   -61,   387,  -235,
    -554,  -554,  -554,   590,   -10,  -103,   -22,   -19,  1233,  1600,
     -41,   541,  1968,  2336,  -554,  -554,   -50,  2674,  -554,   781,
    -284,   346,  -554,  -554,  -554,  -554,  -554,  -554,  -554,  -554,
    -554,  -554,  -554,  -554,  -355,  -554,  -554,  -554,   229,  -554,
     422,  -553,  -554,  -554,  -554,   886,  -554,   -45,  -554,  -554,
    -554,  -543,   725,  -554,  -554,    76,   922,  -554,  -554,    -5,
    -554,  -554,   251,  -554,     2,  -554,  -554,   -39,   593
};

/* YYDEFGOTO[NTERM-NUM].  */
static const yytype_int16 yydefgoto[] =
{
       0,     1,     2,     3,    12,    13,    14,   289,    15,    16,
      17,    18,    19,   300,    47,   236,   409,   238,   239,   240,
     241,   242,   243,   244,   438,   245,   246,   247,   589,   590,
     248,   249,   250,   251,   252,   253,   254,   255,   256,   257,
     394,   554,   670,   736,   737,   258,   401,   427,   260,   601,
     602,   560,   673,   261,   595,   262,   597,   263,   264,   265,
     266,   267,   268,   269,   177,   355,   179,   180,   181,   182,
     183,   184,   379,   185,   186,   187,   499,   500,   501,   188,
     189,   190,   191,   192,   193,   194,   195,   196,   197,   347,
     521,   647,   721,   649,   722,   198,   356,   199,   385,   358,
     525,   652,   342,   638,   508,   509,   793,   510,   511,   718,
     512,   637,   513,   639,   202,   203,   204,   270,   677,   678,
     679,   205,   656,   657,   658,   362,   659,   271,   160,   161,
     162,   136,   137,   138,   139,   140,   141,   142,   143,   144,
     145,   146,   147,   497,   148,    78,    79,    80,    81,    82,
      83,    84,    85,    86,    87,   472,    88,    89,   149,   150,
     321,   487,   628,   163,    91,    92,   272,   273,   274,   275,
     388,   207,   276,   209,   404,   405,   277,   377,   738,   374,
     515,   516,   517,   548,   164,   296,   279,   407,   411,   281,
     282,   283,   412,   285,   365,   286,    99,   287,   101,   102,
     607,   608,   462,   463,   612,   464,   614,   465,   466,   693,
     467,   616,   468,   609,   788,   796,   806,   811,   797,   804,
     619,   697,    20,    42,    52,    61,   155,   313,   124,   125,
     126,   127,   314,   481,   625,   469,    27,    28,    29,   103,
     104,   105,   106,   107,   108,   109,   110,   111,    34
};

/* YYTABLE[YYPACT[STATE-NUM]] -- What to do in state STATE-NUM.  If
   positive, shift that token.  If negative, reduce the rule whose
   number is the opposite.  If YYTABLE_NINF, syntax error.  */
static const yytype_int16 yytable[] =
{
      30,    30,    33,    30,    30,    30,    30,    31,    31,   121,
      31,    31,    31,    31,   123,   461,   428,    95,   119,    95,
     129,   380,   635,    95,   214,    77,    95,   317,   583,   320,
     259,    77,   410,    95,    95,   395,   402,   159,   201,   598,
     547,    77,   293,   237,    76,    30,   337,   514,   474,   475,
      76,   655,    31,   676,   128,   211,   278,   178,    30,   646,
      76,   338,   542,   544,   200,    31,   297,   121,   680,   298,
     592,    95,    95,    95,   214,   698,   119,   440,   129,    77,
     259,    26,    32,   384,    35,    36,    37,    38,   201,   335,
      95,   441,    95,   237,   539,    23,   375,   151,    76,   582,
     585,   586,   587,   588,   151,   211,   278,   178,   403,     4,
     596,    95,   128,   711,   200,   307,   290,    95,   527,   531,
     535,   536,   537,   538,   333,    77,    62,   214,   133,   214,
     134,   562,   363,   551,   552,   553,   339,    90,   751,   156,
     348,   754,   755,   432,    76,   433,   434,    39,   698,    30,
     151,   698,   698,   291,    25,   429,    31,   344,    40,   387,
     353,    41,   306,   372,   712,   528,   214,   200,   151,   357,
     151,  -133,  -133,  -133,  -133,   308,    50,   297,   563,   322,
     376,   720,   532,   532,   532,   532,   532,   259,    43,   151,
    -312,   305,   294,  -365,   363,  -365,   259,    44,   431,  -133,
     400,   406,    51,   343,  -199,   402,   555,   440,   514,   514,
      69,    70,   396,   396,  -312,   317,  -303,   337,   337,   337,
     367,   441,   170,   421,   172,  -314,   337,   337,  -199,   373,
      62,   310,   490,   491,   492,   676,   297,   291,    45,   430,
    -303,   494,   495,   295,   534,   534,   534,   534,   534,  -314,
     680,    95,    46,   309,   655,    95,  -202,    95,    53,   451,
      95,    95,    95,    95,   383,   121,   121,   224,    77,  -366,
     483,  -366,   297,    58,   119,   119,   129,   129,    95,   414,
    -202,   598,    95,    95,    95,    59,   705,    76,   575,   577,
     661,    95,    95,   403,    30,   716,    60,   307,   -94,   307,
     -93,    31,   646,   307,   307,   307,    63,   339,   339,   339,
     128,   128,   592,   214,    21,    22,   339,   339,   807,   522,
      23,  -201,   -94,    24,   -93,   373,    64,   214,   214,   214,
     214,   214,   449,   214,   214,   214,   443,   334,   387,   519,
     728,    65,   423,  -200,    66,  -201,   353,   550,   214,   214,
     214,    67,   596,   200,   603,   604,   151,   308,   153,   308,
     151,   151,   151,   308,   308,   308,   699,  -200,   439,   151,
     151,   727,   259,   357,    21,    22,   545,   154,   549,    25,
      23,   299,   396,   396,  -199,   400,   406,   301,   357,   357,
     357,   302,   259,   -93,  -203,   578,   426,   303,   533,   533,
     533,   533,   533,   550,   323,   572,   -95,   304,  -199,   294,
     259,   259,   259,   452,   315,   453,   514,   -93,  -203,   473,
     473,   473,   442,   789,   790,   383,   383,   383,   383,   383,
     -95,   316,   541,   541,   549,   309,   232,   309,   233,    25,
     428,   309,   309,   309,   768,   117,   769,   118,   324,    30,
     610,    33,   613,   615,   617,   640,    31,   709,   403,    21,
      22,   334,    69,    70,   403,    23,   336,   341,   410,    21,
      22,   344,    69,    70,  -365,    23,   167,  -366,  -268,  -268,
     555,  -268,   366,   514,   771,   786,   214,   787,    21,    22,
      68,    69,    70,    71,    23,    72,    73,    24,   439,   214,
     519,   519,   795,   368,   369,   214,  -268,   378,   386,   292,
     423,   423,   423,   423,   423,   423,   423,   389,  -269,  -269,
     259,  -269,   650,   701,    25,   173,   795,   580,   580,   580,
     580,   580,   660,   669,    25,   653,   390,   259,   594,   200,
     423,   391,   415,   259,   416,   357,  -269,   532,   417,   435,
     681,   406,   442,    25,   436,   437,   682,   406,   445,   741,
    -134,  -134,  -134,  -134,   426,   426,   426,   426,   426,   426,
     426,   446,   447,   422,   121,    21,    22,   448,   450,   700,
      95,    23,   224,   119,   654,   129,    95,   470,  -134,   482,
     476,   477,   426,   478,   426,   520,   337,   479,   488,    96,
     120,    96,  -201,   480,   214,    96,   215,   485,    96,   534,
     214,   757,   214,   489,   486,    96,    96,   522,   334,   128,
     493,  -192,   307,   645,    71,   172,  -201,   503,   519,   523,
     504,   524,   259,   526,   529,   519,   259,   519,   530,   546,
      25,   556,   443,   557,   723,   735,   558,   559,   561,   740,
     357,   564,   742,    96,    96,    96,   215,   396,   120,   605,
     606,    95,   618,    95,   151,   620,   621,   206,   622,   623,
     624,    77,    96,   626,    96,    21,    22,   627,   630,    70,
     629,    23,   308,   214,    30,   214,   339,    30,   632,   214,
      76,    31,   214,    96,    31,   633,   345,   640,   631,    96,
    -221,   519,   259,   259,   519,   641,   642,   519,   519,   215,
     541,   215,   643,   644,   120,   774,   775,   206,   651,   662,
     663,   664,   665,   357,   666,   357,    21,    22,    68,    69,
      70,    71,    23,    72,    73,    24,   259,   667,   473,   151,
      25,   565,   566,   567,   568,   569,   570,   571,   215,   669,
     672,   636,   425,   121,   432,   683,   520,   520,   809,   519,
     309,   684,   119,   533,   129,   650,   685,   419,   752,   593,
     206,   600,   206,    21,    22,   519,   120,    70,   425,    23,
     594,    30,   686,   -48,   687,   688,   519,   654,    31,   689,
     383,    25,   691,   690,   392,    75,   519,   692,   128,   702,
     694,   695,   208,   708,   710,    30,   704,   714,   713,   206,
     424,   724,    31,    21,    22,   373,   729,   725,   730,    23,
      21,    22,    68,    69,    70,    71,    23,    72,    73,    24,
     130,   731,   732,    96,   426,   733,   739,    96,    25,    96,
     122,   131,    96,    96,    96,    96,   219,   288,  -136,  -136,
    -136,  -136,   208,   743,   745,   744,   120,   120,   746,   132,
      96,   170,   747,   172,    96,    96,    96,   753,   133,   756,
     134,    21,    22,    96,    96,    70,  -136,    23,    25,   707,
     764,   763,   765,  -191,   520,    25,   715,   766,   717,   135,
     767,   520,   345,   520,   772,   215,   219,   288,   122,   773,
     777,   778,   779,   780,   783,   208,   785,   208,   425,   215,
     215,   215,   215,   215,   798,   215,   215,   215,   799,   346,
     425,   425,   425,   425,   425,   425,   425,   800,   803,   120,
     215,   215,   215,   805,   574,   574,    25,   581,   581,   581,
     581,   581,   808,   810,   208,   748,   709,   312,   425,   219,
     425,   219,   759,   734,   671,   760,   206,   520,   761,   784,
     520,    48,    48,   520,   520,    48,    48,    48,    48,   749,
     206,   206,   206,   206,   206,   311,   206,   719,   424,   424,
     424,   424,   424,   424,   424,   120,   648,   381,   219,   507,
     782,   206,   206,   206,   -29,   -29,   -29,   -29,   382,   634,
     792,   781,   -29,   802,   288,   762,   424,   776,   424,   770,
     717,   593,   758,   288,    49,   520,   703,    54,    55,    56,
      57,   413,   -29,   496,    21,    22,   794,   318,   288,   471,
      23,   520,   444,    24,   599,   750,   726,   636,   696,   812,
     340,   484,   520,     0,     0,    21,    22,   636,    69,   611,
      71,    23,   520,     0,   288,    21,    22,    68,    69,    70,
      71,    23,    72,    73,    24,   130,   706,   675,   215,     0,
       0,     0,   454,     0,     0,     0,   319,     0,   455,   456,
       0,   215,   457,   458,     0,     0,   459,   215,     0,   460,
       0,   208,     0,   506,   132,     0,   122,   122,    21,    22,
       0,    69,     0,    71,    23,   208,   208,   208,   208,   208,
      25,   208,     0,   -31,   -31,   -31,   -31,   498,     0,   801,
      25,   -31,   502,     0,   135,   518,   208,   208,   208,     0,
       0,     0,     0,     0,     0,   219,     0,     0,     0,    21,
      22,   -31,   206,    70,     0,    23,   506,     0,   206,   219,
     219,   219,   219,   219,     0,   219,   543,   543,     0,     0,
     392,     0,    96,    25,     0,   120,     0,   502,    96,     0,
     219,   219,   219,    21,    22,    68,    69,    70,    71,    23,
      72,    73,    24,     0,   288,     0,   215,   393,     0,   288,
     425,     0,   215,     0,   215,     0,   288,   288,   288,   288,
     288,   288,   288,     0,    25,     0,     0,     0,     0,   288,
     576,   576,     0,   584,   584,   584,   584,   584,   591,   418,
       0,     0,     0,     0,   288,     0,   288,   288,   288,   288,
       0,     0,   326,   327,   328,     0,     0,   329,    25,     0,
       0,   419,     0,    96,     0,    96,     0,   206,   424,   675,
       0,     0,     0,   206,    21,    22,    68,    69,    70,    71,
      23,    72,    73,    24,   157,   215,   325,   215,   330,   331,
     420,   215,     0,     0,   215,   158,     0,   208,     0,   326,
     327,   328,     0,   208,   329,     0,   518,   518,     0,     0,
       0,    93,     0,    93,     0,     0,     0,   165,   212,   280,
      93,   -28,   -28,   -28,   -28,     0,     0,    93,    93,   -28,
       0,     0,     0,     0,     0,   330,   331,   332,     0,    25,
       0,   219,     0,    75,     0,     0,   206,   219,   206,   -28,
       0,     0,     0,     0,     0,   206,     0,   288,     0,     0,
       0,     0,     0,   370,   120,    93,    93,    93,   212,   280,
    -116,     0,  -116,  -116,   288,     0,   326,   327,   328,     0,
     288,   329,     0,     0,    93,     0,    93,     0,    21,    22,
      68,    69,    70,    71,    23,    72,    73,    24,   157,     0,
       0,     0,   208,     0,     0,    93,     0,     0,   208,    74,
       0,   165,   330,   331,   371,     0,     0,     0,     0,     0,
     349,   212,     0,   359,     0,   122,     0,     0,     0,     0,
       0,   498,     0,   502,   518,     0,     0,     0,     0,     0,
       0,   518,   502,   518,     0,     0,   219,     0,     0,     0,
       0,     0,   219,    25,   543,     5,     0,    75,     6,     7,
     359,     0,     8,     9,     0,    10,    11,     0,     0,   288,
       0,     0,     0,   288,     0,   349,   280,     0,     0,     0,
       0,   208,     0,   208,     0,   591,   288,     0,     0,     0,
     208,     0,     0,     0,    21,    22,    68,    69,    70,    71,
      23,    72,    73,    24,   130,     0,     0,   518,     0,     0,
     518,   167,     0,   518,   518,   168,   169,     0,     0,     0,
       0,     0,     0,     0,     0,   219,     0,   219,     0,     0,
       0,     0,     0,   132,   219,     0,     0,     0,     0,   288,
     288,   152,   170,   171,   172,    93,   210,     0,   152,    93,
       0,    93,     0,     0,    93,    93,    93,    93,     0,    25,
     173,   174,     0,   135,     0,   518,     0,   175,     0,     0,
     176,     0,    93,   288,     0,     0,    93,    93,    93,     0,
       0,   518,     0,     0,     0,    93,    93,     0,     0,     0,
       0,     0,   518,     0,   152,     0,   210,     0,   349,   349,
       0,     0,   518,     0,   122,     0,     0,   359,     0,     0,
       0,     0,   152,     0,   152,     0,     0,     0,     0,     0,
       0,   359,   359,   359,   359,   359,     0,   359,   359,   359,
       0,     0,     0,   152,     0,     0,     0,     0,     0,     0,
       0,   349,   359,   359,   359,   349,   349,     0,     0,   210,
       0,   210,    21,    22,    68,    69,    70,    71,    23,    72,
      73,    24,    21,    22,    68,    69,    70,    71,    23,    72,
      73,    24,     0,    74,     0,     0,     0,     0,    94,     0,
      94,     0,     0,   158,    94,   213,     0,    94,   210,     0,
       0,     0,     0,     0,    94,    94,     0,   349,    21,    22,
      68,    69,    70,    71,    23,    72,    73,    24,   130,   220,
       0,   221,     0,     0,     0,   222,     0,    25,     0,   408,
     169,    75,     0,     0,     0,     0,     0,    25,     0,     0,
       0,    75,    94,    94,    94,   213,     0,   132,   225,   226,
       0,   227,   228,   229,   230,   231,   232,   171,   233,     0,
     234,    94,     0,    94,     0,     0,     0,     0,     0,     0,
       0,     0,     0,    25,   235,   174,     0,   135,     0,     0,
       0,   175,    94,     0,   176,     0,   359,     0,    94,     0,
     359,     0,     0,     0,     0,     0,     0,   350,   213,     0,
     213,     0,     0,   359,     0,     0,     0,     0,     0,   359,
     152,     0,     0,     0,   152,   152,   152,     0,     0,     0,
       0,     0,     0,   152,   152,     0,     0,    21,    22,    68,
      69,    70,     0,    23,    72,    73,    24,   213,   220,     0,
       0,     0,     0,     0,   222,   210,     0,     0,   674,     0,
       0,     0,   350,     0,     0,     0,     0,     0,     0,   210,
     210,   210,   210,   210,     0,   210,     0,     0,   226,     0,
       0,     0,   229,   230,   231,   232,     0,   233,     0,     0,
     210,   210,   210,     0,    93,     0,     0,     0,     0,     0,
      93,     0,    25,   235,     0,     0,    21,    22,     0,    69,
       0,    71,    23,   653,     0,     0,     0,   349,   359,   221,
       0,     0,     0,     0,   359,     0,   359,   505,     0,     0,
       0,     0,    94,     0,     0,     0,    94,     0,    94,     0,
     349,    94,    94,    94,    94,     0,   225,     0,     0,     0,
       0,     0,     0,     0,   506,     0,     0,     0,     0,    94,
       0,     0,     0,    94,    94,    94,     0,     0,     0,     0,
       0,    25,    94,    94,     0,    93,     0,    93,     0,     0,
       0,     0,     0,     0,     0,   350,   350,     0,     0,     0,
       0,     0,     0,     0,   213,     0,     0,   359,     0,   359,
       0,     0,     0,   359,     0,     0,   359,     0,   213,   213,
     213,   213,   213,     0,   213,   213,   213,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,   350,   213,
     213,   213,   350,   350,     0,     0,     0,     0,     0,   359,
       0,   210,     0,     0,     0,     0,     0,   210,     0,     0,
      21,    22,    68,    69,    70,    71,    23,    72,    73,    24,
     130,   220,     0,   221,     0,     0,    97,   222,    97,     0,
       0,   579,   166,   216,   284,    97,     0,     0,     0,     0,
       0,     0,    97,    97,   350,     0,     0,     0,     0,   132,
     225,   226,     0,   227,   228,   229,   230,   231,   232,     0,
     233,     0,   234,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,    25,   235,     0,     0,     0,
      97,    97,    97,   216,   284,     0,   176,     0,   152,     0,
       0,     0,     0,     0,     0,     0,     0,    21,    22,    97,
      69,    97,    71,    23,     0,     0,   210,     0,     0,     0,
     221,     0,   210,     0,     0,     0,     0,     0,   791,     0,
      97,     0,     0,   213,     0,     0,   166,   213,     0,     0,
       0,     0,     0,     0,     0,   351,   216,   225,   360,     0,
     213,   364,     0,     0,     0,   506,   213,    21,    22,    68,
      69,    70,    71,    23,    72,    73,    24,   130,     0,     0,
       0,     0,    25,   152,   167,     0,     0,     0,   354,   169,
       0,     0,     0,     0,     0,   360,     0,     0,     0,     0,
       0,     0,     0,     0,     0,   210,   132,   210,     0,     0,
     351,   284,     0,     0,   210,   170,   171,   172,     0,     0,
       0,     0,     0,   364,     0,     0,     0,     0,     0,     0,
       0,     0,    25,   173,   174,     0,   135,     0,     0,     0,
     175,    94,     0,   176,     0,     0,     0,    94,     0,    21,
      22,    68,    69,    70,    71,    23,    72,    73,    24,     0,
       0,     0,     0,     0,   350,   213,   167,     0,     0,     0,
     540,   213,     0,   213,     0,     0,     0,     0,     0,     0,
      97,     0,     0,     0,    97,     0,    97,   350,     0,    97,
      97,    97,    97,     0,     0,     0,     0,   170,     0,   172,
       0,     0,     0,     0,     0,     0,     0,    97,     0,     0,
       0,    97,    97,    97,    25,   173,     0,     0,     0,     0,
      97,    97,    94,     0,    94,     0,     0,     0,     0,     0,
       0,     0,     0,   351,   351,     0,     0,     0,     0,     0,
       0,     0,   360,     0,   213,     0,   213,     0,     0,     0,
     213,     0,     0,   213,     0,     0,   360,   360,   360,   360,
     360,     0,   360,   360,   360,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   351,   360,   360,   360,
     351,   351,     0,     0,     0,     0,   213,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,    98,     0,    98,     0,     0,     0,
      98,   217,     0,    98,     0,     0,     0,     0,     0,     0,
      98,    98,   351,     0,     0,     0,    21,    22,    68,    69,
      70,    71,    23,    72,    73,    24,   130,   220,     0,   221,
       0,     0,     0,   222,     0,     0,     0,   223,   169,     0,
       0,     0,     0,     0,     0,     0,     0,     0,    98,    98,
      98,   217,   224,     0,     0,   132,   225,   226,     0,   227,
     228,   229,   230,   231,   232,   171,   233,    98,   234,    98,
       0,     0,     0,     0,     0,     0,   295,     0,     0,     0,
       0,    25,   235,   174,   397,   135,   169,     0,    98,   175,
       0,     0,   176,     0,    98,   360,     0,   326,   327,   328,
     224,     0,   329,   352,   217,     0,   217,     0,   360,   352,
       0,     0,     0,   171,   360,    21,    22,    68,    69,    70,
      71,    23,    72,    73,    24,     0,   220,     0,     0,     0,
       0,   174,   222,   398,   331,   399,   573,   175,     0,     0,
       0,     0,     0,   217,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   226,     0,   352,     0,
     229,   230,   231,   232,     0,   233,     0,     0,     0,     0,
       0,   352,     0,     0,     0,     0,     0,     0,     0,     0,
      25,   235,     0,     0,     0,     0,     0,     0,     0,    97,
       0,     0,     0,     0,     0,    97,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,   351,   360,     0,     0,     0,     0,     0,   360,
       0,   360,     0,     0,     0,     0,     0,     0,    98,     0,
       0,     0,    98,     0,    98,   351,     0,    98,    98,    98,
      98,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,    98,     0,     0,     0,    98,
      98,    98,     0,     0,     0,     0,     0,     0,    98,    98,
      97,     0,    97,     0,     0,     0,     0,     0,     0,     0,
       0,   352,   352,     0,     0,     0,     0,     0,     0,     0,
     217,     0,   360,     0,   360,     0,     0,     0,   360,     0,
       0,   360,     0,     0,   217,   217,   217,   217,   217,     0,
     217,   217,   217,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,   352,   217,   217,   217,   352,   352,
       0,     0,   100,     0,   100,     0,     0,     0,   100,   218,
       0,   100,     0,     0,     0,     0,     0,     0,   100,   100,
       0,     0,     0,     0,    21,    22,    68,    69,    70,    71,
      23,    72,    73,    24,   130,   220,     0,   221,     0,     0,
       0,   222,     0,     0,     0,   408,   169,     0,     0,     0,
     352,     0,     0,     0,     0,     0,   100,   100,   100,   218,
     224,     0,     0,   132,   225,   226,     0,   227,   228,   229,
     230,   231,   232,   171,   233,   100,   234,   100,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,    25,
     235,   174,     0,   135,     0,     0,   100,   175,     0,     0,
     176,     0,   100,     0,     0,     0,     0,     0,     0,     0,
       0,     0,   218,     0,   361,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,   217,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   217,     0,     0,     0,
       0,   218,   217,    21,    22,    68,    69,    70,    71,    23,
      72,    73,    24,   130,   220,   295,   221,     0,     0,     0,
     222,     0,     0,   397,   223,   169,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   326,   327,   328,   224,
       0,   329,   132,   225,   226,     0,   227,   228,   229,   230,
     231,   232,   171,   233,     0,   234,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,    25,   235,
     174,     0,   398,   331,   399,     0,   175,    98,     0,   176,
       0,     0,     0,    98,     0,     0,   100,     0,     0,     0,
     100,     0,   100,     0,     0,   100,   100,   100,   100,     0,
     352,   217,     0,     0,     0,     0,     0,   217,     0,   217,
       0,     0,     0,   100,     0,     0,     0,   100,   100,   100,
       0,     0,     0,   352,     0,     0,   100,   100,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,   218,     0,
       0,     0,     0,     0,     0,     0,     0,     0,    98,     0,
      98,     0,   218,   218,   218,   218,   218,     0,   361,   218,
     218,     0,     0,     0,     0,     0,     0,     0,     0,     0,
     217,     0,   217,   361,   361,   361,   217,     0,     0,   217,
      21,    22,    68,    69,    70,    71,    23,    72,    73,    24,
     130,   220,   295,   221,     0,     0,     0,   222,     0,     0,
     397,   408,   169,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,   326,   327,   328,   224,     0,   329,   132,
     225,   226,     0,   227,   228,   229,   230,   231,   232,   171,
     233,     0,   234,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,    25,   235,   174,     0,   398,
     331,   399,     0,   175,     0,     0,   176,     0,     0,     0,
      21,    22,    68,    69,    70,    71,    23,    72,    73,    24,
     130,   220,     0,   221,     0,     0,     0,   222,     0,     0,
       0,   408,   169,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   224,     0,     0,   132,
     225,   226,     0,   227,   228,   229,   230,   231,   668,   171,
     233,     0,   234,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,   218,    25,   235,   174,     0,   135,
     361,     0,     0,   175,     0,     0,   176,    21,    22,    68,
      69,     0,    71,    23,    72,    73,    24,     0,     0,     0,
       0,   112,   113,   114,     0,   115,   116,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,   117,     0,   118,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,    25,     0,     0,   100,     0,     0,     0,     0,
       0,   100,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,   361,
       0,     0,     0,     0,     0,   361,     0,   218,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   100,     0,   100,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,   361,     0,
     361,     0,     0,     0,     0,     0,     0,   218
};

static const yytype_int16 yycheck[] =
{
       5,     6,     7,     8,     9,    10,    11,     5,     6,    59,
       8,     9,    10,    11,    59,   299,   251,    58,    59,    60,
      59,   207,   505,    64,    65,    58,    67,   131,   432,   133,
      66,    64,   232,    74,    75,   222,   223,    64,    65,   443,
     386,    74,    75,    66,    58,    50,   152,   344,   303,   304,
      64,   527,    50,   562,    59,    65,    66,    65,    63,   523,
      74,   152,   375,   376,    65,    63,    88,   117,   562,    88,
     443,   112,   113,   114,   115,   618,   117,   273,   117,   112,
     116,     5,     6,   207,     8,     9,    10,    11,   115,   150,
     131,   273,   133,   116,   374,     9,   199,    60,   112,   432,
     433,   434,   435,   436,    67,   115,   116,   115,   223,     0,
     443,   152,   117,    26,   115,   114,    67,   158,    24,   368,
     369,   370,   371,   372,   145,   158,    50,   168,    51,   170,
      53,    24,   173,   389,   390,   391,   152,    58,   691,    63,
     167,   694,   695,    75,   158,    77,    78,    29,   691,   154,
     113,   694,   695,    74,    68,   258,   154,    33,    29,    35,
     168,    29,   113,   184,    77,    71,   207,   168,   131,   170,
     133,    26,    27,    28,    29,   114,    51,   199,    71,   136,
     199,   645,   368,   369,   370,   371,   372,   223,    29,   152,
      15,   112,    75,    33,   235,    35,   232,    29,   259,    54,
     223,   223,    77,   160,    15,   392,   393,   403,   505,   506,
       6,     7,   222,   223,    39,   319,    15,   323,   324,   325,
     177,   403,    51,   244,    53,    15,   332,   333,    39,    40,
     154,   114,   323,   324,   325,   744,   258,   158,    29,   258,
      39,   332,   333,    15,   368,   369,   370,   371,   372,    39,
     744,   292,    29,   114,   730,   296,    15,   298,    27,   292,
     301,   302,   303,   304,   207,   315,   316,    39,   301,    33,
     315,    35,   294,    29,   315,   316,   315,   316,   319,   236,
      39,   685,   323,   324,   325,    30,   632,   301,   429,   430,
     546,   332,   333,   408,   299,   641,    29,   296,    15,   298,
      15,   299,   766,   302,   303,   304,    29,   323,   324,   325,
     315,   316,   685,   354,     3,     4,   332,   333,   801,   346,
       9,    15,    39,    12,    39,    40,    29,   368,   369,   370,
     371,   372,   289,   374,   375,   376,    33,    31,    35,   344,
     653,    29,   247,    15,    29,    39,   354,   388,   389,   390,
     391,    29,   685,   354,   447,   448,   319,   296,    54,   298,
     323,   324,   325,   302,   303,   304,   621,    39,   273,   332,
     333,   651,   408,   374,     3,     4,   377,    29,   388,    68,
       9,    29,   392,   393,    15,   408,   408,    74,   389,   390,
     391,    24,   428,    15,    15,   431,   247,    24,   368,   369,
     370,   371,   372,   444,    74,   428,    15,    24,    39,   292,
     446,   447,   448,   296,    33,   298,   713,    39,    39,   302,
     303,   304,   273,   778,   779,   368,   369,   370,   371,   372,
      39,    24,   375,   376,   444,   296,    51,   298,    53,    68,
     675,   302,   303,   304,   724,    51,   726,    53,    23,   454,
     455,   456,   457,   458,   459,    75,   454,    77,   573,     3,
       4,    31,     6,     7,   579,     9,    51,    51,   668,     3,
       4,    33,     6,     7,    33,     9,    20,    33,    26,    27,
     667,    29,    32,   780,   733,    51,   527,    53,     3,     4,
       5,     6,     7,     8,     9,    10,    11,    12,   403,   540,
     505,   506,   786,    74,    23,   546,    54,    45,    51,    24,
     415,   416,   417,   418,   419,   420,   421,    24,    26,    27,
     556,    29,   523,   627,    68,    69,   810,   432,   433,   434,
     435,   436,   540,   556,    68,    79,    24,   573,   443,   540,
     445,    24,    74,   579,    23,   546,    54,   733,    45,    77,
     573,   573,   403,    68,    78,    51,   579,   579,    45,   674,
      26,    27,    28,    29,   415,   416,   417,   418,   419,   420,
     421,    24,    24,   247,   624,     3,     4,    24,    26,   624,
     621,     9,    39,   624,   527,   624,   627,    27,    54,    54,
      26,    26,   443,    26,   445,   344,   702,    26,    54,    58,
      59,    60,    15,    26,   645,    64,    65,    26,    67,   733,
     651,   702,   653,    27,    26,    74,    75,   644,    31,   624,
      74,    34,   621,    51,     8,    53,    39,    26,   633,    29,
      27,    26,   668,    54,    75,   640,   672,   642,    27,    24,
      68,    29,    33,    26,   645,   668,    26,    26,    54,   672,
     651,    27,   674,   112,   113,   114,   115,   667,   117,    27,
      26,   702,    29,   704,   627,    26,    29,    65,    26,    26,
      29,   704,   131,    26,   133,     3,     4,    29,    29,     7,
      54,     9,   621,   724,   689,   726,   702,   692,    29,   730,
     704,   689,   733,   152,   692,    33,    24,    75,    54,   158,
      75,   706,   738,   739,   709,    51,    24,   712,   713,   168,
     653,   170,    54,    29,   173,   738,   739,   115,    29,    54,
      26,    26,    26,   724,    54,   726,     3,     4,     5,     6,
       7,     8,     9,    10,    11,    12,   772,    29,   621,   702,
      68,   415,   416,   417,   418,   419,   420,   421,   207,   772,
      29,   505,   247,   803,    75,    54,   505,   506,   803,   764,
     621,    29,   803,   733,   803,   766,    33,    45,   692,   443,
     168,   445,   170,     3,     4,   780,   235,     7,   273,     9,
     685,   786,    26,    45,    26,    26,   791,   730,   786,    29,
     733,    68,    29,    54,    24,    72,   801,    29,   803,    33,
      29,    29,    65,    26,    26,   810,    33,    54,    29,   207,
     247,    29,   810,     3,     4,    40,    28,    34,    29,     9,
       3,     4,     5,     6,     7,     8,     9,    10,    11,    12,
      13,    26,    26,   292,   685,    33,    29,   296,    68,   298,
      59,    24,   301,   302,   303,   304,    65,    66,    26,    27,
      28,    29,   115,    28,    26,    29,   315,   316,    26,    42,
     319,    51,    33,    53,   323,   324,   325,    26,    51,    26,
      53,     3,     4,   332,   333,     7,    54,     9,    68,   633,
      29,    54,    26,    34,   633,    68,   640,    29,   642,    72,
      54,   640,    24,   642,    29,   354,   115,   116,   117,    54,
      29,    29,    29,    33,    26,   168,    26,   170,   403,   368,
     369,   370,   371,   372,    26,   374,   375,   376,    26,    51,
     415,   416,   417,   418,   419,   420,   421,    26,    33,   388,
     389,   390,   391,    54,   429,   430,    68,   432,   433,   434,
     435,   436,    26,    29,   207,   684,    77,   116,   443,   168,
     445,   170,   706,   667,   556,   709,   354,   706,   712,   772,
     709,    39,    40,   712,   713,    43,    44,    45,    46,   685,
     368,   369,   370,   371,   372,   115,   374,   644,   415,   416,
     417,   418,   419,   420,   421,   444,   523,   207,   207,   344,
     766,   389,   390,   391,    26,    27,    28,    29,   207,   505,
     780,   764,    34,   791,   223,   713,   443,   744,   445,   730,
     764,   685,   704,   232,    40,   764,   630,    43,    44,    45,
      46,   235,    54,   335,     3,     4,   780,   131,   247,   301,
       9,   780,   278,    12,   444,   689,   649,   791,   616,   810,
     154,   316,   791,    -1,    -1,     3,     4,   801,     6,   456,
       8,     9,   801,    -1,   273,     3,     4,     5,     6,     7,
       8,     9,    10,    11,    12,    13,    24,   562,   527,    -1,
      -1,    -1,    51,    -1,    -1,    -1,    24,    -1,    57,    58,
      -1,   540,    61,    62,    -1,    -1,    65,   546,    -1,    68,
      -1,   354,    -1,    51,    42,    -1,   315,   316,     3,     4,
      -1,     6,    -1,     8,     9,   368,   369,   370,   371,   372,
      68,   374,    -1,    26,    27,    28,    29,   336,    -1,    24,
      68,    34,   341,    -1,    72,   344,   389,   390,   391,    -1,
      -1,    -1,    -1,    -1,    -1,   354,    -1,    -1,    -1,     3,
       4,    54,   540,     7,    -1,     9,    51,    -1,   546,   368,
     369,   370,   371,   372,    -1,   374,   375,   376,    -1,    -1,
      24,    -1,   621,    68,    -1,   624,    -1,   386,   627,    -1,
     389,   390,   391,     3,     4,     5,     6,     7,     8,     9,
      10,    11,    12,    -1,   403,    -1,   645,    51,    -1,   408,
     685,    -1,   651,    -1,   653,    -1,   415,   416,   417,   418,
     419,   420,   421,    -1,    68,    -1,    -1,    -1,    -1,   428,
     429,   430,    -1,   432,   433,   434,   435,   436,   437,    23,
      -1,    -1,    -1,    -1,   443,    -1,   445,   446,   447,   448,
      -1,    -1,    36,    37,    38,    -1,    -1,    41,    68,    -1,
      -1,    45,    -1,   702,    -1,   704,    -1,   645,   685,   744,
      -1,    -1,    -1,   651,     3,     4,     5,     6,     7,     8,
       9,    10,    11,    12,    13,   724,    23,   726,    72,    73,
      74,   730,    -1,    -1,   733,    24,    -1,   540,    -1,    36,
      37,    38,    -1,   546,    41,    -1,   505,   506,    -1,    -1,
      -1,    58,    -1,    60,    -1,    -1,    -1,    64,    65,    66,
      67,    26,    27,    28,    29,    -1,    -1,    74,    75,    34,
      -1,    -1,    -1,    -1,    -1,    72,    73,    74,    -1,    68,
      -1,   540,    -1,    72,    -1,    -1,   724,   546,   726,    54,
      -1,    -1,    -1,    -1,    -1,   733,    -1,   556,    -1,    -1,
      -1,    -1,    -1,    23,   803,   112,   113,   114,   115,   116,
      75,    -1,    77,    78,   573,    -1,    36,    37,    38,    -1,
     579,    41,    -1,    -1,   131,    -1,   133,    -1,     3,     4,
       5,     6,     7,     8,     9,    10,    11,    12,    13,    -1,
      -1,    -1,   645,    -1,    -1,   152,    -1,    -1,   651,    24,
      -1,   158,    72,    73,    74,    -1,    -1,    -1,    -1,    -1,
     167,   168,    -1,   170,    -1,   624,    -1,    -1,    -1,    -1,
      -1,   630,    -1,   632,   633,    -1,    -1,    -1,    -1,    -1,
      -1,   640,   641,   642,    -1,    -1,   645,    -1,    -1,    -1,
      -1,    -1,   651,    68,   653,    56,    -1,    72,    59,    60,
     207,    -1,    63,    64,    -1,    66,    67,    -1,    -1,   668,
      -1,    -1,    -1,   672,    -1,   222,   223,    -1,    -1,    -1,
      -1,   724,    -1,   726,    -1,   684,   685,    -1,    -1,    -1,
     733,    -1,    -1,    -1,     3,     4,     5,     6,     7,     8,
       9,    10,    11,    12,    13,    -1,    -1,   706,    -1,    -1,
     709,    20,    -1,   712,   713,    24,    25,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,   724,    -1,   726,    -1,    -1,
      -1,    -1,    -1,    42,   733,    -1,    -1,    -1,    -1,   738,
     739,    60,    51,    52,    53,   292,    65,    -1,    67,   296,
      -1,   298,    -1,    -1,   301,   302,   303,   304,    -1,    68,
      69,    70,    -1,    72,    -1,   764,    -1,    76,    -1,    -1,
      79,    -1,   319,   772,    -1,    -1,   323,   324,   325,    -1,
      -1,   780,    -1,    -1,    -1,   332,   333,    -1,    -1,    -1,
      -1,    -1,   791,    -1,   113,    -1,   115,    -1,   345,   346,
      -1,    -1,   801,    -1,   803,    -1,    -1,   354,    -1,    -1,
      -1,    -1,   131,    -1,   133,    -1,    -1,    -1,    -1,    -1,
      -1,   368,   369,   370,   371,   372,    -1,   374,   375,   376,
      -1,    -1,    -1,   152,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,   388,   389,   390,   391,   392,   393,    -1,    -1,   168,
      -1,   170,     3,     4,     5,     6,     7,     8,     9,    10,
      11,    12,     3,     4,     5,     6,     7,     8,     9,    10,
      11,    12,    -1,    24,    -1,    -1,    -1,    -1,    58,    -1,
      60,    -1,    -1,    24,    64,    65,    -1,    67,   207,    -1,
      -1,    -1,    -1,    -1,    74,    75,    -1,   444,     3,     4,
       5,     6,     7,     8,     9,    10,    11,    12,    13,    14,
      -1,    16,    -1,    -1,    -1,    20,    -1,    68,    -1,    24,
      25,    72,    -1,    -1,    -1,    -1,    -1,    68,    -1,    -1,
      -1,    72,   112,   113,   114,   115,    -1,    42,    43,    44,
      -1,    46,    47,    48,    49,    50,    51,    52,    53,    -1,
      55,   131,    -1,   133,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    68,    69,    70,    -1,    72,    -1,    -1,
      -1,    76,   152,    -1,    79,    -1,   523,    -1,   158,    -1,
     527,    -1,    -1,    -1,    -1,    -1,    -1,   167,   168,    -1,
     170,    -1,    -1,   540,    -1,    -1,    -1,    -1,    -1,   546,
     319,    -1,    -1,    -1,   323,   324,   325,    -1,    -1,    -1,
      -1,    -1,    -1,   332,   333,    -1,    -1,     3,     4,     5,
       6,     7,    -1,     9,    10,    11,    12,   207,    14,    -1,
      -1,    -1,    -1,    -1,    20,   354,    -1,    -1,    24,    -1,
      -1,    -1,   222,    -1,    -1,    -1,    -1,    -1,    -1,   368,
     369,   370,   371,   372,    -1,   374,    -1,    -1,    44,    -1,
      -1,    -1,    48,    49,    50,    51,    -1,    53,    -1,    -1,
     389,   390,   391,    -1,   621,    -1,    -1,    -1,    -1,    -1,
     627,    -1,    68,    69,    -1,    -1,     3,     4,    -1,     6,
      -1,     8,     9,    79,    -1,    -1,    -1,   644,   645,    16,
      -1,    -1,    -1,    -1,   651,    -1,   653,    24,    -1,    -1,
      -1,    -1,   292,    -1,    -1,    -1,   296,    -1,   298,    -1,
     667,   301,   302,   303,   304,    -1,    43,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    51,    -1,    -1,    -1,    -1,   319,
      -1,    -1,    -1,   323,   324,   325,    -1,    -1,    -1,    -1,
      -1,    68,   332,   333,    -1,   702,    -1,   704,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,   345,   346,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   354,    -1,    -1,   724,    -1,   726,
      -1,    -1,    -1,   730,    -1,    -1,   733,    -1,   368,   369,
     370,   371,   372,    -1,   374,   375,   376,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   388,   389,
     390,   391,   392,   393,    -1,    -1,    -1,    -1,    -1,   766,
      -1,   540,    -1,    -1,    -1,    -1,    -1,   546,    -1,    -1,
       3,     4,     5,     6,     7,     8,     9,    10,    11,    12,
      13,    14,    -1,    16,    -1,    -1,    58,    20,    60,    -1,
      -1,    24,    64,    65,    66,    67,    -1,    -1,    -1,    -1,
      -1,    -1,    74,    75,   444,    -1,    -1,    -1,    -1,    42,
      43,    44,    -1,    46,    47,    48,    49,    50,    51,    -1,
      53,    -1,    55,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    68,    69,    -1,    -1,    -1,
     112,   113,   114,   115,   116,    -1,    79,    -1,   627,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,     3,     4,   131,
       6,   133,     8,     9,    -1,    -1,   645,    -1,    -1,    -1,
      16,    -1,   651,    -1,    -1,    -1,    -1,    -1,    24,    -1,
     152,    -1,    -1,   523,    -1,    -1,   158,   527,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,   167,   168,    43,   170,    -1,
     540,   173,    -1,    -1,    -1,    51,   546,     3,     4,     5,
       6,     7,     8,     9,    10,    11,    12,    13,    -1,    -1,
      -1,    -1,    68,   702,    20,    -1,    -1,    -1,    24,    25,
      -1,    -1,    -1,    -1,    -1,   207,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,   724,    42,   726,    -1,    -1,
     222,   223,    -1,    -1,   733,    51,    52,    53,    -1,    -1,
      -1,    -1,    -1,   235,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    68,    69,    70,    -1,    72,    -1,    -1,    -1,
      76,   621,    -1,    79,    -1,    -1,    -1,   627,    -1,     3,
       4,     5,     6,     7,     8,     9,    10,    11,    12,    -1,
      -1,    -1,    -1,    -1,   644,   645,    20,    -1,    -1,    -1,
      24,   651,    -1,   653,    -1,    -1,    -1,    -1,    -1,    -1,
     292,    -1,    -1,    -1,   296,    -1,   298,   667,    -1,   301,
     302,   303,   304,    -1,    -1,    -1,    -1,    51,    -1,    53,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,   319,    -1,    -1,
      -1,   323,   324,   325,    68,    69,    -1,    -1,    -1,    -1,
     332,   333,   702,    -1,   704,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,   345,   346,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,   354,    -1,   724,    -1,   726,    -1,    -1,    -1,
     730,    -1,    -1,   733,    -1,    -1,   368,   369,   370,   371,
     372,    -1,   374,   375,   376,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   388,   389,   390,   391,
     392,   393,    -1,    -1,    -1,    -1,   766,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    58,    -1,    60,    -1,    -1,    -1,
      64,    65,    -1,    67,    -1,    -1,    -1,    -1,    -1,    -1,
      74,    75,   444,    -1,    -1,    -1,     3,     4,     5,     6,
       7,     8,     9,    10,    11,    12,    13,    14,    -1,    16,
      -1,    -1,    -1,    20,    -1,    -1,    -1,    24,    25,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   112,   113,
     114,   115,    39,    -1,    -1,    42,    43,    44,    -1,    46,
      47,    48,    49,    50,    51,    52,    53,   131,    55,   133,
      -1,    -1,    -1,    -1,    -1,    -1,    15,    -1,    -1,    -1,
      -1,    68,    69,    70,    23,    72,    25,    -1,   152,    76,
      -1,    -1,    79,    -1,   158,   527,    -1,    36,    37,    38,
      39,    -1,    41,   167,   168,    -1,   170,    -1,   540,   173,
      -1,    -1,    -1,    52,   546,     3,     4,     5,     6,     7,
       8,     9,    10,    11,    12,    -1,    14,    -1,    -1,    -1,
      -1,    70,    20,    72,    73,    74,    24,    76,    -1,    -1,
      -1,    -1,    -1,   207,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    44,    -1,   222,    -1,
      48,    49,    50,    51,    -1,    53,    -1,    -1,    -1,    -1,
      -1,   235,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      68,    69,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   621,
      -1,    -1,    -1,    -1,    -1,   627,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,   644,   645,    -1,    -1,    -1,    -1,    -1,   651,
      -1,   653,    -1,    -1,    -1,    -1,    -1,    -1,   292,    -1,
      -1,    -1,   296,    -1,   298,   667,    -1,   301,   302,   303,
     304,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,   319,    -1,    -1,    -1,   323,
     324,   325,    -1,    -1,    -1,    -1,    -1,    -1,   332,   333,
     702,    -1,   704,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,   345,   346,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
     354,    -1,   724,    -1,   726,    -1,    -1,    -1,   730,    -1,
      -1,   733,    -1,    -1,   368,   369,   370,   371,   372,    -1,
     374,   375,   376,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   388,   389,   390,   391,   392,   393,
      -1,    -1,    58,    -1,    60,    -1,    -1,    -1,    64,    65,
      -1,    67,    -1,    -1,    -1,    -1,    -1,    -1,    74,    75,
      -1,    -1,    -1,    -1,     3,     4,     5,     6,     7,     8,
       9,    10,    11,    12,    13,    14,    -1,    16,    -1,    -1,
      -1,    20,    -1,    -1,    -1,    24,    25,    -1,    -1,    -1,
     444,    -1,    -1,    -1,    -1,    -1,   112,   113,   114,   115,
      39,    -1,    -1,    42,    43,    44,    -1,    46,    47,    48,
      49,    50,    51,    52,    53,   131,    55,   133,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    68,
      69,    70,    -1,    72,    -1,    -1,   152,    76,    -1,    -1,
      79,    -1,   158,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,   168,    -1,   170,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,   527,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   540,    -1,    -1,    -1,
      -1,   207,   546,     3,     4,     5,     6,     7,     8,     9,
      10,    11,    12,    13,    14,    15,    16,    -1,    -1,    -1,
      20,    -1,    -1,    23,    24,    25,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    36,    37,    38,    39,
      -1,    41,    42,    43,    44,    -1,    46,    47,    48,    49,
      50,    51,    52,    53,    -1,    55,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    68,    69,
      70,    -1,    72,    73,    74,    -1,    76,   621,    -1,    79,
      -1,    -1,    -1,   627,    -1,    -1,   292,    -1,    -1,    -1,
     296,    -1,   298,    -1,    -1,   301,   302,   303,   304,    -1,
     644,   645,    -1,    -1,    -1,    -1,    -1,   651,    -1,   653,
      -1,    -1,    -1,   319,    -1,    -1,    -1,   323,   324,   325,
      -1,    -1,    -1,   667,    -1,    -1,   332,   333,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   354,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   702,    -1,
     704,    -1,   368,   369,   370,   371,   372,    -1,   374,   375,
     376,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
     724,    -1,   726,   389,   390,   391,   730,    -1,    -1,   733,
       3,     4,     5,     6,     7,     8,     9,    10,    11,    12,
      13,    14,    15,    16,    -1,    -1,    -1,    20,    -1,    -1,
      23,    24,    25,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    36,    37,    38,    39,    -1,    41,    42,
      43,    44,    -1,    46,    47,    48,    49,    50,    51,    52,
      53,    -1,    55,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    68,    69,    70,    -1,    72,
      73,    74,    -1,    76,    -1,    -1,    79,    -1,    -1,    -1,
       3,     4,     5,     6,     7,     8,     9,    10,    11,    12,
      13,    14,    -1,    16,    -1,    -1,    -1,    20,    -1,    -1,
      -1,    24,    25,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    39,    -1,    -1,    42,
      43,    44,    -1,    46,    47,    48,    49,    50,    51,    52,
      53,    -1,    55,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   540,    68,    69,    70,    -1,    72,
     546,    -1,    -1,    76,    -1,    -1,    79,     3,     4,     5,
       6,    -1,     8,     9,    10,    11,    12,    -1,    -1,    -1,
      -1,    17,    18,    19,    -1,    21,    22,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    51,    -1,    53,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    68,    -1,    -1,   621,    -1,    -1,    -1,    -1,
      -1,   627,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   645,
      -1,    -1,    -1,    -1,    -1,   651,    -1,   653,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   702,    -1,   704,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   724,    -1,
     726,    -1,    -1,    -1,    -1,    -1,    -1,   733
};

/* YYSTOS[STATE-NUM] -- The symbol kind of the accessing symbol of
   state STATE-NUM.  */
static const yytype_int16 yystos[] =
{
       0,    81,    82,    83,     0,    56,    59,    60,    63,    64,
      66,    67,    84,    85,    86,    88,    89,    90,    91,    92,
     302,     3,     4,     9,    12,    68,   315,   316,   317,   318,
     319,   324,   315,   319,   328,   315,   315,   315,   315,    29,
      29,    29,   303,    29,    29,    29,    29,    94,   316,    94,
      51,    77,   304,    27,    94,    94,    94,    94,    29,    30,
      29,   305,   315,    29,    29,    29,    29,    29,     5,     6,
       7,     8,    10,    11,    24,    72,   219,   224,   225,   226,
     227,   228,   229,   230,   231,   232,   233,   234,   236,   237,
     243,   244,   245,   268,   269,   270,   271,   272,   273,   276,
     277,   278,   279,   319,   320,   321,   322,   323,   324,   325,
     326,   327,    17,    18,    19,    21,    22,    51,    53,   270,
     271,   276,   279,   307,   308,   309,   310,   311,   319,   327,
      13,    24,    42,    51,    53,    72,   211,   212,   213,   214,
     215,   216,   217,   218,   219,   220,   221,   222,   224,   238,
     239,   253,   256,    54,    29,   306,   315,    13,    24,   182,
     208,   209,   210,   243,   264,   268,   272,    20,    24,    25,
      51,    52,    53,    69,    70,    76,    79,   144,   145,   146,
     147,   148,   149,   150,   151,   153,   154,   155,   159,   160,
     161,   162,   163,   164,   165,   166,   167,   168,   175,   177,
     178,   182,   194,   195,   196,   201,   207,   251,   252,   253,
     256,   264,   268,   269,   270,   271,   272,   273,   277,   279,
      14,    16,    20,    24,    39,    43,    44,    46,    47,    48,
      49,    50,    51,    53,    55,    69,    95,    96,    97,    98,
      99,   100,   101,   102,   103,   105,   106,   107,   110,   111,
     112,   113,   114,   115,   116,   117,   118,   119,   125,   127,
     128,   133,   135,   137,   138,   139,   140,   141,   142,   143,
     197,   207,   246,   247,   248,   249,   252,   256,   264,   266,
     268,   269,   270,   271,   272,   273,   275,   277,   279,    87,
     211,   243,    24,   224,   236,    15,   265,   266,   267,    29,
      93,    74,    24,    24,    24,   243,   211,   230,   233,   234,
     236,   144,    95,   307,   312,    33,    24,   212,   238,    24,
     212,   240,    93,    74,    23,    23,    36,    37,    38,    41,
      72,    73,    74,   254,    31,   257,    51,   218,   220,   221,
     305,    51,   182,    93,    33,    24,    51,   169,   182,   268,
     269,   272,   273,   145,    24,   145,   176,   178,   179,   268,
     272,   277,   205,   270,   272,   274,    32,    93,    74,    23,
      23,    74,   254,    40,   259,   265,   267,   257,    45,   152,
     153,   160,   161,   162,   166,   178,    51,    35,   250,    24,
      24,    24,    24,    51,   120,   133,   264,    23,    72,    74,
      96,   126,   133,   247,   254,   255,   266,   267,    24,    96,
     130,   268,   272,   205,    93,    74,    23,    45,    23,    45,
      74,   254,   103,   105,   110,   113,   117,   127,   259,   265,
     267,   257,    75,    77,    78,    77,    78,    51,   104,   105,
     111,   112,   117,    33,   250,    45,    24,    24,    24,    93,
      26,   224,   236,   236,    51,    57,    58,    61,    62,    65,
      68,   280,   282,   283,   285,   287,   288,   290,   292,   315,
      27,   245,   235,   236,   235,   235,    26,    26,    26,    26,
      26,   313,    54,   307,   312,    26,    26,   241,    54,    27,
     220,   220,   220,    74,   220,   220,   239,   223,   279,   156,
     157,   158,   279,    26,    27,    24,    51,   183,   184,   185,
     187,   188,   190,   192,   249,   260,   261,   262,   279,   319,
     322,   170,   182,    29,    26,   180,    54,    24,    71,    75,
      27,   151,   153,   159,   166,   151,   151,   151,   151,   176,
      24,   162,   177,   279,   177,   178,    24,   156,   263,   264,
     270,   179,   179,   179,   121,   133,    29,    26,    26,    26,
     131,    54,    24,    71,    27,   103,   103,   103,   103,   103,
     103,   103,    96,    24,   113,   125,   279,   125,   127,    24,
     105,   113,   135,   138,   279,   135,   135,   135,   135,   108,
     109,   279,   102,   103,   105,   134,   135,   136,   138,   263,
     103,   129,   130,   129,   129,    27,    26,   280,   281,   293,
     319,   328,   284,   319,   286,   319,   291,   319,    29,   300,
      26,    29,    26,    26,    29,   314,    26,    29,   242,    54,
      29,    54,    29,    33,   184,   187,   188,   191,   183,   193,
      75,    51,    24,    54,    29,    51,   163,   171,   172,   173,
     178,    29,   181,    79,   162,   195,   202,   203,   204,   206,
     145,   179,    54,    26,    26,    26,    54,    29,    51,    96,
     122,   123,    29,   132,    24,   113,   142,   198,   199,   200,
     206,    96,    96,    54,    29,    33,    26,    26,    26,    29,
      54,    29,    29,   289,    29,    29,   300,   301,   311,   235,
     307,   212,    33,   223,    33,   156,    24,   188,    26,    77,
      26,    26,    77,    29,    54,   188,   156,   188,   189,   170,
     163,   172,   174,   178,    29,    34,   258,   176,   177,    28,
      29,    26,    26,    33,   121,    96,   123,   124,   258,    29,
      96,   247,   266,    28,    29,    26,    26,    33,   108,   134,
     281,   301,   315,    26,   301,   301,    26,   220,   209,   188,
     188,   188,   193,    54,    29,    26,    29,    54,   176,   176,
     202,   151,    29,    54,    96,    96,   198,    29,    29,    29,
      33,   189,   174,    26,   124,    26,    51,    53,   294,   294,
     294,    24,   185,   186,   188,   280,   295,   298,    26,    26,
      26,    24,   190,    33,   299,    54,   296,   187,    26,   307,
      29,   297,   298
};

/* YYR1[RULE-NUM] -- Symbol kind of the left-hand side of rule RULE-NUM.  */
static const yytype_int16 yyr1[] =
{
       0,    80,    81,    82,    83,    83,    84,    84,    85,    85,
      85,    85,    85,    85,    86,    87,    88,    89,    90,    91,
      92,    93,    93,    94,    94,    95,    95,    95,    96,    96,
      96,    96,    96,    96,    97,    97,    97,    98,    99,    99,
      99,   100,   100,   101,   101,   102,   102,   102,   103,   103,
     103,   104,   104,   104,   104,   105,   105,   105,   105,   106,
     107,   108,   108,   109,   110,   110,   111,   112,   113,   113,
     113,   113,   114,   114,   115,   115,   115,   115,   115,   116,
     116,   117,   118,   119,   120,   120,   121,   121,   122,   122,
     123,   124,   124,   125,   125,   125,   126,   126,   126,   126,
     126,   127,   127,   128,   128,   128,   129,   130,   131,   131,
     132,   133,   133,   134,   134,   134,   135,   136,   137,   137,
     137,   138,   138,   139,   139,   140,   140,   141,   142,   143,
     144,   144,   144,   145,   145,   145,   145,   145,   145,   146,
     146,   147,   148,   148,   149,   149,   150,   150,   151,   151,
     151,   152,   152,   152,   152,   153,   153,   153,   153,   154,
     155,   156,   156,   157,   157,   158,   159,   159,   160,   161,
     162,   162,   162,   163,   163,   164,   165,   165,   165,   165,
     166,   167,   167,   168,   169,   169,   170,   170,   171,   171,
     172,   173,   173,   174,   174,   175,   176,   176,   176,   177,
     177,   177,   177,   177,   178,   178,   179,   180,   180,   181,
     182,   182,   183,   183,   184,   184,   184,   185,   186,   186,
     186,   187,   187,   188,   188,   188,   188,   188,   188,   189,
     189,   190,   191,   191,   192,   193,   193,   194,   195,   196,
     197,   197,   198,   198,   199,   199,   200,   201,   201,   202,
     202,   203,   203,   204,   205,   206,   207,   207,   207,   207,
     208,   208,   209,   209,   210,   211,   211,   212,   212,   212,
     213,   213,   214,   215,   215,   216,   216,   217,   217,   218,
     218,   219,   220,   220,   221,   221,   221,   222,   223,   223,
     224,   224,   224,   225,   226,   226,   227,   228,   229,   230,
     230,   231,   231,   232,   233,   233,   234,   234,   235,   235,
     236,   236,   237,   237,   237,   238,   238,   239,   239,   240,
     241,   241,   242,   243,   243,   244,   244,   245,   245,   245,
     245,   246,   246,   246,   247,   247,   248,   248,   248,   249,
     249,   250,   251,   251,   252,   252,   253,   253,   254,   254,
     254,   254,   254,   254,   255,   255,   256,   257,   258,   259,
     260,   261,   262,   263,   263,   264,   264,   265,   266,   267,
     268,   269,   270,   271,   272,   273,   274,   274,   275,   275,
     275,   275,   275,   276,   277,   277,   278,   279,   280,   280,
     280,   280,   280,   281,   281,   282,   282,   283,   284,   285,
     286,   287,   287,   287,   288,   289,   289,   290,   291,   292,
     293,   294,   294,   295,   296,   296,   297,   298,   299,   299,
     300,   300,   301,   302,   303,   303,   303,   304,   304,   305,
     305,   306,   307,   307,   307,   308,   308,   308,   308,   308,
     308,   308,   309,   310,   310,   310,   310,   310,   311,   311,
     312,   313,   313,   314,   315,   315,   316,   316,   317,   318,
     319,   319,   319,   320,   321,   322,   323,   324,   325,   326,
     327,   327,   327,   328
};

/* YYR2[RULE-NUM] -- Number of symbols on the right-hand side of rule RULE-NUM.  */
static const yytype_int8 yyr2[] =
{
       0,     2,     1,     1,     0,     2,     1,     1,     1,     1,
       1,     1,     1,     1,     8,     1,     8,     8,     8,     8,
       8,     3,     0,     1,     3,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     3,     1,     1,
       1,     3,     3,     3,     3,     3,     3,     3,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     3,     2,
       5,     1,     3,     3,     1,     1,     2,     3,     1,     1,
       1,     1,     1,     1,     1,     1,     3,     1,     1,     1,
       1,     3,     1,     7,     1,     3,     1,     3,     1,     3,
       3,     1,     3,     1,     1,     3,     1,     1,     1,     1,
       1,     1,     3,     4,     4,     4,     1,     2,     0,     2,
       2,     3,     3,     1,     1,     1,     1,     1,     1,     1,
       1,     3,     3,     3,     3,     3,     3,     3,     3,     3,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     3,     1,     1,     3,     3,     3,     3,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     3,     1,
       6,     1,     3,     1,     1,     3,     1,     1,     2,     3,
       1,     1,     1,     1,     4,     1,     1,     4,     1,     1,
       3,     1,     4,     7,     1,     3,     1,     3,     1,     3,
       3,     1,     1,     1,     3,     5,     1,     1,     1,     1,
       1,     1,     1,     3,     1,     3,     2,     0,     2,     2,
       3,     3,     1,     1,     1,     1,     3,     6,     1,     3,
       1,     1,     3,     1,     1,     1,     4,     3,     1,     1,
       3,     3,     3,     3,     3,     1,     3,     3,     3,     3,
       3,     5,     1,     3,     1,     1,     1,     3,     5,     1,
       3,     1,     1,     1,     1,     2,     1,     3,     1,     1,
       1,     1,     1,     1,     6,     1,     1,     1,     1,     1,
       1,     1,     3,     1,     1,     3,     3,     3,     3,     2,
       1,     3,     1,     1,     1,     1,     3,     6,     1,     3,
       1,     1,     1,     1,     1,     1,     1,     3,     1,     1,
       4,     1,     1,     1,     1,     4,     1,     4,     1,     3,
       1,     1,     1,     1,     1,     3,     3,     1,     3,     2,
       0,     2,     2,     1,     3,     1,     3,     1,     2,     4,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     2,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     3,     1,     3,     1,     1,     7,     1,     7,
       1,     1,     1,     1,     4,     2,     0,     4,     1,     7,
       1,     1,     3,     2,     0,     2,     2,     2,     2,     0,
       2,     0,     1,     4,     0,     2,     4,     3,     1,     1,
       3,     1,     1,     3,     1,     1,     1,     1,     1,     1,
       1,     1,     4,     3,     3,     3,     3,     3,     1,     3,
       2,     0,     2,     2,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1
};


enum { YYENOMEM = -2 };

#define yyerrok         (yyerrstatus = 0)
#define yyclearin       (yychar = TOK_YYEMPTY)

#define YYACCEPT        goto yyacceptlab
#define YYABORT         goto yyabortlab
#define YYERROR         goto yyerrorlab
#define YYNOMEM         goto yyexhaustedlab


#define YYRECOVERING()  (!!yyerrstatus)

#define YYBACKUP(Token, Value)                                    \
  do                                                              \
    if (yychar == TOK_YYEMPTY)                                        \
      {                                                           \
        yychar = (Token);                                         \
        yylval = (Value);                                         \
        YYPOPSTACK (yylen);                                       \
        yystate = *yyssp;                                         \
        goto yybackup;                                            \
      }                                                           \
    else                                                          \
      {                                                           \
        yyerror (scanner, context, YY_("syntax error: cannot back up")); \
        YYERROR;                                                  \
      }                                                           \
  while (0)

/* Backward compatibility with an undocumented macro.
   Use TOK_YYerror or TOK_YYUNDEF. */
#define YYERRCODE TOK_YYUNDEF


/* Enable debugging if requested.  */
#if YYDEBUG

# ifndef YYFPRINTF
#  include <stdio.h> /* INFRINGES ON USER NAME SPACE */
#  define YYFPRINTF fprintf
# endif

# define YYDPRINTF(Args)                        \
do {                                            \
  if (yydebug)                                  \
    YYFPRINTF Args;                             \
} while (0)




# define YY_SYMBOL_PRINT(Title, Kind, Value, Location)                    \
do {                                                                      \
  if (yydebug)                                                            \
    {                                                                     \
      YYFPRINTF (stderr, "%s ", Title);                                   \
      yy_symbol_print (stderr,                                            \
                  Kind, Value, scanner, context); \
      YYFPRINTF (stderr, "\n");                                           \
    }                                                                     \
} while (0)


/*-----------------------------------.
| Print this symbol's value on YYO.  |
`-----------------------------------*/

static void
yy_symbol_value_print (FILE *yyo,
                       yysymbol_kind_t yykind, YYSTYPE const * const yyvaluep, yyscan_t scanner, TptpParseContext *context)
{
  FILE *yyoutput = yyo;
  YY_USE (yyoutput);
  YY_USE (scanner);
  YY_USE (context);
  if (!yyvaluep)
    return;
  YY_IGNORE_MAYBE_UNINITIALIZED_BEGIN
  YY_USE (yykind);
  YY_IGNORE_MAYBE_UNINITIALIZED_END
}


/*---------------------------.
| Print this symbol on YYO.  |
`---------------------------*/

static void
yy_symbol_print (FILE *yyo,
                 yysymbol_kind_t yykind, YYSTYPE const * const yyvaluep, yyscan_t scanner, TptpParseContext *context)
{
  YYFPRINTF (yyo, "%s %s (",
             yykind < YYNTOKENS ? "token" : "nterm", yysymbol_name (yykind));

  yy_symbol_value_print (yyo, yykind, yyvaluep, scanner, context);
  YYFPRINTF (yyo, ")");
}

/*------------------------------------------------------------------.
| yy_stack_print -- Print the state stack from its BOTTOM up to its |
| TOP (included).                                                   |
`------------------------------------------------------------------*/

static void
yy_stack_print (yy_state_t *yybottom, yy_state_t *yytop)
{
  YYFPRINTF (stderr, "Stack now");
  for (; yybottom <= yytop; yybottom++)
    {
      int yybot = *yybottom;
      YYFPRINTF (stderr, " %d", yybot);
    }
  YYFPRINTF (stderr, "\n");
}

# define YY_STACK_PRINT(Bottom, Top)                            \
do {                                                            \
  if (yydebug)                                                  \
    yy_stack_print ((Bottom), (Top));                           \
} while (0)


/*------------------------------------------------.
| Report that the YYRULE is going to be reduced.  |
`------------------------------------------------*/

static void
yy_reduce_print (yy_state_t *yyssp, YYSTYPE *yyvsp,
                 int yyrule, yyscan_t scanner, TptpParseContext *context)
{
  int yylno = yyrline[yyrule];
  int yynrhs = yyr2[yyrule];
  int yyi;
  YYFPRINTF (stderr, "Reducing stack by rule %d (line %d):\n",
             yyrule - 1, yylno);
  /* The symbols being reduced.  */
  for (yyi = 0; yyi < yynrhs; yyi++)
    {
      YYFPRINTF (stderr, "   $%d = ", yyi + 1);
      yy_symbol_print (stderr,
                       YY_ACCESSING_SYMBOL (+yyssp[yyi + 1 - yynrhs]),
                       &yyvsp[(yyi + 1) - (yynrhs)], scanner, context);
      YYFPRINTF (stderr, "\n");
    }
}

# define YY_REDUCE_PRINT(Rule)          \
do {                                    \
  if (yydebug)                          \
    yy_reduce_print (yyssp, yyvsp, Rule, scanner, context); \
} while (0)

/* Nonzero means print parse trace.  It is left uninitialized so that
   multiple parsers can coexist.  */
int yydebug;
#else /* !YYDEBUG */
# define YYDPRINTF(Args) ((void) 0)
# define YY_SYMBOL_PRINT(Title, Kind, Value, Location)
# define YY_STACK_PRINT(Bottom, Top)
# define YY_REDUCE_PRINT(Rule)
#endif /* !YYDEBUG */


/* YYINITDEPTH -- initial size of the parser's stacks.  */
#ifndef YYINITDEPTH
# define YYINITDEPTH 200
#endif

/* YYMAXDEPTH -- maximum size the stacks can grow to (effective only
   if the built-in stack extension method is used).

   Do not make this value too large; the results are undefined if
   YYSTACK_ALLOC_MAXIMUM < YYSTACK_BYTES (YYMAXDEPTH)
   evaluated with infinite-precision integer arithmetic.  */

#ifndef YYMAXDEPTH
# define YYMAXDEPTH 10000
#endif






/*-----------------------------------------------.
| Release the memory associated to this symbol.  |
`-----------------------------------------------*/

static void
yydestruct (const char *yymsg,
            yysymbol_kind_t yykind, YYSTYPE *yyvaluep, yyscan_t scanner, TptpParseContext *context)
{
  YY_USE (yyvaluep);
  YY_USE (scanner);
  YY_USE (context);
  if (!yymsg)
    yymsg = "Deleting";
  YY_SYMBOL_PRINT (yymsg, yykind, yyvaluep, yylocationp);

  YY_IGNORE_MAYBE_UNINITIALIZED_BEGIN
  switch (yykind)
    {
    case YYSYMBOL_SINGLE_QUOTED: /* SINGLE_QUOTED  */
#line 440 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2392 "parser.tab.c"
        break;

    case YYSYMBOL_BACK_QUOTED: /* BACK_QUOTED  */
#line 440 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2398 "parser.tab.c"
        break;

    case YYSYMBOL_DISTINCT_OBJECT: /* DISTINCT_OBJECT  */
#line 440 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2404 "parser.tab.c"
        break;

    case YYSYMBOL_DOLLAR_WORD: /* DOLLAR_WORD  */
#line 440 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2410 "parser.tab.c"
        break;

    case YYSYMBOL_DOLLAR_DOLLAR_WORD: /* DOLLAR_DOLLAR_WORD  */
#line 440 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2416 "parser.tab.c"
        break;

    case YYSYMBOL_UPPER_WORD: /* UPPER_WORD  */
#line 440 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2422 "parser.tab.c"
        break;

    case YYSYMBOL_LOWER_WORD: /* LOWER_WORD  */
#line 440 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2428 "parser.tab.c"
        break;

    case YYSYMBOL_REAL: /* REAL  */
#line 440 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2434 "parser.tab.c"
        break;

    case YYSYMBOL_RATIONAL: /* RATIONAL  */
#line 440 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2440 "parser.tab.c"
        break;

    case YYSYMBOL_INTEGER: /* INTEGER  */
#line 440 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2446 "parser.tab.c"
        break;

    case YYSYMBOL_tptp_file: /* tptp_file  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2452 "parser.tab.c"
        break;

    case YYSYMBOL_tptp_input_list: /* tptp_input_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2458 "parser.tab.c"
        break;

    case YYSYMBOL_tptp_input: /* tptp_input  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2464 "parser.tab.c"
        break;

    case YYSYMBOL_annotated_formula: /* annotated_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2470 "parser.tab.c"
        break;

    case YYSYMBOL_tpi_annotated: /* tpi_annotated  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2476 "parser.tab.c"
        break;

    case YYSYMBOL_tpi_formula: /* tpi_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2482 "parser.tab.c"
        break;

    case YYSYMBOL_thf_annotated: /* thf_annotated  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2488 "parser.tab.c"
        break;

    case YYSYMBOL_tff_annotated: /* tff_annotated  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2494 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_annotated: /* tcf_annotated  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2500 "parser.tab.c"
        break;

    case YYSYMBOL_fof_annotated: /* fof_annotated  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2506 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_annotated: /* cnf_annotated  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2512 "parser.tab.c"
        break;

    case YYSYMBOL_annotations: /* annotations  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2518 "parser.tab.c"
        break;

    case YYSYMBOL_formula_role: /* formula_role  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2524 "parser.tab.c"
        break;

    case YYSYMBOL_thf_formula: /* thf_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2530 "parser.tab.c"
        break;

    case YYSYMBOL_thf_logic_formula: /* thf_logic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2536 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_formula: /* thf_binary_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2542 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_nonassoc: /* thf_binary_nonassoc  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2548 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_assoc: /* thf_binary_assoc  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2554 "parser.tab.c"
        break;

    case YYSYMBOL_thf_or_formula: /* thf_or_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2560 "parser.tab.c"
        break;

    case YYSYMBOL_thf_and_formula: /* thf_and_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2566 "parser.tab.c"
        break;

    case YYSYMBOL_thf_apply_formula: /* thf_apply_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2572 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unit_formula: /* thf_unit_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2578 "parser.tab.c"
        break;

    case YYSYMBOL_thf_preunit_formula: /* thf_preunit_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2584 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unitary_formula: /* thf_unitary_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2590 "parser.tab.c"
        break;

    case YYSYMBOL_thf_quantified_formula: /* thf_quantified_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2596 "parser.tab.c"
        break;

    case YYSYMBOL_thf_quantification: /* thf_quantification  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2602 "parser.tab.c"
        break;

    case YYSYMBOL_thf_variable_list: /* thf_variable_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2608 "parser.tab.c"
        break;

    case YYSYMBOL_thf_typed_variable: /* thf_typed_variable  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2614 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unary_formula: /* thf_unary_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2620 "parser.tab.c"
        break;

    case YYSYMBOL_thf_prefix_unary: /* thf_prefix_unary  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2626 "parser.tab.c"
        break;

    case YYSYMBOL_thf_infix_unary: /* thf_infix_unary  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2632 "parser.tab.c"
        break;

    case YYSYMBOL_thf_atomic_formula: /* thf_atomic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2638 "parser.tab.c"
        break;

    case YYSYMBOL_thf_plain_atomic: /* thf_plain_atomic  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2644 "parser.tab.c"
        break;

    case YYSYMBOL_thf_defined_atomic: /* thf_defined_atomic  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2650 "parser.tab.c"
        break;

    case YYSYMBOL_thf_defined_term: /* thf_defined_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2656 "parser.tab.c"
        break;

    case YYSYMBOL_thf_defined_infix: /* thf_defined_infix  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2662 "parser.tab.c"
        break;

    case YYSYMBOL_thf_system_atomic: /* thf_system_atomic  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2668 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let: /* thf_let  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2674 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_types: /* thf_let_types  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2680 "parser.tab.c"
        break;

    case YYSYMBOL_thf_atom_typing_list: /* thf_atom_typing_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2686 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_defns: /* thf_let_defns  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2692 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_defn: /* thf_let_defn  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2698 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_defn_list: /* thf_let_defn_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2704 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unitary_term: /* thf_unitary_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2710 "parser.tab.c"
        break;

    case YYSYMBOL_thf_conn_term: /* thf_conn_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2716 "parser.tab.c"
        break;

    case YYSYMBOL_thf_tuple: /* thf_tuple  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2722 "parser.tab.c"
        break;

    case YYSYMBOL_thf_fof_function: /* thf_fof_function  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2728 "parser.tab.c"
        break;

    case YYSYMBOL_thf_arguments: /* thf_arguments  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2734 "parser.tab.c"
        break;

    case YYSYMBOL_thf_formula_list: /* thf_formula_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2740 "parser.tab.c"
        break;

    case YYSYMBOL_comma_thf_logic_formula_list: /* comma_thf_logic_formula_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2746 "parser.tab.c"
        break;

    case YYSYMBOL_comma_thf_logic_formula: /* comma_thf_logic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2752 "parser.tab.c"
        break;

    case YYSYMBOL_thf_atom_typing: /* thf_atom_typing  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2758 "parser.tab.c"
        break;

    case YYSYMBOL_thf_top_level_type: /* thf_top_level_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2764 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unitary_type: /* thf_unitary_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2770 "parser.tab.c"
        break;

    case YYSYMBOL_thf_apply_type: /* thf_apply_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2776 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_type: /* thf_binary_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2782 "parser.tab.c"
        break;

    case YYSYMBOL_thf_mapping_type: /* thf_mapping_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2788 "parser.tab.c"
        break;

    case YYSYMBOL_thf_xprod_type: /* thf_xprod_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2794 "parser.tab.c"
        break;

    case YYSYMBOL_thf_union_type: /* thf_union_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2800 "parser.tab.c"
        break;

    case YYSYMBOL_thf_subtype: /* thf_subtype  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2806 "parser.tab.c"
        break;

    case YYSYMBOL_thf_definition: /* thf_definition  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2812 "parser.tab.c"
        break;

    case YYSYMBOL_thf_sequent: /* thf_sequent  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2818 "parser.tab.c"
        break;

    case YYSYMBOL_tff_formula: /* tff_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2824 "parser.tab.c"
        break;

    case YYSYMBOL_tff_logic_formula: /* tff_logic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2830 "parser.tab.c"
        break;

    case YYSYMBOL_tff_binary_formula: /* tff_binary_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2836 "parser.tab.c"
        break;

    case YYSYMBOL_tff_binary_nonassoc: /* tff_binary_nonassoc  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2842 "parser.tab.c"
        break;

    case YYSYMBOL_tff_binary_assoc: /* tff_binary_assoc  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2848 "parser.tab.c"
        break;

    case YYSYMBOL_tff_or_formula: /* tff_or_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2854 "parser.tab.c"
        break;

    case YYSYMBOL_tff_and_formula: /* tff_and_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2860 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unit_formula: /* tff_unit_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2866 "parser.tab.c"
        break;

    case YYSYMBOL_tff_preunit_formula: /* tff_preunit_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2872 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unitary_formula: /* tff_unitary_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2878 "parser.tab.c"
        break;

    case YYSYMBOL_txf_unitary_formula: /* txf_unitary_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2884 "parser.tab.c"
        break;

    case YYSYMBOL_tff_quantified_formula: /* tff_quantified_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2890 "parser.tab.c"
        break;

    case YYSYMBOL_tff_variable_list: /* tff_variable_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2896 "parser.tab.c"
        break;

    case YYSYMBOL_tff_variable: /* tff_variable  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2902 "parser.tab.c"
        break;

    case YYSYMBOL_tff_typed_variable: /* tff_typed_variable  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2908 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unary_formula: /* tff_unary_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2914 "parser.tab.c"
        break;

    case YYSYMBOL_tff_prefix_unary: /* tff_prefix_unary  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2920 "parser.tab.c"
        break;

    case YYSYMBOL_tff_infix_unary: /* tff_infix_unary  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2926 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atomic_formula: /* tff_atomic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2932 "parser.tab.c"
        break;

    case YYSYMBOL_tff_plain_atomic: /* tff_plain_atomic  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2938 "parser.tab.c"
        break;

    case YYSYMBOL_tff_defined_atomic: /* tff_defined_atomic  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2944 "parser.tab.c"
        break;

    case YYSYMBOL_tff_defined_plain: /* tff_defined_plain  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2950 "parser.tab.c"
        break;

    case YYSYMBOL_tff_defined_infix: /* tff_defined_infix  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2956 "parser.tab.c"
        break;

    case YYSYMBOL_tff_system_atomic: /* tff_system_atomic  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2962 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let: /* txf_let  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2968 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_types: /* txf_let_types  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2974 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atom_typing_list: /* tff_atom_typing_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2980 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_defns: /* txf_let_defns  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2986 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_defn: /* txf_let_defn  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2992 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_LHS: /* txf_let_LHS  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2998 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_defn_list: /* txf_let_defn_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3004 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_atom: /* nxf_atom  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3010 "parser.tab.c"
        break;

    case YYSYMBOL_tff_term: /* tff_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3016 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unitary_term: /* tff_unitary_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3022 "parser.tab.c"
        break;

    case YYSYMBOL_txf_tuple: /* txf_tuple  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3028 "parser.tab.c"
        break;

    case YYSYMBOL_tff_arguments: /* tff_arguments  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3034 "parser.tab.c"
        break;

    case YYSYMBOL_comma_tff_term_list: /* comma_tff_term_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3040 "parser.tab.c"
        break;

    case YYSYMBOL_comma_tff_term: /* comma_tff_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3046 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atom_typing: /* tff_atom_typing  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3052 "parser.tab.c"
        break;

    case YYSYMBOL_tff_top_level_type: /* tff_top_level_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3058 "parser.tab.c"
        break;

    case YYSYMBOL_tff_non_atomic_type: /* tff_non_atomic_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3064 "parser.tab.c"
        break;

    case YYSYMBOL_tf1_quantified_type: /* tf1_quantified_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3070 "parser.tab.c"
        break;

    case YYSYMBOL_tff_monotype: /* tff_monotype  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3076 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unitary_type: /* tff_unitary_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3082 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atomic_type: /* tff_atomic_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3088 "parser.tab.c"
        break;

    case YYSYMBOL_tff_type_arguments: /* tff_type_arguments  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3094 "parser.tab.c"
        break;

    case YYSYMBOL_tff_mapping_type: /* tff_mapping_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3100 "parser.tab.c"
        break;

    case YYSYMBOL_tff_xprod_type: /* tff_xprod_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3106 "parser.tab.c"
        break;

    case YYSYMBOL_txf_tuple_type: /* txf_tuple_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3112 "parser.tab.c"
        break;

    case YYSYMBOL_tff_type_list: /* tff_type_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3118 "parser.tab.c"
        break;

    case YYSYMBOL_tff_subtype: /* tff_subtype  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3124 "parser.tab.c"
        break;

    case YYSYMBOL_txf_definition: /* txf_definition  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3130 "parser.tab.c"
        break;

    case YYSYMBOL_txf_sequent: /* txf_sequent  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3136 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_long_connective: /* nhf_long_connective  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3142 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_parameter_list: /* nhf_parameter_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3148 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_parameter: /* nhf_parameter  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3154 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_key_pair: /* nhf_key_pair  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3160 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_long_connective: /* nxf_long_connective  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3166 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_parameter_list: /* nxf_parameter_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3172 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_parameter: /* nxf_parameter  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3178 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_key_pair: /* nxf_key_pair  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3184 "parser.tab.c"
        break;

    case YYSYMBOL_ntf_connective_name: /* ntf_connective_name  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3190 "parser.tab.c"
        break;

    case YYSYMBOL_ntf_index: /* ntf_index  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3196 "parser.tab.c"
        break;

    case YYSYMBOL_ntf_short_connective: /* ntf_short_connective  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3202 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_formula: /* tcf_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3208 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_logic_formula: /* tcf_logic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3214 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_quantified_formula: /* tcf_quantified_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3220 "parser.tab.c"
        break;

    case YYSYMBOL_fof_formula: /* fof_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3226 "parser.tab.c"
        break;

    case YYSYMBOL_fof_logic_formula: /* fof_logic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3232 "parser.tab.c"
        break;

    case YYSYMBOL_fof_binary_formula: /* fof_binary_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3238 "parser.tab.c"
        break;

    case YYSYMBOL_fof_binary_nonassoc: /* fof_binary_nonassoc  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3244 "parser.tab.c"
        break;

    case YYSYMBOL_fof_binary_assoc: /* fof_binary_assoc  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3250 "parser.tab.c"
        break;

    case YYSYMBOL_fof_or_formula: /* fof_or_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3256 "parser.tab.c"
        break;

    case YYSYMBOL_fof_and_formula: /* fof_and_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3262 "parser.tab.c"
        break;

    case YYSYMBOL_fof_unary_formula: /* fof_unary_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3268 "parser.tab.c"
        break;

    case YYSYMBOL_fof_infix_unary: /* fof_infix_unary  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3274 "parser.tab.c"
        break;

    case YYSYMBOL_fof_unit_formula: /* fof_unit_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3280 "parser.tab.c"
        break;

    case YYSYMBOL_fof_unitary_formula: /* fof_unitary_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3286 "parser.tab.c"
        break;

    case YYSYMBOL_fof_quantified_formula: /* fof_quantified_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3292 "parser.tab.c"
        break;

    case YYSYMBOL_fof_variable_list: /* fof_variable_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3298 "parser.tab.c"
        break;

    case YYSYMBOL_fof_atomic_formula: /* fof_atomic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3304 "parser.tab.c"
        break;

    case YYSYMBOL_fof_plain_atomic_formula: /* fof_plain_atomic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3310 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_atomic_formula: /* fof_defined_atomic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3316 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_plain_formula: /* fof_defined_plain_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3322 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_infix_formula: /* fof_defined_infix_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3328 "parser.tab.c"
        break;

    case YYSYMBOL_fof_system_atomic_formula: /* fof_system_atomic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3334 "parser.tab.c"
        break;

    case YYSYMBOL_fof_plain_term: /* fof_plain_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3340 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_term: /* fof_defined_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3346 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_atomic_term: /* fof_defined_atomic_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3352 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_plain_term: /* fof_defined_plain_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3358 "parser.tab.c"
        break;

    case YYSYMBOL_fof_system_term: /* fof_system_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3364 "parser.tab.c"
        break;

    case YYSYMBOL_fof_arguments: /* fof_arguments  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3370 "parser.tab.c"
        break;

    case YYSYMBOL_fof_term: /* fof_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3376 "parser.tab.c"
        break;

    case YYSYMBOL_fof_function_term: /* fof_function_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3382 "parser.tab.c"
        break;

    case YYSYMBOL_fof_sequent: /* fof_sequent  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3388 "parser.tab.c"
        break;

    case YYSYMBOL_fof_formula_tuple: /* fof_formula_tuple  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3394 "parser.tab.c"
        break;

    case YYSYMBOL_fof_formula_tuple_list: /* fof_formula_tuple_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3400 "parser.tab.c"
        break;

    case YYSYMBOL_comma_fof_logic_formula_list: /* comma_fof_logic_formula_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3406 "parser.tab.c"
        break;

    case YYSYMBOL_comma_fof_logic_formula: /* comma_fof_logic_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3412 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_formula: /* cnf_formula  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3418 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_disjunction: /* cnf_disjunction  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3424 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_literal: /* cnf_literal  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3430 "parser.tab.c"
        break;

    case YYSYMBOL_thf_quantifier: /* thf_quantifier  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3436 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unary_connective: /* thf_unary_connective  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3442 "parser.tab.c"
        break;

    case YYSYMBOL_th0_quantifier: /* th0_quantifier  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3448 "parser.tab.c"
        break;

    case YYSYMBOL_type_quantifier: /* type_quantifier  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3454 "parser.tab.c"
        break;

    case YYSYMBOL_subtype_sign: /* subtype_sign  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3460 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unary_connective: /* tff_unary_connective  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3466 "parser.tab.c"
        break;

    case YYSYMBOL_tff_quantifier: /* tff_quantifier  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3472 "parser.tab.c"
        break;

    case YYSYMBOL_fof_quantifier: /* fof_quantifier  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3478 "parser.tab.c"
        break;

    case YYSYMBOL_nonassoc_connective: /* nonassoc_connective  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3484 "parser.tab.c"
        break;

    case YYSYMBOL_assoc_connective: /* assoc_connective  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3490 "parser.tab.c"
        break;

    case YYSYMBOL_unary_connective: /* unary_connective  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3496 "parser.tab.c"
        break;

    case YYSYMBOL_gentzen_arrow: /* gentzen_arrow  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3502 "parser.tab.c"
        break;

    case YYSYMBOL_assignment: /* assignment  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3508 "parser.tab.c"
        break;

    case YYSYMBOL_identical: /* identical  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3514 "parser.tab.c"
        break;

    case YYSYMBOL_type_constant: /* type_constant  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3520 "parser.tab.c"
        break;

    case YYSYMBOL_type_functor: /* type_functor  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3526 "parser.tab.c"
        break;

    case YYSYMBOL_defined_type: /* defined_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3532 "parser.tab.c"
        break;

    case YYSYMBOL_atom: /* atom  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3538 "parser.tab.c"
        break;

    case YYSYMBOL_untyped_atom: /* untyped_atom  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3544 "parser.tab.c"
        break;

    case YYSYMBOL_defined_infix_pred: /* defined_infix_pred  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3550 "parser.tab.c"
        break;

    case YYSYMBOL_infix_equality: /* infix_equality  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3556 "parser.tab.c"
        break;

    case YYSYMBOL_infix_inequality: /* infix_inequality  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3562 "parser.tab.c"
        break;

    case YYSYMBOL_constant: /* constant  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3568 "parser.tab.c"
        break;

    case YYSYMBOL_functor: /* functor  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3574 "parser.tab.c"
        break;

    case YYSYMBOL_defined_constant: /* defined_constant  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3580 "parser.tab.c"
        break;

    case YYSYMBOL_defined_functor: /* defined_functor  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3586 "parser.tab.c"
        break;

    case YYSYMBOL_system_constant: /* system_constant  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3592 "parser.tab.c"
        break;

    case YYSYMBOL_system_functor: /* system_functor  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3598 "parser.tab.c"
        break;

    case YYSYMBOL_def_or_sys_constant: /* def_or_sys_constant  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3604 "parser.tab.c"
        break;

    case YYSYMBOL_th1_defined_term: /* th1_defined_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3610 "parser.tab.c"
        break;

    case YYSYMBOL_distinct_object: /* distinct_object  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3616 "parser.tab.c"
        break;

    case YYSYMBOL_defined_term: /* defined_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3622 "parser.tab.c"
        break;

    case YYSYMBOL_upper_word: /* upper_word  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3628 "parser.tab.c"
        break;

    case YYSYMBOL_variable: /* variable  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3634 "parser.tab.c"
        break;

    case YYSYMBOL_source: /* source  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3640 "parser.tab.c"
        break;

    case YYSYMBOL_sources: /* sources  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3646 "parser.tab.c"
        break;

    case YYSYMBOL_dag_source: /* dag_source  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3652 "parser.tab.c"
        break;

    case YYSYMBOL_inference_record: /* inference_record  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3658 "parser.tab.c"
        break;

    case YYSYMBOL_inference_rule: /* inference_rule  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3664 "parser.tab.c"
        break;

    case YYSYMBOL_internal_source: /* internal_source  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3670 "parser.tab.c"
        break;

    case YYSYMBOL_intro_type: /* intro_type  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3676 "parser.tab.c"
        break;

    case YYSYMBOL_external_source: /* external_source  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3682 "parser.tab.c"
        break;

    case YYSYMBOL_file_source: /* file_source  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3688 "parser.tab.c"
        break;

    case YYSYMBOL_file_info: /* file_info  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3694 "parser.tab.c"
        break;

    case YYSYMBOL_theory: /* theory  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3700 "parser.tab.c"
        break;

    case YYSYMBOL_theory_name: /* theory_name  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3706 "parser.tab.c"
        break;

    case YYSYMBOL_creator_source: /* creator_source  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3712 "parser.tab.c"
        break;

    case YYSYMBOL_creator_name: /* creator_name  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3718 "parser.tab.c"
        break;

    case YYSYMBOL_parents: /* parents  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3724 "parser.tab.c"
        break;

    case YYSYMBOL_parent_list: /* parent_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3730 "parser.tab.c"
        break;

    case YYSYMBOL_comma_parent_info_list: /* comma_parent_info_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3736 "parser.tab.c"
        break;

    case YYSYMBOL_comma_parent_info: /* comma_parent_info  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3742 "parser.tab.c"
        break;

    case YYSYMBOL_parent_info: /* parent_info  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3748 "parser.tab.c"
        break;

    case YYSYMBOL_parent_details: /* parent_details  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3754 "parser.tab.c"
        break;

    case YYSYMBOL_optional_info: /* optional_info  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3760 "parser.tab.c"
        break;

    case YYSYMBOL_useful_info: /* useful_info  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3766 "parser.tab.c"
        break;

    case YYSYMBOL_include: /* include  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3772 "parser.tab.c"
        break;

    case YYSYMBOL_include_optionals: /* include_optionals  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3778 "parser.tab.c"
        break;

    case YYSYMBOL_formula_selection: /* formula_selection  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3784 "parser.tab.c"
        break;

    case YYSYMBOL_name_list: /* name_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3790 "parser.tab.c"
        break;

    case YYSYMBOL_space_name: /* space_name  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3796 "parser.tab.c"
        break;

    case YYSYMBOL_general_term: /* general_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3802 "parser.tab.c"
        break;

    case YYSYMBOL_general_data: /* general_data  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3808 "parser.tab.c"
        break;

    case YYSYMBOL_general_function: /* general_function  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3814 "parser.tab.c"
        break;

    case YYSYMBOL_formula_data: /* formula_data  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3820 "parser.tab.c"
        break;

    case YYSYMBOL_general_list: /* general_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3826 "parser.tab.c"
        break;

    case YYSYMBOL_general_terms: /* general_terms  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3832 "parser.tab.c"
        break;

    case YYSYMBOL_comma_general_term_list: /* comma_general_term_list  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3838 "parser.tab.c"
        break;

    case YYSYMBOL_comma_general_term: /* comma_general_term  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3844 "parser.tab.c"
        break;

    case YYSYMBOL_name: /* name  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3850 "parser.tab.c"
        break;

    case YYSYMBOL_lower_word: /* lower_word  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3856 "parser.tab.c"
        break;

    case YYSYMBOL_single_quoted: /* single_quoted  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3862 "parser.tab.c"
        break;

    case YYSYMBOL_back_quoted: /* back_quoted  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3868 "parser.tab.c"
        break;

    case YYSYMBOL_atomic_word: /* atomic_word  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3874 "parser.tab.c"
        break;

    case YYSYMBOL_dollar_word: /* dollar_word  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3880 "parser.tab.c"
        break;

    case YYSYMBOL_dollar_dollar_word: /* dollar_dollar_word  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3886 "parser.tab.c"
        break;

    case YYSYMBOL_atomic_defined_word: /* atomic_defined_word  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3892 "parser.tab.c"
        break;

    case YYSYMBOL_atomic_system_word: /* atomic_system_word  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3898 "parser.tab.c"
        break;

    case YYSYMBOL_integer: /* integer  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3904 "parser.tab.c"
        break;

    case YYSYMBOL_rational: /* rational  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3910 "parser.tab.c"
        break;

    case YYSYMBOL_real: /* real  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3916 "parser.tab.c"
        break;

    case YYSYMBOL_number: /* number  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3922 "parser.tab.c"
        break;

    case YYSYMBOL_file_name: /* file_name  */
#line 442 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3928 "parser.tab.c"
        break;

      default:
        break;
    }
  YY_IGNORE_MAYBE_UNINITIALIZED_END
}






/*----------.
| yyparse.  |
`----------*/

int
yyparse (yyscan_t scanner, TptpParseContext *context)
{
/* Lookahead token kind.  */
int yychar;


/* The semantic value of the lookahead symbol.  */
/* Default value used for initialization, for pacifying older GCCs
   or non-GCC compilers.  */
YY_INITIAL_VALUE (static YYSTYPE yyval_default;)
YYSTYPE yylval YY_INITIAL_VALUE (= yyval_default);

    /* Number of syntax errors so far.  */
    int yynerrs = 0;

    yy_state_fast_t yystate = 0;
    /* Number of tokens to shift before error messages enabled.  */
    int yyerrstatus = 0;

    /* Refer to the stacks through separate pointers, to allow yyoverflow
       to reallocate them elsewhere.  */

    /* Their size.  */
    YYPTRDIFF_T yystacksize = YYINITDEPTH;

    /* The state stack: array, bottom, top.  */
    yy_state_t yyssa[YYINITDEPTH];
    yy_state_t *yyss = yyssa;
    yy_state_t *yyssp = yyss;

    /* The semantic value stack: array, bottom, top.  */
    YYSTYPE yyvsa[YYINITDEPTH];
    YYSTYPE *yyvs = yyvsa;
    YYSTYPE *yyvsp = yyvs;

  int yyn;
  /* The return value of yyparse.  */
  int yyresult;
  /* Lookahead symbol kind.  */
  yysymbol_kind_t yytoken = YYSYMBOL_YYEMPTY;
  /* The variables used to return semantic value and location from the
     action routines.  */
  YYSTYPE yyval;



#define YYPOPSTACK(N)   (yyvsp -= (N), yyssp -= (N))

  /* The number of symbols on the RHS of the reduced rule.
     Keep to zero when no symbol should be popped.  */
  int yylen = 0;

  YYDPRINTF ((stderr, "Starting parse\n"));

  yychar = TOK_YYEMPTY; /* Cause a token to be read.  */

  goto yysetstate;


/*------------------------------------------------------------.
| yynewstate -- push a new state, which is found in yystate.  |
`------------------------------------------------------------*/
yynewstate:
  /* In all cases, when you get here, the value and location stacks
     have just been pushed.  So pushing a state here evens the stacks.  */
  yyssp++;


/*--------------------------------------------------------------------.
| yysetstate -- set current state (the top of the stack) to yystate.  |
`--------------------------------------------------------------------*/
yysetstate:
  YYDPRINTF ((stderr, "Entering state %d\n", yystate));
  YY_ASSERT (0 <= yystate && yystate < YYNSTATES);
  YY_IGNORE_USELESS_CAST_BEGIN
  *yyssp = YY_CAST (yy_state_t, yystate);
  YY_IGNORE_USELESS_CAST_END
  YY_STACK_PRINT (yyss, yyssp);

  if (yyss + yystacksize - 1 <= yyssp)
#if !defined yyoverflow && !defined YYSTACK_RELOCATE
    YYNOMEM;
#else
    {
      /* Get the current used size of the three stacks, in elements.  */
      YYPTRDIFF_T yysize = yyssp - yyss + 1;

# if defined yyoverflow
      {
        /* Give user a chance to reallocate the stack.  Use copies of
           these so that the &'s don't force the real ones into
           memory.  */
        yy_state_t *yyss1 = yyss;
        YYSTYPE *yyvs1 = yyvs;

        /* Each stack pointer address is followed by the size of the
           data in use in that stack, in bytes.  This used to be a
           conditional around just the two extra args, but that might
           be undefined if yyoverflow is a macro.  */
        yyoverflow (YY_("memory exhausted"),
                    &yyss1, yysize * YYSIZEOF (*yyssp),
                    &yyvs1, yysize * YYSIZEOF (*yyvsp),
                    &yystacksize);
        yyss = yyss1;
        yyvs = yyvs1;
      }
# else /* defined YYSTACK_RELOCATE */
      /* Extend the stack our own way.  */
      if (YYMAXDEPTH <= yystacksize)
        YYNOMEM;
      yystacksize *= 2;
      if (YYMAXDEPTH < yystacksize)
        yystacksize = YYMAXDEPTH;

      {
        yy_state_t *yyss1 = yyss;
        union yyalloc *yyptr =
          YY_CAST (union yyalloc *,
                   YYSTACK_ALLOC (YY_CAST (YYSIZE_T, YYSTACK_BYTES (yystacksize))));
        if (! yyptr)
          YYNOMEM;
        YYSTACK_RELOCATE (yyss_alloc, yyss);
        YYSTACK_RELOCATE (yyvs_alloc, yyvs);
#  undef YYSTACK_RELOCATE
        if (yyss1 != yyssa)
          YYSTACK_FREE (yyss1);
      }
# endif

      yyssp = yyss + yysize - 1;
      yyvsp = yyvs + yysize - 1;

      YY_IGNORE_USELESS_CAST_BEGIN
      YYDPRINTF ((stderr, "Stack size increased to %ld\n",
                  YY_CAST (long, yystacksize)));
      YY_IGNORE_USELESS_CAST_END

      if (yyss + yystacksize - 1 <= yyssp)
        YYABORT;
    }
#endif /* !defined yyoverflow && !defined YYSTACK_RELOCATE */


  if (yystate == YYFINAL)
    YYACCEPT;

  goto yybackup;


/*-----------.
| yybackup.  |
`-----------*/
yybackup:
  /* Do appropriate processing given the current state.  Read a
     lookahead token if we need one and don't already have one.  */

  /* First try to decide what to do without reference to lookahead token.  */
  yyn = yypact[yystate];
  if (yypact_value_is_default (yyn))
    goto yydefault;

  /* Not known => get a lookahead token if don't already have one.  */

  /* YYCHAR is either empty, or end-of-input, or a valid lookahead.  */
  if (yychar == TOK_YYEMPTY)
    {
      YYDPRINTF ((stderr, "Reading a token\n"));
      yychar = yylex (&yylval, scanner);
    }

  if (yychar <= TOK_YYEOF)
    {
      yychar = TOK_YYEOF;
      yytoken = YYSYMBOL_YYEOF;
      YYDPRINTF ((stderr, "Now at end of input.\n"));
    }
  else if (yychar == TOK_YYerror)
    {
      /* The scanner already issued an error message, process directly
         to error recovery.  But do not keep the error token as
         lookahead, it is too special and may lead us to an endless
         loop in error recovery. */
      yychar = TOK_YYUNDEF;
      yytoken = YYSYMBOL_YYerror;
      goto yyerrlab1;
    }
  else
    {
      yytoken = YYTRANSLATE (yychar);
      YY_SYMBOL_PRINT ("Next token is", yytoken, &yylval, &yylloc);
    }

  /* If the proper action on seeing token YYTOKEN is to reduce or to
     detect an error, take that action.  */
  yyn += yytoken;
  if (yyn < 0 || YYLAST < yyn || yycheck[yyn] != yytoken)
    goto yydefault;
  yyn = yytable[yyn];
  if (yyn <= 0)
    {
      if (yytable_value_is_error (yyn))
        goto yyerrlab;
      yyn = -yyn;
      goto yyreduce;
    }

  /* Count tokens shifted since error; after three, turn off error
     status.  */
  if (yyerrstatus)
    yyerrstatus--;

  /* Shift the lookahead token.  */
  YY_SYMBOL_PRINT ("Shifting", yytoken, &yylval, &yylloc);
  yystate = yyn;
  YY_IGNORE_MAYBE_UNINITIALIZED_BEGIN
  *++yyvsp = yylval;
  YY_IGNORE_MAYBE_UNINITIALIZED_END

  /* Discard the shifted token.  */
  yychar = TOK_YYEMPTY;
  goto yynewstate;


/*-----------------------------------------------------------.
| yydefault -- do the default action for the current state.  |
`-----------------------------------------------------------*/
yydefault:
  yyn = yydefact[yystate];
  if (yyn == 0)
    goto yyerrlab;
  goto yyreduce;


/*-----------------------------.
| yyreduce -- do a reduction.  |
`-----------------------------*/
yyreduce:
  /* yyn is the number of a rule to reduce with.  */
  yylen = yyr2[yyn];

  /* If YYLEN is nonzero, implement the default value of the action:
     '$$ = $1'.

     Otherwise, the following line sets YYVAL to garbage.
     This behavior is undocumented and Bison
     users should not rely upon it.  Assigning to YYVAL
     unconditionally makes the parser a bit smaller, and it avoids a
     GCC warning that YYVAL may be used uninitialized.  */
  yyval = yyvsp[1-yylen];


  YY_REDUCE_PRINT (yyn);
  switch (yyn)
    {
  case 2: /* start: tptp_file  */
#line 449 "parser.y"
            { context->result = (yyvsp[0].data); }
#line 4204 "parser.tab.c"
    break;

  case 3: /* tptp_file: tptp_input_list  */
#line 453 "parser.y"
                  { (yyval.data) = Tptp_mk_TptpFile_mk(lean_array_to_list((yyvsp[0].data))); }
#line 4210 "parser.tab.c"
    break;

  case 4: /* tptp_input_list: %empty  */
#line 457 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 4216 "parser.tab.c"
    break;

  case 5: /* tptp_input_list: tptp_input_list tptp_input  */
#line 458 "parser.y"
                               { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4222 "parser.tab.c"
    break;

  case 6: /* tptp_input: annotated_formula  */
#line 462 "parser.y"
                    { (yyval.data) = Tptp_mk_TptpInput_annotatedFormula((yyvsp[0].data)); }
#line 4228 "parser.tab.c"
    break;

  case 7: /* tptp_input: include  */
#line 463 "parser.y"
            { (yyval.data) = Tptp_mk_TptpInput_include((yyvsp[0].data)); }
#line 4234 "parser.tab.c"
    break;

  case 8: /* annotated_formula: thf_annotated  */
#line 467 "parser.y"
                { (yyval.data) = Tptp_mk_AnnotatedFormula_thfAnnotated((yyvsp[0].data)); }
#line 4240 "parser.tab.c"
    break;

  case 9: /* annotated_formula: tff_annotated  */
#line 468 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_tffAnnotated((yyvsp[0].data)); }
#line 4246 "parser.tab.c"
    break;

  case 10: /* annotated_formula: tcf_annotated  */
#line 469 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_tcfAnnotated((yyvsp[0].data)); }
#line 4252 "parser.tab.c"
    break;

  case 11: /* annotated_formula: fof_annotated  */
#line 470 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_fofAnnotated((yyvsp[0].data)); }
#line 4258 "parser.tab.c"
    break;

  case 12: /* annotated_formula: cnf_annotated  */
#line 471 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_cnfAnnotated((yyvsp[0].data)); }
#line 4264 "parser.tab.c"
    break;

  case 13: /* annotated_formula: tpi_annotated  */
#line 472 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_tpiAnnotated((yyvsp[0].data)); }
#line 4270 "parser.tab.c"
    break;

  case 14: /* tpi_annotated: "tpi(" name "," formula_role "," tpi_formula annotations ")."  */
#line 476 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TpiAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4276 "parser.tab.c"
    break;

  case 15: /* tpi_formula: fof_formula  */
#line 480 "parser.y"
              { (yyval.data) = Tptp_mk_TpiFormula_mk((yyvsp[0].data)); }
#line 4282 "parser.tab.c"
    break;

  case 16: /* thf_annotated: "thf(" name "," formula_role "," thf_formula annotations ")."  */
#line 484 "parser.y"
                                                                { (yyval.data) = Tptp_mk_ThfAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4288 "parser.tab.c"
    break;

  case 17: /* tff_annotated: "tff(" name "," formula_role "," tff_formula annotations ")."  */
#line 488 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TffAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4294 "parser.tab.c"
    break;

  case 18: /* tcf_annotated: "tcf(" name "," formula_role "," tcf_formula annotations ")."  */
#line 492 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TcfAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4300 "parser.tab.c"
    break;

  case 19: /* fof_annotated: "fof(" name "," formula_role "," fof_formula annotations ")."  */
#line 496 "parser.y"
                                                                { (yyval.data) = Tptp_mk_FofAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4306 "parser.tab.c"
    break;

  case 20: /* cnf_annotated: "cnf(" name "," formula_role "," cnf_formula annotations ")."  */
#line 500 "parser.y"
                                                                { (yyval.data) = Tptp_mk_CnfAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4312 "parser.tab.c"
    break;

  case 21: /* annotations: "," source optional_info  */
#line 504 "parser.y"
                           { (yyval.data) = Tptp_mk_Annotations_sourceOptionalInfo((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4318 "parser.tab.c"
    break;

  case 22: /* annotations: %empty  */
#line 505 "parser.y"
           { (yyval.data) = Tptp_mk_Annotations_nothing; }
#line 4324 "parser.tab.c"
    break;

  case 23: /* formula_role: lower_word  */
#line 509 "parser.y"
             { (yyval.data) = Tptp_mk_FormulaRole_lowerWord((yyvsp[0].data)); }
#line 4330 "parser.tab.c"
    break;

  case 24: /* formula_role: lower_word "-" general_term  */
#line 510 "parser.y"
                                { (yyval.data) = Tptp_mk_FormulaRole_lowerWordGeneralTerm((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4336 "parser.tab.c"
    break;

  case 25: /* thf_formula: thf_logic_formula  */
#line 514 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfFormula_thfLogicFormula((yyvsp[0].data)); }
#line 4342 "parser.tab.c"
    break;

  case 26: /* thf_formula: thf_atom_typing  */
#line 515 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfFormula_thfAtomTyping((yyvsp[0].data)); }
#line 4348 "parser.tab.c"
    break;

  case 27: /* thf_formula: thf_subtype  */
#line 516 "parser.y"
                { (yyval.data) = Tptp_mk_ThfFormula_thfSubtype((yyvsp[0].data)); }
#line 4354 "parser.tab.c"
    break;

  case 28: /* thf_logic_formula: thf_unitary_formula  */
#line 520 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfLogicFormula_thfUnitaryFormula((yyvsp[0].data)); }
#line 4360 "parser.tab.c"
    break;

  case 29: /* thf_logic_formula: thf_unary_formula  */
#line 521 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfLogicFormula_thfUnaryFormula((yyvsp[0].data)); }
#line 4366 "parser.tab.c"
    break;

  case 30: /* thf_logic_formula: thf_binary_formula  */
#line 522 "parser.y"
                       { (yyval.data) = Tptp_mk_ThfLogicFormula_thfBinaryFormula((yyvsp[0].data)); }
#line 4372 "parser.tab.c"
    break;

  case 31: /* thf_logic_formula: thf_defined_infix  */
#line 523 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfLogicFormula_thfDefinedInfix((yyvsp[0].data)); }
#line 4378 "parser.tab.c"
    break;

  case 32: /* thf_logic_formula: thf_definition  */
#line 524 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfLogicFormula_thfDefinition((yyvsp[0].data)); }
#line 4384 "parser.tab.c"
    break;

  case 33: /* thf_logic_formula: thf_sequent  */
#line 525 "parser.y"
                { (yyval.data) = Tptp_mk_ThfLogicFormula_thfSequent((yyvsp[0].data)); }
#line 4390 "parser.tab.c"
    break;

  case 34: /* thf_binary_formula: thf_binary_nonassoc  */
#line 529 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfBinaryFormula_thfBinaryNonassoc((yyvsp[0].data)); }
#line 4396 "parser.tab.c"
    break;

  case 35: /* thf_binary_formula: thf_binary_assoc  */
#line 530 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfBinaryFormula_thfBinaryAssoc((yyvsp[0].data)); }
#line 4402 "parser.tab.c"
    break;

  case 36: /* thf_binary_formula: thf_binary_type  */
#line 531 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfBinaryFormula_thfBinaryType((yyvsp[0].data)); }
#line 4408 "parser.tab.c"
    break;

  case 37: /* thf_binary_nonassoc: thf_unit_formula nonassoc_connective thf_unit_formula  */
#line 535 "parser.y"
                                                        { (yyval.data) = Tptp_mk_ThfBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4414 "parser.tab.c"
    break;

  case 38: /* thf_binary_assoc: thf_or_formula  */
#line 539 "parser.y"
                 { (yyval.data) = Tptp_mk_ThfBinaryAssoc_thfOrFormula((yyvsp[0].data)); }
#line 4420 "parser.tab.c"
    break;

  case 39: /* thf_binary_assoc: thf_and_formula  */
#line 540 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfBinaryAssoc_thfAndFormula((yyvsp[0].data)); }
#line 4426 "parser.tab.c"
    break;

  case 40: /* thf_binary_assoc: thf_apply_formula  */
#line 541 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfBinaryAssoc_thfApplyFormula((yyvsp[0].data)); }
#line 4432 "parser.tab.c"
    break;

  case 41: /* thf_or_formula: thf_unit_formula "|" thf_unit_formula  */
#line 545 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfOrFormula_thfUnitFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4438 "parser.tab.c"
    break;

  case 42: /* thf_or_formula: thf_or_formula "|" thf_unit_formula  */
#line 546 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfOrFormula_thfOrFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4444 "parser.tab.c"
    break;

  case 43: /* thf_and_formula: thf_unit_formula "&" thf_unit_formula  */
#line 550 "parser.y"
                                        { (yyval.data) = Tptp_mk_ThfAndFormula_thfUnitFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4450 "parser.tab.c"
    break;

  case 44: /* thf_and_formula: thf_and_formula "&" thf_unit_formula  */
#line 551 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfAndFormula_thfAndFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4456 "parser.tab.c"
    break;

  case 45: /* thf_apply_formula: infix_equality "@" thf_unit_formula  */
#line 557 "parser.y"
                                      {
    lean_object *head = Tptp_mk_ThfUnitFormula_thfUnitaryFormula(
      Tptp_mk_ThfUnitaryFormula_thfAtomicFormula(
        Tptp_mk_ThfAtomicFormula_thfDefinedAtomic(
          Tptp_mk_ThfDefinedAtomic_thfConnTerm(
            Tptp_mk_ThfConnTerm_infixEquality((yyvsp[-2].data))))));
    (yyval.data) = Tptp_mk_ThfApplyFormula_thfUnitFormulaThfUnitFormula(head, (yyvsp[0].data));
  }
#line 4469 "parser.tab.c"
    break;

  case 46: /* thf_apply_formula: thf_unit_formula "@" thf_unit_formula  */
#line 565 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfApplyFormula_thfUnitFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4475 "parser.tab.c"
    break;

  case 47: /* thf_apply_formula: thf_apply_formula "@" thf_unit_formula  */
#line 566 "parser.y"
                                           { (yyval.data) = Tptp_mk_ThfApplyFormula_thfApplyFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4481 "parser.tab.c"
    break;

  case 48: /* thf_unit_formula: thf_unitary_formula  */
#line 570 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitFormula_thfUnitaryFormula((yyvsp[0].data)); }
#line 4487 "parser.tab.c"
    break;

  case 49: /* thf_unit_formula: thf_unary_formula  */
#line 571 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitFormula_thfUnaryFormula((yyvsp[0].data)); }
#line 4493 "parser.tab.c"
    break;

  case 50: /* thf_unit_formula: thf_defined_infix  */
#line 572 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitFormula_thfDefinedInfix((yyvsp[0].data)); }
#line 4499 "parser.tab.c"
    break;

  case 51: /* thf_preunit_formula: thf_defined_infix  */
#line 577 "parser.y"
                    {
    (yyval.data) = Tptp_mk_ThfPreunitFormula_thfUnitaryFormula(
      Tptp_mk_ThfUnitaryFormula_thfLogicFormula(
        Tptp_mk_ThfLogicFormula_thfDefinedInfix((yyvsp[0].data))));
  }
#line 4509 "parser.tab.c"
    break;

  case 52: /* thf_preunit_formula: thf_infix_unary  */
#line 582 "parser.y"
                    {
    (yyval.data) = Tptp_mk_ThfPreunitFormula_thfUnitaryFormula(
      Tptp_mk_ThfUnitaryFormula_thfLogicFormula(
        Tptp_mk_ThfLogicFormula_thfUnaryFormula(
          Tptp_mk_ThfUnaryFormula_thfInfixUnary((yyvsp[0].data)))));
  }
#line 4520 "parser.tab.c"
    break;

  case 53: /* thf_preunit_formula: thf_unitary_formula  */
#line 588 "parser.y"
                        { (yyval.data) = Tptp_mk_ThfPreunitFormula_thfUnitaryFormula((yyvsp[0].data)); }
#line 4526 "parser.tab.c"
    break;

  case 54: /* thf_preunit_formula: thf_prefix_unary  */
#line 589 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfPreunitFormula_thfPrefixUnary((yyvsp[0].data)); }
#line 4532 "parser.tab.c"
    break;

  case 55: /* thf_unitary_formula: thf_quantified_formula  */
#line 593 "parser.y"
                         { (yyval.data) = Tptp_mk_ThfUnitaryFormula_thfQuantifiedFormula((yyvsp[0].data)); }
#line 4538 "parser.tab.c"
    break;

  case 56: /* thf_unitary_formula: thf_atomic_formula  */
#line 594 "parser.y"
                       { (yyval.data) = Tptp_mk_ThfUnitaryFormula_thfAtomicFormula((yyvsp[0].data)); }
#line 4544 "parser.tab.c"
    break;

  case 57: /* thf_unitary_formula: variable  */
#line 595 "parser.y"
             { (yyval.data) = Tptp_mk_ThfUnitaryFormula_variable((yyvsp[0].data)); }
#line 4550 "parser.tab.c"
    break;

  case 58: /* thf_unitary_formula: "(" thf_logic_formula ")"  */
#line 596 "parser.y"
                              { (yyval.data) = Tptp_mk_ThfUnitaryFormula_thfLogicFormula((yyvsp[-1].data)); }
#line 4556 "parser.tab.c"
    break;

  case 59: /* thf_quantified_formula: thf_quantification thf_unit_formula  */
#line 600 "parser.y"
                                      { (yyval.data) = Tptp_mk_ThfQuantifiedFormula_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4562 "parser.tab.c"
    break;

  case 60: /* thf_quantification: thf_quantifier "[" thf_variable_list "]" ":"  */
#line 604 "parser.y"
                                               { (yyval.data) = Tptp_mk_ThfQuantification_mk((yyvsp[-4].data), (yyvsp[-2].data)); }
#line 4568 "parser.tab.c"
    break;

  case 61: /* thf_variable_list: thf_typed_variable  */
#line 608 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfVariableList_thfTypedVariable((yyvsp[0].data)); }
#line 4574 "parser.tab.c"
    break;

  case 62: /* thf_variable_list: thf_typed_variable "," thf_variable_list  */
#line 609 "parser.y"
                                             { (yyval.data) = Tptp_mk_ThfVariableList_thfTypedVariableThfVariableList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4580 "parser.tab.c"
    break;

  case 63: /* thf_typed_variable: variable ":" thf_top_level_type  */
#line 613 "parser.y"
                                  { (yyval.data) = Tptp_mk_ThfTypedVariable_mk((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4586 "parser.tab.c"
    break;

  case 64: /* thf_unary_formula: thf_prefix_unary  */
#line 617 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfUnaryFormula_thfPrefixUnary((yyvsp[0].data)); }
#line 4592 "parser.tab.c"
    break;

  case 65: /* thf_unary_formula: thf_infix_unary  */
#line 618 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfUnaryFormula_thfInfixUnary((yyvsp[0].data)); }
#line 4598 "parser.tab.c"
    break;

  case 66: /* thf_prefix_unary: thf_unary_connective thf_preunit_formula  */
#line 622 "parser.y"
                                           { (yyval.data) = Tptp_mk_ThfPrefixUnary_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4604 "parser.tab.c"
    break;

  case 67: /* thf_infix_unary: thf_unitary_term infix_inequality thf_unitary_term  */
#line 626 "parser.y"
                                                     { (yyval.data) = Tptp_mk_ThfInfixUnary_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4610 "parser.tab.c"
    break;

  case 68: /* thf_atomic_formula: thf_plain_atomic  */
#line 630 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfPlainAtomic((yyvsp[0].data)); }
#line 4616 "parser.tab.c"
    break;

  case 69: /* thf_atomic_formula: thf_defined_atomic  */
#line 631 "parser.y"
                       { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfDefinedAtomic((yyvsp[0].data)); }
#line 4622 "parser.tab.c"
    break;

  case 70: /* thf_atomic_formula: thf_system_atomic  */
#line 632 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfSystemAtomic((yyvsp[0].data)); }
#line 4628 "parser.tab.c"
    break;

  case 71: /* thf_atomic_formula: thf_fof_function  */
#line 633 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfFofFunction((yyvsp[0].data)); }
#line 4634 "parser.tab.c"
    break;

  case 72: /* thf_plain_atomic: constant  */
#line 637 "parser.y"
           { (yyval.data) = Tptp_mk_ThfPlainAtomic_constant((yyvsp[0].data)); }
#line 4640 "parser.tab.c"
    break;

  case 73: /* thf_plain_atomic: thf_tuple  */
#line 638 "parser.y"
              { (yyval.data) = Tptp_mk_ThfPlainAtomic_thfTuple((yyvsp[0].data)); }
#line 4646 "parser.tab.c"
    break;

  case 74: /* thf_defined_atomic: defined_constant  */
#line 642 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfDefinedAtomic_definedConstant((yyvsp[0].data)); }
#line 4652 "parser.tab.c"
    break;

  case 75: /* thf_defined_atomic: thf_defined_term  */
#line 643 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfDefinedAtomic_thfDefinedTerm((yyvsp[0].data)); }
#line 4658 "parser.tab.c"
    break;

  case 76: /* thf_defined_atomic: "(" thf_conn_term ")"  */
#line 644 "parser.y"
                          { (yyval.data) = Tptp_mk_ThfDefinedAtomic_thfConnTerm((yyvsp[-1].data)); }
#line 4664 "parser.tab.c"
    break;

  case 77: /* thf_defined_atomic: nhf_long_connective  */
#line 645 "parser.y"
                        { (yyval.data) = Tptp_mk_ThfDefinedAtomic_nhfLongConnective((yyvsp[0].data)); }
#line 4670 "parser.tab.c"
    break;

  case 78: /* thf_defined_atomic: thf_let  */
#line 646 "parser.y"
            { (yyval.data) = Tptp_mk_ThfDefinedAtomic_thfLet((yyvsp[0].data)); }
#line 4676 "parser.tab.c"
    break;

  case 79: /* thf_defined_term: defined_term  */
#line 650 "parser.y"
               { (yyval.data) = Tptp_mk_ThfDefinedTerm_definedTerm((yyvsp[0].data)); }
#line 4682 "parser.tab.c"
    break;

  case 80: /* thf_defined_term: th1_defined_term  */
#line 651 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfDefinedTerm_th1DefinedTerm((yyvsp[0].data)); }
#line 4688 "parser.tab.c"
    break;

  case 81: /* thf_defined_infix: thf_unitary_term defined_infix_pred thf_unitary_term  */
#line 655 "parser.y"
                                                       { (yyval.data) = Tptp_mk_ThfDefinedInfix_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4694 "parser.tab.c"
    break;

  case 82: /* thf_system_atomic: system_constant  */
#line 659 "parser.y"
                  { (yyval.data) = Tptp_mk_ThfSystemAtomic_mk((yyvsp[0].data)); }
#line 4700 "parser.tab.c"
    break;

  case 83: /* thf_let: "$let(" thf_let_types "," thf_let_defns "," thf_logic_formula ")"  */
#line 663 "parser.y"
                                                                    { (yyval.data) = Tptp_mk_ThfLet_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4706 "parser.tab.c"
    break;

  case 84: /* thf_let_types: thf_atom_typing  */
#line 667 "parser.y"
                  { (yyval.data) = Tptp_mk_ThfLetTypes_thfAtomTyping((yyvsp[0].data)); }
#line 4712 "parser.tab.c"
    break;

  case 85: /* thf_let_types: "[" thf_atom_typing_list "]"  */
#line 668 "parser.y"
                                 { (yyval.data) = Tptp_mk_ThfLetTypes_thfAtomTypingList((yyvsp[-1].data)); }
#line 4718 "parser.tab.c"
    break;

  case 86: /* thf_atom_typing_list: thf_atom_typing  */
#line 672 "parser.y"
                  { (yyval.data) = Tptp_mk_ThfAtomTypingList_thfAtomTyping((yyvsp[0].data)); }
#line 4724 "parser.tab.c"
    break;

  case 87: /* thf_atom_typing_list: thf_atom_typing "," thf_atom_typing_list  */
#line 673 "parser.y"
                                             { (yyval.data) = Tptp_mk_ThfAtomTypingList_thfAtomTypingThfAtomTypingList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4730 "parser.tab.c"
    break;

  case 88: /* thf_let_defns: thf_let_defn  */
#line 677 "parser.y"
               { (yyval.data) = Tptp_mk_ThfLetDefns_thfLetDefn((yyvsp[0].data)); }
#line 4736 "parser.tab.c"
    break;

  case 89: /* thf_let_defns: "[" thf_let_defn_list "]"  */
#line 678 "parser.y"
                              { (yyval.data) = Tptp_mk_ThfLetDefns_thfLetDefnList((yyvsp[-1].data)); }
#line 4742 "parser.tab.c"
    break;

  case 90: /* thf_let_defn: thf_logic_formula assignment thf_logic_formula  */
#line 682 "parser.y"
                                                 { (yyval.data) = Tptp_mk_ThfLetDefn_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4748 "parser.tab.c"
    break;

  case 91: /* thf_let_defn_list: thf_let_defn  */
#line 686 "parser.y"
               { (yyval.data) = Tptp_mk_ThfLetDefnList_thfLetDefn((yyvsp[0].data)); }
#line 4754 "parser.tab.c"
    break;

  case 92: /* thf_let_defn_list: thf_let_defn "," thf_let_defn_list  */
#line 687 "parser.y"
                                       { (yyval.data) = Tptp_mk_ThfLetDefnList_thfLetDefnThfLetDefnList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4760 "parser.tab.c"
    break;

  case 93: /* thf_unitary_term: thf_atomic_formula  */
#line 691 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfUnitaryTerm_thfAtomicFormula((yyvsp[0].data)); }
#line 4766 "parser.tab.c"
    break;

  case 94: /* thf_unitary_term: variable  */
#line 692 "parser.y"
             { (yyval.data) = Tptp_mk_ThfUnitaryTerm_variable((yyvsp[0].data)); }
#line 4772 "parser.tab.c"
    break;

  case 95: /* thf_unitary_term: "(" thf_logic_formula ")"  */
#line 693 "parser.y"
                              { (yyval.data) = Tptp_mk_ThfUnitaryTerm_thfLogicFormula((yyvsp[-1].data)); }
#line 4778 "parser.tab.c"
    break;

  case 96: /* thf_conn_term: nonassoc_connective  */
#line 697 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfConnTerm_nonassocConnective((yyvsp[0].data)); }
#line 4784 "parser.tab.c"
    break;

  case 97: /* thf_conn_term: assoc_connective  */
#line 698 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfConnTerm_assocConnective((yyvsp[0].data)); }
#line 4790 "parser.tab.c"
    break;

  case 98: /* thf_conn_term: infix_equality  */
#line 699 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfConnTerm_infixEquality((yyvsp[0].data)); }
#line 4796 "parser.tab.c"
    break;

  case 99: /* thf_conn_term: infix_inequality  */
#line 700 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfConnTerm_infixInequality((yyvsp[0].data)); }
#line 4802 "parser.tab.c"
    break;

  case 100: /* thf_conn_term: thf_unary_connective  */
#line 701 "parser.y"
                         { (yyval.data) = Tptp_mk_ThfConnTerm_thfUnaryConnective((yyvsp[0].data)); }
#line 4808 "parser.tab.c"
    break;

  case 101: /* thf_tuple: "[]"  */
#line 705 "parser.y"
       { (yyval.data) = Tptp_mk_ThfTuple_empty; }
#line 4814 "parser.tab.c"
    break;

  case 102: /* thf_tuple: "[" thf_formula_list "]"  */
#line 706 "parser.y"
                             { (yyval.data) = Tptp_mk_ThfTuple_thfFormulaList((yyvsp[-1].data)); }
#line 4820 "parser.tab.c"
    break;

  case 103: /* thf_fof_function: functor "(" thf_arguments ")"  */
#line 710 "parser.y"
                                { (yyval.data) = Tptp_mk_ThfFofFunction_functorThfArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4826 "parser.tab.c"
    break;

  case 104: /* thf_fof_function: defined_functor "(" thf_arguments ")"  */
#line 711 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfFofFunction_definedFunctorThfArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4832 "parser.tab.c"
    break;

  case 105: /* thf_fof_function: system_functor "(" thf_arguments ")"  */
#line 712 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfFofFunction_systemFunctorThfArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4838 "parser.tab.c"
    break;

  case 106: /* thf_arguments: thf_formula_list  */
#line 716 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfArguments_mk((yyvsp[0].data)); }
#line 4844 "parser.tab.c"
    break;

  case 107: /* thf_formula_list: thf_logic_formula comma_thf_logic_formula_list  */
#line 720 "parser.y"
                                                 { (yyval.data) = Tptp_mk_ThfFormulaList_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 4850 "parser.tab.c"
    break;

  case 108: /* comma_thf_logic_formula_list: %empty  */
#line 724 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 4856 "parser.tab.c"
    break;

  case 109: /* comma_thf_logic_formula_list: comma_thf_logic_formula_list comma_thf_logic_formula  */
#line 725 "parser.y"
                                                         { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4862 "parser.tab.c"
    break;

  case 110: /* comma_thf_logic_formula: "," thf_logic_formula  */
#line 729 "parser.y"
                        { (yyval.data) = Tptp_mk_CommaThfLogicFormula_mk((yyvsp[0].data)); }
#line 4868 "parser.tab.c"
    break;

  case 111: /* thf_atom_typing: untyped_atom ":" thf_top_level_type  */
#line 733 "parser.y"
                                      { (yyval.data) = Tptp_mk_ThfAtomTyping_untypedAtomThfTopLevelType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4874 "parser.tab.c"
    break;

  case 112: /* thf_atom_typing: "(" thf_atom_typing ")"  */
#line 734 "parser.y"
                            { (yyval.data) = Tptp_mk_ThfAtomTyping_thfAtomTyping((yyvsp[-1].data)); }
#line 4880 "parser.tab.c"
    break;

  case 113: /* thf_top_level_type: thf_unitary_type  */
#line 738 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfTopLevelType_thfUnitaryType((yyvsp[0].data)); }
#line 4886 "parser.tab.c"
    break;

  case 114: /* thf_top_level_type: thf_mapping_type  */
#line 739 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfTopLevelType_thfMappingType((yyvsp[0].data)); }
#line 4892 "parser.tab.c"
    break;

  case 115: /* thf_top_level_type: thf_apply_type  */
#line 740 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfTopLevelType_thfApplyType((yyvsp[0].data)); }
#line 4898 "parser.tab.c"
    break;

  case 116: /* thf_unitary_type: thf_unitary_formula  */
#line 744 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitaryType_mk((yyvsp[0].data)); }
#line 4904 "parser.tab.c"
    break;

  case 117: /* thf_apply_type: thf_apply_formula  */
#line 748 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfApplyType_mk((yyvsp[0].data)); }
#line 4910 "parser.tab.c"
    break;

  case 118: /* thf_binary_type: thf_mapping_type  */
#line 752 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfBinaryType_thfMappingType((yyvsp[0].data)); }
#line 4916 "parser.tab.c"
    break;

  case 119: /* thf_binary_type: thf_xprod_type  */
#line 753 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfBinaryType_thfXprodType((yyvsp[0].data)); }
#line 4922 "parser.tab.c"
    break;

  case 120: /* thf_binary_type: thf_union_type  */
#line 754 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfBinaryType_thfUnionType((yyvsp[0].data)); }
#line 4928 "parser.tab.c"
    break;

  case 121: /* thf_mapping_type: thf_unitary_type ">" thf_unitary_type  */
#line 758 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfMappingType_thfUnitaryTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4934 "parser.tab.c"
    break;

  case 122: /* thf_mapping_type: thf_unitary_type ">" thf_mapping_type  */
#line 759 "parser.y"
                                            { (yyval.data) = Tptp_mk_ThfMappingType_thfUnitaryTypeThfMappingType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4940 "parser.tab.c"
    break;

  case 123: /* thf_xprod_type: thf_unitary_type "*" thf_unitary_type  */
#line 763 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfXprodType_thfUnitaryTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4946 "parser.tab.c"
    break;

  case 124: /* thf_xprod_type: thf_xprod_type "*" thf_unitary_type  */
#line 764 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfXprodType_thfXprodTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4952 "parser.tab.c"
    break;

  case 125: /* thf_union_type: thf_unitary_type "+" thf_unitary_type  */
#line 768 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfUnionType_thfUnitaryTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4958 "parser.tab.c"
    break;

  case 126: /* thf_union_type: thf_union_type "+" thf_unitary_type  */
#line 769 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfUnionType_thfUnionTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4964 "parser.tab.c"
    break;

  case 127: /* thf_subtype: untyped_atom subtype_sign atom  */
#line 773 "parser.y"
                                 { (yyval.data) = Tptp_mk_ThfSubtype_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4970 "parser.tab.c"
    break;

  case 128: /* thf_definition: thf_atomic_formula identical thf_logic_formula  */
#line 777 "parser.y"
                                                 { (yyval.data) = Tptp_mk_ThfDefinition_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4976 "parser.tab.c"
    break;

  case 129: /* thf_sequent: thf_tuple gentzen_arrow thf_tuple  */
#line 781 "parser.y"
                                    { (yyval.data) = Tptp_mk_ThfSequent_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4982 "parser.tab.c"
    break;

  case 130: /* tff_formula: tff_logic_formula  */
#line 785 "parser.y"
                    { (yyval.data) = Tptp_mk_TffFormula_tffLogicFormula((yyvsp[0].data)); }
#line 4988 "parser.tab.c"
    break;

  case 131: /* tff_formula: tff_atom_typing  */
#line 786 "parser.y"
                    { (yyval.data) = Tptp_mk_TffFormula_tffAtomTyping((yyvsp[0].data)); }
#line 4994 "parser.tab.c"
    break;

  case 132: /* tff_formula: tff_subtype  */
#line 787 "parser.y"
                { (yyval.data) = Tptp_mk_TffFormula_tffSubtype((yyvsp[0].data)); }
#line 5000 "parser.tab.c"
    break;

  case 133: /* tff_logic_formula: tff_unitary_formula  */
#line 791 "parser.y"
                      { (yyval.data) = Tptp_mk_TffLogicFormula_tffUnitaryFormula((yyvsp[0].data)); }
#line 5006 "parser.tab.c"
    break;

  case 134: /* tff_logic_formula: tff_unary_formula  */
#line 792 "parser.y"
                      { (yyval.data) = Tptp_mk_TffLogicFormula_tffUnaryFormula((yyvsp[0].data)); }
#line 5012 "parser.tab.c"
    break;

  case 135: /* tff_logic_formula: tff_binary_formula  */
#line 793 "parser.y"
                       { (yyval.data) = Tptp_mk_TffLogicFormula_tffBinaryFormula((yyvsp[0].data)); }
#line 5018 "parser.tab.c"
    break;

  case 136: /* tff_logic_formula: tff_defined_infix  */
#line 794 "parser.y"
                      { (yyval.data) = Tptp_mk_TffLogicFormula_tffDefinedInfix((yyvsp[0].data)); }
#line 5024 "parser.tab.c"
    break;

  case 137: /* tff_logic_formula: txf_definition  */
#line 795 "parser.y"
                   { (yyval.data) = Tptp_mk_TffLogicFormula_txfDefinition((yyvsp[0].data)); }
#line 5030 "parser.tab.c"
    break;

  case 138: /* tff_logic_formula: txf_sequent  */
#line 796 "parser.y"
                { (yyval.data) = Tptp_mk_TffLogicFormula_txfSequent((yyvsp[0].data)); }
#line 5036 "parser.tab.c"
    break;

  case 139: /* tff_binary_formula: tff_binary_nonassoc  */
#line 800 "parser.y"
                      { (yyval.data) = Tptp_mk_TffBinaryFormula_tffBinaryNonassoc((yyvsp[0].data)); }
#line 5042 "parser.tab.c"
    break;

  case 140: /* tff_binary_formula: tff_binary_assoc  */
#line 801 "parser.y"
                     { (yyval.data) = Tptp_mk_TffBinaryFormula_tffBinaryAssoc((yyvsp[0].data)); }
#line 5048 "parser.tab.c"
    break;

  case 141: /* tff_binary_nonassoc: tff_unit_formula nonassoc_connective tff_unit_formula  */
#line 805 "parser.y"
                                                        { (yyval.data) = Tptp_mk_TffBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5054 "parser.tab.c"
    break;

  case 142: /* tff_binary_assoc: tff_or_formula  */
#line 809 "parser.y"
                 { (yyval.data) = Tptp_mk_TffBinaryAssoc_tffOrFormula((yyvsp[0].data)); }
#line 5060 "parser.tab.c"
    break;

  case 143: /* tff_binary_assoc: tff_and_formula  */
#line 810 "parser.y"
                    { (yyval.data) = Tptp_mk_TffBinaryAssoc_tffAndFormula((yyvsp[0].data)); }
#line 5066 "parser.tab.c"
    break;

  case 144: /* tff_or_formula: tff_unit_formula "|" tff_unit_formula  */
#line 814 "parser.y"
                                          { (yyval.data) = Tptp_mk_TffOrFormula_tffUnitFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5072 "parser.tab.c"
    break;

  case 145: /* tff_or_formula: tff_or_formula "|" tff_unit_formula  */
#line 815 "parser.y"
                                          { (yyval.data) = Tptp_mk_TffOrFormula_tffOrFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5078 "parser.tab.c"
    break;

  case 146: /* tff_and_formula: tff_unit_formula "&" tff_unit_formula  */
#line 819 "parser.y"
                                        { (yyval.data) = Tptp_mk_TffAndFormula_tffUnitFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5084 "parser.tab.c"
    break;

  case 147: /* tff_and_formula: tff_and_formula "&" tff_unit_formula  */
#line 820 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffAndFormula_tffAndFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5090 "parser.tab.c"
    break;

  case 148: /* tff_unit_formula: tff_unitary_formula  */
#line 824 "parser.y"
                      { (yyval.data) = Tptp_mk_TffUnitFormula_tffUnitaryFormula((yyvsp[0].data)); }
#line 5096 "parser.tab.c"
    break;

  case 149: /* tff_unit_formula: tff_unary_formula  */
#line 825 "parser.y"
                      { (yyval.data) = Tptp_mk_TffUnitFormula_tffUnaryFormula((yyvsp[0].data)); }
#line 5102 "parser.tab.c"
    break;

  case 150: /* tff_unit_formula: tff_defined_infix  */
#line 826 "parser.y"
                      { (yyval.data) = Tptp_mk_TffUnitFormula_tffDefinedInfix((yyvsp[0].data)); }
#line 5108 "parser.tab.c"
    break;

  case 151: /* tff_preunit_formula: tff_defined_infix  */
#line 831 "parser.y"
                    {
    (yyval.data) = Tptp_mk_TffPreunitFormula_tffUnitaryFormula(
      Tptp_mk_TffUnitaryFormula_tffLogicFormula(
        Tptp_mk_TffLogicFormula_tffDefinedInfix((yyvsp[0].data))));
  }
#line 5118 "parser.tab.c"
    break;

  case 152: /* tff_preunit_formula: tff_infix_unary  */
#line 836 "parser.y"
                    {
    (yyval.data) = Tptp_mk_TffPreunitFormula_tffUnitaryFormula(
      Tptp_mk_TffUnitaryFormula_tffLogicFormula(
        Tptp_mk_TffLogicFormula_tffUnaryFormula(
          Tptp_mk_TffUnaryFormula_tffInfixUnary((yyvsp[0].data)))));
  }
#line 5129 "parser.tab.c"
    break;

  case 153: /* tff_preunit_formula: tff_unitary_formula  */
#line 842 "parser.y"
                        { (yyval.data) = Tptp_mk_TffPreunitFormula_tffUnitaryFormula((yyvsp[0].data)); }
#line 5135 "parser.tab.c"
    break;

  case 154: /* tff_preunit_formula: tff_prefix_unary  */
#line 843 "parser.y"
                     { (yyval.data) = Tptp_mk_TffPreunitFormula_tffPrefixUnary((yyvsp[0].data)); }
#line 5141 "parser.tab.c"
    break;

  case 155: /* tff_unitary_formula: tff_quantified_formula  */
#line 847 "parser.y"
                         { (yyval.data) = Tptp_mk_TffUnitaryFormula_tffQuantifiedFormula((yyvsp[0].data)); }
#line 5147 "parser.tab.c"
    break;

  case 156: /* tff_unitary_formula: tff_atomic_formula  */
#line 848 "parser.y"
                       { (yyval.data) = Tptp_mk_TffUnitaryFormula_tffAtomicFormula((yyvsp[0].data)); }
#line 5153 "parser.tab.c"
    break;

  case 157: /* tff_unitary_formula: txf_unitary_formula  */
#line 849 "parser.y"
                        { (yyval.data) = Tptp_mk_TffUnitaryFormula_txfUnitaryFormula((yyvsp[0].data)); }
#line 5159 "parser.tab.c"
    break;

  case 158: /* tff_unitary_formula: "(" tff_logic_formula ")"  */
#line 850 "parser.y"
                              { (yyval.data) = Tptp_mk_TffUnitaryFormula_tffLogicFormula((yyvsp[-1].data)); }
#line 5165 "parser.tab.c"
    break;

  case 159: /* txf_unitary_formula: variable  */
#line 854 "parser.y"
           { (yyval.data) = Tptp_mk_TxfUnitaryFormula_mk((yyvsp[0].data)); }
#line 5171 "parser.tab.c"
    break;

  case 160: /* tff_quantified_formula: tff_quantifier "[" tff_variable_list "]" ":" tff_unit_formula  */
#line 858 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TffQuantifiedFormula_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[0].data)); }
#line 5177 "parser.tab.c"
    break;

  case 161: /* tff_variable_list: tff_variable  */
#line 862 "parser.y"
               { (yyval.data) = Tptp_mk_TffVariableList_tffVariable((yyvsp[0].data)); }
#line 5183 "parser.tab.c"
    break;

  case 162: /* tff_variable_list: tff_variable "," tff_variable_list  */
#line 863 "parser.y"
                                       { (yyval.data) = Tptp_mk_TffVariableList_tffVariableTffVariableList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5189 "parser.tab.c"
    break;

  case 163: /* tff_variable: tff_typed_variable  */
#line 867 "parser.y"
                     { (yyval.data) = Tptp_mk_TffVariable_tffTypedVariable((yyvsp[0].data)); }
#line 5195 "parser.tab.c"
    break;

  case 164: /* tff_variable: variable  */
#line 868 "parser.y"
             { (yyval.data) = Tptp_mk_TffVariable_variable((yyvsp[0].data)); }
#line 5201 "parser.tab.c"
    break;

  case 165: /* tff_typed_variable: variable ":" tff_atomic_type  */
#line 872 "parser.y"
                               { (yyval.data) = Tptp_mk_TffTypedVariable_mk((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5207 "parser.tab.c"
    break;

  case 166: /* tff_unary_formula: tff_prefix_unary  */
#line 876 "parser.y"
                   { (yyval.data) = Tptp_mk_TffUnaryFormula_tffPrefixUnary((yyvsp[0].data)); }
#line 5213 "parser.tab.c"
    break;

  case 167: /* tff_unary_formula: tff_infix_unary  */
#line 877 "parser.y"
                    { (yyval.data) = Tptp_mk_TffUnaryFormula_tffInfixUnary((yyvsp[0].data)); }
#line 5219 "parser.tab.c"
    break;

  case 168: /* tff_prefix_unary: tff_unary_connective tff_preunit_formula  */
#line 881 "parser.y"
                                           { (yyval.data) = Tptp_mk_TffPrefixUnary_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 5225 "parser.tab.c"
    break;

  case 169: /* tff_infix_unary: tff_unitary_term infix_inequality tff_unitary_term  */
#line 885 "parser.y"
                                                     { (yyval.data) = Tptp_mk_TffInfixUnary_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5231 "parser.tab.c"
    break;

  case 170: /* tff_atomic_formula: tff_plain_atomic  */
#line 889 "parser.y"
                   { (yyval.data) = Tptp_mk_TffAtomicFormula_tffPlainAtomic((yyvsp[0].data)); }
#line 5237 "parser.tab.c"
    break;

  case 171: /* tff_atomic_formula: tff_defined_atomic  */
#line 890 "parser.y"
                       { (yyval.data) = Tptp_mk_TffAtomicFormula_tffDefinedAtomic((yyvsp[0].data)); }
#line 5243 "parser.tab.c"
    break;

  case 172: /* tff_atomic_formula: tff_system_atomic  */
#line 891 "parser.y"
                      { (yyval.data) = Tptp_mk_TffAtomicFormula_tffSystemAtomic((yyvsp[0].data)); }
#line 5249 "parser.tab.c"
    break;

  case 173: /* tff_plain_atomic: constant  */
#line 895 "parser.y"
           { (yyval.data) = Tptp_mk_TffPlainAtomic_constant((yyvsp[0].data)); }
#line 5255 "parser.tab.c"
    break;

  case 174: /* tff_plain_atomic: functor "(" tff_arguments ")"  */
#line 896 "parser.y"
                                  { (yyval.data) = Tptp_mk_TffPlainAtomic_functorTffArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5261 "parser.tab.c"
    break;

  case 175: /* tff_defined_atomic: tff_defined_plain  */
#line 900 "parser.y"
                    { (yyval.data) = Tptp_mk_TffDefinedAtomic_mk((yyvsp[0].data)); }
#line 5267 "parser.tab.c"
    break;

  case 176: /* tff_defined_plain: defined_constant  */
#line 904 "parser.y"
                   { (yyval.data) = Tptp_mk_TffDefinedPlain_definedConstant((yyvsp[0].data)); }
#line 5273 "parser.tab.c"
    break;

  case 177: /* tff_defined_plain: defined_functor "(" tff_arguments ")"  */
#line 905 "parser.y"
                                          { (yyval.data) = Tptp_mk_TffDefinedPlain_definedFunctorTffArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5279 "parser.tab.c"
    break;

  case 178: /* tff_defined_plain: nxf_atom  */
#line 906 "parser.y"
             { (yyval.data) = Tptp_mk_TffDefinedPlain_nxfAtom((yyvsp[0].data)); }
#line 5285 "parser.tab.c"
    break;

  case 179: /* tff_defined_plain: txf_let  */
#line 907 "parser.y"
            { (yyval.data) = Tptp_mk_TffDefinedPlain_txfLet((yyvsp[0].data)); }
#line 5291 "parser.tab.c"
    break;

  case 180: /* tff_defined_infix: tff_unitary_term defined_infix_pred tff_unitary_term  */
#line 911 "parser.y"
                                                       { (yyval.data) = Tptp_mk_TffDefinedInfix_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5297 "parser.tab.c"
    break;

  case 181: /* tff_system_atomic: system_constant  */
#line 915 "parser.y"
                  { (yyval.data) = Tptp_mk_TffSystemAtomic_systemConstant((yyvsp[0].data)); }
#line 5303 "parser.tab.c"
    break;

  case 182: /* tff_system_atomic: system_functor "(" tff_arguments ")"  */
#line 916 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffSystemAtomic_systemFunctorTffArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5309 "parser.tab.c"
    break;

  case 183: /* txf_let: "$let(" txf_let_types "," txf_let_defns "," tff_term ")"  */
#line 920 "parser.y"
                                                           { (yyval.data) = Tptp_mk_TxfLet_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5315 "parser.tab.c"
    break;

  case 184: /* txf_let_types: tff_atom_typing  */
#line 924 "parser.y"
                  { (yyval.data) = Tptp_mk_TxfLetTypes_tffAtomTyping((yyvsp[0].data)); }
#line 5321 "parser.tab.c"
    break;

  case 185: /* txf_let_types: "[" tff_atom_typing_list "]"  */
#line 925 "parser.y"
                                 { (yyval.data) = Tptp_mk_TxfLetTypes_tffAtomTypingList((yyvsp[-1].data)); }
#line 5327 "parser.tab.c"
    break;

  case 186: /* tff_atom_typing_list: tff_atom_typing  */
#line 929 "parser.y"
                  { (yyval.data) = Tptp_mk_TffAtomTypingList_tffAtomTyping((yyvsp[0].data)); }
#line 5333 "parser.tab.c"
    break;

  case 187: /* tff_atom_typing_list: tff_atom_typing "," tff_atom_typing_list  */
#line 930 "parser.y"
                                             { (yyval.data) = Tptp_mk_TffAtomTypingList_tffAtomTypingTffAtomTypingList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5339 "parser.tab.c"
    break;

  case 188: /* txf_let_defns: txf_let_defn  */
#line 934 "parser.y"
               { (yyval.data) = Tptp_mk_TxfLetDefns_txfLetDefn((yyvsp[0].data)); }
#line 5345 "parser.tab.c"
    break;

  case 189: /* txf_let_defns: "[" txf_let_defn_list "]"  */
#line 935 "parser.y"
                              { (yyval.data) = Tptp_mk_TxfLetDefns_txfLetDefnList((yyvsp[-1].data)); }
#line 5351 "parser.tab.c"
    break;

  case 190: /* txf_let_defn: txf_let_LHS assignment tff_term  */
#line 939 "parser.y"
                                  { (yyval.data) = Tptp_mk_TxfLetDefn_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5357 "parser.tab.c"
    break;

  case 191: /* txf_let_LHS: tff_plain_atomic  */
#line 943 "parser.y"
                   { (yyval.data) = Tptp_mk_TxfLetLHS_tffPlainAtomic((yyvsp[0].data)); }
#line 5363 "parser.tab.c"
    break;

  case 192: /* txf_let_LHS: txf_tuple  */
#line 944 "parser.y"
              { (yyval.data) = Tptp_mk_TxfLetLHS_txfTuple((yyvsp[0].data)); }
#line 5369 "parser.tab.c"
    break;

  case 193: /* txf_let_defn_list: txf_let_defn  */
#line 948 "parser.y"
               { (yyval.data) = Tptp_mk_TxfLetDefnList_txfLetDefn((yyvsp[0].data)); }
#line 5375 "parser.tab.c"
    break;

  case 194: /* txf_let_defn_list: txf_let_defn "," txf_let_defn_list  */
#line 949 "parser.y"
                                       { (yyval.data) = Tptp_mk_TxfLetDefnList_txfLetDefnTxfLetDefnList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5381 "parser.tab.c"
    break;

  case 195: /* nxf_atom: nxf_long_connective "@" "(" tff_arguments ")"  */
#line 953 "parser.y"
                                                { (yyval.data) = Tptp_mk_NxfAtom_mk((yyvsp[-4].data), (yyvsp[-1].data)); }
#line 5387 "parser.tab.c"
    break;

  case 196: /* tff_term: tff_logic_formula  */
#line 957 "parser.y"
                    { (yyval.data) = Tptp_mk_TffTerm_tffLogicFormula((yyvsp[0].data)); }
#line 5393 "parser.tab.c"
    break;

  case 197: /* tff_term: defined_term  */
#line 958 "parser.y"
                 { (yyval.data) = Tptp_mk_TffTerm_definedTerm((yyvsp[0].data)); }
#line 5399 "parser.tab.c"
    break;

  case 198: /* tff_term: txf_tuple  */
#line 959 "parser.y"
              { (yyval.data) = Tptp_mk_TffTerm_txfTuple((yyvsp[0].data)); }
#line 5405 "parser.tab.c"
    break;

  case 199: /* tff_unitary_term: tff_atomic_formula  */
#line 963 "parser.y"
                     { (yyval.data) = Tptp_mk_TffUnitaryTerm_tffAtomicFormula((yyvsp[0].data)); }
#line 5411 "parser.tab.c"
    break;

  case 200: /* tff_unitary_term: defined_term  */
#line 964 "parser.y"
                 { (yyval.data) = Tptp_mk_TffUnitaryTerm_definedTerm((yyvsp[0].data)); }
#line 5417 "parser.tab.c"
    break;

  case 201: /* tff_unitary_term: txf_tuple  */
#line 965 "parser.y"
              { (yyval.data) = Tptp_mk_TffUnitaryTerm_txfTuple((yyvsp[0].data)); }
#line 5423 "parser.tab.c"
    break;

  case 202: /* tff_unitary_term: variable  */
#line 966 "parser.y"
             { (yyval.data) = Tptp_mk_TffUnitaryTerm_variable((yyvsp[0].data)); }
#line 5429 "parser.tab.c"
    break;

  case 203: /* tff_unitary_term: "(" tff_logic_formula ")"  */
#line 967 "parser.y"
                              { (yyval.data) = Tptp_mk_TffUnitaryTerm_tffLogicFormula((yyvsp[-1].data)); }
#line 5435 "parser.tab.c"
    break;

  case 204: /* txf_tuple: "[]"  */
#line 971 "parser.y"
       { (yyval.data) = Tptp_mk_TxfTuple_empty; }
#line 5441 "parser.tab.c"
    break;

  case 205: /* txf_tuple: "[" tff_arguments "]"  */
#line 972 "parser.y"
                          { (yyval.data) = Tptp_mk_TxfTuple_tffArguments((yyvsp[-1].data)); }
#line 5447 "parser.tab.c"
    break;

  case 206: /* tff_arguments: tff_term comma_tff_term_list  */
#line 976 "parser.y"
                               { (yyval.data) = Tptp_mk_TffArguments_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 5453 "parser.tab.c"
    break;

  case 207: /* comma_tff_term_list: %empty  */
#line 980 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 5459 "parser.tab.c"
    break;

  case 208: /* comma_tff_term_list: comma_tff_term_list comma_tff_term  */
#line 981 "parser.y"
                                       { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 5465 "parser.tab.c"
    break;

  case 209: /* comma_tff_term: "," tff_term  */
#line 985 "parser.y"
               { (yyval.data) = Tptp_mk_CommaTffTerm_mk((yyvsp[0].data)); }
#line 5471 "parser.tab.c"
    break;

  case 210: /* tff_atom_typing: untyped_atom ":" tff_top_level_type  */
#line 989 "parser.y"
                                      { (yyval.data) = Tptp_mk_TffAtomTyping_untypedAtomTffTopLevelType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5477 "parser.tab.c"
    break;

  case 211: /* tff_atom_typing: "(" tff_atom_typing ")"  */
#line 990 "parser.y"
                            { (yyval.data) = Tptp_mk_TffAtomTyping_tffAtomTyping((yyvsp[-1].data)); }
#line 5483 "parser.tab.c"
    break;

  case 212: /* tff_top_level_type: tff_atomic_type  */
#line 994 "parser.y"
                  { (yyval.data) = Tptp_mk_TffTopLevelType_tffAtomicType((yyvsp[0].data)); }
#line 5489 "parser.tab.c"
    break;

  case 213: /* tff_top_level_type: tff_non_atomic_type  */
#line 995 "parser.y"
                        { (yyval.data) = Tptp_mk_TffTopLevelType_tffNonAtomicType((yyvsp[0].data)); }
#line 5495 "parser.tab.c"
    break;

  case 214: /* tff_non_atomic_type: tff_mapping_type  */
#line 999 "parser.y"
                   { (yyval.data) = Tptp_mk_TffNonAtomicType_tffMappingType((yyvsp[0].data)); }
#line 5501 "parser.tab.c"
    break;

  case 215: /* tff_non_atomic_type: tf1_quantified_type  */
#line 1000 "parser.y"
                        { (yyval.data) = Tptp_mk_TffNonAtomicType_tf1QuantifiedType((yyvsp[0].data)); }
#line 5507 "parser.tab.c"
    break;

  case 216: /* tff_non_atomic_type: "(" tff_non_atomic_type ")"  */
#line 1001 "parser.y"
                                { (yyval.data) = Tptp_mk_TffNonAtomicType_tffNonAtomicType((yyvsp[-1].data)); }
#line 5513 "parser.tab.c"
    break;

  case 217: /* tf1_quantified_type: type_quantifier "[" tff_variable_list "]" ":" tff_monotype  */
#line 1005 "parser.y"
                                                             { (yyval.data) = Tptp_mk_Tf1QuantifiedType_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[0].data)); }
#line 5519 "parser.tab.c"
    break;

  case 218: /* tff_monotype: tff_atomic_type  */
#line 1009 "parser.y"
                  { (yyval.data) = Tptp_mk_TffMonotype_tffAtomicType((yyvsp[0].data)); }
#line 5525 "parser.tab.c"
    break;

  case 219: /* tff_monotype: "(" tff_mapping_type ")"  */
#line 1010 "parser.y"
                             { (yyval.data) = Tptp_mk_TffMonotype_tffMappingType((yyvsp[-1].data)); }
#line 5531 "parser.tab.c"
    break;

  case 220: /* tff_monotype: tf1_quantified_type  */
#line 1011 "parser.y"
                        { (yyval.data) = Tptp_mk_TffMonotype_tf1QuantifiedType((yyvsp[0].data)); }
#line 5537 "parser.tab.c"
    break;

  case 221: /* tff_unitary_type: tff_atomic_type  */
#line 1015 "parser.y"
                  { (yyval.data) = Tptp_mk_TffUnitaryType_tffAtomicType((yyvsp[0].data)); }
#line 5543 "parser.tab.c"
    break;

  case 222: /* tff_unitary_type: "(" tff_xprod_type ")"  */
#line 1016 "parser.y"
                           { (yyval.data) = Tptp_mk_TffUnitaryType_tffXprodType((yyvsp[-1].data)); }
#line 5549 "parser.tab.c"
    break;

  case 223: /* tff_atomic_type: type_constant  */
#line 1020 "parser.y"
                { (yyval.data) = Tptp_mk_TffAtomicType_typeConstant((yyvsp[0].data)); }
#line 5555 "parser.tab.c"
    break;

  case 224: /* tff_atomic_type: defined_type  */
#line 1021 "parser.y"
                 { (yyval.data) = Tptp_mk_TffAtomicType_definedType((yyvsp[0].data)); }
#line 5561 "parser.tab.c"
    break;

  case 225: /* tff_atomic_type: variable  */
#line 1022 "parser.y"
             { (yyval.data) = Tptp_mk_TffAtomicType_variable((yyvsp[0].data)); }
#line 5567 "parser.tab.c"
    break;

  case 226: /* tff_atomic_type: type_functor "(" tff_type_arguments ")"  */
#line 1023 "parser.y"
                                            { (yyval.data) = Tptp_mk_TffAtomicType_typeFunctorTffTypeArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5573 "parser.tab.c"
    break;

  case 227: /* tff_atomic_type: "(" tff_atomic_type ")"  */
#line 1024 "parser.y"
                            { (yyval.data) = Tptp_mk_TffAtomicType_tffAtomicType((yyvsp[-1].data)); }
#line 5579 "parser.tab.c"
    break;

  case 228: /* tff_atomic_type: txf_tuple_type  */
#line 1025 "parser.y"
                   { (yyval.data) = Tptp_mk_TffAtomicType_txfTupleType((yyvsp[0].data)); }
#line 5585 "parser.tab.c"
    break;

  case 229: /* tff_type_arguments: tff_atomic_type  */
#line 1029 "parser.y"
                  { (yyval.data) = Tptp_mk_TffTypeArguments_tffAtomicType((yyvsp[0].data)); }
#line 5591 "parser.tab.c"
    break;

  case 230: /* tff_type_arguments: tff_atomic_type "," tff_type_arguments  */
#line 1030 "parser.y"
                                           { (yyval.data) = Tptp_mk_TffTypeArguments_tffAtomicTypeTffTypeArguments((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5597 "parser.tab.c"
    break;

  case 231: /* tff_mapping_type: tff_unitary_type ">" tff_atomic_type  */
#line 1034 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffMappingType_mk((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5603 "parser.tab.c"
    break;

  case 232: /* tff_xprod_type: tff_unitary_type "*" tff_atomic_type  */
#line 1038 "parser.y"
                                        { (yyval.data) = Tptp_mk_TffXprodType_tffUnitaryTypeTffAtomicType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5609 "parser.tab.c"
    break;

  case 233: /* tff_xprod_type: tff_xprod_type "*" tff_atomic_type  */
#line 1039 "parser.y"
                                        { (yyval.data) = Tptp_mk_TffXprodType_tffXprodTypeTffAtomicType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5615 "parser.tab.c"
    break;

  case 234: /* txf_tuple_type: "[" tff_type_list "]"  */
#line 1043 "parser.y"
                        { (yyval.data) = Tptp_mk_TxfTupleType_mk((yyvsp[-1].data)); }
#line 5621 "parser.tab.c"
    break;

  case 235: /* tff_type_list: tff_top_level_type  */
#line 1047 "parser.y"
                     { (yyval.data) = Tptp_mk_TffTypeList_tffTopLevelType((yyvsp[0].data)); }
#line 5627 "parser.tab.c"
    break;

  case 236: /* tff_type_list: tff_top_level_type "," tff_type_list  */
#line 1048 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffTypeList_tffTopLevelTypeTffTypeList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5633 "parser.tab.c"
    break;

  case 237: /* tff_subtype: untyped_atom subtype_sign atom  */
#line 1052 "parser.y"
                                 { (yyval.data) = Tptp_mk_TffSubtype_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5639 "parser.tab.c"
    break;

  case 238: /* txf_definition: tff_atomic_formula identical tff_term  */
#line 1056 "parser.y"
                                        { (yyval.data) = Tptp_mk_TxfDefinition_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5645 "parser.tab.c"
    break;

  case 239: /* txf_sequent: txf_tuple gentzen_arrow txf_tuple  */
#line 1060 "parser.y"
                                    { (yyval.data) = Tptp_mk_TxfSequent_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5651 "parser.tab.c"
    break;

  case 240: /* nhf_long_connective: "{" ntf_connective_name "}"  */
#line 1064 "parser.y"
                              { (yyval.data) = Tptp_mk_NhfLongConnective_ntfConnectiveName((yyvsp[-1].data)); }
#line 5657 "parser.tab.c"
    break;

  case 241: /* nhf_long_connective: "{" ntf_connective_name "(" nhf_parameter_list ")}"  */
#line 1065 "parser.y"
                                                        { (yyval.data) = Tptp_mk_NhfLongConnective_ntfConnectiveNameNhfParameterList((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5663 "parser.tab.c"
    break;

  case 242: /* nhf_parameter_list: nhf_parameter  */
#line 1069 "parser.y"
                { (yyval.data) = Tptp_mk_NhfParameterList_nhfParameter((yyvsp[0].data)); }
#line 5669 "parser.tab.c"
    break;

  case 243: /* nhf_parameter_list: nhf_parameter "," nhf_parameter_list  */
#line 1070 "parser.y"
                                         { (yyval.data) = Tptp_mk_NhfParameterList_nhfParameterNhfParameterList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5675 "parser.tab.c"
    break;

  case 244: /* nhf_parameter: ntf_index  */
#line 1074 "parser.y"
            { (yyval.data) = Tptp_mk_NhfParameter_ntfIndex((yyvsp[0].data)); }
#line 5681 "parser.tab.c"
    break;

  case 245: /* nhf_parameter: nhf_key_pair  */
#line 1075 "parser.y"
                 { (yyval.data) = Tptp_mk_NhfParameter_nhfKeyPair((yyvsp[0].data)); }
#line 5687 "parser.tab.c"
    break;

  case 246: /* nhf_key_pair: thf_definition  */
#line 1079 "parser.y"
                 { (yyval.data) = Tptp_mk_NhfKeyPair_mk((yyvsp[0].data)); }
#line 5693 "parser.tab.c"
    break;

  case 247: /* nxf_long_connective: "{" ntf_connective_name "}"  */
#line 1083 "parser.y"
                              { (yyval.data) = Tptp_mk_NxfLongConnective_ntfConnectiveName((yyvsp[-1].data)); }
#line 5699 "parser.tab.c"
    break;

  case 248: /* nxf_long_connective: "{" ntf_connective_name "(" nxf_parameter_list ")}"  */
#line 1084 "parser.y"
                                                        { (yyval.data) = Tptp_mk_NxfLongConnective_ntfConnectiveNameNxfParameterList((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5705 "parser.tab.c"
    break;

  case 249: /* nxf_parameter_list: nxf_parameter  */
#line 1088 "parser.y"
                { (yyval.data) = Tptp_mk_NxfParameterList_nxfParameter((yyvsp[0].data)); }
#line 5711 "parser.tab.c"
    break;

  case 250: /* nxf_parameter_list: nxf_parameter "," nxf_parameter_list  */
#line 1089 "parser.y"
                                         { (yyval.data) = Tptp_mk_NxfParameterList_nxfParameterNxfParameterList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5717 "parser.tab.c"
    break;

  case 251: /* nxf_parameter: ntf_index  */
#line 1093 "parser.y"
            { (yyval.data) = Tptp_mk_NxfParameter_ntfIndex((yyvsp[0].data)); }
#line 5723 "parser.tab.c"
    break;

  case 252: /* nxf_parameter: nxf_key_pair  */
#line 1094 "parser.y"
                 { (yyval.data) = Tptp_mk_NxfParameter_nxfKeyPair((yyvsp[0].data)); }
#line 5729 "parser.tab.c"
    break;

  case 253: /* nxf_key_pair: txf_definition  */
#line 1098 "parser.y"
                 { (yyval.data) = Tptp_mk_NxfKeyPair_mk((yyvsp[0].data)); }
#line 5735 "parser.tab.c"
    break;

  case 254: /* ntf_connective_name: def_or_sys_constant  */
#line 1102 "parser.y"
                      { (yyval.data) = Tptp_mk_NtfConnectiveName_mk((yyvsp[0].data)); }
#line 5741 "parser.tab.c"
    break;

  case 255: /* ntf_index: "#" tff_unitary_term  */
#line 1106 "parser.y"
                        { (yyval.data) = Tptp_mk_NtfIndex_mk((yyvsp[0].data)); }
#line 5747 "parser.tab.c"
    break;

  case 256: /* ntf_short_connective: "[.]"  */
#line 1110 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_bracket); }
#line 5753 "parser.tab.c"
    break;

  case 257: /* ntf_short_connective: "<" "." ">"  */
#line 1111 "parser.y"
                        { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_angle); }
#line 5759 "parser.tab.c"
    break;

  case 258: /* ntf_short_connective: "{.}"  */
#line 1112 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_brace); }
#line 5765 "parser.tab.c"
    break;

  case 259: /* ntf_short_connective: "(.)"  */
#line 1113 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_parens); }
#line 5771 "parser.tab.c"
    break;

  case 260: /* tcf_formula: tcf_logic_formula  */
#line 1117 "parser.y"
                    { (yyval.data) = Tptp_mk_TcfFormula_tcfLogicFormula((yyvsp[0].data)); }
#line 5777 "parser.tab.c"
    break;

  case 261: /* tcf_formula: tff_atom_typing  */
#line 1118 "parser.y"
                    { (yyval.data) = Tptp_mk_TcfFormula_tffAtomTyping((yyvsp[0].data)); }
#line 5783 "parser.tab.c"
    break;

  case 262: /* tcf_logic_formula: tcf_quantified_formula  */
#line 1122 "parser.y"
                         { (yyval.data) = Tptp_mk_TcfLogicFormula_tcfQuantifiedFormula((yyvsp[0].data)); }
#line 5789 "parser.tab.c"
    break;

  case 263: /* tcf_logic_formula: cnf_formula  */
#line 1123 "parser.y"
                { (yyval.data) = Tptp_mk_TcfLogicFormula_cnfFormula((yyvsp[0].data)); }
#line 5795 "parser.tab.c"
    break;

  case 264: /* tcf_quantified_formula: "!" "[" tff_variable_list "]" ":" tcf_logic_formula  */
#line 1127 "parser.y"
                                                      { (yyval.data) = Tptp_mk_TcfQuantifiedFormula_mk((yyvsp[-3].data), (yyvsp[0].data)); }
#line 5801 "parser.tab.c"
    break;

  case 265: /* fof_formula: fof_logic_formula  */
#line 1131 "parser.y"
                    { (yyval.data) = Tptp_mk_FofFormula_fofLogicFormula((yyvsp[0].data)); }
#line 5807 "parser.tab.c"
    break;

  case 266: /* fof_formula: fof_sequent  */
#line 1132 "parser.y"
                { (yyval.data) = Tptp_mk_FofFormula_fofSequent((yyvsp[0].data)); }
#line 5813 "parser.tab.c"
    break;

  case 267: /* fof_logic_formula: fof_binary_formula  */
#line 1136 "parser.y"
                     { (yyval.data) = Tptp_mk_FofLogicFormula_fofBinaryFormula((yyvsp[0].data)); }
#line 5819 "parser.tab.c"
    break;

  case 268: /* fof_logic_formula: fof_unary_formula  */
#line 1137 "parser.y"
                      { (yyval.data) = Tptp_mk_FofLogicFormula_fofUnaryFormula((yyvsp[0].data)); }
#line 5825 "parser.tab.c"
    break;

  case 269: /* fof_logic_formula: fof_unitary_formula  */
#line 1138 "parser.y"
                        { (yyval.data) = Tptp_mk_FofLogicFormula_fofUnitaryFormula((yyvsp[0].data)); }
#line 5831 "parser.tab.c"
    break;

  case 270: /* fof_binary_formula: fof_binary_nonassoc  */
#line 1142 "parser.y"
                      { (yyval.data) = Tptp_mk_FofBinaryFormula_fofBinaryNonassoc((yyvsp[0].data)); }
#line 5837 "parser.tab.c"
    break;

  case 271: /* fof_binary_formula: fof_binary_assoc  */
#line 1143 "parser.y"
                     { (yyval.data) = Tptp_mk_FofBinaryFormula_fofBinaryAssoc((yyvsp[0].data)); }
#line 5843 "parser.tab.c"
    break;

  case 272: /* fof_binary_nonassoc: fof_unit_formula nonassoc_connective fof_unit_formula  */
#line 1147 "parser.y"
                                                        { (yyval.data) = Tptp_mk_FofBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5849 "parser.tab.c"
    break;

  case 273: /* fof_binary_assoc: fof_or_formula  */
#line 1151 "parser.y"
                 { (yyval.data) = Tptp_mk_FofBinaryAssoc_fofOrFormula((yyvsp[0].data)); }
#line 5855 "parser.tab.c"
    break;

  case 274: /* fof_binary_assoc: fof_and_formula  */
#line 1152 "parser.y"
                    { (yyval.data) = Tptp_mk_FofBinaryAssoc_fofAndFormula((yyvsp[0].data)); }
#line 5861 "parser.tab.c"
    break;

  case 275: /* fof_or_formula: fof_unit_formula "|" fof_unit_formula  */
#line 1156 "parser.y"
                                          { (yyval.data) = Tptp_mk_FofOrFormula_fofUnitFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5867 "parser.tab.c"
    break;

  case 276: /* fof_or_formula: fof_or_formula "|" fof_unit_formula  */
#line 1157 "parser.y"
                                          { (yyval.data) = Tptp_mk_FofOrFormula_fofOrFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5873 "parser.tab.c"
    break;

  case 277: /* fof_and_formula: fof_unit_formula "&" fof_unit_formula  */
#line 1161 "parser.y"
                                        { (yyval.data) = Tptp_mk_FofAndFormula_fofUnitFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5879 "parser.tab.c"
    break;

  case 278: /* fof_and_formula: fof_and_formula "&" fof_unit_formula  */
#line 1162 "parser.y"
                                         { (yyval.data) = Tptp_mk_FofAndFormula_fofAndFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5885 "parser.tab.c"
    break;

  case 279: /* fof_unary_formula: unary_connective fof_unit_formula  */
#line 1166 "parser.y"
                                    { (yyval.data) = Tptp_mk_FofUnaryFormula_unaryConnectiveFofUnitFormula((yyvsp[-1].data), (yyvsp[0].data)); }
#line 5891 "parser.tab.c"
    break;

  case 280: /* fof_unary_formula: fof_infix_unary  */
#line 1167 "parser.y"
                    { (yyval.data) = Tptp_mk_FofUnaryFormula_fofInfixUnary((yyvsp[0].data)); }
#line 5897 "parser.tab.c"
    break;

  case 281: /* fof_infix_unary: fof_term infix_inequality fof_term  */
#line 1171 "parser.y"
                                     { (yyval.data) = Tptp_mk_FofInfixUnary_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5903 "parser.tab.c"
    break;

  case 282: /* fof_unit_formula: fof_unitary_formula  */
#line 1175 "parser.y"
                      { (yyval.data) = Tptp_mk_FofUnitFormula_fofUnitaryFormula((yyvsp[0].data)); }
#line 5909 "parser.tab.c"
    break;

  case 283: /* fof_unit_formula: fof_unary_formula  */
#line 1176 "parser.y"
                      { (yyval.data) = Tptp_mk_FofUnitFormula_fofUnaryFormula((yyvsp[0].data)); }
#line 5915 "parser.tab.c"
    break;

  case 284: /* fof_unitary_formula: fof_quantified_formula  */
#line 1180 "parser.y"
                         { (yyval.data) = Tptp_mk_FofUnitaryFormula_fofQuantifiedFormula((yyvsp[0].data)); }
#line 5921 "parser.tab.c"
    break;

  case 285: /* fof_unitary_formula: fof_atomic_formula  */
#line 1181 "parser.y"
                       { (yyval.data) = Tptp_mk_FofUnitaryFormula_fofAtomicFormula((yyvsp[0].data)); }
#line 5927 "parser.tab.c"
    break;

  case 286: /* fof_unitary_formula: "(" fof_logic_formula ")"  */
#line 1182 "parser.y"
                              { (yyval.data) = Tptp_mk_FofUnitaryFormula_fofLogicFormula((yyvsp[-1].data)); }
#line 5933 "parser.tab.c"
    break;

  case 287: /* fof_quantified_formula: fof_quantifier "[" fof_variable_list "]" ":" fof_unit_formula  */
#line 1186 "parser.y"
                                                                { (yyval.data) = Tptp_mk_FofQuantifiedFormula_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[0].data)); }
#line 5939 "parser.tab.c"
    break;

  case 288: /* fof_variable_list: variable  */
#line 1190 "parser.y"
           { (yyval.data) = Tptp_mk_FofVariableList_variable((yyvsp[0].data)); }
#line 5945 "parser.tab.c"
    break;

  case 289: /* fof_variable_list: variable "," fof_variable_list  */
#line 1191 "parser.y"
                                   { (yyval.data) = Tptp_mk_FofVariableList_variableFofVariableList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5951 "parser.tab.c"
    break;

  case 290: /* fof_atomic_formula: fof_plain_atomic_formula  */
#line 1195 "parser.y"
                           { (yyval.data) = Tptp_mk_FofAtomicFormula_fofPlainAtomicFormula((yyvsp[0].data)); }
#line 5957 "parser.tab.c"
    break;

  case 291: /* fof_atomic_formula: fof_defined_atomic_formula  */
#line 1196 "parser.y"
                               { (yyval.data) = Tptp_mk_FofAtomicFormula_fofDefinedAtomicFormula((yyvsp[0].data)); }
#line 5963 "parser.tab.c"
    break;

  case 292: /* fof_atomic_formula: fof_system_atomic_formula  */
#line 1197 "parser.y"
                              { (yyval.data) = Tptp_mk_FofAtomicFormula_fofSystemAtomicFormula((yyvsp[0].data)); }
#line 5969 "parser.tab.c"
    break;

  case 293: /* fof_plain_atomic_formula: fof_plain_term  */
#line 1201 "parser.y"
                 { (yyval.data) = Tptp_mk_FofPlainAtomicFormula_mk((yyvsp[0].data)); }
#line 5975 "parser.tab.c"
    break;

  case 294: /* fof_defined_atomic_formula: fof_defined_plain_formula  */
#line 1205 "parser.y"
                            { (yyval.data) = Tptp_mk_FofDefinedAtomicFormula_fofDefinedPlainFormula((yyvsp[0].data)); }
#line 5981 "parser.tab.c"
    break;

  case 295: /* fof_defined_atomic_formula: fof_defined_infix_formula  */
#line 1206 "parser.y"
                              { (yyval.data) = Tptp_mk_FofDefinedAtomicFormula_fofDefinedInfixFormula((yyvsp[0].data)); }
#line 5987 "parser.tab.c"
    break;

  case 296: /* fof_defined_plain_formula: fof_defined_plain_term  */
#line 1210 "parser.y"
                         { (yyval.data) = Tptp_mk_FofDefinedPlainFormula_mk((yyvsp[0].data)); }
#line 5993 "parser.tab.c"
    break;

  case 297: /* fof_defined_infix_formula: fof_term defined_infix_pred fof_term  */
#line 1214 "parser.y"
                                       { (yyval.data) = Tptp_mk_FofDefinedInfixFormula_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5999 "parser.tab.c"
    break;

  case 298: /* fof_system_atomic_formula: fof_system_term  */
#line 1218 "parser.y"
                  { (yyval.data) = Tptp_mk_FofSystemAtomicFormula_mk((yyvsp[0].data)); }
#line 6005 "parser.tab.c"
    break;

  case 299: /* fof_plain_term: constant  */
#line 1222 "parser.y"
           { (yyval.data) = Tptp_mk_FofPlainTerm_constant((yyvsp[0].data)); }
#line 6011 "parser.tab.c"
    break;

  case 300: /* fof_plain_term: functor "(" fof_arguments ")"  */
#line 1223 "parser.y"
                                  { (yyval.data) = Tptp_mk_FofPlainTerm_functorFofArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6017 "parser.tab.c"
    break;

  case 301: /* fof_defined_term: defined_term  */
#line 1227 "parser.y"
               { (yyval.data) = Tptp_mk_FofDefinedTerm_definedTerm((yyvsp[0].data)); }
#line 6023 "parser.tab.c"
    break;

  case 302: /* fof_defined_term: fof_defined_atomic_term  */
#line 1228 "parser.y"
                            { (yyval.data) = Tptp_mk_FofDefinedTerm_fofDefinedAtomicTerm((yyvsp[0].data)); }
#line 6029 "parser.tab.c"
    break;

  case 303: /* fof_defined_atomic_term: fof_defined_plain_term  */
#line 1232 "parser.y"
                         { (yyval.data) = Tptp_mk_FofDefinedAtomicTerm_mk((yyvsp[0].data)); }
#line 6035 "parser.tab.c"
    break;

  case 304: /* fof_defined_plain_term: defined_constant  */
#line 1236 "parser.y"
                   { (yyval.data) = Tptp_mk_FofDefinedPlainTerm_definedConstant((yyvsp[0].data)); }
#line 6041 "parser.tab.c"
    break;

  case 305: /* fof_defined_plain_term: defined_functor "(" fof_arguments ")"  */
#line 1237 "parser.y"
                                          { (yyval.data) = Tptp_mk_FofDefinedPlainTerm_definedFunctorFofArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6047 "parser.tab.c"
    break;

  case 306: /* fof_system_term: system_constant  */
#line 1241 "parser.y"
                  { (yyval.data) = Tptp_mk_FofSystemTerm_systemConstant((yyvsp[0].data)); }
#line 6053 "parser.tab.c"
    break;

  case 307: /* fof_system_term: system_functor "(" fof_arguments ")"  */
#line 1242 "parser.y"
                                         { (yyval.data) = Tptp_mk_FofSystemTerm_systemFunctorFofArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6059 "parser.tab.c"
    break;

  case 308: /* fof_arguments: fof_term  */
#line 1246 "parser.y"
           { (yyval.data) = Tptp_mk_FofArguments_fofTerm((yyvsp[0].data)); }
#line 6065 "parser.tab.c"
    break;

  case 309: /* fof_arguments: fof_term "," fof_arguments  */
#line 1247 "parser.y"
                               { (yyval.data) = Tptp_mk_FofArguments_fofTermFofArguments((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6071 "parser.tab.c"
    break;

  case 310: /* fof_term: fof_function_term  */
#line 1251 "parser.y"
                    { (yyval.data) = Tptp_mk_FofTerm_fofFunctionTerm((yyvsp[0].data)); }
#line 6077 "parser.tab.c"
    break;

  case 311: /* fof_term: variable  */
#line 1252 "parser.y"
             { (yyval.data) = Tptp_mk_FofTerm_variable((yyvsp[0].data)); }
#line 6083 "parser.tab.c"
    break;

  case 312: /* fof_function_term: fof_plain_term  */
#line 1256 "parser.y"
                 { (yyval.data) = Tptp_mk_FofFunctionTerm_fofPlainTerm((yyvsp[0].data)); }
#line 6089 "parser.tab.c"
    break;

  case 313: /* fof_function_term: fof_defined_term  */
#line 1257 "parser.y"
                     { (yyval.data) = Tptp_mk_FofFunctionTerm_fofDefinedTerm((yyvsp[0].data)); }
#line 6095 "parser.tab.c"
    break;

  case 314: /* fof_function_term: fof_system_term  */
#line 1258 "parser.y"
                    { (yyval.data) = Tptp_mk_FofFunctionTerm_fofSystemTerm((yyvsp[0].data)); }
#line 6101 "parser.tab.c"
    break;

  case 315: /* fof_sequent: fof_formula_tuple gentzen_arrow fof_formula_tuple  */
#line 1262 "parser.y"
                                                    { (yyval.data) = Tptp_mk_FofSequent_fofFormulaTupleGentzenArrowFofFormulaTuple((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 6107 "parser.tab.c"
    break;

  case 316: /* fof_sequent: "(" fof_sequent ")"  */
#line 1263 "parser.y"
                        { (yyval.data) = Tptp_mk_FofSequent_fofSequent((yyvsp[-1].data)); }
#line 6113 "parser.tab.c"
    break;

  case 317: /* fof_formula_tuple: "[]"  */
#line 1267 "parser.y"
       { (yyval.data) = Tptp_mk_FofFormulaTuple_empty; }
#line 6119 "parser.tab.c"
    break;

  case 318: /* fof_formula_tuple: "[" fof_formula_tuple_list "]"  */
#line 1268 "parser.y"
                                   { (yyval.data) = Tptp_mk_FofFormulaTuple_fofFormulaTupleList((yyvsp[-1].data)); }
#line 6125 "parser.tab.c"
    break;

  case 319: /* fof_formula_tuple_list: fof_logic_formula comma_fof_logic_formula_list  */
#line 1272 "parser.y"
                                                 { (yyval.data) = Tptp_mk_FofFormulaTupleList_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 6131 "parser.tab.c"
    break;

  case 320: /* comma_fof_logic_formula_list: %empty  */
#line 1276 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 6137 "parser.tab.c"
    break;

  case 321: /* comma_fof_logic_formula_list: comma_fof_logic_formula_list comma_fof_logic_formula  */
#line 1277 "parser.y"
                                                         { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6143 "parser.tab.c"
    break;

  case 322: /* comma_fof_logic_formula: "," fof_logic_formula  */
#line 1281 "parser.y"
                        { (yyval.data) = Tptp_mk_CommaFofLogicFormula_mk((yyvsp[0].data)); }
#line 6149 "parser.tab.c"
    break;

  case 323: /* cnf_formula: cnf_disjunction  */
#line 1285 "parser.y"
                  { (yyval.data) = Tptp_mk_CnfFormula_cnfDisjunction((yyvsp[0].data)); }
#line 6155 "parser.tab.c"
    break;

  case 324: /* cnf_formula: "(" cnf_formula ")"  */
#line 1286 "parser.y"
                        { (yyval.data) = Tptp_mk_CnfFormula_cnfFormula((yyvsp[-1].data)); }
#line 6161 "parser.tab.c"
    break;

  case 325: /* cnf_disjunction: cnf_literal  */
#line 1290 "parser.y"
              { (yyval.data) = Tptp_mk_CnfDisjunction_cnfLiteral((yyvsp[0].data)); }
#line 6167 "parser.tab.c"
    break;

  case 326: /* cnf_disjunction: cnf_disjunction "|" cnf_literal  */
#line 1291 "parser.y"
                                      { (yyval.data) = Tptp_mk_CnfDisjunction_cnfDisjunctionCnfLiteral((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6173 "parser.tab.c"
    break;

  case 327: /* cnf_literal: fof_atomic_formula  */
#line 1295 "parser.y"
                     { (yyval.data) = Tptp_mk_CnfLiteral_fofAtomicFormula((yyvsp[0].data)); }
#line 6179 "parser.tab.c"
    break;

  case 328: /* cnf_literal: "~" fof_atomic_formula  */
#line 1296 "parser.y"
                           { (yyval.data) = Tptp_mk_CnfLiteral_fofAtomicFormulaNegated((yyvsp[0].data)); }
#line 6185 "parser.tab.c"
    break;

  case 329: /* cnf_literal: "~" "(" fof_atomic_formula ")"  */
#line 1297 "parser.y"
                                   { (yyval.data) = Tptp_mk_CnfLiteral_fofAtomicFormulaNegated((yyvsp[-1].data)); }
#line 6191 "parser.tab.c"
    break;

  case 330: /* cnf_literal: fof_infix_unary  */
#line 1298 "parser.y"
                    { (yyval.data) = Tptp_mk_CnfLiteral_fofInfixUnary((yyvsp[0].data)); }
#line 6197 "parser.tab.c"
    break;

  case 331: /* thf_quantifier: tff_quantifier  */
#line 1302 "parser.y"
                 { (yyval.data) = Tptp_mk_ThfQuantifier_tffQuantifier((yyvsp[0].data)); }
#line 6203 "parser.tab.c"
    break;

  case 332: /* thf_quantifier: th0_quantifier  */
#line 1303 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfQuantifier_th0Quantifier((yyvsp[0].data)); }
#line 6209 "parser.tab.c"
    break;

  case 333: /* thf_quantifier: type_quantifier  */
#line 1304 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfQuantifier_typeQuantifier((yyvsp[0].data)); }
#line 6215 "parser.tab.c"
    break;

  case 334: /* thf_unary_connective: unary_connective  */
#line 1308 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfUnaryConnective_unaryConnective((yyvsp[0].data)); }
#line 6221 "parser.tab.c"
    break;

  case 335: /* thf_unary_connective: ntf_short_connective  */
#line 1309 "parser.y"
                         { (yyval.data) = Tptp_mk_ThfUnaryConnective_ntfShortConnective((yyvsp[0].data)); }
#line 6227 "parser.tab.c"
    break;

  case 336: /* th0_quantifier: "^"  */
#line 1313 "parser.y"
      { (yyval.data) = TPTP_ENUM(Tptp_mk_Th0Quantifier_caret); }
#line 6233 "parser.tab.c"
    break;

  case 337: /* th0_quantifier: "@+"  */
#line 1314 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th0Quantifier_atPlus); }
#line 6239 "parser.tab.c"
    break;

  case 338: /* th0_quantifier: "@-"  */
#line 1315 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th0Quantifier_atMinus); }
#line 6245 "parser.tab.c"
    break;

  case 339: /* type_quantifier: "!>"  */
#line 1319 "parser.y"
       { (yyval.data) = TPTP_ENUM(Tptp_mk_TypeQuantifier_exclamationArrow); }
#line 6251 "parser.tab.c"
    break;

  case 340: /* type_quantifier: "?*"  */
#line 1320 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_TypeQuantifier_questionStar); }
#line 6257 "parser.tab.c"
    break;

  case 341: /* subtype_sign: "<<"  */
#line 1324 "parser.y"
       { (yyval.data) = Tptp_mk_SubtypeSign_mk; }
#line 6263 "parser.tab.c"
    break;

  case 342: /* tff_unary_connective: unary_connective  */
#line 1328 "parser.y"
                   { (yyval.data) = Tptp_mk_TffUnaryConnective_unaryConnective((yyvsp[0].data)); }
#line 6269 "parser.tab.c"
    break;

  case 343: /* tff_unary_connective: ntf_short_connective  */
#line 1329 "parser.y"
                         { (yyval.data) = Tptp_mk_TffUnaryConnective_ntfShortConnective((yyvsp[0].data)); }
#line 6275 "parser.tab.c"
    break;

  case 344: /* tff_quantifier: fof_quantifier  */
#line 1333 "parser.y"
                 { (yyval.data) = Tptp_mk_TffQuantifier_fofQuantifier((yyvsp[0].data)); }
#line 6281 "parser.tab.c"
    break;

  case 345: /* tff_quantifier: "#"  */
#line 1334 "parser.y"
         { (yyval.data) = Tptp_mk_TffQuantifier_hash; }
#line 6287 "parser.tab.c"
    break;

  case 346: /* fof_quantifier: "!"  */
#line 1338 "parser.y"
      { (yyval.data) = TPTP_ENUM(Tptp_mk_FofQuantifier_exclamation); }
#line 6293 "parser.tab.c"
    break;

  case 347: /* fof_quantifier: "?"  */
#line 1339 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_FofQuantifier_question); }
#line 6299 "parser.tab.c"
    break;

  case 348: /* nonassoc_connective: "<=>"  */
#line 1343 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_iff); }
#line 6305 "parser.tab.c"
    break;

  case 349: /* nonassoc_connective: "=>"  */
#line 1344 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_fi); }
#line 6311 "parser.tab.c"
    break;

  case 350: /* nonassoc_connective: "<="  */
#line 1345 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_if); }
#line 6317 "parser.tab.c"
    break;

  case 351: /* nonassoc_connective: "<~>"  */
#line 1346 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_xor); }
#line 6323 "parser.tab.c"
    break;

  case 352: /* nonassoc_connective: "~" "|"  */
#line 1347 "parser.y"
              { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_nor); }
#line 6329 "parser.tab.c"
    break;

  case 353: /* nonassoc_connective: "~&"  */
#line 1348 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_nand); }
#line 6335 "parser.tab.c"
    break;

  case 354: /* assoc_connective: "|"  */
#line 1352 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_AssocConnective_or); }
#line 6341 "parser.tab.c"
    break;

  case 355: /* assoc_connective: "&"  */
#line 1353 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_AssocConnective_and); }
#line 6347 "parser.tab.c"
    break;

  case 356: /* unary_connective: "~"  */
#line 1357 "parser.y"
      { (yyval.data) = Tptp_mk_UnaryConnective_mk; }
#line 6353 "parser.tab.c"
    break;

  case 357: /* gentzen_arrow: "-->"  */
#line 1361 "parser.y"
        { (yyval.data) = Tptp_mk_GentzenArrow_mk; }
#line 6359 "parser.tab.c"
    break;

  case 358: /* assignment: ":="  */
#line 1365 "parser.y"
       { (yyval.data) = Tptp_mk_Assignment_mk; }
#line 6365 "parser.tab.c"
    break;

  case 359: /* identical: "=="  */
#line 1369 "parser.y"
       { (yyval.data) = Tptp_mk_Identical_mk; }
#line 6371 "parser.tab.c"
    break;

  case 360: /* type_constant: type_functor  */
#line 1373 "parser.y"
               { (yyval.data) = Tptp_mk_TypeConstant_mk((yyvsp[0].data)); }
#line 6377 "parser.tab.c"
    break;

  case 361: /* type_functor: atomic_word  */
#line 1377 "parser.y"
              { (yyval.data) = Tptp_mk_TypeFunctor_mk((yyvsp[0].data)); }
#line 6383 "parser.tab.c"
    break;

  case 362: /* defined_type: atomic_defined_word  */
#line 1381 "parser.y"
                      { (yyval.data) = Tptp_mk_DefinedType_mk((yyvsp[0].data)); }
#line 6389 "parser.tab.c"
    break;

  case 363: /* atom: untyped_atom  */
#line 1385 "parser.y"
               { (yyval.data) = Tptp_mk_Atom_untypedAtom((yyvsp[0].data)); }
#line 6395 "parser.tab.c"
    break;

  case 364: /* atom: defined_constant  */
#line 1386 "parser.y"
                     { (yyval.data) = Tptp_mk_Atom_definedConstant((yyvsp[0].data)); }
#line 6401 "parser.tab.c"
    break;

  case 365: /* untyped_atom: constant  */
#line 1390 "parser.y"
           { (yyval.data) = Tptp_mk_UntypedAtom_constant((yyvsp[0].data)); }
#line 6407 "parser.tab.c"
    break;

  case 366: /* untyped_atom: system_constant  */
#line 1391 "parser.y"
                    { (yyval.data) = Tptp_mk_UntypedAtom_systemConstant((yyvsp[0].data)); }
#line 6413 "parser.tab.c"
    break;

  case 367: /* defined_infix_pred: infix_equality  */
#line 1395 "parser.y"
                 { (yyval.data) = Tptp_mk_DefinedInfixPred_mk((yyvsp[0].data)); }
#line 6419 "parser.tab.c"
    break;

  case 368: /* infix_equality: "="  */
#line 1399 "parser.y"
      { (yyval.data) = Tptp_mk_InfixEquality_mk; }
#line 6425 "parser.tab.c"
    break;

  case 369: /* infix_inequality: "!="  */
#line 1403 "parser.y"
       { (yyval.data) = Tptp_mk_InfixInequality_mk; }
#line 6431 "parser.tab.c"
    break;

  case 370: /* constant: functor  */
#line 1407 "parser.y"
          { (yyval.data) = Tptp_mk_Constant_mk((yyvsp[0].data)); }
#line 6437 "parser.tab.c"
    break;

  case 371: /* functor: atomic_word  */
#line 1411 "parser.y"
              { (yyval.data) = Tptp_mk_Functor_mk((yyvsp[0].data)); }
#line 6443 "parser.tab.c"
    break;

  case 372: /* defined_constant: defined_functor  */
#line 1415 "parser.y"
                  { (yyval.data) = Tptp_mk_DefinedConstant_mk((yyvsp[0].data)); }
#line 6449 "parser.tab.c"
    break;

  case 373: /* defined_functor: atomic_defined_word  */
#line 1419 "parser.y"
                      { (yyval.data) = Tptp_mk_DefinedFunctor_mk((yyvsp[0].data)); }
#line 6455 "parser.tab.c"
    break;

  case 374: /* system_constant: system_functor  */
#line 1423 "parser.y"
                 { (yyval.data) = Tptp_mk_SystemConstant_mk((yyvsp[0].data)); }
#line 6461 "parser.tab.c"
    break;

  case 375: /* system_functor: atomic_system_word  */
#line 1427 "parser.y"
                     { (yyval.data) = Tptp_mk_SystemFunctor_mk((yyvsp[0].data)); }
#line 6467 "parser.tab.c"
    break;

  case 376: /* def_or_sys_constant: defined_constant  */
#line 1431 "parser.y"
                   { (yyval.data) = Tptp_mk_DefOrSysConstant_definedConstant((yyvsp[0].data)); }
#line 6473 "parser.tab.c"
    break;

  case 377: /* def_or_sys_constant: system_constant  */
#line 1432 "parser.y"
                    { (yyval.data) = Tptp_mk_DefOrSysConstant_systemConstant((yyvsp[0].data)); }
#line 6479 "parser.tab.c"
    break;

  case 378: /* th1_defined_term: "!!"  */
#line 1436 "parser.y"
       { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleExclamation); }
#line 6485 "parser.tab.c"
    break;

  case 379: /* th1_defined_term: "??"  */
#line 1437 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleQuestion); }
#line 6491 "parser.tab.c"
    break;

  case 380: /* th1_defined_term: "@@+"  */
#line 1438 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleAtPlus); }
#line 6497 "parser.tab.c"
    break;

  case 381: /* th1_defined_term: "@@-"  */
#line 1439 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleAtMinus); }
#line 6503 "parser.tab.c"
    break;

  case 382: /* th1_defined_term: "@="  */
#line 1440 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_atEquals); }
#line 6509 "parser.tab.c"
    break;

  case 383: /* distinct_object: DISTINCT_OBJECT  */
#line 1444 "parser.y"
                  { (yyval.data) = Tptp_mk_DistinctObject_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 6515 "parser.tab.c"
    break;

  case 384: /* defined_term: number  */
#line 1448 "parser.y"
         { (yyval.data) = Tptp_mk_DefinedTerm_number((yyvsp[0].data)); }
#line 6521 "parser.tab.c"
    break;

  case 385: /* defined_term: distinct_object  */
#line 1449 "parser.y"
                    { (yyval.data) = Tptp_mk_DefinedTerm_distinctObject((yyvsp[0].data)); }
#line 6527 "parser.tab.c"
    break;

  case 386: /* upper_word: UPPER_WORD  */
#line 1453 "parser.y"
             { (yyval.data) = Tptp_mk_UpperWord_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 6533 "parser.tab.c"
    break;

  case 387: /* variable: upper_word  */
#line 1457 "parser.y"
             { (yyval.data) = Tptp_mk_Variable_mk((yyvsp[0].data)); }
#line 6539 "parser.tab.c"
    break;

  case 388: /* source: "unknown"  */
#line 1462 "parser.y"
            { (yyval.data) = Tptp_mk_Source_unknown; }
#line 6545 "parser.tab.c"
    break;

  case 389: /* source: dag_source  */
#line 1463 "parser.y"
               { (yyval.data) = Tptp_mk_Source_dagSource((yyvsp[0].data)); }
#line 6551 "parser.tab.c"
    break;

  case 390: /* source: internal_source  */
#line 1464 "parser.y"
                    { (yyval.data) = Tptp_mk_Source_internalSource((yyvsp[0].data)); }
#line 6557 "parser.tab.c"
    break;

  case 391: /* source: external_source  */
#line 1465 "parser.y"
                    { (yyval.data) = Tptp_mk_Source_externalSource((yyvsp[0].data)); }
#line 6563 "parser.tab.c"
    break;

  case 392: /* source: "[" sources "]"  */
#line 1466 "parser.y"
                    { (yyval.data) = Tptp_mk_Source_sources((yyvsp[-1].data)); }
#line 6569 "parser.tab.c"
    break;

  case 393: /* sources: source  */
#line 1470 "parser.y"
         { (yyval.data) = Tptp_mk_Sources_source((yyvsp[0].data)); }
#line 6575 "parser.tab.c"
    break;

  case 394: /* sources: source "," sources  */
#line 1471 "parser.y"
                       { (yyval.data) = Tptp_mk_Sources_sourceSources((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6581 "parser.tab.c"
    break;

  case 395: /* dag_source: name  */
#line 1475 "parser.y"
       { (yyval.data) = Tptp_mk_DagSource_name((yyvsp[0].data)); }
#line 6587 "parser.tab.c"
    break;

  case 396: /* dag_source: inference_record  */
#line 1476 "parser.y"
                     { (yyval.data) = Tptp_mk_DagSource_inferenceRecord((yyvsp[0].data)); }
#line 6593 "parser.tab.c"
    break;

  case 397: /* inference_record: "inference(" inference_rule "," useful_info "," parents ")"  */
#line 1480 "parser.y"
                                                              { (yyval.data) = Tptp_mk_InferenceRecord_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6599 "parser.tab.c"
    break;

  case 398: /* inference_rule: atomic_word  */
#line 1484 "parser.y"
              { (yyval.data) = Tptp_mk_InferenceRule_mk((yyvsp[0].data)); }
#line 6605 "parser.tab.c"
    break;

  case 399: /* internal_source: "introduced(" intro_type "," useful_info "," parents ")"  */
#line 1488 "parser.y"
                                                           { (yyval.data) = Tptp_mk_InternalSource_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6611 "parser.tab.c"
    break;

  case 400: /* intro_type: atomic_word  */
#line 1492 "parser.y"
              { (yyval.data) = Tptp_mk_IntroType_mk((yyvsp[0].data)); }
#line 6617 "parser.tab.c"
    break;

  case 401: /* external_source: file_source  */
#line 1496 "parser.y"
              { (yyval.data) = Tptp_mk_ExternalSource_fileSource((yyvsp[0].data)); }
#line 6623 "parser.tab.c"
    break;

  case 402: /* external_source: theory  */
#line 1497 "parser.y"
           { (yyval.data) = Tptp_mk_ExternalSource_theory((yyvsp[0].data)); }
#line 6629 "parser.tab.c"
    break;

  case 403: /* external_source: creator_source  */
#line 1498 "parser.y"
                   { (yyval.data) = Tptp_mk_ExternalSource_creatorSource((yyvsp[0].data)); }
#line 6635 "parser.tab.c"
    break;

  case 404: /* file_source: "file(" file_name file_info ")"  */
#line 1502 "parser.y"
                                  { (yyval.data) = Tptp_mk_FileSource_mk((yyvsp[-2].data), (yyvsp[-1].data)); }
#line 6641 "parser.tab.c"
    break;

  case 405: /* file_info: "," name  */
#line 1506 "parser.y"
           { (yyval.data) = Tptp_mk_FileInfo_name((yyvsp[0].data)); }
#line 6647 "parser.tab.c"
    break;

  case 406: /* file_info: %empty  */
#line 1507 "parser.y"
           { (yyval.data) = Tptp_mk_FileInfo_nothing; }
#line 6653 "parser.tab.c"
    break;

  case 407: /* theory: "theory(" theory_name optional_info ")"  */
#line 1511 "parser.y"
                                          { (yyval.data) = Tptp_mk_Theory_mk((yyvsp[-2].data), (yyvsp[-1].data)); }
#line 6659 "parser.tab.c"
    break;

  case 408: /* theory_name: atomic_word  */
#line 1515 "parser.y"
              { (yyval.data) = Tptp_mk_TheoryName_mk((yyvsp[0].data)); }
#line 6665 "parser.tab.c"
    break;

  case 409: /* creator_source: "creator(" creator_name "," useful_info "," parents ")"  */
#line 1519 "parser.y"
                                                          { (yyval.data) = Tptp_mk_CreatorSource_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6671 "parser.tab.c"
    break;

  case 410: /* creator_name: atomic_word  */
#line 1523 "parser.y"
              { (yyval.data) = Tptp_mk_CreatorName_mk((yyvsp[0].data)); }
#line 6677 "parser.tab.c"
    break;

  case 411: /* parents: "[]"  */
#line 1527 "parser.y"
       { (yyval.data) = Tptp_mk_Parents_empty; }
#line 6683 "parser.tab.c"
    break;

  case 412: /* parents: "[" parent_list "]"  */
#line 1528 "parser.y"
                        { (yyval.data) = Tptp_mk_Parents_parentList((yyvsp[-1].data)); }
#line 6689 "parser.tab.c"
    break;

  case 413: /* parent_list: parent_info comma_parent_info_list  */
#line 1532 "parser.y"
                                     { (yyval.data) = Tptp_mk_ParentList_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 6695 "parser.tab.c"
    break;

  case 414: /* comma_parent_info_list: %empty  */
#line 1536 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 6701 "parser.tab.c"
    break;

  case 415: /* comma_parent_info_list: comma_parent_info_list comma_parent_info  */
#line 1537 "parser.y"
                                             { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6707 "parser.tab.c"
    break;

  case 416: /* comma_parent_info: "," parent_info  */
#line 1541 "parser.y"
                  { (yyval.data) = Tptp_mk_CommaParentInfo_mk((yyvsp[0].data)); }
#line 6713 "parser.tab.c"
    break;

  case 417: /* parent_info: source parent_details  */
#line 1545 "parser.y"
                        { (yyval.data) = Tptp_mk_ParentInfo_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6719 "parser.tab.c"
    break;

  case 418: /* parent_details: ":" general_term  */
#line 1549 "parser.y"
                   { (yyval.data) = Tptp_mk_ParentDetails_generalTerm((yyvsp[0].data)); }
#line 6725 "parser.tab.c"
    break;

  case 419: /* parent_details: %empty  */
#line 1550 "parser.y"
           { (yyval.data) = Tptp_mk_ParentDetails_nothing; }
#line 6731 "parser.tab.c"
    break;

  case 420: /* optional_info: "," useful_info  */
#line 1554 "parser.y"
                  { (yyval.data) = Tptp_mk_OptionalInfo_usefulInfo((yyvsp[0].data)); }
#line 6737 "parser.tab.c"
    break;

  case 421: /* optional_info: %empty  */
#line 1555 "parser.y"
           { (yyval.data) = Tptp_mk_OptionalInfo_nothing; }
#line 6743 "parser.tab.c"
    break;

  case 422: /* useful_info: general_list  */
#line 1559 "parser.y"
               { (yyval.data) = Tptp_mk_UsefulInfo_mk((yyvsp[0].data)); }
#line 6749 "parser.tab.c"
    break;

  case 423: /* include: "include(" file_name include_optionals ")."  */
#line 1563 "parser.y"
                                              { (yyval.data) = Tptp_mk_Include_mk((yyvsp[-2].data), (yyvsp[-1].data)); }
#line 6755 "parser.tab.c"
    break;

  case 424: /* include_optionals: %empty  */
#line 1567 "parser.y"
         {(yyval.data) = Tptp_mk_IncludeOptionals_nothing; }
#line 6761 "parser.tab.c"
    break;

  case 425: /* include_optionals: "," formula_selection  */
#line 1568 "parser.y"
                          { (yyval.data) = Tptp_mk_IncludeOptionals_formulaSelection((yyvsp[0].data)); }
#line 6767 "parser.tab.c"
    break;

  case 426: /* include_optionals: "," formula_selection "," space_name  */
#line 1569 "parser.y"
                                         { (yyval.data) = Tptp_mk_IncludeOptionals_formulaSelectionSpaceName((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6773 "parser.tab.c"
    break;

  case 427: /* formula_selection: "[" name_list "]"  */
#line 1573 "parser.y"
                    { (yyval.data) = Tptp_mk_FormulaSelection_nameList((yyvsp[-1].data)); }
#line 6779 "parser.tab.c"
    break;

  case 428: /* formula_selection: "*"  */
#line 1574 "parser.y"
         { (yyval.data) = Tptp_mk_FormulaSelection_star; }
#line 6785 "parser.tab.c"
    break;

  case 429: /* name_list: name  */
#line 1578 "parser.y"
       { (yyval.data) = Tptp_mk_NameList_name((yyvsp[0].data)); }
#line 6791 "parser.tab.c"
    break;

  case 430: /* name_list: name "," name_list  */
#line 1579 "parser.y"
                       { (yyval.data) = Tptp_mk_NameList_nameNameList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6797 "parser.tab.c"
    break;

  case 431: /* space_name: name  */
#line 1583 "parser.y"
       { (yyval.data) = Tptp_mk_SpaceName_mk((yyvsp[0].data)); }
#line 6803 "parser.tab.c"
    break;

  case 432: /* general_term: general_data  */
#line 1587 "parser.y"
               { (yyval.data) = Tptp_mk_GeneralTerm_generalData((yyvsp[0].data)); }
#line 6809 "parser.tab.c"
    break;

  case 433: /* general_term: general_data ":" general_term  */
#line 1588 "parser.y"
                                  { (yyval.data) = Tptp_mk_GeneralTerm_generalDataGeneralTerm((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6815 "parser.tab.c"
    break;

  case 434: /* general_term: general_list  */
#line 1589 "parser.y"
                 { (yyval.data) = Tptp_mk_GeneralTerm_generalList((yyvsp[0].data)); }
#line 6821 "parser.tab.c"
    break;

  case 435: /* general_data: atomic_word  */
#line 1593 "parser.y"
              { (yyval.data) = Tptp_mk_GeneralData_atomicWord((yyvsp[0].data)); }
#line 6827 "parser.tab.c"
    break;

  case 436: /* general_data: general_function  */
#line 1594 "parser.y"
                     { (yyval.data) = Tptp_mk_GeneralData_generalFunction((yyvsp[0].data)); }
#line 6833 "parser.tab.c"
    break;

  case 437: /* general_data: variable  */
#line 1595 "parser.y"
             { (yyval.data) = Tptp_mk_GeneralData_variable((yyvsp[0].data)); }
#line 6839 "parser.tab.c"
    break;

  case 438: /* general_data: number  */
#line 1596 "parser.y"
           { (yyval.data) = Tptp_mk_GeneralData_number((yyvsp[0].data)); }
#line 6845 "parser.tab.c"
    break;

  case 439: /* general_data: distinct_object  */
#line 1597 "parser.y"
                    { (yyval.data) = Tptp_mk_GeneralData_distinctObject((yyvsp[0].data)); }
#line 6851 "parser.tab.c"
    break;

  case 440: /* general_data: formula_data  */
#line 1598 "parser.y"
                 { (yyval.data) = Tptp_mk_GeneralData_formulaData((yyvsp[0].data)); }
#line 6857 "parser.tab.c"
    break;

  case 441: /* general_data: defined_constant  */
#line 1602 "parser.y"
                     { (yyval.data) = Tptp_mk_GeneralData_formulaData(Tptp_mk_FormulaData_fofTerm(
      Tptp_mk_FofTerm_fofFunctionTerm(Tptp_mk_FofFunctionTerm_fofDefinedTerm(
        Tptp_mk_FofDefinedTerm_fofDefinedAtomicTerm(Tptp_mk_FofDefinedAtomicTerm_mk(
          Tptp_mk_FofDefinedPlainTerm_definedConstant((yyvsp[0].data)))))))); }
#line 6866 "parser.tab.c"
    break;

  case 442: /* general_function: atomic_word "(" general_terms ")"  */
#line 1609 "parser.y"
                                    { (yyval.data) = Tptp_mk_GeneralFunction_mk((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6872 "parser.tab.c"
    break;

  case 443: /* formula_data: "$thf(" thf_formula ")"  */
#line 1613 "parser.y"
                          { (yyval.data) = Tptp_mk_FormulaData_thfFormula((yyvsp[-1].data)); }
#line 6878 "parser.tab.c"
    break;

  case 444: /* formula_data: "$tff(" tff_formula ")"  */
#line 1614 "parser.y"
                            { (yyval.data) = Tptp_mk_FormulaData_tffFormula((yyvsp[-1].data)); }
#line 6884 "parser.tab.c"
    break;

  case 445: /* formula_data: "$fof(" fof_formula ")"  */
#line 1615 "parser.y"
                            { (yyval.data) = Tptp_mk_FormulaData_fofFormula((yyvsp[-1].data)); }
#line 6890 "parser.tab.c"
    break;

  case 446: /* formula_data: "$cnf(" cnf_formula ")"  */
#line 1616 "parser.y"
                            { (yyval.data) = Tptp_mk_FormulaData_cnfFormula((yyvsp[-1].data)); }
#line 6896 "parser.tab.c"
    break;

  case 447: /* formula_data: "$fot(" fof_term ")"  */
#line 1617 "parser.y"
                         { (yyval.data) = Tptp_mk_FormulaData_fofTerm((yyvsp[-1].data)); }
#line 6902 "parser.tab.c"
    break;

  case 448: /* general_list: "[]"  */
#line 1621 "parser.y"
       { (yyval.data) = Tptp_mk_GeneralList_empty; }
#line 6908 "parser.tab.c"
    break;

  case 449: /* general_list: "[" general_terms "]"  */
#line 1622 "parser.y"
                          { (yyval.data) = Tptp_mk_GeneralList_generalTerms((yyvsp[-1].data)); }
#line 6914 "parser.tab.c"
    break;

  case 450: /* general_terms: general_term comma_general_term_list  */
#line 1626 "parser.y"
                                       { (yyval.data) = Tptp_mk_GeneralTerms_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 6920 "parser.tab.c"
    break;

  case 451: /* comma_general_term_list: %empty  */
#line 1630 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 6926 "parser.tab.c"
    break;

  case 452: /* comma_general_term_list: comma_general_term_list comma_general_term  */
#line 1631 "parser.y"
                                               { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6932 "parser.tab.c"
    break;

  case 453: /* comma_general_term: "," general_term  */
#line 1635 "parser.y"
                   { (yyval.data) = Tptp_mk_CommaGeneralTerm_mk((yyvsp[0].data)); }
#line 6938 "parser.tab.c"
    break;

  case 454: /* name: atomic_word  */
#line 1639 "parser.y"
              { (yyval.data) = Tptp_mk_Name_atomicWord((yyvsp[0].data)); }
#line 6944 "parser.tab.c"
    break;

  case 455: /* name: integer  */
#line 1640 "parser.y"
            { (yyval.data) = Tptp_mk_Name_integer((yyvsp[0].data)); }
#line 6950 "parser.tab.c"
    break;

  case 456: /* lower_word: "unknown"  */
#line 1644 "parser.y"
          { (yyval.data) = Tptp_mk_LowerWord_mk(lean_mk_string("unknown")); }
#line 6956 "parser.tab.c"
    break;

  case 457: /* lower_word: LOWER_WORD  */
#line 1645 "parser.y"
               { (yyval.data) = Tptp_mk_LowerWord_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 6962 "parser.tab.c"
    break;

  case 458: /* single_quoted: SINGLE_QUOTED  */
#line 1649 "parser.y"
                { (yyval.data) = Tptp_mk_SingleQuoted_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 6968 "parser.tab.c"
    break;

  case 459: /* back_quoted: BACK_QUOTED  */
#line 1653 "parser.y"
              { (yyval.data) = Tptp_mk_BackQuoted_mk(Tptp_mk_UpperWord_mk(lean_mk_string((yyvsp[0].raw)))); free((yyvsp[0].raw)); }
#line 6974 "parser.tab.c"
    break;

  case 460: /* atomic_word: lower_word  */
#line 1657 "parser.y"
             { (yyval.data) = Tptp_mk_AtomicWord_lowerWord((yyvsp[0].data)); }
#line 6980 "parser.tab.c"
    break;

  case 461: /* atomic_word: single_quoted  */
#line 1658 "parser.y"
                  { (yyval.data) = Tptp_mk_AtomicWord_singleQuoted((yyvsp[0].data)); }
#line 6986 "parser.tab.c"
    break;

  case 462: /* atomic_word: back_quoted  */
#line 1659 "parser.y"
                { (yyval.data) = Tptp_mk_AtomicWord_backQuoted((yyvsp[0].data)); }
#line 6992 "parser.tab.c"
    break;

  case 463: /* dollar_word: DOLLAR_WORD  */
#line 1663 "parser.y"
              { (yyval.data) = Tptp_mk_DollarWord_mk(lean_mk_string((yyvsp[0].raw))) ; free((yyvsp[0].raw)); }
#line 6998 "parser.tab.c"
    break;

  case 464: /* dollar_dollar_word: DOLLAR_DOLLAR_WORD  */
#line 1667 "parser.y"
                     { (yyval.data) = Tptp_mk_DollarDollarWord_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 7004 "parser.tab.c"
    break;

  case 465: /* atomic_defined_word: dollar_word  */
#line 1671 "parser.y"
              { (yyval.data) = Tptp_mk_AtomicDefinedWord_mk((yyvsp[0].data)); }
#line 7010 "parser.tab.c"
    break;

  case 466: /* atomic_system_word: dollar_dollar_word  */
#line 1675 "parser.y"
                     { (yyval.data) = Tptp_mk_AtomicSystemWord_mk((yyvsp[0].data)); }
#line 7016 "parser.tab.c"
    break;

  case 467: /* integer: INTEGER  */
#line 1679 "parser.y"
          { (yyval.data) = parse_integer((yyvsp[0].raw)); free((yyvsp[0].raw)); }
#line 7022 "parser.tab.c"
    break;

  case 468: /* rational: RATIONAL  */
#line 1683 "parser.y"
           { (yyval.data) = parse_rational((yyvsp[0].raw)); free((yyvsp[0].raw)); }
#line 7028 "parser.tab.c"
    break;

  case 469: /* real: REAL  */
#line 1687 "parser.y"
       { (yyval.data) = parse_real((yyvsp[0].raw)); free((yyvsp[0].raw)); }
#line 7034 "parser.tab.c"
    break;

  case 470: /* number: integer  */
#line 1691 "parser.y"
          { (yyval.data) = Tptp_mk_Number_integer((yyvsp[0].data)); }
#line 7040 "parser.tab.c"
    break;

  case 471: /* number: rational  */
#line 1692 "parser.y"
             { (yyval.data) = Tptp_mk_Number_rational((yyvsp[0].data)); }
#line 7046 "parser.tab.c"
    break;

  case 472: /* number: real  */
#line 1693 "parser.y"
         { (yyval.data) = Tptp_mk_Number_real((yyvsp[0].data)); }
#line 7052 "parser.tab.c"
    break;

  case 473: /* file_name: atomic_word  */
#line 1697 "parser.y"
              { (yyval.data) = Tptp_mk_FileName_mk((yyvsp[0].data)); }
#line 7058 "parser.tab.c"
    break;


#line 7062 "parser.tab.c"

      default: break;
    }
  /* User semantic actions sometimes alter yychar, and that requires
     that yytoken be updated with the new translation.  We take the
     approach of translating immediately before every use of yytoken.
     One alternative is translating here after every semantic action,
     but that translation would be missed if the semantic action invokes
     YYABORT, YYACCEPT, or YYERROR immediately after altering yychar or
     if it invokes YYBACKUP.  In the case of YYABORT or YYACCEPT, an
     incorrect destructor might then be invoked immediately.  In the
     case of YYERROR or YYBACKUP, subsequent parser actions might lead
     to an incorrect destructor call or verbose syntax error message
     before the lookahead is translated.  */
  YY_SYMBOL_PRINT ("-> $$ =", YY_CAST (yysymbol_kind_t, yyr1[yyn]), &yyval, &yyloc);

  YYPOPSTACK (yylen);
  yylen = 0;

  *++yyvsp = yyval;

  /* Now 'shift' the result of the reduction.  Determine what state
     that goes to, based on the state we popped back to and the rule
     number reduced by.  */
  {
    const int yylhs = yyr1[yyn] - YYNTOKENS;
    const int yyi = yypgoto[yylhs] + *yyssp;
    yystate = (0 <= yyi && yyi <= YYLAST && yycheck[yyi] == *yyssp
               ? yytable[yyi]
               : yydefgoto[yylhs]);
  }

  goto yynewstate;


/*--------------------------------------.
| yyerrlab -- here on detecting error.  |
`--------------------------------------*/
yyerrlab:
  /* Make sure we have latest lookahead translation.  See comments at
     user semantic actions for why this is necessary.  */
  yytoken = yychar == TOK_YYEMPTY ? YYSYMBOL_YYEMPTY : YYTRANSLATE (yychar);
  /* If not already recovering from an error, report this error.  */
  if (!yyerrstatus)
    {
      ++yynerrs;
      yyerror (scanner, context, YY_("syntax error"));
    }

  if (yyerrstatus == 3)
    {
      /* If just tried and failed to reuse lookahead token after an
         error, discard it.  */

      if (yychar <= TOK_YYEOF)
        {
          /* Return failure if at end of input.  */
          if (yychar == TOK_YYEOF)
            YYABORT;
        }
      else
        {
          yydestruct ("Error: discarding",
                      yytoken, &yylval, scanner, context);
          yychar = TOK_YYEMPTY;
        }
    }

  /* Else will try to reuse lookahead token after shifting the error
     token.  */
  goto yyerrlab1;


/*---------------------------------------------------.
| yyerrorlab -- error raised explicitly by YYERROR.  |
`---------------------------------------------------*/
yyerrorlab:
  /* Pacify compilers when the user code never invokes YYERROR and the
     label yyerrorlab therefore never appears in user code.  */
  if (0)
    YYERROR;
  ++yynerrs;

  /* Do not reclaim the symbols of the rule whose action triggered
     this YYERROR.  */
  YYPOPSTACK (yylen);
  yylen = 0;
  YY_STACK_PRINT (yyss, yyssp);
  yystate = *yyssp;
  goto yyerrlab1;


/*-------------------------------------------------------------.
| yyerrlab1 -- common code for both syntax error and YYERROR.  |
`-------------------------------------------------------------*/
yyerrlab1:
  yyerrstatus = 3;      /* Each real token shifted decrements this.  */

  /* Pop stack until we find a state that shifts the error token.  */
  for (;;)
    {
      yyn = yypact[yystate];
      if (!yypact_value_is_default (yyn))
        {
          yyn += YYSYMBOL_YYerror;
          if (0 <= yyn && yyn <= YYLAST && yycheck[yyn] == YYSYMBOL_YYerror)
            {
              yyn = yytable[yyn];
              if (0 < yyn)
                break;
            }
        }

      /* Pop the current state because it cannot handle the error token.  */
      if (yyssp == yyss)
        YYABORT;


      yydestruct ("Error: popping",
                  YY_ACCESSING_SYMBOL (yystate), yyvsp, scanner, context);
      YYPOPSTACK (1);
      yystate = *yyssp;
      YY_STACK_PRINT (yyss, yyssp);
    }

  YY_IGNORE_MAYBE_UNINITIALIZED_BEGIN
  *++yyvsp = yylval;
  YY_IGNORE_MAYBE_UNINITIALIZED_END


  /* Shift the error token.  */
  YY_SYMBOL_PRINT ("Shifting", YY_ACCESSING_SYMBOL (yyn), yyvsp, yylsp);

  yystate = yyn;
  goto yynewstate;


/*-------------------------------------.
| yyacceptlab -- YYACCEPT comes here.  |
`-------------------------------------*/
yyacceptlab:
  yyresult = 0;
  goto yyreturnlab;


/*-----------------------------------.
| yyabortlab -- YYABORT comes here.  |
`-----------------------------------*/
yyabortlab:
  yyresult = 1;
  goto yyreturnlab;


/*-----------------------------------------------------------.
| yyexhaustedlab -- YYNOMEM (memory exhaustion) comes here.  |
`-----------------------------------------------------------*/
yyexhaustedlab:
  yyerror (scanner, context, YY_("memory exhausted"));
  yyresult = 2;
  goto yyreturnlab;


/*----------------------------------------------------------.
| yyreturnlab -- parsing is finished, clean up and return.  |
`----------------------------------------------------------*/
yyreturnlab:
  if (yychar != TOK_YYEMPTY)
    {
      /* Make sure we have latest lookahead translation.  See comments at
         user semantic actions for why this is necessary.  */
      yytoken = YYTRANSLATE (yychar);
      yydestruct ("Cleanup: discarding lookahead",
                  yytoken, &yylval, scanner, context);
    }
  /* Do not reclaim the symbols of the rule whose action triggered
     this YYABORT or YYACCEPT.  */
  YYPOPSTACK (yylen);
  YY_STACK_PRINT (yyss, yyssp);
  while (yyssp != yyss)
    {
      yydestruct ("Cleanup: popping",
                  YY_ACCESSING_SYMBOL (+*yyssp), yyvsp, scanner, context);
      YYPOPSTACK (1);
    }
#ifndef yyoverflow
  if (yyss != yyssa)
    YYSTACK_FREE (yyss);
#endif

  return yyresult;
}

#line 1700 "parser.y"


void yyerror(yyscan_t scanner, TptpParseContext *context, const char *message) {
  (void)scanner;
  (void)message;
  context->error = true;
}
