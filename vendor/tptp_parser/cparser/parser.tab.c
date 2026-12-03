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
/* An application formula as a parenthesized unit formula. */
static lean_object *thf_apply_unit(lean_object *apply) {
  return Tptp_mk_ThfUnitFormula_thfUnitaryFormula(
    Tptp_mk_ThfUnitaryFormula_thfLogicFormula(
      Tptp_mk_ThfLogicFormula_thfBinaryFormula(
        Tptp_mk_ThfBinaryFormula_thfBinaryAssoc(
          Tptp_mk_ThfBinaryAssoc_thfApplyFormula(apply)))));
}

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


#line 152 "parser.tab.c"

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
#define YYLAST   3419

/* YYNTOKENS -- Number of terminals.  */
#define YYNTOKENS  80
/* YYNNTS -- Number of nonterminals.  */
#define YYNNTS  249
/* YYNRULES -- Number of rules.  */
#define YYNRULES  477
/* YYNSTATES -- Number of states.  */
#define YYNSTATES  818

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
       0,   458,   458,   462,   466,   467,   471,   472,   476,   477,
     478,   479,   480,   481,   485,   489,   493,   497,   501,   505,
     509,   513,   514,   518,   519,   523,   524,   525,   529,   530,
     531,   532,   533,   534,   538,   539,   540,   544,   547,   548,
     549,   553,   554,   555,   559,   560,   564,   565,   571,   579,
     580,   584,   585,   586,   591,   596,   602,   603,   607,   608,
     609,   610,   614,   618,   622,   626,   627,   631,   635,   636,
     640,   644,   648,   649,   650,   651,   655,   656,   660,   661,
     662,   663,   664,   668,   669,   673,   677,   681,   685,   686,
     690,   691,   695,   696,   700,   704,   705,   709,   710,   711,
     715,   716,   717,   718,   719,   723,   724,   728,   729,   730,
     734,   738,   742,   743,   747,   751,   752,   756,   757,   758,
     762,   766,   770,   771,   772,   776,   777,   781,   782,   786,
     787,   791,   795,   799,   803,   804,   805,   809,   810,   811,
     812,   813,   814,   818,   819,   823,   827,   828,   832,   833,
     837,   838,   842,   843,   844,   849,   854,   860,   861,   865,
     866,   867,   868,   872,   876,   880,   881,   885,   886,   890,
     894,   895,   899,   903,   907,   908,   909,   913,   914,   918,
     922,   923,   924,   925,   929,   933,   934,   938,   942,   943,
     947,   948,   952,   953,   957,   961,   962,   966,   967,   971,
     975,   976,   977,   981,   982,   983,   984,   985,   989,   990,
     994,   998,   999,  1003,  1007,  1008,  1012,  1013,  1017,  1018,
    1019,  1023,  1027,  1028,  1029,  1033,  1034,  1038,  1039,  1040,
    1041,  1042,  1043,  1047,  1048,  1052,  1056,  1057,  1061,  1065,
    1066,  1070,  1074,  1078,  1082,  1083,  1087,  1088,  1092,  1093,
    1097,  1101,  1102,  1106,  1107,  1111,  1112,  1116,  1120,  1124,
    1128,  1129,  1130,  1131,  1135,  1136,  1140,  1141,  1145,  1149,
    1150,  1154,  1155,  1156,  1160,  1161,  1165,  1169,  1170,  1174,
    1175,  1179,  1180,  1184,  1185,  1189,  1193,  1194,  1198,  1199,
    1200,  1204,  1208,  1209,  1213,  1214,  1215,  1219,  1223,  1224,
    1228,  1232,  1236,  1240,  1241,  1245,  1246,  1250,  1254,  1255,
    1259,  1260,  1264,  1265,  1269,  1270,  1274,  1275,  1276,  1280,
    1281,  1285,  1286,  1290,  1294,  1295,  1299,  1303,  1304,  1308,
    1309,  1313,  1314,  1315,  1316,  1320,  1321,  1322,  1326,  1327,
    1331,  1332,  1333,  1337,  1338,  1342,  1346,  1347,  1351,  1352,
    1356,  1357,  1361,  1362,  1363,  1364,  1365,  1366,  1370,  1371,
    1375,  1379,  1383,  1387,  1391,  1395,  1399,  1403,  1404,  1408,
    1409,  1413,  1417,  1421,  1425,  1429,  1433,  1437,  1441,  1445,
    1449,  1450,  1454,  1455,  1456,  1457,  1458,  1462,  1466,  1467,
    1471,  1475,  1480,  1481,  1482,  1483,  1484,  1488,  1489,  1493,
    1494,  1498,  1502,  1506,  1510,  1514,  1515,  1516,  1520,  1524,
    1525,  1529,  1533,  1537,  1541,  1545,  1546,  1550,  1554,  1555,
    1559,  1563,  1567,  1568,  1572,  1573,  1577,  1581,  1585,  1586,
    1587,  1591,  1592,  1596,  1597,  1601,  1605,  1606,  1607,  1611,
    1612,  1613,  1614,  1615,  1616,  1620,  1627,  1631,  1632,  1633,
    1634,  1635,  1639,  1640,  1644,  1648,  1649,  1653,  1657,  1658,
    1662,  1663,  1667,  1671,  1675,  1676,  1677,  1681,  1685,  1689,
    1693,  1697,  1701,  1705,  1709,  1710,  1711,  1715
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

#define YYPACT_NINF (-510)

#define yypact_value_is_default(Yyn) \
  ((Yyn) == YYPACT_NINF)

#define YYTABLE_NINF (-371)

#define yytable_value_is_error(Yyn) \
  0

/* YYPACT[STATE-NUM] -- Index in YYTABLE of the portion describing
   STATE-NUM.  */
static const yytype_int16 yypact[] =
{
    -510,    75,  -510,  1136,  -510,   421,   421,   343,   421,   421,
     421,   421,  -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,
    -510,  -510,  -510,  -510,  -510,  -510,    59,  -510,  -510,  -510,
    -510,  -510,    96,  -510,   111,   194,   206,   229,   240,    60,
      60,   103,   261,    60,    60,    60,    60,   289,   307,   314,
     421,  -510,   322,  -510,   325,   331,   344,   348,  1546,  1138,
    1116,   329,   360,   421,  1394,  1943,  3186,  1116,  -510,  -510,
    -510,  -510,  -510,  -510,  1546,  1569,  -510,  -510,  -510,  -510,
    -510,  -510,  -510,   195,  -510,  -510,   228,   283,   305,  -510,
     363,   328,  -510,  -510,   381,  -510,   408,  -510,   419,  -510,
    -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,
    -510,  -510,  1546,  1116,  1579,  1943,  3186,  1138,  -510,  -510,
    -510,  -510,  -510,  -510,   417,  -510,  -510,  -510,   435,  -510,
    -510,  1116,  -510,  1318,  -510,  -510,   363,  -510,  -510,  -510,
    -510,   395,   447,   678,  -510,   608,   780,  -510,  -510,  -510,
     448,   427,  1318,  -510,   421,  -510,  -510,   431,  1729,  -510,
     363,  -510,  -510,  -510,   457,   466,   467,   857,  1943,  -510,
    2132,  -510,  -510,   102,  -510,   477,  -510,   363,  -510,  -510,
    -510,  -510,   438,   485,  1139,   940,  -510,  -510,   975,  -510,
    -510,   137,  -510,  -510,  -510,   979,  -510,  -510,  -510,   305,
     448,  -510,  -510,  -510,  -510,   473,  -510,  2132,   468,  -510,
    -510,   124,   156,   524,  -510,   528,   189,   531,  -510,   442,
    -510,  -510,  1606,  2843,  -510,  -510,  -510,  -510,  -510,  -510,
    -510,  -510,  3263,  -510,  -510,   102,   363,  -510,  -510,  -510,
    -510,   484,   536,   404,   591,   845,  -510,  3263,   434,  -510,
    -510,   143,  -510,  -510,  -510,   828,  -510,  -510,   305,   448,
    -510,  -510,   486,  -510,  -510,   496,   499,  -510,  -510,  -510,
    -510,  -510,   523,  2371,  -510,  -510,  -510,  -510,   246,   533,
     156,   557,  -510,   565,   189,   571,  -510,  -510,   476,   363,
    -510,   575,  1579,  -510,   564,  -510,  1579,  -510,  1579,   925,
     580,  1100,  1579,  1579,  1579,   582,   586,  -510,  -510,  -510,
     587,   590,   592,  -510,   567,  1138,  1138,   600,   611,  1318,
    -510,   584,   612,  1318,  1318,  1318,  -510,  -510,  -510,  -510,
     569,  -510,  1318,  1318,  -510,   236,   642,  -510,  -510,  -510,
    -510,   642,   625,   629,  1807,   117,   117,   628,  -510,  -510,
    -510,  -510,  -510,   633,  2132,  -510,  -510,   241,   607,  -510,
    -510,   481,    62,  -510,  -510,  -510,   594,   635,  2132,  2132,
    2132,  2132,  2132,  -510,  2132,  2102,  2102,   313,   648,  -510,
    -510,  -510,  -510,   490,  -510,  -510,   642,  -510,   616,  2132,
    2132,  2132,   730,   730,   650,  -510,   660,  -510,   569,  -510,
     652,   668,   672,  2371,  -510,  -510,   533,  -510,  3109,  -510,
     632,  -510,  -510,   110,   681,  2371,  2371,  2371,  3263,  2371,
    2371,  2371,  3263,   666,   673,  -510,  -510,   532,  -510,  -510,
    3263,  2473,  2473,   367,  1225,  1225,  1225,  1225,  1225,   642,
    -510,  -510,  -510,  -510,  -510,  3263,   616,  2371,  3263,  3263,
    3263,   692,  -510,   698,  -510,  -510,   925,   343,   343,   343,
     343,   343,  -510,   697,  -510,  -510,  -510,  -510,  -510,  -510,
    -510,  -510,  -510,  -510,   709,   707,   712,   714,  -510,  -510,
    -510,  -510,  -510,   716,  -510,  -510,   717,  -510,  -510,   718,
    -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,   694,
     721,   702,   722,  -510,   713,  -510,  -510,  1807,  1807,  -510,
    -510,  -510,   677,   682,  -510,  -510,   708,  -510,   737,  -510,
    -510,  -510,  -510,   723,   753,   649,   551,   754,  -510,   406,
    -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,
    -510,  -510,  2132,  -510,  -510,  -510,  -510,  -510,  2132,   731,
    -510,  -510,  -510,   740,   758,   762,   736,   768,  3340,   553,
    -510,  -510,   770,  -510,  2277,  -510,  -510,  -510,  -510,  -510,
     666,   673,  -510,  -510,  -510,   666,   673,  -510,  3109,  -510,
    -510,  -510,  -510,  -510,  3109,  -510,  -510,   727,  -510,  -510,
    -510,  -510,  -510,  -510,   738,   775,   778,   666,   673,   767,
    -510,   727,  -510,  -510,  -510,  -510,   792,  -510,   799,   805,
    -510,  -510,   804,   781,   807,  -510,   810,   811,  -510,   812,
    -510,   697,  -510,   370,  -510,  -510,  1579,  -510,  -510,  1138,
    -510,  -510,  1318,  -510,   813,   642,   814,   642,   489,   817,
     362,   823,    74,   821,   816,   489,   642,   489,  -510,   117,
    2132,  -510,   829,  -510,   831,  -510,  2132,  -510,  2102,   827,
    -510,   840,   859,  -510,  -510,   864,   866,   860,  -510,  -510,
    -510,  -510,   730,  3263,   831,   868,  -510,  3263,  -510,  2655,
     827,  -510,   867,   869,  -510,  -510,   875,   876,   874,   642,
    3263,  -510,  -510,  -510,   925,  -510,   370,   421,   884,   370,
     370,   885,  -510,  -510,  -510,  -510,  -510,  1318,  -510,  1419,
    -510,   489,  -510,  -510,   489,  -510,  -510,   489,  1807,  -510,
    -510,   862,   888,   887,  -510,   880,   889,   870,   369,  2132,
    -510,  2132,  -510,  -510,  -510,   406,  -510,  -510,  2132,  -510,
     831,   898,   878,  3263,  3263,  -510,  -510,  -510,  -510,  2277,
    -510,  -510,  -510,  -510,  -510,  -510,   906,  -510,  -510,   909,
     910,  -510,  -510,  -510,   823,  -510,  -510,  -510,   908,   489,
    -510,   791,  -510,   916,  -510,  -510,  -510,  3263,  -510,  -510,
     917,  -510,   547,   547,   547,  1894,  -510,  -510,  -510,  -510,
    -510,   925,  -510,   920,   927,   929,   941,  -510,  -510,  -510,
     918,   902,  -510,  -510,  -510,  -510,   941,   935,  1138,  -510,
    -510,   933,   886,  -510,  -510,   925,  -510,  -510
};

/* YYDEFACT[STATE-NUM] -- Default reduction number in state STATE-NUM.
   Performed when YYTABLE does not specify something else to do.  Zero
   means the default is an error.  */
static const yytype_int16 yydefact[] =
{
       4,     0,     2,     3,     1,     0,     0,     0,     0,     0,
       0,     0,     5,     6,    13,     8,     9,    10,    11,    12,
       7,   462,   463,   461,   471,   460,     0,   464,   465,   466,
     458,   459,     0,   477,   428,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,    23,     0,
       0,   432,   429,   427,     0,     0,     0,     0,     0,     0,
       0,     0,   433,     0,     0,     0,     0,     0,   387,   467,
     468,   390,   473,   472,     0,     0,   334,   331,   294,   295,
     298,   299,   296,   297,   317,   306,   300,   302,     0,   314,
      22,   327,   329,   303,   374,   308,   376,   310,   378,   389,
     305,   391,   315,   375,   469,   470,   377,   379,   474,   475,
     476,   388,     0,     0,     0,     0,     0,     0,   452,   445,
     376,   443,   441,    24,   436,   440,   444,   438,   439,   442,
     350,     0,   351,     0,   321,   360,    22,   269,   271,   274,
     275,   277,   278,   287,   284,     0,   286,   288,   289,   270,
       0,     0,     0,   431,     0,   430,   435,     0,     0,   265,
      22,   264,   266,   267,     0,   303,   310,     0,     0,   263,
       0,   260,   208,     0,   262,     0,   349,    22,   134,   139,
     143,   144,   146,   147,     0,   152,   161,   159,   153,   170,
     171,   160,   174,   175,   179,   154,   176,   183,   182,     0,
     205,   135,   136,   141,   142,     0,   347,     0,     0,   348,
     346,     0,   177,   374,   180,   376,   185,   378,   204,   163,
     382,   343,     0,     0,   372,   344,   383,   341,   342,   386,
     384,   385,     0,   105,   340,     0,    22,    25,    30,    34,
      35,    41,    42,    43,     0,    51,    58,     0,    52,    68,
      69,    59,    72,    73,    79,    53,    74,    82,     0,    77,
      75,    26,     0,    36,   122,   123,   124,    27,    32,    33,
      81,   339,     0,     0,   336,   337,   335,   338,     0,     0,
      76,   374,    78,   376,    86,   378,    84,    83,    60,    22,
      15,     0,     0,   332,     0,   373,     0,   371,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   316,   307,   318,
       0,     0,     0,   455,     0,     0,     0,     0,     0,     0,
     324,     0,     0,     0,     0,     0,   354,   352,   355,   353,
       0,   357,     0,     0,   361,     0,     0,   287,   283,   286,
     434,     0,     0,     0,     0,     0,     0,     0,   188,   369,
     374,   370,   378,     0,     0,   200,   211,   202,     0,   177,
     185,   201,     0,   380,   381,   258,     0,     0,     0,     0,
       0,     0,     0,   363,     0,     0,     0,     0,     0,   172,
     157,   158,   156,   160,   155,   205,     0,   345,     0,     0,
       0,     0,     0,     0,     0,    88,     0,   359,   360,   358,
       0,     0,     0,   104,   100,   101,   102,   103,     0,   112,
       0,    76,    86,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,    63,    62,    51,    52,    59,    53,    77,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
      70,    56,    57,    55,    54,     0,     0,     0,     0,     0,
       0,     0,   328,     0,   301,   285,     0,     0,     0,     0,
       0,     0,   392,   425,   393,   400,   394,   395,   405,   406,
     407,   399,    20,   330,     0,   312,     0,     0,   450,   449,
     451,   448,   447,   454,   453,   437,     0,   290,   320,   323,
     322,    19,   280,   282,   281,   356,   279,   276,   319,     0,
     292,     0,   165,   167,   168,   215,    18,     0,     0,   214,
     217,   219,     0,   216,   218,   232,     0,   227,   364,   228,
     229,   365,   366,     0,   190,     0,   162,   210,   209,     0,
     251,   261,    17,   149,   152,   153,   154,   151,   150,   148,
     145,   242,     0,   203,   184,   206,   173,   243,     0,     0,
     241,   367,   368,     0,     0,     0,     0,    90,     0,    61,
      80,   116,   111,   106,     0,   244,    16,    45,    47,    50,
      40,    38,    46,    49,    44,    39,    37,   132,     0,    97,
      85,    98,    71,   133,     0,   120,    59,   125,   126,    60,
     127,   129,   128,   130,     0,    65,     0,   121,     0,   120,
     115,   117,   119,   118,   131,    48,     0,   110,     0,     0,
      14,   333,   397,     0,     0,   414,   410,     0,   402,     0,
     404,   425,   412,     0,    21,   304,     0,   309,   311,     0,
     456,   446,     0,   325,     0,     0,     0,     0,     0,     0,
       0,   225,     0,   239,     0,     0,     0,     0,   189,     0,
       0,   195,     0,   192,     0,   196,     0,   212,     0,     0,
     257,     0,   253,   256,   255,     0,     0,     0,   178,   181,
     186,    89,     0,     0,     0,     0,    92,     0,   113,     0,
       0,   250,     0,   246,   249,   248,     0,     0,     0,     0,
       0,   107,   108,   109,     0,   396,     0,     0,     0,     0,
       0,     0,   424,   426,   313,   457,   326,     0,   293,     0,
     166,     0,   169,   220,     0,   231,   226,     0,     0,   238,
     235,     0,   233,     0,   191,   174,   197,     0,   202,     0,
     362,     0,   213,   259,   252,     0,   207,   199,     0,    91,
     112,    95,     0,     0,     0,   114,   104,   102,   245,     0,
      99,    61,    64,    66,    67,   398,     0,   409,   408,     0,
       0,   411,   291,   268,     0,   236,   237,   240,     0,     0,
     230,     0,   193,     0,   194,   254,   164,     0,    93,    94,
       0,   247,     0,     0,     0,     0,   234,   198,   187,    96,
      87,     0,   415,     0,     0,     0,     0,   224,   221,   222,
     423,     0,   418,   413,   401,   403,     0,     0,     0,   421,
     416,   417,     0,   223,   422,     0,   419,   420
};

/* YYPGOTO[NTERM-NUM].  */
static const yytype_int16 yypgoto[] =
{
    -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,
    -510,  -510,  -510,    37,   997,   848,    76,  -510,  -510,  -510,
    -510,  -510,   -80,   106,  -510,   932,  -510,  -510,   284,  -510,
     115,  -210,  -150,  1224,  -510,  -510,  -510,   653,  -510,  -510,
    -510,   302,  -510,   420,   200,  -117,  -510,    -2,  -510,  -275,
    -202,  -510,  -510,  -161,   294,  -273,  -510,  -510,  -349,  -510,
    -510,  -510,  -509,  -510,   881,   -38,  -510,  -510,  -510,  -510,
    -510,  -265,  -510,   -64,  -510,  -510,  -344,  -510,  -510,  -224,
     784,   788,   174,  -481,  -510,  -510,   -13,  -510,  -510,  -510,
     336,  -510,   472,  -510,   247,  -510,  -359,  -257,    45,  -252,
    -510,  -510,   -14,   667,   493,   227,  -510,  -470,   134,   251,
     225,  -510,  -510,   304,  -510,  -483,  -510,  -510,   274,  -510,
    -510,  -510,   303,  -510,  -510,   815,  -485,   515,  -510,   330,
    -510,   -11,   -65,  -510,  -510,  -510,  -510,  -510,  -124,   -42,
    -121,  -105,  -510,   413,    20,  -510,  -510,  -510,  -510,  -510,
     -57,  -510,  -510,    21,    65,  -222,   -54,  -510,   921,   719,
    -510,  -510,  -510,   113,  -510,   748,  -510,  -140,  -510,  -291,
     773,  -510,   645,    55,   -48,  -510,  1396,   -61,   399,  -208,
    -510,  -510,  -510,   614,   -17,  -108,   -68,   -29,  1150,  1537,
     656,   763,  1924,  2297,  -510,  -510,   -50,  2434,  -510,   -41,
    -274,   364,  -510,  -510,  -510,  -510,  -510,  -510,  -510,  -510,
    -510,  -510,  -510,  -510,  -319,  -510,  -510,  -510,   262,  -510,
     441,  -463,  -510,  -510,  -510,   922,  -510,   -45,  -510,  -510,
    -510,  -314,   764,  -510,  -510,    30,  1211,  -510,  -510,    -5,
    -510,  -510,  -231,  -510,     2,  -510,  -510,   -30,   623
};

/* YYDEFGOTO[NTERM-NUM].  */
static const yytype_int16 yydefgoto[] =
{
       0,     1,     2,     3,    12,    13,    14,   289,    15,    16,
      17,    18,    19,   300,    47,   236,   409,   238,   239,   240,
     241,   242,   243,   244,   440,   245,   246,   247,   594,   595,
     248,   249,   250,   251,   252,   253,   254,   255,   256,   257,
     394,   556,   675,   741,   742,   258,   401,   429,   260,   606,
     607,   562,   678,   261,   600,   262,   602,   263,   264,   265,
     266,   267,   268,   269,   177,   355,   179,   180,   181,   182,
     183,   184,   379,   185,   186,   187,   501,   502,   503,   188,
     189,   190,   191,   192,   193,   194,   195,   196,   197,   347,
     523,   652,   726,   654,   727,   198,   356,   199,   385,   358,
     527,   657,   342,   643,   510,   511,   798,   512,   513,   723,
     514,   642,   515,   644,   202,   203,   204,   270,   682,   683,
     684,   205,   661,   662,   663,   362,   664,   271,   160,   161,
     162,   136,   137,   138,   139,   140,   141,   142,   143,   144,
     145,   146,   147,   499,   148,    78,    79,    80,    81,    82,
      83,    84,    85,    86,    87,   474,    88,    89,   149,   150,
     321,   489,   633,   163,    91,    92,   272,   273,   274,   275,
     388,   207,   276,   209,   404,   405,   277,   377,   743,   374,
     517,   518,   519,   550,   164,   296,   279,   407,   411,   281,
     282,   283,   412,   285,   365,   286,    99,   287,   101,   288,
     612,   613,   464,   465,   617,   466,   619,   467,   468,   698,
     469,   621,   470,   614,   793,   801,   811,   816,   802,   809,
     624,   702,    20,    42,    52,    61,   155,   313,   124,   125,
     126,   127,   314,   483,   630,   471,    27,    28,    29,   103,
     104,   105,   106,   107,   108,   109,   110,   111,    34
};

/* YYTABLE[YYPACT[STATE-NUM]] -- What to do in state STATE-NUM.  If
   positive, shift that token.  If negative, reduce the rule whose
   number is the opposite.  If YYTABLE_NINF, syntax error.  */
static const yytype_int16 yytable[] =
{
      30,    30,    33,    30,    30,    30,    30,    31,    31,   121,
      31,    31,    31,    31,   123,   541,    76,   102,   122,   102,
     297,   294,    76,   102,   219,   463,   102,   178,   337,   129,
     410,   338,    76,   102,   102,    26,    32,   640,    35,    36,
      37,    38,   549,   430,   651,    30,   660,   339,   211,   278,
     159,   201,    31,   516,   128,   681,   290,   307,    30,   298,
     310,   395,   402,   442,   259,    31,   317,   121,   320,    23,
      76,   102,   102,   102,   219,     4,   122,   178,    77,   685,
      62,   476,   477,   403,    77,   588,   529,   129,    39,   335,
     102,   375,   102,   156,    77,   293,   603,   333,   211,   278,
     716,   201,   306,   533,   537,   538,   539,   540,    69,    70,
     200,   102,   128,   522,   259,   151,    76,   102,   544,   546,
      21,    22,   151,   443,    70,    40,    23,   219,    25,   219,
     353,   297,    77,   530,   564,   308,   372,   553,   554,   555,
      41,   345,   237,   380,   535,   535,   535,   535,   535,    30,
     431,   717,  -203,   348,    50,   406,    31,   344,   -97,   387,
     200,   587,   590,   591,   592,   593,   219,   423,   151,   725,
     376,    90,   601,   322,   608,   609,  -203,   373,    77,   309,
      51,   565,   -97,   373,    62,    25,   151,   291,   151,  -369,
     297,  -369,   237,   442,   384,   418,   422,   343,   433,   337,
     337,   337,   492,   493,   494,   396,   396,   151,   337,   337,
    -316,   496,   497,   200,   367,   357,   516,   516,   339,   339,
     339,   259,  -370,    43,  -370,   305,   297,   339,   339,   432,
     259,   402,   557,   756,  -316,    44,   759,   760,   294,   307,
     681,   307,   454,  -307,   455,   307,   307,   307,   475,   475,
     475,   102,   660,   443,   317,   102,  -205,   102,    45,    76,
     102,   102,   102,   102,   685,   121,   121,  -307,   403,    46,
     485,   291,   334,   414,   122,   122,   522,   522,   102,   445,
    -205,   387,   102,   102,   102,   129,   129,   133,    53,   134,
     651,   102,   102,   710,    30,   500,   666,   732,  -318,   400,
     504,    31,   721,   520,   534,   534,   534,   534,   534,   703,
     128,   128,   453,   219,   580,   582,   353,   308,    58,   308,
     295,    77,  -318,   308,   308,   308,   451,   219,   219,   219,
     219,   219,   524,   219,   545,   545,   812,    59,   570,   521,
     406,   603,   575,    60,   224,   504,    21,    22,   219,   219,
     219,    63,    23,   424,    64,   536,   536,   536,   536,   536,
      65,   309,   426,   309,   170,   597,   172,   309,   309,   309,
     773,   551,   774,    66,   151,   396,   396,    67,   151,   151,
     151,   383,   703,   153,  -205,   703,   703,   151,   151,   154,
     581,   581,   299,   589,   589,   589,   589,   589,   596,   200,
     334,   733,   301,  -196,   704,   302,   259,   522,  -205,    21,
      22,    25,    69,    70,   522,    23,   522,   601,   232,   357,
     233,   117,   547,   118,    21,    22,   167,   516,   259,   551,
      23,   583,   303,    24,   357,   357,   357,   645,   403,   714,
     326,   327,   328,   304,   403,   329,   259,   259,   259,   417,
     315,    30,   615,    33,   618,   620,   622,  -206,    31,   316,
     -29,   -29,   -29,   -29,   794,   795,   520,   520,   -29,   323,
     324,   410,   430,   776,    25,   173,   330,   331,   336,   334,
     522,  -206,   341,   522,   400,   658,   522,   522,   -29,    25,
     344,   -98,    21,    22,   516,    69,  -204,    71,    23,  -369,
    -370,   219,   521,   521,   665,  -203,   577,   219,   369,   366,
     406,   557,   368,   711,   535,   -98,   406,   800,   378,   386,
    -204,   567,   568,   569,   571,   572,   573,   574,   576,  -203,
     426,   426,   426,   426,   426,   426,   426,   426,   522,   746,
     508,   800,   383,   383,   383,   383,   383,   -97,   389,   543,
     543,   598,   390,   605,   522,   391,   259,    25,   415,   416,
     426,   434,   426,   435,   436,   522,  -207,   706,   -99,   307,
     655,   -97,   475,   437,   439,   522,   259,   438,   447,   121,
     206,   448,   259,   337,   705,   102,   762,   200,   122,   449,
    -207,   102,   -99,   357,   500,   450,   504,   520,   791,   129,
     792,   452,   339,   224,   520,   504,   520,   472,   478,   219,
     597,   747,   479,   480,   419,   219,   481,   545,   482,    21,
      22,   484,    69,    70,   128,    23,   487,   326,   327,   328,
     206,   325,   329,   521,   674,   524,   420,   488,   490,   491,
     521,   641,   521,   495,   326,   327,   328,   308,   596,   329,
      71,   505,    21,    22,   686,   396,   506,   525,    23,   526,
     687,   528,   532,   330,   331,   421,   102,    76,   102,   531,
     520,   259,   548,   520,   534,   259,   520,   520,   559,   558,
     330,   331,   332,   206,    25,   206,   563,   151,   219,    30,
     219,   309,    30,   445,   560,   728,    31,   219,   561,    31,
     650,   357,   172,   659,  -272,  -272,   521,  -272,   566,   521,
     208,   417,   521,   521,    95,   119,    95,    25,   420,   610,
      95,   214,   206,    95,   611,   536,   623,   757,   520,    77,
      95,    95,  -272,    21,    22,   625,   626,    70,   627,    23,
     628,   259,   259,   631,   520,   629,   638,   632,   634,   740,
     635,   637,   645,   745,   392,   520,   636,  -225,   121,   646,
     208,   647,   151,   814,   521,   520,   668,   122,    95,    95,
      95,   214,   712,   119,   357,   259,   357,   648,   129,   720,
     521,   722,   649,   656,   669,   667,    30,    95,   670,    95,
     671,   521,   688,    31,    21,    22,   598,   672,    25,   677,
      23,   521,   434,   128,   689,   426,  -273,  -273,    95,  -273,
      30,   690,   -51,   208,    95,   208,   655,    31,   691,   779,
     780,    96,   120,    96,   214,   692,   214,    96,   215,   363,
      96,   693,   543,   694,  -273,   695,   696,    96,    96,   697,
     699,   700,   170,   713,   172,   764,   707,   709,   765,   715,
     718,   766,   208,   674,   -31,   -31,   -31,   -31,   729,    25,
      21,    22,   -31,   214,    70,   730,    23,   373,   734,   206,
     719,   -28,   -28,   -28,   -28,    96,    96,    96,   215,   -28,
     120,   345,   -31,   206,   206,   206,   206,   206,   735,   206,
     736,   363,   737,   738,    96,   748,    96,   744,   749,   -28,
     428,   750,   751,   722,   206,   206,   206,   752,   346,   659,
     758,   761,   383,   770,  -195,    96,   768,   769,   771,   799,
    -120,    96,  -120,  -120,   772,    25,   444,   777,    21,    22,
     641,   215,   778,   215,    23,   782,   120,    24,   783,   784,
     641,   785,   788,   790,    21,    22,   803,    69,    95,    71,
      23,   808,    95,   804,    95,   805,   810,    95,    95,    95,
      95,   813,   815,   714,   312,   806,  -137,  -137,  -137,  -137,
     215,   119,   119,   753,   739,    95,   456,   789,   676,    95,
      95,    95,   457,   458,   754,   724,   459,   460,    95,    95,
     461,   381,   508,   462,  -137,   382,   311,   653,   120,   208,
     639,  -138,  -138,  -138,  -138,  -140,  -140,  -140,  -140,    25,
     214,   509,   797,   208,   208,   208,   208,   208,   787,   208,
     786,   807,   767,   781,   214,   214,   214,   214,   214,  -138,
     214,   214,   214,  -140,   208,   208,   208,    49,   775,   763,
      54,    55,    56,    57,   552,   214,   214,   214,   708,   473,
     413,   446,   318,   731,   498,    96,   444,   206,   755,    96,
     604,    96,   701,   206,    96,    96,    96,    96,   428,   428,
     428,   428,   428,   428,   428,   428,   340,   817,   120,   120,
     486,   616,    96,     0,     0,     0,    96,    96,    96,     0,
       0,     0,     0,     0,     0,    96,    96,     0,   428,     0,
     428,     0,   552,    21,    22,    68,    69,    70,    71,    23,
      72,    73,    24,     0,     0,     0,     0,   215,     0,    21,
      22,    68,    69,    70,    71,    23,    72,    73,    24,   130,
       0,   215,   215,   215,   215,   215,     0,   215,   215,   215,
     131,    21,    22,    68,    69,     0,    71,    23,    72,    73,
      24,   120,   215,   215,   215,   112,   113,   114,   132,   115,
     116,     0,   370,     0,     0,   206,     0,   133,    25,   134,
       0,   206,    75,     0,     0,   326,   327,   328,     0,   425,
     329,     0,     0,     0,    25,   214,     0,   208,   135,   117,
       0,   118,     5,   208,     0,     6,     7,     0,   214,     8,
       9,     0,    10,    11,   214,   441,    25,     0,    93,   120,
      93,   330,   331,   371,   165,   212,   280,    93,     0,     0,
       0,     0,     0,     0,    93,    93,     0,     0,    21,    22,
      68,    69,    70,    71,    23,    72,    73,    24,   130,   220,
       0,   221,     0,     0,   206,   222,   206,     0,     0,   584,
      48,    48,     0,   206,    48,    48,    48,    48,     0,     0,
       0,     0,    93,    93,    93,   212,   280,   132,   225,   226,
       0,   227,   228,   229,   230,   231,   232,     0,   233,     0,
     234,    93,    95,    93,     0,   119,     0,     0,    95,     0,
       0,     0,   215,    25,   235,   208,     0,     0,     0,     0,
       0,   208,    93,     0,   176,   215,   214,     0,   165,     0,
       0,   215,   214,     0,   214,     0,     0,   349,   212,     0,
     359,    21,    22,    68,    69,    70,    71,    23,    72,    73,
      24,   130,     0,     0,     0,   441,     0,     0,     0,     0,
       0,     0,   319,   428,     0,     0,     0,   425,   425,   425,
     425,   425,   425,   425,   425,     0,     0,   359,     0,     0,
     132,     0,     0,    95,     0,    95,   585,   585,   585,   585,
     585,     0,   349,   280,   208,     0,   208,   599,     0,   425,
       0,     0,     0,   208,     0,   214,    25,   214,     0,    96,
     135,   214,   120,     0,   214,    96,     0,    21,    22,    68,
      69,    70,    71,    23,    72,    73,    24,   157,     0,     0,
       0,     0,     0,   215,     0,     0,     0,     0,   158,   215,
       0,   215,    21,    22,    68,    69,    70,    71,    23,    72,
      73,    24,   157,     0,     0,     0,     0,     0,     0,     0,
       0,     0,    93,    74,     0,     0,    93,     0,    93,     0,
       0,    93,    93,    93,    93,     0,   152,     0,     0,     0,
       0,   210,    25,   152,   119,     0,    75,     0,     0,    93,
      96,   427,    96,    93,    93,    93,     0,     0,     0,     0,
       0,     0,    93,    93,     0,     0,     0,    25,     0,     0,
       0,    75,   215,     0,   215,   349,   349,   427,   215,     0,
       0,   215,     0,     0,   359,     0,     0,     0,     0,   152,
       0,   210,     0,     0,     0,     0,     0,     0,   359,   359,
     359,   359,   359,     0,   359,   359,   359,   152,     0,   152,
       0,     0,     0,     0,     0,     0,     0,     0,   349,   359,
     359,   359,   349,   349,     0,     0,     0,     0,   152,    21,
      22,    68,    69,    70,    71,    23,    72,    73,    24,     0,
       0,     0,     0,     0,   210,     0,   210,     0,     0,     0,
      74,   120,    21,    22,    68,    69,    70,    71,    23,    72,
      73,    24,    21,    22,    68,    69,    70,    71,    23,    72,
      73,    24,     0,   292,     0,    94,   349,    94,     0,     0,
       0,    94,   213,   210,    94,     0,     0,     0,     0,    21,
      22,    94,    94,    70,    25,    23,     0,     0,    75,     0,
       0,     0,   599,     0,     0,     0,     0,   427,     0,     0,
     392,     0,     0,     0,     0,     0,     0,    25,     0,   427,
     427,   427,   427,   427,   427,   427,   427,    25,     0,    94,
      94,    94,   213,     0,     0,   579,   579,   393,   586,   586,
     586,   586,   586,     0,     0,     0,     0,     0,    94,   427,
      94,   427,     0,     0,    25,   359,     0,     0,     0,   359,
       0,     0,     0,     0,     0,     0,     0,     0,     0,    94,
       0,     0,   359,     0,     0,    94,     0,     0,   359,     0,
       0,     0,     0,     0,   350,   213,     0,   213,     0,     0,
       0,     0,     0,     0,     0,   152,     0,     0,     0,   152,
     152,   152,     0,     0,     0,     0,     0,     0,   152,   152,
       0,     0,    21,    22,    68,    69,    70,    71,    23,    72,
      73,    24,     0,     0,   213,     0,     0,     0,     0,     0,
     210,     0,     0,   158,     0,     0,     0,     0,     0,   350,
       0,     0,     0,     0,   210,   210,   210,   210,   210,     0,
     210,     0,     0,     0,     0,     0,    93,     0,     0,     0,
       0,     0,    93,     0,     0,   210,   210,   210,   680,     0,
       0,     0,     0,     0,     0,     0,     0,    25,     0,   349,
     359,    75,     0,     0,     0,     0,   359,     0,   359,     0,
      21,    22,     0,    69,     0,    71,    23,     0,     0,     0,
       0,     0,   349,   221,     0,     0,     0,     0,     0,    94,
       0,   507,     0,    94,     0,    94,     0,     0,    94,    94,
      94,    94,     0,     0,     0,     0,     0,     0,     0,     0,
     225,     0,     0,     0,     0,     0,    94,    93,   508,    93,
      94,    94,    94,     0,     0,     0,     0,     0,     0,    94,
      94,     0,     0,     0,     0,    25,     0,     0,     0,   359,
       0,   359,   350,   350,     0,   359,     0,     0,   359,     0,
       0,   213,     0,     0,     0,     0,     0,    21,    22,     0,
      69,     0,    71,    23,     0,   213,   213,   213,   213,   213,
     221,   213,   213,   213,   427,     0,     0,     0,   796,     0,
       0,   359,     0,     0,     0,   350,   213,   213,   213,   350,
     350,     0,     0,     0,     0,     0,     0,   225,   210,     0,
       0,     0,     0,     0,   210,   508,    21,    22,    68,    69,
      70,    71,    23,    72,    73,    24,   130,     0,     0,     0,
       0,     0,    25,   167,     0,     0,     0,   168,   169,     0,
       0,     0,     0,   680,     0,     0,     0,     0,     0,     0,
       0,     0,    97,   350,    97,   132,     0,     0,   166,   216,
     284,    97,     0,     0,   170,   171,   172,     0,    97,    97,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,    25,   173,   174,     0,   135,     0,     0,     0,   175,
       0,     0,   176,     0,     0,     0,     0,     0,   152,     0,
       0,     0,     0,     0,     0,     0,    97,    97,    97,   216,
     284,     0,     0,     0,     0,     0,   210,     0,     0,     0,
       0,     0,   210,     0,     0,    97,     0,    97,     0,     0,
       0,     0,   213,     0,     0,     0,   213,     0,     0,     0,
       0,     0,     0,     0,     0,     0,    97,     0,     0,   213,
       0,     0,   166,     0,     0,   213,     0,     0,     0,     0,
       0,   351,   216,     0,   360,     0,     0,   364,     0,     0,
       0,     0,     0,   152,     0,    21,    22,    68,    69,    70,
      71,    23,    72,    73,    24,     0,     0,     0,     0,     0,
       0,     0,   167,     0,     0,   210,   542,   210,     0,     0,
       0,   360,     0,     0,   210,    21,    22,    68,    69,    70,
      71,    23,    72,    73,    24,   130,   351,   284,     0,     0,
       0,     0,   167,   170,     0,   172,   354,   169,     0,   364,
       0,     0,     0,    94,     0,     0,     0,     0,     0,    94,
      25,   173,     0,     0,   132,     0,     0,     0,     0,     0,
       0,     0,     0,   170,   171,   172,   350,   213,     0,     0,
       0,     0,     0,   213,     0,   213,     0,     0,     0,     0,
      25,   173,   174,     0,   135,     0,     0,     0,   175,   350,
       0,   176,     0,     0,     0,     0,    97,     0,     0,     0,
      97,     0,    97,     0,     0,    97,    97,    97,    97,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,    97,    94,     0,    94,    97,    97,    97,
       0,     0,     0,     0,     0,     0,    97,    97,     0,     0,
       0,     0,     0,     0,     0,     0,   213,     0,   213,   351,
     351,     0,   213,     0,     0,   213,     0,     0,   360,     0,
      21,    22,    68,    69,    70,     0,    23,    72,    73,    24,
       0,   220,   360,   360,   360,   360,   360,   222,   360,   360,
     360,   679,     0,     0,     0,     0,     0,     0,   213,     0,
       0,     0,   351,   360,   360,   360,   351,   351,     0,     0,
       0,   226,     0,     0,     0,   229,   230,   231,   232,     0,
     233,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,    25,   235,     0,     0,     0,
       0,     0,     0,     0,     0,    98,   658,    98,     0,     0,
       0,    98,   217,     0,    98,     0,     0,     0,     0,     0,
     351,    98,    98,     0,    21,    22,    68,    69,    70,    71,
      23,    72,    73,    24,   130,   220,     0,   221,     0,     0,
       0,   222,     0,     0,     0,   408,   169,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,    98,
      98,    98,   217,   132,   225,   226,     0,   227,   228,   229,
     230,   231,   232,   171,   233,     0,   234,     0,    98,     0,
      98,     0,     0,     0,     0,     0,     0,     0,     0,    25,
     235,   174,     0,   135,     0,     0,     0,   175,     0,    98,
     176,     0,     0,   360,     0,    98,     0,     0,     0,     0,
       0,     0,     0,     0,   352,   217,   360,   217,     0,     0,
     352,     0,   360,     0,     0,     0,    21,    22,    68,    69,
      70,    71,    23,    72,    73,    24,     0,   220,     0,     0,
       0,     0,   100,   222,   100,     0,     0,   578,   100,   218,
       0,   100,     0,     0,   217,     0,     0,     0,   100,   100,
       0,     0,     0,     0,     0,     0,     0,   226,     0,   352,
       0,   229,   230,   231,   232,     0,   233,     0,     0,     0,
       0,     0,   352,     0,     0,     0,     0,     0,     0,     0,
       0,    25,   235,     0,     0,     0,   100,   100,   100,   218,
      97,     0,     0,     0,     0,     0,    97,     0,     0,     0,
       0,     0,     0,     0,     0,   100,     0,   100,     0,     0,
       0,     0,     0,   351,   360,     0,     0,     0,     0,     0,
     360,     0,   360,     0,     0,     0,   100,     0,     0,    98,
       0,     0,   100,    98,     0,    98,   351,     0,    98,    98,
      98,    98,   218,     0,   361,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,    98,     0,     0,     0,
      98,    98,    98,     0,     0,     0,     0,     0,     0,    98,
      98,    97,     0,    97,     0,     0,     0,     0,     0,     0,
       0,   218,   352,   352,     0,     0,     0,     0,     0,     0,
       0,   217,     0,   360,     0,   360,     0,     0,     0,   360,
       0,     0,   360,     0,     0,   217,   217,   217,   217,   217,
     295,   217,   217,   217,     0,     0,     0,     0,   397,     0,
     169,     0,     0,     0,     0,   352,   217,   217,   217,   352,
     352,   326,   327,   328,   224,     0,   329,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   171,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,   174,   100,   398,   331,   399,
     100,   175,   100,     0,     0,   100,   100,   100,   100,     0,
       0,     0,     0,   352,     0,     0,     0,     0,     0,     0,
       0,     0,     0,   100,     0,     0,     0,   100,   100,   100,
       0,     0,     0,     0,     0,     0,   100,   100,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,   218,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,   218,   218,   218,   218,   218,     0,   361,   218,
     218,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,   361,   361,   361,   217,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,   217,
       0,     0,     0,     0,     0,   217,    21,    22,    68,    69,
      70,    71,    23,    72,    73,    24,   130,   220,   295,   221,
       0,     0,     0,   222,     0,     0,   397,   223,   169,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,   326,
     327,   328,   224,     0,   329,   132,   225,   226,     0,   227,
     228,   229,   230,   231,   232,   171,   233,     0,   234,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,    25,   235,   174,     0,   398,   331,   399,     0,   175,
       0,     0,   176,    98,     0,     0,     0,     0,     0,    98,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   352,   217,     0,     0,
       0,     0,     0,   217,     0,   217,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,   352,
       0,     0,     0,     0,     0,     0,   218,     0,     0,     0,
       0,     0,   361,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,    98,     0,    98,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   217,     0,   217,     0,
       0,     0,   217,     0,     0,   217,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
     100,     0,     0,     0,     0,     0,   100,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,   361,     0,     0,     0,     0,     0,
     361,     0,   218,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,    21,    22,    68,    69,    70,    71,    23,    72,
      73,    24,   130,   220,   295,   221,     0,     0,     0,   222,
       0,     0,   397,   408,   169,     0,     0,     0,     0,     0,
       0,   100,     0,   100,     0,   326,   327,   328,   224,     0,
     329,   132,   225,   226,     0,   227,   228,   229,   230,   231,
     232,   171,   233,   361,   234,   361,     0,     0,     0,     0,
       0,     0,   218,     0,     0,     0,     0,    25,   235,   174,
       0,   398,   331,   399,     0,   175,     0,     0,   176,    21,
      22,    68,    69,    70,    71,    23,    72,    73,    24,   130,
     220,     0,   221,     0,     0,     0,   222,     0,     0,     0,
     223,   169,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,   224,     0,     0,   132,   225,
     226,     0,   227,   228,   229,   230,   231,   232,   171,   233,
       0,   234,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,    25,   235,   174,     0,   135,     0,
       0,     0,   175,     0,     0,   176,    21,    22,    68,    69,
      70,    71,    23,    72,    73,    24,   130,   220,     0,   221,
       0,     0,     0,   222,     0,     0,     0,   408,   169,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,   224,     0,     0,   132,   225,   226,     0,   227,
     228,   229,   230,   231,   232,   171,   233,     0,   234,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,    25,   235,   174,     0,   135,     0,     0,     0,   175,
       0,     0,   176,    21,    22,    68,    69,    70,    71,    23,
      72,    73,    24,   130,   220,     0,   221,     0,     0,     0,
     222,     0,     0,     0,   408,   169,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,   224,
       0,     0,   132,   225,   226,     0,   227,   228,   229,   230,
     231,   673,   171,   233,     0,   234,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,    25,   235,
     174,     0,   135,     0,     0,     0,   175,     0,     0,   176
};

static const yytype_int16 yycheck[] =
{
       5,     6,     7,     8,     9,    10,    11,     5,     6,    59,
       8,     9,    10,    11,    59,   374,    58,    58,    59,    60,
      88,    75,    64,    64,    65,   299,    67,    65,   152,    59,
     232,   152,    74,    74,    75,     5,     6,   507,     8,     9,
      10,    11,   386,   251,   525,    50,   529,   152,    65,    66,
      64,    65,    50,   344,    59,   564,    67,   114,    63,    88,
     114,   222,   223,   273,    66,    63,   131,   117,   133,     9,
     112,   112,   113,   114,   115,     0,   117,   115,    58,   564,
      50,   303,   304,   223,    64,   434,    24,   117,    29,   150,
     131,   199,   133,    63,    74,    75,   445,   145,   115,   116,
      26,   115,   113,   368,   369,   370,   371,   372,     6,     7,
      65,   152,   117,   344,   116,    60,   158,   158,   375,   376,
       3,     4,    67,   273,     7,    29,     9,   168,    68,   170,
     168,   199,   112,    71,    24,   114,   184,   389,   390,   391,
      29,    24,    66,   207,   368,   369,   370,   371,   372,   154,
     258,    77,    15,   167,    51,   223,   154,    33,    15,    35,
     115,   434,   435,   436,   437,   438,   207,   247,   113,   650,
     199,    58,   445,   136,   449,   450,    39,    40,   158,   114,
      77,    71,    39,    40,   154,    68,   131,    74,   133,    33,
     258,    35,   116,   403,   207,   243,   244,   160,   259,   323,
     324,   325,   323,   324,   325,   222,   223,   152,   332,   333,
      15,   332,   333,   168,   177,   170,   507,   508,   323,   324,
     325,   223,    33,    29,    35,   112,   294,   332,   333,   258,
     232,   392,   393,   696,    39,    29,   699,   700,   292,   296,
     749,   298,   296,    15,   298,   302,   303,   304,   302,   303,
     304,   292,   735,   403,   319,   296,    15,   298,    29,   301,
     301,   302,   303,   304,   749,   315,   316,    39,   408,    29,
     315,   158,    31,   236,   315,   316,   507,   508,   319,    33,
      39,    35,   323,   324,   325,   315,   316,    51,    27,    53,
     771,   332,   333,   637,   299,   336,   548,   656,    15,   223,
     341,   299,   646,   344,   368,   369,   370,   371,   372,   623,
     315,   316,   292,   354,   431,   432,   354,   296,    29,   298,
      15,   301,    39,   302,   303,   304,   289,   368,   369,   370,
     371,   372,   346,   374,   375,   376,   806,    30,   418,   344,
     408,   690,   422,    29,    39,   386,     3,     4,   389,   390,
     391,    29,     9,   247,    29,   368,   369,   370,   371,   372,
      29,   296,   247,   298,    51,   445,    53,   302,   303,   304,
     729,   388,   731,    29,   319,   392,   393,    29,   323,   324,
     325,   207,   696,    54,    15,   699,   700,   332,   333,    29,
     431,   432,    29,   434,   435,   436,   437,   438,   439,   354,
      31,   658,    74,    34,   626,    24,   408,   638,    39,     3,
       4,    68,     6,     7,   645,     9,   647,   690,    51,   374,
      53,    51,   377,    53,     3,     4,    20,   718,   430,   446,
       9,   433,    24,    12,   389,   390,   391,    75,   578,    77,
      36,    37,    38,    24,   584,    41,   448,   449,   450,    45,
      33,   456,   457,   458,   459,   460,   461,    15,   456,    24,
      26,    27,    28,    29,   783,   784,   507,   508,    34,    74,
      23,   673,   680,   738,    68,    69,    72,    73,    51,    31,
     711,    39,    51,   714,   408,    79,   717,   718,    54,    68,
      33,    15,     3,     4,   785,     6,    15,     8,     9,    33,
      33,   542,   507,   508,   542,    15,   430,   548,    23,    32,
     578,   672,    74,    24,   738,    39,   584,   791,    45,    51,
      39,   415,   416,   417,   418,   419,   420,   421,   422,    39,
     415,   416,   417,   418,   419,   420,   421,   422,   769,   679,
      51,   815,   368,   369,   370,   371,   372,    15,    24,   375,
     376,   445,    24,   447,   785,    24,   558,    68,    74,    23,
     445,    75,   447,    77,    78,   796,    15,   632,    15,   626,
     525,    39,   626,    77,    51,   806,   578,    78,    45,   629,
      65,    24,   584,   707,   629,   626,   707,   542,   629,    24,
      39,   632,    39,   548,   635,    24,   637,   638,    51,   629,
      53,    26,   707,    39,   645,   646,   647,    27,    26,   650,
     690,   679,    26,    26,    23,   656,    26,   658,    26,     3,
       4,    54,     6,     7,   629,     9,    26,    36,    37,    38,
     115,    23,    41,   638,   558,   649,    45,    26,    54,    27,
     645,   507,   647,    74,    36,    37,    38,   626,   689,    41,
       8,    26,     3,     4,   578,   672,    27,    29,     9,    26,
     584,    54,    27,    72,    73,    74,   707,   709,   709,    75,
     711,   673,    24,   714,   738,   677,   717,   718,    26,    29,
      72,    73,    74,   168,    68,   170,    54,   632,   729,   694,
     731,   626,   697,    33,    26,   650,   694,   738,    26,   697,
      51,   656,    53,   529,    26,    27,   711,    29,    27,   714,
      65,    45,   717,   718,    58,    59,    60,    68,    45,    27,
      64,    65,   207,    67,    26,   738,    29,   697,   769,   709,
      74,    75,    54,     3,     4,    26,    29,     7,    26,     9,
      26,   743,   744,    26,   785,    29,    33,    29,    54,   673,
      29,    29,    75,   677,    24,   796,    54,    75,   808,    51,
     115,    24,   707,   808,   769,   806,    26,   808,   112,   113,
     114,   115,   638,   117,   729,   777,   731,    54,   808,   645,
     785,   647,    29,    29,    26,    54,   791,   131,    26,   133,
      54,   796,    54,   791,     3,     4,   690,    29,    68,    29,
       9,   806,    75,   808,    29,   690,    26,    27,   152,    29,
     815,    33,    45,   168,   158,   170,   771,   815,    26,   743,
     744,    58,    59,    60,   168,    26,   170,    64,    65,   173,
      67,    26,   658,    29,    54,    54,    29,    74,    75,    29,
      29,    29,    51,    26,    53,   711,    33,    33,   714,    26,
      29,   717,   207,   777,    26,    27,    28,    29,    29,    68,
       3,     4,    34,   207,     7,    34,     9,    40,    28,   354,
      54,    26,    27,    28,    29,   112,   113,   114,   115,    34,
     117,    24,    54,   368,   369,   370,   371,   372,    29,   374,
      26,   235,    26,    33,   131,    28,   133,    29,    29,    54,
     247,    26,    26,   769,   389,   390,   391,    33,    51,   735,
      26,    26,   738,    26,    34,   152,    54,    29,    29,   785,
      75,   158,    77,    78,    54,    68,   273,    29,     3,     4,
     796,   168,    54,   170,     9,    29,   173,    12,    29,    29,
     806,    33,    26,    26,     3,     4,    26,     6,   292,     8,
       9,    33,   296,    26,   298,    26,    54,   301,   302,   303,
     304,    26,    29,    77,   116,    24,    26,    27,    28,    29,
     207,   315,   316,   689,   672,   319,    51,   777,   558,   323,
     324,   325,    57,    58,   690,   649,    61,    62,   332,   333,
      65,   207,    51,    68,    54,   207,   115,   525,   235,   354,
     507,    26,    27,    28,    29,    26,    27,    28,    29,    68,
     354,   344,   785,   368,   369,   370,   371,   372,   771,   374,
     769,   796,   718,   749,   368,   369,   370,   371,   372,    54,
     374,   375,   376,    54,   389,   390,   391,    40,   735,   709,
      43,    44,    45,    46,   388,   389,   390,   391,   635,   301,
     235,   278,   131,   654,   335,   292,   403,   542,   694,   296,
     446,   298,   621,   548,   301,   302,   303,   304,   415,   416,
     417,   418,   419,   420,   421,   422,   154,   815,   315,   316,
     316,   458,   319,    -1,    -1,    -1,   323,   324,   325,    -1,
      -1,    -1,    -1,    -1,    -1,   332,   333,    -1,   445,    -1,
     447,    -1,   446,     3,     4,     5,     6,     7,     8,     9,
      10,    11,    12,    -1,    -1,    -1,    -1,   354,    -1,     3,
       4,     5,     6,     7,     8,     9,    10,    11,    12,    13,
      -1,   368,   369,   370,   371,   372,    -1,   374,   375,   376,
      24,     3,     4,     5,     6,    -1,     8,     9,    10,    11,
      12,   388,   389,   390,   391,    17,    18,    19,    42,    21,
      22,    -1,    23,    -1,    -1,   650,    -1,    51,    68,    53,
      -1,   656,    72,    -1,    -1,    36,    37,    38,    -1,   247,
      41,    -1,    -1,    -1,    68,   529,    -1,   542,    72,    51,
      -1,    53,    56,   548,    -1,    59,    60,    -1,   542,    63,
      64,    -1,    66,    67,   548,   273,    68,    -1,    58,   446,
      60,    72,    73,    74,    64,    65,    66,    67,    -1,    -1,
      -1,    -1,    -1,    -1,    74,    75,    -1,    -1,     3,     4,
       5,     6,     7,     8,     9,    10,    11,    12,    13,    14,
      -1,    16,    -1,    -1,   729,    20,   731,    -1,    -1,    24,
      39,    40,    -1,   738,    43,    44,    45,    46,    -1,    -1,
      -1,    -1,   112,   113,   114,   115,   116,    42,    43,    44,
      -1,    46,    47,    48,    49,    50,    51,    -1,    53,    -1,
      55,   131,   626,   133,    -1,   629,    -1,    -1,   632,    -1,
      -1,    -1,   529,    68,    69,   650,    -1,    -1,    -1,    -1,
      -1,   656,   152,    -1,    79,   542,   650,    -1,   158,    -1,
      -1,   548,   656,    -1,   658,    -1,    -1,   167,   168,    -1,
     170,     3,     4,     5,     6,     7,     8,     9,    10,    11,
      12,    13,    -1,    -1,    -1,   403,    -1,    -1,    -1,    -1,
      -1,    -1,    24,   690,    -1,    -1,    -1,   415,   416,   417,
     418,   419,   420,   421,   422,    -1,    -1,   207,    -1,    -1,
      42,    -1,    -1,   707,    -1,   709,   434,   435,   436,   437,
     438,    -1,   222,   223,   729,    -1,   731,   445,    -1,   447,
      -1,    -1,    -1,   738,    -1,   729,    68,   731,    -1,   626,
      72,   735,   629,    -1,   738,   632,    -1,     3,     4,     5,
       6,     7,     8,     9,    10,    11,    12,    13,    -1,    -1,
      -1,    -1,    -1,   650,    -1,    -1,    -1,    -1,    24,   656,
      -1,   658,     3,     4,     5,     6,     7,     8,     9,    10,
      11,    12,    13,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,   292,    24,    -1,    -1,   296,    -1,   298,    -1,
      -1,   301,   302,   303,   304,    -1,    60,    -1,    -1,    -1,
      -1,    65,    68,    67,   808,    -1,    72,    -1,    -1,   319,
     707,   247,   709,   323,   324,   325,    -1,    -1,    -1,    -1,
      -1,    -1,   332,   333,    -1,    -1,    -1,    68,    -1,    -1,
      -1,    72,   729,    -1,   731,   345,   346,   273,   735,    -1,
      -1,   738,    -1,    -1,   354,    -1,    -1,    -1,    -1,   113,
      -1,   115,    -1,    -1,    -1,    -1,    -1,    -1,   368,   369,
     370,   371,   372,    -1,   374,   375,   376,   131,    -1,   133,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   388,   389,
     390,   391,   392,   393,    -1,    -1,    -1,    -1,   152,     3,
       4,     5,     6,     7,     8,     9,    10,    11,    12,    -1,
      -1,    -1,    -1,    -1,   168,    -1,   170,    -1,    -1,    -1,
      24,   808,     3,     4,     5,     6,     7,     8,     9,    10,
      11,    12,     3,     4,     5,     6,     7,     8,     9,    10,
      11,    12,    -1,    24,    -1,    58,   446,    60,    -1,    -1,
      -1,    64,    65,   207,    67,    -1,    -1,    -1,    -1,     3,
       4,    74,    75,     7,    68,     9,    -1,    -1,    72,    -1,
      -1,    -1,   690,    -1,    -1,    -1,    -1,   403,    -1,    -1,
      24,    -1,    -1,    -1,    -1,    -1,    -1,    68,    -1,   415,
     416,   417,   418,   419,   420,   421,   422,    68,    -1,   112,
     113,   114,   115,    -1,    -1,   431,   432,    51,   434,   435,
     436,   437,   438,    -1,    -1,    -1,    -1,    -1,   131,   445,
     133,   447,    -1,    -1,    68,   525,    -1,    -1,    -1,   529,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   152,
      -1,    -1,   542,    -1,    -1,   158,    -1,    -1,   548,    -1,
      -1,    -1,    -1,    -1,   167,   168,    -1,   170,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,   319,    -1,    -1,    -1,   323,
     324,   325,    -1,    -1,    -1,    -1,    -1,    -1,   332,   333,
      -1,    -1,     3,     4,     5,     6,     7,     8,     9,    10,
      11,    12,    -1,    -1,   207,    -1,    -1,    -1,    -1,    -1,
     354,    -1,    -1,    24,    -1,    -1,    -1,    -1,    -1,   222,
      -1,    -1,    -1,    -1,   368,   369,   370,   371,   372,    -1,
     374,    -1,    -1,    -1,    -1,    -1,   626,    -1,    -1,    -1,
      -1,    -1,   632,    -1,    -1,   389,   390,   391,   564,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    68,    -1,   649,
     650,    72,    -1,    -1,    -1,    -1,   656,    -1,   658,    -1,
       3,     4,    -1,     6,    -1,     8,     9,    -1,    -1,    -1,
      -1,    -1,   672,    16,    -1,    -1,    -1,    -1,    -1,   292,
      -1,    24,    -1,   296,    -1,   298,    -1,    -1,   301,   302,
     303,   304,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      43,    -1,    -1,    -1,    -1,    -1,   319,   707,    51,   709,
     323,   324,   325,    -1,    -1,    -1,    -1,    -1,    -1,   332,
     333,    -1,    -1,    -1,    -1,    68,    -1,    -1,    -1,   729,
      -1,   731,   345,   346,    -1,   735,    -1,    -1,   738,    -1,
      -1,   354,    -1,    -1,    -1,    -1,    -1,     3,     4,    -1,
       6,    -1,     8,     9,    -1,   368,   369,   370,   371,   372,
      16,   374,   375,   376,   690,    -1,    -1,    -1,    24,    -1,
      -1,   771,    -1,    -1,    -1,   388,   389,   390,   391,   392,
     393,    -1,    -1,    -1,    -1,    -1,    -1,    43,   542,    -1,
      -1,    -1,    -1,    -1,   548,    51,     3,     4,     5,     6,
       7,     8,     9,    10,    11,    12,    13,    -1,    -1,    -1,
      -1,    -1,    68,    20,    -1,    -1,    -1,    24,    25,    -1,
      -1,    -1,    -1,   749,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    58,   446,    60,    42,    -1,    -1,    64,    65,
      66,    67,    -1,    -1,    51,    52,    53,    -1,    74,    75,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    68,    69,    70,    -1,    72,    -1,    -1,    -1,    76,
      -1,    -1,    79,    -1,    -1,    -1,    -1,    -1,   632,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   112,   113,   114,   115,
     116,    -1,    -1,    -1,    -1,    -1,   650,    -1,    -1,    -1,
      -1,    -1,   656,    -1,    -1,   131,    -1,   133,    -1,    -1,
      -1,    -1,   525,    -1,    -1,    -1,   529,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   152,    -1,    -1,   542,
      -1,    -1,   158,    -1,    -1,   548,    -1,    -1,    -1,    -1,
      -1,   167,   168,    -1,   170,    -1,    -1,   173,    -1,    -1,
      -1,    -1,    -1,   707,    -1,     3,     4,     5,     6,     7,
       8,     9,    10,    11,    12,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    20,    -1,    -1,   729,    24,   731,    -1,    -1,
      -1,   207,    -1,    -1,   738,     3,     4,     5,     6,     7,
       8,     9,    10,    11,    12,    13,   222,   223,    -1,    -1,
      -1,    -1,    20,    51,    -1,    53,    24,    25,    -1,   235,
      -1,    -1,    -1,   626,    -1,    -1,    -1,    -1,    -1,   632,
      68,    69,    -1,    -1,    42,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    51,    52,    53,   649,   650,    -1,    -1,
      -1,    -1,    -1,   656,    -1,   658,    -1,    -1,    -1,    -1,
      68,    69,    70,    -1,    72,    -1,    -1,    -1,    76,   672,
      -1,    79,    -1,    -1,    -1,    -1,   292,    -1,    -1,    -1,
     296,    -1,   298,    -1,    -1,   301,   302,   303,   304,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,   319,   707,    -1,   709,   323,   324,   325,
      -1,    -1,    -1,    -1,    -1,    -1,   332,   333,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   729,    -1,   731,   345,
     346,    -1,   735,    -1,    -1,   738,    -1,    -1,   354,    -1,
       3,     4,     5,     6,     7,    -1,     9,    10,    11,    12,
      -1,    14,   368,   369,   370,   371,   372,    20,   374,   375,
     376,    24,    -1,    -1,    -1,    -1,    -1,    -1,   771,    -1,
      -1,    -1,   388,   389,   390,   391,   392,   393,    -1,    -1,
      -1,    44,    -1,    -1,    -1,    48,    49,    50,    51,    -1,
      53,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    68,    69,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    58,    79,    60,    -1,    -1,
      -1,    64,    65,    -1,    67,    -1,    -1,    -1,    -1,    -1,
     446,    74,    75,    -1,     3,     4,     5,     6,     7,     8,
       9,    10,    11,    12,    13,    14,    -1,    16,    -1,    -1,
      -1,    20,    -1,    -1,    -1,    24,    25,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   112,
     113,   114,   115,    42,    43,    44,    -1,    46,    47,    48,
      49,    50,    51,    52,    53,    -1,    55,    -1,   131,    -1,
     133,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    68,
      69,    70,    -1,    72,    -1,    -1,    -1,    76,    -1,   152,
      79,    -1,    -1,   529,    -1,   158,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   167,   168,   542,   170,    -1,    -1,
     173,    -1,   548,    -1,    -1,    -1,     3,     4,     5,     6,
       7,     8,     9,    10,    11,    12,    -1,    14,    -1,    -1,
      -1,    -1,    58,    20,    60,    -1,    -1,    24,    64,    65,
      -1,    67,    -1,    -1,   207,    -1,    -1,    -1,    74,    75,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    44,    -1,   222,
      -1,    48,    49,    50,    51,    -1,    53,    -1,    -1,    -1,
      -1,    -1,   235,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    68,    69,    -1,    -1,    -1,   112,   113,   114,   115,
     626,    -1,    -1,    -1,    -1,    -1,   632,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,   131,    -1,   133,    -1,    -1,
      -1,    -1,    -1,   649,   650,    -1,    -1,    -1,    -1,    -1,
     656,    -1,   658,    -1,    -1,    -1,   152,    -1,    -1,   292,
      -1,    -1,   158,   296,    -1,   298,   672,    -1,   301,   302,
     303,   304,   168,    -1,   170,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   319,    -1,    -1,    -1,
     323,   324,   325,    -1,    -1,    -1,    -1,    -1,    -1,   332,
     333,   707,    -1,   709,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,   207,   345,   346,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,   354,    -1,   729,    -1,   731,    -1,    -1,    -1,   735,
      -1,    -1,   738,    -1,    -1,   368,   369,   370,   371,   372,
      15,   374,   375,   376,    -1,    -1,    -1,    -1,    23,    -1,
      25,    -1,    -1,    -1,    -1,   388,   389,   390,   391,   392,
     393,    36,    37,    38,    39,    -1,    41,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    52,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    70,   292,    72,    73,    74,
     296,    76,   298,    -1,    -1,   301,   302,   303,   304,    -1,
      -1,    -1,    -1,   446,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,   319,    -1,    -1,    -1,   323,   324,   325,
      -1,    -1,    -1,    -1,    -1,    -1,   332,   333,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   354,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,   368,   369,   370,   371,   372,    -1,   374,   375,
     376,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,   389,   390,   391,   529,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   542,
      -1,    -1,    -1,    -1,    -1,   548,     3,     4,     5,     6,
       7,     8,     9,    10,    11,    12,    13,    14,    15,    16,
      -1,    -1,    -1,    20,    -1,    -1,    23,    24,    25,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    36,
      37,    38,    39,    -1,    41,    42,    43,    44,    -1,    46,
      47,    48,    49,    50,    51,    52,    53,    -1,    55,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    68,    69,    70,    -1,    72,    73,    74,    -1,    76,
      -1,    -1,    79,   626,    -1,    -1,    -1,    -1,    -1,   632,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   649,   650,    -1,    -1,
      -1,    -1,    -1,   656,    -1,   658,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   672,
      -1,    -1,    -1,    -1,    -1,    -1,   542,    -1,    -1,    -1,
      -1,    -1,   548,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   707,    -1,   709,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   729,    -1,   731,    -1,
      -1,    -1,   735,    -1,    -1,   738,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
     626,    -1,    -1,    -1,    -1,    -1,   632,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   650,    -1,    -1,    -1,    -1,    -1,
     656,    -1,   658,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,     3,     4,     5,     6,     7,     8,     9,    10,
      11,    12,    13,    14,    15,    16,    -1,    -1,    -1,    20,
      -1,    -1,    23,    24,    25,    -1,    -1,    -1,    -1,    -1,
      -1,   707,    -1,   709,    -1,    36,    37,    38,    39,    -1,
      41,    42,    43,    44,    -1,    46,    47,    48,    49,    50,
      51,    52,    53,   729,    55,   731,    -1,    -1,    -1,    -1,
      -1,    -1,   738,    -1,    -1,    -1,    -1,    68,    69,    70,
      -1,    72,    73,    74,    -1,    76,    -1,    -1,    79,     3,
       4,     5,     6,     7,     8,     9,    10,    11,    12,    13,
      14,    -1,    16,    -1,    -1,    -1,    20,    -1,    -1,    -1,
      24,    25,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    39,    -1,    -1,    42,    43,
      44,    -1,    46,    47,    48,    49,    50,    51,    52,    53,
      -1,    55,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    68,    69,    70,    -1,    72,    -1,
      -1,    -1,    76,    -1,    -1,    79,     3,     4,     5,     6,
       7,     8,     9,    10,    11,    12,    13,    14,    -1,    16,
      -1,    -1,    -1,    20,    -1,    -1,    -1,    24,    25,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    39,    -1,    -1,    42,    43,    44,    -1,    46,
      47,    48,    49,    50,    51,    52,    53,    -1,    55,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    68,    69,    70,    -1,    72,    -1,    -1,    -1,    76,
      -1,    -1,    79,     3,     4,     5,     6,     7,     8,     9,
      10,    11,    12,    13,    14,    -1,    16,    -1,    -1,    -1,
      20,    -1,    -1,    -1,    24,    25,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    39,
      -1,    -1,    42,    43,    44,    -1,    46,    47,    48,    49,
      50,    51,    52,    53,    -1,    55,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    68,    69,
      70,    -1,    72,    -1,    -1,    -1,    76,    -1,    -1,    79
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
     130,   268,   272,   205,    93,    74,    23,    45,   254,    23,
      45,    74,   254,   102,   103,   105,   110,   113,   117,   127,
     259,   265,   267,   257,    75,    77,    78,    77,    78,    51,
     104,   105,   111,   112,   117,    33,   250,    45,    24,    24,
      24,    93,    26,   224,   236,   236,    51,    57,    58,    61,
      62,    65,    68,   280,   282,   283,   285,   287,   288,   290,
     292,   315,    27,   245,   235,   236,   235,   235,    26,    26,
      26,    26,    26,   313,    54,   307,   312,    26,    26,   241,
      54,    27,   220,   220,   220,    74,   220,   220,   239,   223,
     279,   156,   157,   158,   279,    26,    27,    24,    51,   183,
     184,   185,   187,   188,   190,   192,   249,   260,   261,   262,
     279,   319,   322,   170,   182,    29,    26,   180,    54,    24,
      71,    75,    27,   151,   153,   159,   166,   151,   151,   151,
     151,   176,    24,   162,   177,   279,   177,   178,    24,   156,
     263,   264,   270,   179,   179,   179,   121,   133,    29,    26,
      26,    26,   131,    54,    24,    71,    27,   103,   103,   103,
     102,   103,   103,   103,   103,   102,   103,    96,    24,   113,
     125,   279,   125,   127,    24,   105,   113,   135,   138,   279,
     135,   135,   135,   135,   108,   109,   279,   102,   103,   105,
     134,   135,   136,   138,   263,   103,   129,   130,   129,   129,
      27,    26,   280,   281,   293,   319,   328,   284,   319,   286,
     319,   291,   319,    29,   300,    26,    29,    26,    26,    29,
     314,    26,    29,   242,    54,    29,    54,    29,    33,   184,
     187,   188,   191,   183,   193,    75,    51,    24,    54,    29,
      51,   163,   171,   172,   173,   178,    29,   181,    79,   162,
     195,   202,   203,   204,   206,   145,   179,    54,    26,    26,
      26,    54,    29,    51,    96,   122,   123,    29,   132,    24,
     113,   142,   198,   199,   200,   206,    96,    96,    54,    29,
      33,    26,    26,    26,    29,    54,    29,    29,   289,    29,
      29,   300,   301,   311,   235,   307,   212,    33,   223,    33,
     156,    24,   188,    26,    77,    26,    26,    77,    29,    54,
     188,   156,   188,   189,   170,   163,   172,   174,   178,    29,
      34,   258,   176,   177,    28,    29,    26,    26,    33,   121,
      96,   123,   124,   258,    29,    96,   247,   266,    28,    29,
      26,    26,    33,   108,   134,   281,   301,   315,    26,   301,
     301,    26,   220,   209,   188,   188,   188,   193,    54,    29,
      26,    29,    54,   176,   176,   202,   151,    29,    54,    96,
      96,   198,    29,    29,    29,    33,   189,   174,    26,   124,
      26,    51,    53,   294,   294,   294,    24,   185,   186,   188,
     280,   295,   298,    26,    26,    26,    24,   190,    33,   299,
      54,   296,   187,    26,   307,    29,   297,   298
};

/* YYR1[RULE-NUM] -- Symbol kind of the left-hand side of rule RULE-NUM.  */
static const yytype_int16 yyr1[] =
{
       0,    80,    81,    82,    83,    83,    84,    84,    85,    85,
      85,    85,    85,    85,    86,    87,    88,    89,    90,    91,
      92,    93,    93,    94,    94,    95,    95,    95,    96,    96,
      96,    96,    96,    96,    97,    97,    97,    98,    98,    98,
      98,    99,    99,    99,   100,   100,   101,   101,   102,   102,
     102,   103,   103,   103,   104,   104,   104,   104,   105,   105,
     105,   105,   106,   106,   107,   108,   108,   109,   110,   110,
     111,   112,   113,   113,   113,   113,   114,   114,   115,   115,
     115,   115,   115,   116,   116,   117,   118,   119,   120,   120,
     121,   121,   122,   122,   123,   124,   124,   125,   125,   125,
     126,   126,   126,   126,   126,   127,   127,   128,   128,   128,
     129,   130,   131,   131,   132,   133,   133,   134,   134,   134,
     135,   136,   137,   137,   137,   138,   138,   139,   139,   140,
     140,   141,   142,   143,   144,   144,   144,   145,   145,   145,
     145,   145,   145,   146,   146,   147,   148,   148,   149,   149,
     150,   150,   151,   151,   151,   152,   152,   152,   152,   153,
     153,   153,   153,   154,   155,   156,   156,   157,   157,   158,
     159,   159,   160,   161,   162,   162,   162,   163,   163,   164,
     165,   165,   165,   165,   166,   167,   167,   168,   169,   169,
     170,   170,   171,   171,   172,   173,   173,   174,   174,   175,
     176,   176,   176,   177,   177,   177,   177,   177,   178,   178,
     179,   180,   180,   181,   182,   182,   183,   183,   184,   184,
     184,   185,   186,   186,   186,   187,   187,   188,   188,   188,
     188,   188,   188,   189,   189,   190,   191,   191,   192,   193,
     193,   194,   195,   196,   197,   197,   198,   198,   199,   199,
     200,   201,   201,   202,   202,   203,   203,   204,   205,   206,
     207,   207,   207,   207,   208,   208,   209,   209,   210,   211,
     211,   212,   212,   212,   213,   213,   214,   215,   215,   216,
     216,   217,   217,   218,   218,   219,   220,   220,   221,   221,
     221,   222,   223,   223,   224,   224,   224,   225,   226,   226,
     227,   228,   229,   230,   230,   231,   231,   232,   233,   233,
     234,   234,   235,   235,   236,   236,   237,   237,   237,   238,
     238,   239,   239,   240,   241,   241,   242,   243,   243,   244,
     244,   245,   245,   245,   245,   246,   246,   246,   247,   247,
     248,   248,   248,   249,   249,   250,   251,   251,   252,   252,
     253,   253,   254,   254,   254,   254,   254,   254,   255,   255,
     256,   257,   258,   259,   260,   261,   262,   263,   263,   264,
     264,   265,   266,   267,   268,   269,   270,   271,   272,   273,
     274,   274,   275,   275,   275,   275,   275,   276,   277,   277,
     278,   279,   280,   280,   280,   280,   280,   281,   281,   282,
     282,   283,   284,   285,   286,   287,   287,   287,   288,   289,
     289,   290,   291,   292,   293,   294,   294,   295,   296,   296,
     297,   298,   299,   299,   300,   300,   301,   302,   303,   303,
     303,   304,   304,   305,   305,   306,   307,   307,   307,   308,
     308,   308,   308,   308,   308,   308,   309,   310,   310,   310,
     310,   310,   311,   311,   312,   313,   313,   314,   315,   315,
     316,   316,   317,   318,   319,   319,   319,   320,   321,   322,
     323,   324,   325,   326,   327,   327,   327,   328
};

/* YYR2[RULE-NUM] -- Number of symbols on the right-hand side of rule RULE-NUM.  */
static const yytype_int8 yyr2[] =
{
       0,     2,     1,     1,     0,     2,     1,     1,     1,     1,
       1,     1,     1,     1,     8,     1,     8,     8,     8,     8,
       8,     3,     0,     1,     3,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     3,     3,     3,
       3,     1,     1,     1,     3,     3,     3,     3,     3,     3,
       3,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     3,     2,     2,     5,     1,     3,     3,     1,     1,
       2,     3,     1,     1,     1,     1,     1,     1,     1,     1,
       3,     1,     1,     1,     1,     3,     1,     7,     1,     3,
       1,     3,     1,     3,     3,     1,     3,     1,     1,     3,
       1,     1,     1,     1,     1,     1,     3,     4,     4,     4,
       1,     2,     0,     2,     2,     3,     3,     1,     1,     1,
       1,     1,     1,     1,     1,     3,     3,     3,     3,     3,
       3,     3,     3,     3,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     3,     1,     1,     3,     3,
       3,     3,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     3,     1,     6,     1,     3,     1,     1,     3,
       1,     1,     2,     3,     1,     1,     1,     1,     4,     1,
       1,     4,     1,     1,     3,     1,     4,     7,     1,     3,
       1,     3,     1,     3,     3,     1,     1,     1,     3,     5,
       1,     1,     1,     1,     1,     1,     1,     3,     1,     3,
       2,     0,     2,     2,     3,     3,     1,     1,     1,     1,
       3,     6,     1,     3,     1,     1,     3,     1,     1,     1,
       4,     3,     1,     1,     3,     3,     3,     3,     3,     1,
       3,     3,     3,     3,     3,     5,     1,     3,     1,     1,
       1,     3,     5,     1,     3,     1,     1,     1,     1,     2,
       1,     3,     1,     1,     1,     1,     1,     1,     6,     1,
       1,     1,     1,     1,     1,     1,     3,     1,     1,     3,
       3,     3,     3,     2,     1,     3,     1,     1,     1,     1,
       3,     6,     1,     3,     1,     1,     1,     1,     1,     1,
       1,     3,     1,     1,     4,     1,     1,     1,     1,     4,
       1,     4,     1,     3,     1,     1,     1,     1,     1,     3,
       3,     1,     3,     2,     0,     2,     2,     1,     3,     1,
       3,     1,     2,     4,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     2,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     3,     1,     3,     1,
       1,     7,     1,     7,     1,     1,     1,     1,     4,     2,
       0,     4,     1,     7,     1,     1,     3,     2,     0,     2,
       2,     2,     2,     0,     2,     0,     1,     4,     0,     2,
       4,     3,     1,     1,     3,     1,     1,     3,     1,     1,
       1,     1,     1,     1,     1,     1,     4,     3,     3,     3,
       3,     3,     1,     3,     2,     0,     2,     2,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1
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
#line 449 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2403 "parser.tab.c"
        break;

    case YYSYMBOL_BACK_QUOTED: /* BACK_QUOTED  */
#line 449 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2409 "parser.tab.c"
        break;

    case YYSYMBOL_DISTINCT_OBJECT: /* DISTINCT_OBJECT  */
#line 449 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2415 "parser.tab.c"
        break;

    case YYSYMBOL_DOLLAR_WORD: /* DOLLAR_WORD  */
#line 449 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2421 "parser.tab.c"
        break;

    case YYSYMBOL_DOLLAR_DOLLAR_WORD: /* DOLLAR_DOLLAR_WORD  */
#line 449 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2427 "parser.tab.c"
        break;

    case YYSYMBOL_UPPER_WORD: /* UPPER_WORD  */
#line 449 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2433 "parser.tab.c"
        break;

    case YYSYMBOL_LOWER_WORD: /* LOWER_WORD  */
#line 449 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2439 "parser.tab.c"
        break;

    case YYSYMBOL_REAL: /* REAL  */
#line 449 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2445 "parser.tab.c"
        break;

    case YYSYMBOL_RATIONAL: /* RATIONAL  */
#line 449 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2451 "parser.tab.c"
        break;

    case YYSYMBOL_INTEGER: /* INTEGER  */
#line 449 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2457 "parser.tab.c"
        break;

    case YYSYMBOL_tptp_file: /* tptp_file  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2463 "parser.tab.c"
        break;

    case YYSYMBOL_tptp_input_list: /* tptp_input_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2469 "parser.tab.c"
        break;

    case YYSYMBOL_tptp_input: /* tptp_input  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2475 "parser.tab.c"
        break;

    case YYSYMBOL_annotated_formula: /* annotated_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2481 "parser.tab.c"
        break;

    case YYSYMBOL_tpi_annotated: /* tpi_annotated  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2487 "parser.tab.c"
        break;

    case YYSYMBOL_tpi_formula: /* tpi_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2493 "parser.tab.c"
        break;

    case YYSYMBOL_thf_annotated: /* thf_annotated  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2499 "parser.tab.c"
        break;

    case YYSYMBOL_tff_annotated: /* tff_annotated  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2505 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_annotated: /* tcf_annotated  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2511 "parser.tab.c"
        break;

    case YYSYMBOL_fof_annotated: /* fof_annotated  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2517 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_annotated: /* cnf_annotated  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2523 "parser.tab.c"
        break;

    case YYSYMBOL_annotations: /* annotations  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2529 "parser.tab.c"
        break;

    case YYSYMBOL_formula_role: /* formula_role  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2535 "parser.tab.c"
        break;

    case YYSYMBOL_thf_formula: /* thf_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2541 "parser.tab.c"
        break;

    case YYSYMBOL_thf_logic_formula: /* thf_logic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2547 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_formula: /* thf_binary_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2553 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_nonassoc: /* thf_binary_nonassoc  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2559 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_assoc: /* thf_binary_assoc  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2565 "parser.tab.c"
        break;

    case YYSYMBOL_thf_or_formula: /* thf_or_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2571 "parser.tab.c"
        break;

    case YYSYMBOL_thf_and_formula: /* thf_and_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2577 "parser.tab.c"
        break;

    case YYSYMBOL_thf_apply_formula: /* thf_apply_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2583 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unit_formula: /* thf_unit_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2589 "parser.tab.c"
        break;

    case YYSYMBOL_thf_preunit_formula: /* thf_preunit_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2595 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unitary_formula: /* thf_unitary_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2601 "parser.tab.c"
        break;

    case YYSYMBOL_thf_quantified_formula: /* thf_quantified_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2607 "parser.tab.c"
        break;

    case YYSYMBOL_thf_quantification: /* thf_quantification  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2613 "parser.tab.c"
        break;

    case YYSYMBOL_thf_variable_list: /* thf_variable_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2619 "parser.tab.c"
        break;

    case YYSYMBOL_thf_typed_variable: /* thf_typed_variable  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2625 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unary_formula: /* thf_unary_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2631 "parser.tab.c"
        break;

    case YYSYMBOL_thf_prefix_unary: /* thf_prefix_unary  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2637 "parser.tab.c"
        break;

    case YYSYMBOL_thf_infix_unary: /* thf_infix_unary  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2643 "parser.tab.c"
        break;

    case YYSYMBOL_thf_atomic_formula: /* thf_atomic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2649 "parser.tab.c"
        break;

    case YYSYMBOL_thf_plain_atomic: /* thf_plain_atomic  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2655 "parser.tab.c"
        break;

    case YYSYMBOL_thf_defined_atomic: /* thf_defined_atomic  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2661 "parser.tab.c"
        break;

    case YYSYMBOL_thf_defined_term: /* thf_defined_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2667 "parser.tab.c"
        break;

    case YYSYMBOL_thf_defined_infix: /* thf_defined_infix  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2673 "parser.tab.c"
        break;

    case YYSYMBOL_thf_system_atomic: /* thf_system_atomic  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2679 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let: /* thf_let  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2685 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_types: /* thf_let_types  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2691 "parser.tab.c"
        break;

    case YYSYMBOL_thf_atom_typing_list: /* thf_atom_typing_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2697 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_defns: /* thf_let_defns  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2703 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_defn: /* thf_let_defn  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2709 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_defn_list: /* thf_let_defn_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2715 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unitary_term: /* thf_unitary_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2721 "parser.tab.c"
        break;

    case YYSYMBOL_thf_conn_term: /* thf_conn_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2727 "parser.tab.c"
        break;

    case YYSYMBOL_thf_tuple: /* thf_tuple  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2733 "parser.tab.c"
        break;

    case YYSYMBOL_thf_fof_function: /* thf_fof_function  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2739 "parser.tab.c"
        break;

    case YYSYMBOL_thf_arguments: /* thf_arguments  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2745 "parser.tab.c"
        break;

    case YYSYMBOL_thf_formula_list: /* thf_formula_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2751 "parser.tab.c"
        break;

    case YYSYMBOL_comma_thf_logic_formula_list: /* comma_thf_logic_formula_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2757 "parser.tab.c"
        break;

    case YYSYMBOL_comma_thf_logic_formula: /* comma_thf_logic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2763 "parser.tab.c"
        break;

    case YYSYMBOL_thf_atom_typing: /* thf_atom_typing  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2769 "parser.tab.c"
        break;

    case YYSYMBOL_thf_top_level_type: /* thf_top_level_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2775 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unitary_type: /* thf_unitary_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2781 "parser.tab.c"
        break;

    case YYSYMBOL_thf_apply_type: /* thf_apply_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2787 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_type: /* thf_binary_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2793 "parser.tab.c"
        break;

    case YYSYMBOL_thf_mapping_type: /* thf_mapping_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2799 "parser.tab.c"
        break;

    case YYSYMBOL_thf_xprod_type: /* thf_xprod_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2805 "parser.tab.c"
        break;

    case YYSYMBOL_thf_union_type: /* thf_union_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2811 "parser.tab.c"
        break;

    case YYSYMBOL_thf_subtype: /* thf_subtype  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2817 "parser.tab.c"
        break;

    case YYSYMBOL_thf_definition: /* thf_definition  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2823 "parser.tab.c"
        break;

    case YYSYMBOL_thf_sequent: /* thf_sequent  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2829 "parser.tab.c"
        break;

    case YYSYMBOL_tff_formula: /* tff_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2835 "parser.tab.c"
        break;

    case YYSYMBOL_tff_logic_formula: /* tff_logic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2841 "parser.tab.c"
        break;

    case YYSYMBOL_tff_binary_formula: /* tff_binary_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2847 "parser.tab.c"
        break;

    case YYSYMBOL_tff_binary_nonassoc: /* tff_binary_nonassoc  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2853 "parser.tab.c"
        break;

    case YYSYMBOL_tff_binary_assoc: /* tff_binary_assoc  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2859 "parser.tab.c"
        break;

    case YYSYMBOL_tff_or_formula: /* tff_or_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2865 "parser.tab.c"
        break;

    case YYSYMBOL_tff_and_formula: /* tff_and_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2871 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unit_formula: /* tff_unit_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2877 "parser.tab.c"
        break;

    case YYSYMBOL_tff_preunit_formula: /* tff_preunit_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2883 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unitary_formula: /* tff_unitary_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2889 "parser.tab.c"
        break;

    case YYSYMBOL_txf_unitary_formula: /* txf_unitary_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2895 "parser.tab.c"
        break;

    case YYSYMBOL_tff_quantified_formula: /* tff_quantified_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2901 "parser.tab.c"
        break;

    case YYSYMBOL_tff_variable_list: /* tff_variable_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2907 "parser.tab.c"
        break;

    case YYSYMBOL_tff_variable: /* tff_variable  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2913 "parser.tab.c"
        break;

    case YYSYMBOL_tff_typed_variable: /* tff_typed_variable  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2919 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unary_formula: /* tff_unary_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2925 "parser.tab.c"
        break;

    case YYSYMBOL_tff_prefix_unary: /* tff_prefix_unary  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2931 "parser.tab.c"
        break;

    case YYSYMBOL_tff_infix_unary: /* tff_infix_unary  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2937 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atomic_formula: /* tff_atomic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2943 "parser.tab.c"
        break;

    case YYSYMBOL_tff_plain_atomic: /* tff_plain_atomic  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2949 "parser.tab.c"
        break;

    case YYSYMBOL_tff_defined_atomic: /* tff_defined_atomic  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2955 "parser.tab.c"
        break;

    case YYSYMBOL_tff_defined_plain: /* tff_defined_plain  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2961 "parser.tab.c"
        break;

    case YYSYMBOL_tff_defined_infix: /* tff_defined_infix  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2967 "parser.tab.c"
        break;

    case YYSYMBOL_tff_system_atomic: /* tff_system_atomic  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2973 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let: /* txf_let  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2979 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_types: /* txf_let_types  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2985 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atom_typing_list: /* tff_atom_typing_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2991 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_defns: /* txf_let_defns  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2997 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_defn: /* txf_let_defn  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3003 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_LHS: /* txf_let_LHS  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3009 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_defn_list: /* txf_let_defn_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3015 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_atom: /* nxf_atom  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3021 "parser.tab.c"
        break;

    case YYSYMBOL_tff_term: /* tff_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3027 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unitary_term: /* tff_unitary_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3033 "parser.tab.c"
        break;

    case YYSYMBOL_txf_tuple: /* txf_tuple  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3039 "parser.tab.c"
        break;

    case YYSYMBOL_tff_arguments: /* tff_arguments  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3045 "parser.tab.c"
        break;

    case YYSYMBOL_comma_tff_term_list: /* comma_tff_term_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3051 "parser.tab.c"
        break;

    case YYSYMBOL_comma_tff_term: /* comma_tff_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3057 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atom_typing: /* tff_atom_typing  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3063 "parser.tab.c"
        break;

    case YYSYMBOL_tff_top_level_type: /* tff_top_level_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3069 "parser.tab.c"
        break;

    case YYSYMBOL_tff_non_atomic_type: /* tff_non_atomic_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3075 "parser.tab.c"
        break;

    case YYSYMBOL_tf1_quantified_type: /* tf1_quantified_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3081 "parser.tab.c"
        break;

    case YYSYMBOL_tff_monotype: /* tff_monotype  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3087 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unitary_type: /* tff_unitary_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3093 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atomic_type: /* tff_atomic_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3099 "parser.tab.c"
        break;

    case YYSYMBOL_tff_type_arguments: /* tff_type_arguments  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3105 "parser.tab.c"
        break;

    case YYSYMBOL_tff_mapping_type: /* tff_mapping_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3111 "parser.tab.c"
        break;

    case YYSYMBOL_tff_xprod_type: /* tff_xprod_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3117 "parser.tab.c"
        break;

    case YYSYMBOL_txf_tuple_type: /* txf_tuple_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3123 "parser.tab.c"
        break;

    case YYSYMBOL_tff_type_list: /* tff_type_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3129 "parser.tab.c"
        break;

    case YYSYMBOL_tff_subtype: /* tff_subtype  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3135 "parser.tab.c"
        break;

    case YYSYMBOL_txf_definition: /* txf_definition  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3141 "parser.tab.c"
        break;

    case YYSYMBOL_txf_sequent: /* txf_sequent  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3147 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_long_connective: /* nhf_long_connective  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3153 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_parameter_list: /* nhf_parameter_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3159 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_parameter: /* nhf_parameter  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3165 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_key_pair: /* nhf_key_pair  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3171 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_long_connective: /* nxf_long_connective  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3177 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_parameter_list: /* nxf_parameter_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3183 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_parameter: /* nxf_parameter  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3189 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_key_pair: /* nxf_key_pair  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3195 "parser.tab.c"
        break;

    case YYSYMBOL_ntf_connective_name: /* ntf_connective_name  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3201 "parser.tab.c"
        break;

    case YYSYMBOL_ntf_index: /* ntf_index  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3207 "parser.tab.c"
        break;

    case YYSYMBOL_ntf_short_connective: /* ntf_short_connective  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3213 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_formula: /* tcf_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3219 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_logic_formula: /* tcf_logic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3225 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_quantified_formula: /* tcf_quantified_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3231 "parser.tab.c"
        break;

    case YYSYMBOL_fof_formula: /* fof_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3237 "parser.tab.c"
        break;

    case YYSYMBOL_fof_logic_formula: /* fof_logic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3243 "parser.tab.c"
        break;

    case YYSYMBOL_fof_binary_formula: /* fof_binary_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3249 "parser.tab.c"
        break;

    case YYSYMBOL_fof_binary_nonassoc: /* fof_binary_nonassoc  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3255 "parser.tab.c"
        break;

    case YYSYMBOL_fof_binary_assoc: /* fof_binary_assoc  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3261 "parser.tab.c"
        break;

    case YYSYMBOL_fof_or_formula: /* fof_or_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3267 "parser.tab.c"
        break;

    case YYSYMBOL_fof_and_formula: /* fof_and_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3273 "parser.tab.c"
        break;

    case YYSYMBOL_fof_unary_formula: /* fof_unary_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3279 "parser.tab.c"
        break;

    case YYSYMBOL_fof_infix_unary: /* fof_infix_unary  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3285 "parser.tab.c"
        break;

    case YYSYMBOL_fof_unit_formula: /* fof_unit_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3291 "parser.tab.c"
        break;

    case YYSYMBOL_fof_unitary_formula: /* fof_unitary_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3297 "parser.tab.c"
        break;

    case YYSYMBOL_fof_quantified_formula: /* fof_quantified_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3303 "parser.tab.c"
        break;

    case YYSYMBOL_fof_variable_list: /* fof_variable_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3309 "parser.tab.c"
        break;

    case YYSYMBOL_fof_atomic_formula: /* fof_atomic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3315 "parser.tab.c"
        break;

    case YYSYMBOL_fof_plain_atomic_formula: /* fof_plain_atomic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3321 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_atomic_formula: /* fof_defined_atomic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3327 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_plain_formula: /* fof_defined_plain_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3333 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_infix_formula: /* fof_defined_infix_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3339 "parser.tab.c"
        break;

    case YYSYMBOL_fof_system_atomic_formula: /* fof_system_atomic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3345 "parser.tab.c"
        break;

    case YYSYMBOL_fof_plain_term: /* fof_plain_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3351 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_term: /* fof_defined_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3357 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_atomic_term: /* fof_defined_atomic_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3363 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_plain_term: /* fof_defined_plain_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3369 "parser.tab.c"
        break;

    case YYSYMBOL_fof_system_term: /* fof_system_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3375 "parser.tab.c"
        break;

    case YYSYMBOL_fof_arguments: /* fof_arguments  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3381 "parser.tab.c"
        break;

    case YYSYMBOL_fof_term: /* fof_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3387 "parser.tab.c"
        break;

    case YYSYMBOL_fof_function_term: /* fof_function_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3393 "parser.tab.c"
        break;

    case YYSYMBOL_fof_sequent: /* fof_sequent  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3399 "parser.tab.c"
        break;

    case YYSYMBOL_fof_formula_tuple: /* fof_formula_tuple  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3405 "parser.tab.c"
        break;

    case YYSYMBOL_fof_formula_tuple_list: /* fof_formula_tuple_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3411 "parser.tab.c"
        break;

    case YYSYMBOL_comma_fof_logic_formula_list: /* comma_fof_logic_formula_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3417 "parser.tab.c"
        break;

    case YYSYMBOL_comma_fof_logic_formula: /* comma_fof_logic_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3423 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_formula: /* cnf_formula  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3429 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_disjunction: /* cnf_disjunction  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3435 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_literal: /* cnf_literal  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3441 "parser.tab.c"
        break;

    case YYSYMBOL_thf_quantifier: /* thf_quantifier  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3447 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unary_connective: /* thf_unary_connective  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3453 "parser.tab.c"
        break;

    case YYSYMBOL_th0_quantifier: /* th0_quantifier  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3459 "parser.tab.c"
        break;

    case YYSYMBOL_type_quantifier: /* type_quantifier  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3465 "parser.tab.c"
        break;

    case YYSYMBOL_subtype_sign: /* subtype_sign  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3471 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unary_connective: /* tff_unary_connective  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3477 "parser.tab.c"
        break;

    case YYSYMBOL_tff_quantifier: /* tff_quantifier  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3483 "parser.tab.c"
        break;

    case YYSYMBOL_fof_quantifier: /* fof_quantifier  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3489 "parser.tab.c"
        break;

    case YYSYMBOL_nonassoc_connective: /* nonassoc_connective  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3495 "parser.tab.c"
        break;

    case YYSYMBOL_assoc_connective: /* assoc_connective  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3501 "parser.tab.c"
        break;

    case YYSYMBOL_unary_connective: /* unary_connective  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3507 "parser.tab.c"
        break;

    case YYSYMBOL_gentzen_arrow: /* gentzen_arrow  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3513 "parser.tab.c"
        break;

    case YYSYMBOL_assignment: /* assignment  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3519 "parser.tab.c"
        break;

    case YYSYMBOL_identical: /* identical  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3525 "parser.tab.c"
        break;

    case YYSYMBOL_type_constant: /* type_constant  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3531 "parser.tab.c"
        break;

    case YYSYMBOL_type_functor: /* type_functor  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3537 "parser.tab.c"
        break;

    case YYSYMBOL_defined_type: /* defined_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3543 "parser.tab.c"
        break;

    case YYSYMBOL_atom: /* atom  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3549 "parser.tab.c"
        break;

    case YYSYMBOL_untyped_atom: /* untyped_atom  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3555 "parser.tab.c"
        break;

    case YYSYMBOL_defined_infix_pred: /* defined_infix_pred  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3561 "parser.tab.c"
        break;

    case YYSYMBOL_infix_equality: /* infix_equality  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3567 "parser.tab.c"
        break;

    case YYSYMBOL_infix_inequality: /* infix_inequality  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3573 "parser.tab.c"
        break;

    case YYSYMBOL_constant: /* constant  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3579 "parser.tab.c"
        break;

    case YYSYMBOL_functor: /* functor  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3585 "parser.tab.c"
        break;

    case YYSYMBOL_defined_constant: /* defined_constant  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3591 "parser.tab.c"
        break;

    case YYSYMBOL_defined_functor: /* defined_functor  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3597 "parser.tab.c"
        break;

    case YYSYMBOL_system_constant: /* system_constant  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3603 "parser.tab.c"
        break;

    case YYSYMBOL_system_functor: /* system_functor  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3609 "parser.tab.c"
        break;

    case YYSYMBOL_def_or_sys_constant: /* def_or_sys_constant  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3615 "parser.tab.c"
        break;

    case YYSYMBOL_th1_defined_term: /* th1_defined_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3621 "parser.tab.c"
        break;

    case YYSYMBOL_distinct_object: /* distinct_object  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3627 "parser.tab.c"
        break;

    case YYSYMBOL_defined_term: /* defined_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3633 "parser.tab.c"
        break;

    case YYSYMBOL_upper_word: /* upper_word  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3639 "parser.tab.c"
        break;

    case YYSYMBOL_variable: /* variable  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3645 "parser.tab.c"
        break;

    case YYSYMBOL_source: /* source  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3651 "parser.tab.c"
        break;

    case YYSYMBOL_sources: /* sources  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3657 "parser.tab.c"
        break;

    case YYSYMBOL_dag_source: /* dag_source  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3663 "parser.tab.c"
        break;

    case YYSYMBOL_inference_record: /* inference_record  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3669 "parser.tab.c"
        break;

    case YYSYMBOL_inference_rule: /* inference_rule  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3675 "parser.tab.c"
        break;

    case YYSYMBOL_internal_source: /* internal_source  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3681 "parser.tab.c"
        break;

    case YYSYMBOL_intro_type: /* intro_type  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3687 "parser.tab.c"
        break;

    case YYSYMBOL_external_source: /* external_source  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3693 "parser.tab.c"
        break;

    case YYSYMBOL_file_source: /* file_source  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3699 "parser.tab.c"
        break;

    case YYSYMBOL_file_info: /* file_info  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3705 "parser.tab.c"
        break;

    case YYSYMBOL_theory: /* theory  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3711 "parser.tab.c"
        break;

    case YYSYMBOL_theory_name: /* theory_name  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3717 "parser.tab.c"
        break;

    case YYSYMBOL_creator_source: /* creator_source  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3723 "parser.tab.c"
        break;

    case YYSYMBOL_creator_name: /* creator_name  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3729 "parser.tab.c"
        break;

    case YYSYMBOL_parents: /* parents  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3735 "parser.tab.c"
        break;

    case YYSYMBOL_parent_list: /* parent_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3741 "parser.tab.c"
        break;

    case YYSYMBOL_comma_parent_info_list: /* comma_parent_info_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3747 "parser.tab.c"
        break;

    case YYSYMBOL_comma_parent_info: /* comma_parent_info  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3753 "parser.tab.c"
        break;

    case YYSYMBOL_parent_info: /* parent_info  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3759 "parser.tab.c"
        break;

    case YYSYMBOL_parent_details: /* parent_details  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3765 "parser.tab.c"
        break;

    case YYSYMBOL_optional_info: /* optional_info  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3771 "parser.tab.c"
        break;

    case YYSYMBOL_useful_info: /* useful_info  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3777 "parser.tab.c"
        break;

    case YYSYMBOL_include: /* include  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3783 "parser.tab.c"
        break;

    case YYSYMBOL_include_optionals: /* include_optionals  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3789 "parser.tab.c"
        break;

    case YYSYMBOL_formula_selection: /* formula_selection  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3795 "parser.tab.c"
        break;

    case YYSYMBOL_name_list: /* name_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3801 "parser.tab.c"
        break;

    case YYSYMBOL_space_name: /* space_name  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3807 "parser.tab.c"
        break;

    case YYSYMBOL_general_term: /* general_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3813 "parser.tab.c"
        break;

    case YYSYMBOL_general_data: /* general_data  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3819 "parser.tab.c"
        break;

    case YYSYMBOL_general_function: /* general_function  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3825 "parser.tab.c"
        break;

    case YYSYMBOL_formula_data: /* formula_data  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3831 "parser.tab.c"
        break;

    case YYSYMBOL_general_list: /* general_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3837 "parser.tab.c"
        break;

    case YYSYMBOL_general_terms: /* general_terms  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3843 "parser.tab.c"
        break;

    case YYSYMBOL_comma_general_term_list: /* comma_general_term_list  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3849 "parser.tab.c"
        break;

    case YYSYMBOL_comma_general_term: /* comma_general_term  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3855 "parser.tab.c"
        break;

    case YYSYMBOL_name: /* name  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3861 "parser.tab.c"
        break;

    case YYSYMBOL_lower_word: /* lower_word  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3867 "parser.tab.c"
        break;

    case YYSYMBOL_single_quoted: /* single_quoted  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3873 "parser.tab.c"
        break;

    case YYSYMBOL_back_quoted: /* back_quoted  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3879 "parser.tab.c"
        break;

    case YYSYMBOL_atomic_word: /* atomic_word  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3885 "parser.tab.c"
        break;

    case YYSYMBOL_dollar_word: /* dollar_word  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3891 "parser.tab.c"
        break;

    case YYSYMBOL_dollar_dollar_word: /* dollar_dollar_word  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3897 "parser.tab.c"
        break;

    case YYSYMBOL_atomic_defined_word: /* atomic_defined_word  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3903 "parser.tab.c"
        break;

    case YYSYMBOL_atomic_system_word: /* atomic_system_word  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3909 "parser.tab.c"
        break;

    case YYSYMBOL_integer: /* integer  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3915 "parser.tab.c"
        break;

    case YYSYMBOL_rational: /* rational  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3921 "parser.tab.c"
        break;

    case YYSYMBOL_real: /* real  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3927 "parser.tab.c"
        break;

    case YYSYMBOL_number: /* number  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3933 "parser.tab.c"
        break;

    case YYSYMBOL_file_name: /* file_name  */
#line 451 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3939 "parser.tab.c"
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
#line 458 "parser.y"
            { context->result = (yyvsp[0].data); }
#line 4215 "parser.tab.c"
    break;

  case 3: /* tptp_file: tptp_input_list  */
#line 462 "parser.y"
                  { (yyval.data) = Tptp_mk_TptpFile_mk(lean_array_to_list((yyvsp[0].data))); }
#line 4221 "parser.tab.c"
    break;

  case 4: /* tptp_input_list: %empty  */
#line 466 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 4227 "parser.tab.c"
    break;

  case 5: /* tptp_input_list: tptp_input_list tptp_input  */
#line 467 "parser.y"
                               { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4233 "parser.tab.c"
    break;

  case 6: /* tptp_input: annotated_formula  */
#line 471 "parser.y"
                    { (yyval.data) = Tptp_mk_TptpInput_annotatedFormula((yyvsp[0].data)); }
#line 4239 "parser.tab.c"
    break;

  case 7: /* tptp_input: include  */
#line 472 "parser.y"
            { (yyval.data) = Tptp_mk_TptpInput_include((yyvsp[0].data)); }
#line 4245 "parser.tab.c"
    break;

  case 8: /* annotated_formula: thf_annotated  */
#line 476 "parser.y"
                { (yyval.data) = Tptp_mk_AnnotatedFormula_thfAnnotated((yyvsp[0].data)); }
#line 4251 "parser.tab.c"
    break;

  case 9: /* annotated_formula: tff_annotated  */
#line 477 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_tffAnnotated((yyvsp[0].data)); }
#line 4257 "parser.tab.c"
    break;

  case 10: /* annotated_formula: tcf_annotated  */
#line 478 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_tcfAnnotated((yyvsp[0].data)); }
#line 4263 "parser.tab.c"
    break;

  case 11: /* annotated_formula: fof_annotated  */
#line 479 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_fofAnnotated((yyvsp[0].data)); }
#line 4269 "parser.tab.c"
    break;

  case 12: /* annotated_formula: cnf_annotated  */
#line 480 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_cnfAnnotated((yyvsp[0].data)); }
#line 4275 "parser.tab.c"
    break;

  case 13: /* annotated_formula: tpi_annotated  */
#line 481 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_tpiAnnotated((yyvsp[0].data)); }
#line 4281 "parser.tab.c"
    break;

  case 14: /* tpi_annotated: "tpi(" name "," formula_role "," tpi_formula annotations ")."  */
#line 485 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TpiAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4287 "parser.tab.c"
    break;

  case 15: /* tpi_formula: fof_formula  */
#line 489 "parser.y"
              { (yyval.data) = Tptp_mk_TpiFormula_mk((yyvsp[0].data)); }
#line 4293 "parser.tab.c"
    break;

  case 16: /* thf_annotated: "thf(" name "," formula_role "," thf_formula annotations ")."  */
#line 493 "parser.y"
                                                                { (yyval.data) = Tptp_mk_ThfAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4299 "parser.tab.c"
    break;

  case 17: /* tff_annotated: "tff(" name "," formula_role "," tff_formula annotations ")."  */
#line 497 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TffAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4305 "parser.tab.c"
    break;

  case 18: /* tcf_annotated: "tcf(" name "," formula_role "," tcf_formula annotations ")."  */
#line 501 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TcfAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4311 "parser.tab.c"
    break;

  case 19: /* fof_annotated: "fof(" name "," formula_role "," fof_formula annotations ")."  */
#line 505 "parser.y"
                                                                { (yyval.data) = Tptp_mk_FofAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4317 "parser.tab.c"
    break;

  case 20: /* cnf_annotated: "cnf(" name "," formula_role "," cnf_formula annotations ")."  */
#line 509 "parser.y"
                                                                { (yyval.data) = Tptp_mk_CnfAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4323 "parser.tab.c"
    break;

  case 21: /* annotations: "," source optional_info  */
#line 513 "parser.y"
                           { (yyval.data) = Tptp_mk_Annotations_sourceOptionalInfo((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4329 "parser.tab.c"
    break;

  case 22: /* annotations: %empty  */
#line 514 "parser.y"
           { (yyval.data) = Tptp_mk_Annotations_nothing; }
#line 4335 "parser.tab.c"
    break;

  case 23: /* formula_role: lower_word  */
#line 518 "parser.y"
             { (yyval.data) = Tptp_mk_FormulaRole_lowerWord((yyvsp[0].data)); }
#line 4341 "parser.tab.c"
    break;

  case 24: /* formula_role: lower_word "-" general_term  */
#line 519 "parser.y"
                                { (yyval.data) = Tptp_mk_FormulaRole_lowerWordGeneralTerm((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4347 "parser.tab.c"
    break;

  case 25: /* thf_formula: thf_logic_formula  */
#line 523 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfFormula_thfLogicFormula((yyvsp[0].data)); }
#line 4353 "parser.tab.c"
    break;

  case 26: /* thf_formula: thf_atom_typing  */
#line 524 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfFormula_thfAtomTyping((yyvsp[0].data)); }
#line 4359 "parser.tab.c"
    break;

  case 27: /* thf_formula: thf_subtype  */
#line 525 "parser.y"
                { (yyval.data) = Tptp_mk_ThfFormula_thfSubtype((yyvsp[0].data)); }
#line 4365 "parser.tab.c"
    break;

  case 28: /* thf_logic_formula: thf_unitary_formula  */
#line 529 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfLogicFormula_thfUnitaryFormula((yyvsp[0].data)); }
#line 4371 "parser.tab.c"
    break;

  case 29: /* thf_logic_formula: thf_unary_formula  */
#line 530 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfLogicFormula_thfUnaryFormula((yyvsp[0].data)); }
#line 4377 "parser.tab.c"
    break;

  case 30: /* thf_logic_formula: thf_binary_formula  */
#line 531 "parser.y"
                       { (yyval.data) = Tptp_mk_ThfLogicFormula_thfBinaryFormula((yyvsp[0].data)); }
#line 4383 "parser.tab.c"
    break;

  case 31: /* thf_logic_formula: thf_defined_infix  */
#line 532 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfLogicFormula_thfDefinedInfix((yyvsp[0].data)); }
#line 4389 "parser.tab.c"
    break;

  case 32: /* thf_logic_formula: thf_definition  */
#line 533 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfLogicFormula_thfDefinition((yyvsp[0].data)); }
#line 4395 "parser.tab.c"
    break;

  case 33: /* thf_logic_formula: thf_sequent  */
#line 534 "parser.y"
                { (yyval.data) = Tptp_mk_ThfLogicFormula_thfSequent((yyvsp[0].data)); }
#line 4401 "parser.tab.c"
    break;

  case 34: /* thf_binary_formula: thf_binary_nonassoc  */
#line 538 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfBinaryFormula_thfBinaryNonassoc((yyvsp[0].data)); }
#line 4407 "parser.tab.c"
    break;

  case 35: /* thf_binary_formula: thf_binary_assoc  */
#line 539 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfBinaryFormula_thfBinaryAssoc((yyvsp[0].data)); }
#line 4413 "parser.tab.c"
    break;

  case 36: /* thf_binary_formula: thf_binary_type  */
#line 540 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfBinaryFormula_thfBinaryType((yyvsp[0].data)); }
#line 4419 "parser.tab.c"
    break;

  case 37: /* thf_binary_nonassoc: thf_unit_formula nonassoc_connective thf_unit_formula  */
#line 544 "parser.y"
                                                        { (yyval.data) = Tptp_mk_ThfBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4425 "parser.tab.c"
    break;

  case 38: /* thf_binary_nonassoc: thf_apply_formula nonassoc_connective thf_unit_formula  */
#line 547 "parser.y"
                                                           { (yyval.data) = Tptp_mk_ThfBinaryNonassoc_mk(thf_apply_unit((yyvsp[-2].data)), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4431 "parser.tab.c"
    break;

  case 39: /* thf_binary_nonassoc: thf_unit_formula nonassoc_connective thf_apply_formula  */
#line 548 "parser.y"
                                                           { (yyval.data) = Tptp_mk_ThfBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), thf_apply_unit((yyvsp[0].data))); }
#line 4437 "parser.tab.c"
    break;

  case 40: /* thf_binary_nonassoc: thf_apply_formula nonassoc_connective thf_apply_formula  */
#line 549 "parser.y"
                                                            { (yyval.data) = Tptp_mk_ThfBinaryNonassoc_mk(thf_apply_unit((yyvsp[-2].data)), (yyvsp[-1].data), thf_apply_unit((yyvsp[0].data))); }
#line 4443 "parser.tab.c"
    break;

  case 41: /* thf_binary_assoc: thf_or_formula  */
#line 553 "parser.y"
                 { (yyval.data) = Tptp_mk_ThfBinaryAssoc_thfOrFormula((yyvsp[0].data)); }
#line 4449 "parser.tab.c"
    break;

  case 42: /* thf_binary_assoc: thf_and_formula  */
#line 554 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfBinaryAssoc_thfAndFormula((yyvsp[0].data)); }
#line 4455 "parser.tab.c"
    break;

  case 43: /* thf_binary_assoc: thf_apply_formula  */
#line 555 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfBinaryAssoc_thfApplyFormula((yyvsp[0].data)); }
#line 4461 "parser.tab.c"
    break;

  case 44: /* thf_or_formula: thf_unit_formula "|" thf_unit_formula  */
#line 559 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfOrFormula_thfUnitFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4467 "parser.tab.c"
    break;

  case 45: /* thf_or_formula: thf_or_formula "|" thf_unit_formula  */
#line 560 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfOrFormula_thfOrFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4473 "parser.tab.c"
    break;

  case 46: /* thf_and_formula: thf_unit_formula "&" thf_unit_formula  */
#line 564 "parser.y"
                                        { (yyval.data) = Tptp_mk_ThfAndFormula_thfUnitFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4479 "parser.tab.c"
    break;

  case 47: /* thf_and_formula: thf_and_formula "&" thf_unit_formula  */
#line 565 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfAndFormula_thfAndFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4485 "parser.tab.c"
    break;

  case 48: /* thf_apply_formula: infix_equality "@" thf_unit_formula  */
#line 571 "parser.y"
                                      {
    lean_object *head = Tptp_mk_ThfUnitFormula_thfUnitaryFormula(
      Tptp_mk_ThfUnitaryFormula_thfAtomicFormula(
        Tptp_mk_ThfAtomicFormula_thfDefinedAtomic(
          Tptp_mk_ThfDefinedAtomic_thfConnTerm(
            Tptp_mk_ThfConnTerm_infixEquality((yyvsp[-2].data))))));
    (yyval.data) = Tptp_mk_ThfApplyFormula_thfUnitFormulaThfUnitFormula(head, (yyvsp[0].data));
  }
#line 4498 "parser.tab.c"
    break;

  case 49: /* thf_apply_formula: thf_unit_formula "@" thf_unit_formula  */
#line 579 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfApplyFormula_thfUnitFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4504 "parser.tab.c"
    break;

  case 50: /* thf_apply_formula: thf_apply_formula "@" thf_unit_formula  */
#line 580 "parser.y"
                                           { (yyval.data) = Tptp_mk_ThfApplyFormula_thfApplyFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4510 "parser.tab.c"
    break;

  case 51: /* thf_unit_formula: thf_unitary_formula  */
#line 584 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitFormula_thfUnitaryFormula((yyvsp[0].data)); }
#line 4516 "parser.tab.c"
    break;

  case 52: /* thf_unit_formula: thf_unary_formula  */
#line 585 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitFormula_thfUnaryFormula((yyvsp[0].data)); }
#line 4522 "parser.tab.c"
    break;

  case 53: /* thf_unit_formula: thf_defined_infix  */
#line 586 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitFormula_thfDefinedInfix((yyvsp[0].data)); }
#line 4528 "parser.tab.c"
    break;

  case 54: /* thf_preunit_formula: thf_defined_infix  */
#line 591 "parser.y"
                    {
    (yyval.data) = Tptp_mk_ThfPreunitFormula_thfUnitaryFormula(
      Tptp_mk_ThfUnitaryFormula_thfLogicFormula(
        Tptp_mk_ThfLogicFormula_thfDefinedInfix((yyvsp[0].data))));
  }
#line 4538 "parser.tab.c"
    break;

  case 55: /* thf_preunit_formula: thf_infix_unary  */
#line 596 "parser.y"
                    {
    (yyval.data) = Tptp_mk_ThfPreunitFormula_thfUnitaryFormula(
      Tptp_mk_ThfUnitaryFormula_thfLogicFormula(
        Tptp_mk_ThfLogicFormula_thfUnaryFormula(
          Tptp_mk_ThfUnaryFormula_thfInfixUnary((yyvsp[0].data)))));
  }
#line 4549 "parser.tab.c"
    break;

  case 56: /* thf_preunit_formula: thf_unitary_formula  */
#line 602 "parser.y"
                        { (yyval.data) = Tptp_mk_ThfPreunitFormula_thfUnitaryFormula((yyvsp[0].data)); }
#line 4555 "parser.tab.c"
    break;

  case 57: /* thf_preunit_formula: thf_prefix_unary  */
#line 603 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfPreunitFormula_thfPrefixUnary((yyvsp[0].data)); }
#line 4561 "parser.tab.c"
    break;

  case 58: /* thf_unitary_formula: thf_quantified_formula  */
#line 607 "parser.y"
                         { (yyval.data) = Tptp_mk_ThfUnitaryFormula_thfQuantifiedFormula((yyvsp[0].data)); }
#line 4567 "parser.tab.c"
    break;

  case 59: /* thf_unitary_formula: thf_atomic_formula  */
#line 608 "parser.y"
                       { (yyval.data) = Tptp_mk_ThfUnitaryFormula_thfAtomicFormula((yyvsp[0].data)); }
#line 4573 "parser.tab.c"
    break;

  case 60: /* thf_unitary_formula: variable  */
#line 609 "parser.y"
             { (yyval.data) = Tptp_mk_ThfUnitaryFormula_variable((yyvsp[0].data)); }
#line 4579 "parser.tab.c"
    break;

  case 61: /* thf_unitary_formula: "(" thf_logic_formula ")"  */
#line 610 "parser.y"
                              { (yyval.data) = Tptp_mk_ThfUnitaryFormula_thfLogicFormula((yyvsp[-1].data)); }
#line 4585 "parser.tab.c"
    break;

  case 62: /* thf_quantified_formula: thf_quantification thf_unit_formula  */
#line 614 "parser.y"
                                      { (yyval.data) = Tptp_mk_ThfQuantifiedFormula_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4591 "parser.tab.c"
    break;

  case 63: /* thf_quantified_formula: thf_quantification thf_apply_formula  */
#line 618 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfQuantifiedFormula_mk((yyvsp[-1].data), thf_apply_unit((yyvsp[0].data))); }
#line 4597 "parser.tab.c"
    break;

  case 64: /* thf_quantification: thf_quantifier "[" thf_variable_list "]" ":"  */
#line 622 "parser.y"
                                               { (yyval.data) = Tptp_mk_ThfQuantification_mk((yyvsp[-4].data), (yyvsp[-2].data)); }
#line 4603 "parser.tab.c"
    break;

  case 65: /* thf_variable_list: thf_typed_variable  */
#line 626 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfVariableList_thfTypedVariable((yyvsp[0].data)); }
#line 4609 "parser.tab.c"
    break;

  case 66: /* thf_variable_list: thf_typed_variable "," thf_variable_list  */
#line 627 "parser.y"
                                             { (yyval.data) = Tptp_mk_ThfVariableList_thfTypedVariableThfVariableList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4615 "parser.tab.c"
    break;

  case 67: /* thf_typed_variable: variable ":" thf_top_level_type  */
#line 631 "parser.y"
                                  { (yyval.data) = Tptp_mk_ThfTypedVariable_mk((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4621 "parser.tab.c"
    break;

  case 68: /* thf_unary_formula: thf_prefix_unary  */
#line 635 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfUnaryFormula_thfPrefixUnary((yyvsp[0].data)); }
#line 4627 "parser.tab.c"
    break;

  case 69: /* thf_unary_formula: thf_infix_unary  */
#line 636 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfUnaryFormula_thfInfixUnary((yyvsp[0].data)); }
#line 4633 "parser.tab.c"
    break;

  case 70: /* thf_prefix_unary: thf_unary_connective thf_preunit_formula  */
#line 640 "parser.y"
                                           { (yyval.data) = Tptp_mk_ThfPrefixUnary_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4639 "parser.tab.c"
    break;

  case 71: /* thf_infix_unary: thf_unitary_term infix_inequality thf_unitary_term  */
#line 644 "parser.y"
                                                     { (yyval.data) = Tptp_mk_ThfInfixUnary_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4645 "parser.tab.c"
    break;

  case 72: /* thf_atomic_formula: thf_plain_atomic  */
#line 648 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfPlainAtomic((yyvsp[0].data)); }
#line 4651 "parser.tab.c"
    break;

  case 73: /* thf_atomic_formula: thf_defined_atomic  */
#line 649 "parser.y"
                       { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfDefinedAtomic((yyvsp[0].data)); }
#line 4657 "parser.tab.c"
    break;

  case 74: /* thf_atomic_formula: thf_system_atomic  */
#line 650 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfSystemAtomic((yyvsp[0].data)); }
#line 4663 "parser.tab.c"
    break;

  case 75: /* thf_atomic_formula: thf_fof_function  */
#line 651 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfFofFunction((yyvsp[0].data)); }
#line 4669 "parser.tab.c"
    break;

  case 76: /* thf_plain_atomic: constant  */
#line 655 "parser.y"
           { (yyval.data) = Tptp_mk_ThfPlainAtomic_constant((yyvsp[0].data)); }
#line 4675 "parser.tab.c"
    break;

  case 77: /* thf_plain_atomic: thf_tuple  */
#line 656 "parser.y"
              { (yyval.data) = Tptp_mk_ThfPlainAtomic_thfTuple((yyvsp[0].data)); }
#line 4681 "parser.tab.c"
    break;

  case 78: /* thf_defined_atomic: defined_constant  */
#line 660 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfDefinedAtomic_definedConstant((yyvsp[0].data)); }
#line 4687 "parser.tab.c"
    break;

  case 79: /* thf_defined_atomic: thf_defined_term  */
#line 661 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfDefinedAtomic_thfDefinedTerm((yyvsp[0].data)); }
#line 4693 "parser.tab.c"
    break;

  case 80: /* thf_defined_atomic: "(" thf_conn_term ")"  */
#line 662 "parser.y"
                          { (yyval.data) = Tptp_mk_ThfDefinedAtomic_thfConnTerm((yyvsp[-1].data)); }
#line 4699 "parser.tab.c"
    break;

  case 81: /* thf_defined_atomic: nhf_long_connective  */
#line 663 "parser.y"
                        { (yyval.data) = Tptp_mk_ThfDefinedAtomic_nhfLongConnective((yyvsp[0].data)); }
#line 4705 "parser.tab.c"
    break;

  case 82: /* thf_defined_atomic: thf_let  */
#line 664 "parser.y"
            { (yyval.data) = Tptp_mk_ThfDefinedAtomic_thfLet((yyvsp[0].data)); }
#line 4711 "parser.tab.c"
    break;

  case 83: /* thf_defined_term: defined_term  */
#line 668 "parser.y"
               { (yyval.data) = Tptp_mk_ThfDefinedTerm_definedTerm((yyvsp[0].data)); }
#line 4717 "parser.tab.c"
    break;

  case 84: /* thf_defined_term: th1_defined_term  */
#line 669 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfDefinedTerm_th1DefinedTerm((yyvsp[0].data)); }
#line 4723 "parser.tab.c"
    break;

  case 85: /* thf_defined_infix: thf_unitary_term defined_infix_pred thf_unitary_term  */
#line 673 "parser.y"
                                                       { (yyval.data) = Tptp_mk_ThfDefinedInfix_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4729 "parser.tab.c"
    break;

  case 86: /* thf_system_atomic: system_constant  */
#line 677 "parser.y"
                  { (yyval.data) = Tptp_mk_ThfSystemAtomic_mk((yyvsp[0].data)); }
#line 4735 "parser.tab.c"
    break;

  case 87: /* thf_let: "$let(" thf_let_types "," thf_let_defns "," thf_logic_formula ")"  */
#line 681 "parser.y"
                                                                    { (yyval.data) = Tptp_mk_ThfLet_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4741 "parser.tab.c"
    break;

  case 88: /* thf_let_types: thf_atom_typing  */
#line 685 "parser.y"
                  { (yyval.data) = Tptp_mk_ThfLetTypes_thfAtomTyping((yyvsp[0].data)); }
#line 4747 "parser.tab.c"
    break;

  case 89: /* thf_let_types: "[" thf_atom_typing_list "]"  */
#line 686 "parser.y"
                                 { (yyval.data) = Tptp_mk_ThfLetTypes_thfAtomTypingList((yyvsp[-1].data)); }
#line 4753 "parser.tab.c"
    break;

  case 90: /* thf_atom_typing_list: thf_atom_typing  */
#line 690 "parser.y"
                  { (yyval.data) = Tptp_mk_ThfAtomTypingList_thfAtomTyping((yyvsp[0].data)); }
#line 4759 "parser.tab.c"
    break;

  case 91: /* thf_atom_typing_list: thf_atom_typing "," thf_atom_typing_list  */
#line 691 "parser.y"
                                             { (yyval.data) = Tptp_mk_ThfAtomTypingList_thfAtomTypingThfAtomTypingList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4765 "parser.tab.c"
    break;

  case 92: /* thf_let_defns: thf_let_defn  */
#line 695 "parser.y"
               { (yyval.data) = Tptp_mk_ThfLetDefns_thfLetDefn((yyvsp[0].data)); }
#line 4771 "parser.tab.c"
    break;

  case 93: /* thf_let_defns: "[" thf_let_defn_list "]"  */
#line 696 "parser.y"
                              { (yyval.data) = Tptp_mk_ThfLetDefns_thfLetDefnList((yyvsp[-1].data)); }
#line 4777 "parser.tab.c"
    break;

  case 94: /* thf_let_defn: thf_logic_formula assignment thf_logic_formula  */
#line 700 "parser.y"
                                                 { (yyval.data) = Tptp_mk_ThfLetDefn_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4783 "parser.tab.c"
    break;

  case 95: /* thf_let_defn_list: thf_let_defn  */
#line 704 "parser.y"
               { (yyval.data) = Tptp_mk_ThfLetDefnList_thfLetDefn((yyvsp[0].data)); }
#line 4789 "parser.tab.c"
    break;

  case 96: /* thf_let_defn_list: thf_let_defn "," thf_let_defn_list  */
#line 705 "parser.y"
                                       { (yyval.data) = Tptp_mk_ThfLetDefnList_thfLetDefnThfLetDefnList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4795 "parser.tab.c"
    break;

  case 97: /* thf_unitary_term: thf_atomic_formula  */
#line 709 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfUnitaryTerm_thfAtomicFormula((yyvsp[0].data)); }
#line 4801 "parser.tab.c"
    break;

  case 98: /* thf_unitary_term: variable  */
#line 710 "parser.y"
             { (yyval.data) = Tptp_mk_ThfUnitaryTerm_variable((yyvsp[0].data)); }
#line 4807 "parser.tab.c"
    break;

  case 99: /* thf_unitary_term: "(" thf_logic_formula ")"  */
#line 711 "parser.y"
                              { (yyval.data) = Tptp_mk_ThfUnitaryTerm_thfLogicFormula((yyvsp[-1].data)); }
#line 4813 "parser.tab.c"
    break;

  case 100: /* thf_conn_term: nonassoc_connective  */
#line 715 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfConnTerm_nonassocConnective((yyvsp[0].data)); }
#line 4819 "parser.tab.c"
    break;

  case 101: /* thf_conn_term: assoc_connective  */
#line 716 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfConnTerm_assocConnective((yyvsp[0].data)); }
#line 4825 "parser.tab.c"
    break;

  case 102: /* thf_conn_term: infix_equality  */
#line 717 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfConnTerm_infixEquality((yyvsp[0].data)); }
#line 4831 "parser.tab.c"
    break;

  case 103: /* thf_conn_term: infix_inequality  */
#line 718 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfConnTerm_infixInequality((yyvsp[0].data)); }
#line 4837 "parser.tab.c"
    break;

  case 104: /* thf_conn_term: thf_unary_connective  */
#line 719 "parser.y"
                         { (yyval.data) = Tptp_mk_ThfConnTerm_thfUnaryConnective((yyvsp[0].data)); }
#line 4843 "parser.tab.c"
    break;

  case 105: /* thf_tuple: "[]"  */
#line 723 "parser.y"
       { (yyval.data) = Tptp_mk_ThfTuple_empty; }
#line 4849 "parser.tab.c"
    break;

  case 106: /* thf_tuple: "[" thf_formula_list "]"  */
#line 724 "parser.y"
                             { (yyval.data) = Tptp_mk_ThfTuple_thfFormulaList((yyvsp[-1].data)); }
#line 4855 "parser.tab.c"
    break;

  case 107: /* thf_fof_function: functor "(" thf_arguments ")"  */
#line 728 "parser.y"
                                { (yyval.data) = Tptp_mk_ThfFofFunction_functorThfArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4861 "parser.tab.c"
    break;

  case 108: /* thf_fof_function: defined_functor "(" thf_arguments ")"  */
#line 729 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfFofFunction_definedFunctorThfArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4867 "parser.tab.c"
    break;

  case 109: /* thf_fof_function: system_functor "(" thf_arguments ")"  */
#line 730 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfFofFunction_systemFunctorThfArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4873 "parser.tab.c"
    break;

  case 110: /* thf_arguments: thf_formula_list  */
#line 734 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfArguments_mk((yyvsp[0].data)); }
#line 4879 "parser.tab.c"
    break;

  case 111: /* thf_formula_list: thf_logic_formula comma_thf_logic_formula_list  */
#line 738 "parser.y"
                                                 { (yyval.data) = Tptp_mk_ThfFormulaList_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 4885 "parser.tab.c"
    break;

  case 112: /* comma_thf_logic_formula_list: %empty  */
#line 742 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 4891 "parser.tab.c"
    break;

  case 113: /* comma_thf_logic_formula_list: comma_thf_logic_formula_list comma_thf_logic_formula  */
#line 743 "parser.y"
                                                         { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4897 "parser.tab.c"
    break;

  case 114: /* comma_thf_logic_formula: "," thf_logic_formula  */
#line 747 "parser.y"
                        { (yyval.data) = Tptp_mk_CommaThfLogicFormula_mk((yyvsp[0].data)); }
#line 4903 "parser.tab.c"
    break;

  case 115: /* thf_atom_typing: untyped_atom ":" thf_top_level_type  */
#line 751 "parser.y"
                                      { (yyval.data) = Tptp_mk_ThfAtomTyping_untypedAtomThfTopLevelType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4909 "parser.tab.c"
    break;

  case 116: /* thf_atom_typing: "(" thf_atom_typing ")"  */
#line 752 "parser.y"
                            { (yyval.data) = Tptp_mk_ThfAtomTyping_thfAtomTyping((yyvsp[-1].data)); }
#line 4915 "parser.tab.c"
    break;

  case 117: /* thf_top_level_type: thf_unitary_type  */
#line 756 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfTopLevelType_thfUnitaryType((yyvsp[0].data)); }
#line 4921 "parser.tab.c"
    break;

  case 118: /* thf_top_level_type: thf_mapping_type  */
#line 757 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfTopLevelType_thfMappingType((yyvsp[0].data)); }
#line 4927 "parser.tab.c"
    break;

  case 119: /* thf_top_level_type: thf_apply_type  */
#line 758 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfTopLevelType_thfApplyType((yyvsp[0].data)); }
#line 4933 "parser.tab.c"
    break;

  case 120: /* thf_unitary_type: thf_unitary_formula  */
#line 762 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitaryType_mk((yyvsp[0].data)); }
#line 4939 "parser.tab.c"
    break;

  case 121: /* thf_apply_type: thf_apply_formula  */
#line 766 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfApplyType_mk((yyvsp[0].data)); }
#line 4945 "parser.tab.c"
    break;

  case 122: /* thf_binary_type: thf_mapping_type  */
#line 770 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfBinaryType_thfMappingType((yyvsp[0].data)); }
#line 4951 "parser.tab.c"
    break;

  case 123: /* thf_binary_type: thf_xprod_type  */
#line 771 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfBinaryType_thfXprodType((yyvsp[0].data)); }
#line 4957 "parser.tab.c"
    break;

  case 124: /* thf_binary_type: thf_union_type  */
#line 772 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfBinaryType_thfUnionType((yyvsp[0].data)); }
#line 4963 "parser.tab.c"
    break;

  case 125: /* thf_mapping_type: thf_unitary_type ">" thf_unitary_type  */
#line 776 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfMappingType_thfUnitaryTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4969 "parser.tab.c"
    break;

  case 126: /* thf_mapping_type: thf_unitary_type ">" thf_mapping_type  */
#line 777 "parser.y"
                                            { (yyval.data) = Tptp_mk_ThfMappingType_thfUnitaryTypeThfMappingType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4975 "parser.tab.c"
    break;

  case 127: /* thf_xprod_type: thf_unitary_type "*" thf_unitary_type  */
#line 781 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfXprodType_thfUnitaryTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4981 "parser.tab.c"
    break;

  case 128: /* thf_xprod_type: thf_xprod_type "*" thf_unitary_type  */
#line 782 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfXprodType_thfXprodTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4987 "parser.tab.c"
    break;

  case 129: /* thf_union_type: thf_unitary_type "+" thf_unitary_type  */
#line 786 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfUnionType_thfUnitaryTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4993 "parser.tab.c"
    break;

  case 130: /* thf_union_type: thf_union_type "+" thf_unitary_type  */
#line 787 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfUnionType_thfUnionTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4999 "parser.tab.c"
    break;

  case 131: /* thf_subtype: untyped_atom subtype_sign atom  */
#line 791 "parser.y"
                                 { (yyval.data) = Tptp_mk_ThfSubtype_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5005 "parser.tab.c"
    break;

  case 132: /* thf_definition: thf_atomic_formula identical thf_logic_formula  */
#line 795 "parser.y"
                                                 { (yyval.data) = Tptp_mk_ThfDefinition_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5011 "parser.tab.c"
    break;

  case 133: /* thf_sequent: thf_tuple gentzen_arrow thf_tuple  */
#line 799 "parser.y"
                                    { (yyval.data) = Tptp_mk_ThfSequent_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5017 "parser.tab.c"
    break;

  case 134: /* tff_formula: tff_logic_formula  */
#line 803 "parser.y"
                    { (yyval.data) = Tptp_mk_TffFormula_tffLogicFormula((yyvsp[0].data)); }
#line 5023 "parser.tab.c"
    break;

  case 135: /* tff_formula: tff_atom_typing  */
#line 804 "parser.y"
                    { (yyval.data) = Tptp_mk_TffFormula_tffAtomTyping((yyvsp[0].data)); }
#line 5029 "parser.tab.c"
    break;

  case 136: /* tff_formula: tff_subtype  */
#line 805 "parser.y"
                { (yyval.data) = Tptp_mk_TffFormula_tffSubtype((yyvsp[0].data)); }
#line 5035 "parser.tab.c"
    break;

  case 137: /* tff_logic_formula: tff_unitary_formula  */
#line 809 "parser.y"
                      { (yyval.data) = Tptp_mk_TffLogicFormula_tffUnitaryFormula((yyvsp[0].data)); }
#line 5041 "parser.tab.c"
    break;

  case 138: /* tff_logic_formula: tff_unary_formula  */
#line 810 "parser.y"
                      { (yyval.data) = Tptp_mk_TffLogicFormula_tffUnaryFormula((yyvsp[0].data)); }
#line 5047 "parser.tab.c"
    break;

  case 139: /* tff_logic_formula: tff_binary_formula  */
#line 811 "parser.y"
                       { (yyval.data) = Tptp_mk_TffLogicFormula_tffBinaryFormula((yyvsp[0].data)); }
#line 5053 "parser.tab.c"
    break;

  case 140: /* tff_logic_formula: tff_defined_infix  */
#line 812 "parser.y"
                      { (yyval.data) = Tptp_mk_TffLogicFormula_tffDefinedInfix((yyvsp[0].data)); }
#line 5059 "parser.tab.c"
    break;

  case 141: /* tff_logic_formula: txf_definition  */
#line 813 "parser.y"
                   { (yyval.data) = Tptp_mk_TffLogicFormula_txfDefinition((yyvsp[0].data)); }
#line 5065 "parser.tab.c"
    break;

  case 142: /* tff_logic_formula: txf_sequent  */
#line 814 "parser.y"
                { (yyval.data) = Tptp_mk_TffLogicFormula_txfSequent((yyvsp[0].data)); }
#line 5071 "parser.tab.c"
    break;

  case 143: /* tff_binary_formula: tff_binary_nonassoc  */
#line 818 "parser.y"
                      { (yyval.data) = Tptp_mk_TffBinaryFormula_tffBinaryNonassoc((yyvsp[0].data)); }
#line 5077 "parser.tab.c"
    break;

  case 144: /* tff_binary_formula: tff_binary_assoc  */
#line 819 "parser.y"
                     { (yyval.data) = Tptp_mk_TffBinaryFormula_tffBinaryAssoc((yyvsp[0].data)); }
#line 5083 "parser.tab.c"
    break;

  case 145: /* tff_binary_nonassoc: tff_unit_formula nonassoc_connective tff_unit_formula  */
#line 823 "parser.y"
                                                        { (yyval.data) = Tptp_mk_TffBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5089 "parser.tab.c"
    break;

  case 146: /* tff_binary_assoc: tff_or_formula  */
#line 827 "parser.y"
                 { (yyval.data) = Tptp_mk_TffBinaryAssoc_tffOrFormula((yyvsp[0].data)); }
#line 5095 "parser.tab.c"
    break;

  case 147: /* tff_binary_assoc: tff_and_formula  */
#line 828 "parser.y"
                    { (yyval.data) = Tptp_mk_TffBinaryAssoc_tffAndFormula((yyvsp[0].data)); }
#line 5101 "parser.tab.c"
    break;

  case 148: /* tff_or_formula: tff_unit_formula "|" tff_unit_formula  */
#line 832 "parser.y"
                                          { (yyval.data) = Tptp_mk_TffOrFormula_tffUnitFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5107 "parser.tab.c"
    break;

  case 149: /* tff_or_formula: tff_or_formula "|" tff_unit_formula  */
#line 833 "parser.y"
                                          { (yyval.data) = Tptp_mk_TffOrFormula_tffOrFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5113 "parser.tab.c"
    break;

  case 150: /* tff_and_formula: tff_unit_formula "&" tff_unit_formula  */
#line 837 "parser.y"
                                        { (yyval.data) = Tptp_mk_TffAndFormula_tffUnitFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5119 "parser.tab.c"
    break;

  case 151: /* tff_and_formula: tff_and_formula "&" tff_unit_formula  */
#line 838 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffAndFormula_tffAndFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5125 "parser.tab.c"
    break;

  case 152: /* tff_unit_formula: tff_unitary_formula  */
#line 842 "parser.y"
                      { (yyval.data) = Tptp_mk_TffUnitFormula_tffUnitaryFormula((yyvsp[0].data)); }
#line 5131 "parser.tab.c"
    break;

  case 153: /* tff_unit_formula: tff_unary_formula  */
#line 843 "parser.y"
                      { (yyval.data) = Tptp_mk_TffUnitFormula_tffUnaryFormula((yyvsp[0].data)); }
#line 5137 "parser.tab.c"
    break;

  case 154: /* tff_unit_formula: tff_defined_infix  */
#line 844 "parser.y"
                      { (yyval.data) = Tptp_mk_TffUnitFormula_tffDefinedInfix((yyvsp[0].data)); }
#line 5143 "parser.tab.c"
    break;

  case 155: /* tff_preunit_formula: tff_defined_infix  */
#line 849 "parser.y"
                    {
    (yyval.data) = Tptp_mk_TffPreunitFormula_tffUnitaryFormula(
      Tptp_mk_TffUnitaryFormula_tffLogicFormula(
        Tptp_mk_TffLogicFormula_tffDefinedInfix((yyvsp[0].data))));
  }
#line 5153 "parser.tab.c"
    break;

  case 156: /* tff_preunit_formula: tff_infix_unary  */
#line 854 "parser.y"
                    {
    (yyval.data) = Tptp_mk_TffPreunitFormula_tffUnitaryFormula(
      Tptp_mk_TffUnitaryFormula_tffLogicFormula(
        Tptp_mk_TffLogicFormula_tffUnaryFormula(
          Tptp_mk_TffUnaryFormula_tffInfixUnary((yyvsp[0].data)))));
  }
#line 5164 "parser.tab.c"
    break;

  case 157: /* tff_preunit_formula: tff_unitary_formula  */
#line 860 "parser.y"
                        { (yyval.data) = Tptp_mk_TffPreunitFormula_tffUnitaryFormula((yyvsp[0].data)); }
#line 5170 "parser.tab.c"
    break;

  case 158: /* tff_preunit_formula: tff_prefix_unary  */
#line 861 "parser.y"
                     { (yyval.data) = Tptp_mk_TffPreunitFormula_tffPrefixUnary((yyvsp[0].data)); }
#line 5176 "parser.tab.c"
    break;

  case 159: /* tff_unitary_formula: tff_quantified_formula  */
#line 865 "parser.y"
                         { (yyval.data) = Tptp_mk_TffUnitaryFormula_tffQuantifiedFormula((yyvsp[0].data)); }
#line 5182 "parser.tab.c"
    break;

  case 160: /* tff_unitary_formula: tff_atomic_formula  */
#line 866 "parser.y"
                       { (yyval.data) = Tptp_mk_TffUnitaryFormula_tffAtomicFormula((yyvsp[0].data)); }
#line 5188 "parser.tab.c"
    break;

  case 161: /* tff_unitary_formula: txf_unitary_formula  */
#line 867 "parser.y"
                        { (yyval.data) = Tptp_mk_TffUnitaryFormula_txfUnitaryFormula((yyvsp[0].data)); }
#line 5194 "parser.tab.c"
    break;

  case 162: /* tff_unitary_formula: "(" tff_logic_formula ")"  */
#line 868 "parser.y"
                              { (yyval.data) = Tptp_mk_TffUnitaryFormula_tffLogicFormula((yyvsp[-1].data)); }
#line 5200 "parser.tab.c"
    break;

  case 163: /* txf_unitary_formula: variable  */
#line 872 "parser.y"
           { (yyval.data) = Tptp_mk_TxfUnitaryFormula_mk((yyvsp[0].data)); }
#line 5206 "parser.tab.c"
    break;

  case 164: /* tff_quantified_formula: tff_quantifier "[" tff_variable_list "]" ":" tff_unit_formula  */
#line 876 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TffQuantifiedFormula_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[0].data)); }
#line 5212 "parser.tab.c"
    break;

  case 165: /* tff_variable_list: tff_variable  */
#line 880 "parser.y"
               { (yyval.data) = Tptp_mk_TffVariableList_tffVariable((yyvsp[0].data)); }
#line 5218 "parser.tab.c"
    break;

  case 166: /* tff_variable_list: tff_variable "," tff_variable_list  */
#line 881 "parser.y"
                                       { (yyval.data) = Tptp_mk_TffVariableList_tffVariableTffVariableList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5224 "parser.tab.c"
    break;

  case 167: /* tff_variable: tff_typed_variable  */
#line 885 "parser.y"
                     { (yyval.data) = Tptp_mk_TffVariable_tffTypedVariable((yyvsp[0].data)); }
#line 5230 "parser.tab.c"
    break;

  case 168: /* tff_variable: variable  */
#line 886 "parser.y"
             { (yyval.data) = Tptp_mk_TffVariable_variable((yyvsp[0].data)); }
#line 5236 "parser.tab.c"
    break;

  case 169: /* tff_typed_variable: variable ":" tff_atomic_type  */
#line 890 "parser.y"
                               { (yyval.data) = Tptp_mk_TffTypedVariable_mk((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5242 "parser.tab.c"
    break;

  case 170: /* tff_unary_formula: tff_prefix_unary  */
#line 894 "parser.y"
                   { (yyval.data) = Tptp_mk_TffUnaryFormula_tffPrefixUnary((yyvsp[0].data)); }
#line 5248 "parser.tab.c"
    break;

  case 171: /* tff_unary_formula: tff_infix_unary  */
#line 895 "parser.y"
                    { (yyval.data) = Tptp_mk_TffUnaryFormula_tffInfixUnary((yyvsp[0].data)); }
#line 5254 "parser.tab.c"
    break;

  case 172: /* tff_prefix_unary: tff_unary_connective tff_preunit_formula  */
#line 899 "parser.y"
                                           { (yyval.data) = Tptp_mk_TffPrefixUnary_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 5260 "parser.tab.c"
    break;

  case 173: /* tff_infix_unary: tff_unitary_term infix_inequality tff_unitary_term  */
#line 903 "parser.y"
                                                     { (yyval.data) = Tptp_mk_TffInfixUnary_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5266 "parser.tab.c"
    break;

  case 174: /* tff_atomic_formula: tff_plain_atomic  */
#line 907 "parser.y"
                   { (yyval.data) = Tptp_mk_TffAtomicFormula_tffPlainAtomic((yyvsp[0].data)); }
#line 5272 "parser.tab.c"
    break;

  case 175: /* tff_atomic_formula: tff_defined_atomic  */
#line 908 "parser.y"
                       { (yyval.data) = Tptp_mk_TffAtomicFormula_tffDefinedAtomic((yyvsp[0].data)); }
#line 5278 "parser.tab.c"
    break;

  case 176: /* tff_atomic_formula: tff_system_atomic  */
#line 909 "parser.y"
                      { (yyval.data) = Tptp_mk_TffAtomicFormula_tffSystemAtomic((yyvsp[0].data)); }
#line 5284 "parser.tab.c"
    break;

  case 177: /* tff_plain_atomic: constant  */
#line 913 "parser.y"
           { (yyval.data) = Tptp_mk_TffPlainAtomic_constant((yyvsp[0].data)); }
#line 5290 "parser.tab.c"
    break;

  case 178: /* tff_plain_atomic: functor "(" tff_arguments ")"  */
#line 914 "parser.y"
                                  { (yyval.data) = Tptp_mk_TffPlainAtomic_functorTffArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5296 "parser.tab.c"
    break;

  case 179: /* tff_defined_atomic: tff_defined_plain  */
#line 918 "parser.y"
                    { (yyval.data) = Tptp_mk_TffDefinedAtomic_mk((yyvsp[0].data)); }
#line 5302 "parser.tab.c"
    break;

  case 180: /* tff_defined_plain: defined_constant  */
#line 922 "parser.y"
                   { (yyval.data) = Tptp_mk_TffDefinedPlain_definedConstant((yyvsp[0].data)); }
#line 5308 "parser.tab.c"
    break;

  case 181: /* tff_defined_plain: defined_functor "(" tff_arguments ")"  */
#line 923 "parser.y"
                                          { (yyval.data) = Tptp_mk_TffDefinedPlain_definedFunctorTffArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5314 "parser.tab.c"
    break;

  case 182: /* tff_defined_plain: nxf_atom  */
#line 924 "parser.y"
             { (yyval.data) = Tptp_mk_TffDefinedPlain_nxfAtom((yyvsp[0].data)); }
#line 5320 "parser.tab.c"
    break;

  case 183: /* tff_defined_plain: txf_let  */
#line 925 "parser.y"
            { (yyval.data) = Tptp_mk_TffDefinedPlain_txfLet((yyvsp[0].data)); }
#line 5326 "parser.tab.c"
    break;

  case 184: /* tff_defined_infix: tff_unitary_term defined_infix_pred tff_unitary_term  */
#line 929 "parser.y"
                                                       { (yyval.data) = Tptp_mk_TffDefinedInfix_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5332 "parser.tab.c"
    break;

  case 185: /* tff_system_atomic: system_constant  */
#line 933 "parser.y"
                  { (yyval.data) = Tptp_mk_TffSystemAtomic_systemConstant((yyvsp[0].data)); }
#line 5338 "parser.tab.c"
    break;

  case 186: /* tff_system_atomic: system_functor "(" tff_arguments ")"  */
#line 934 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffSystemAtomic_systemFunctorTffArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5344 "parser.tab.c"
    break;

  case 187: /* txf_let: "$let(" txf_let_types "," txf_let_defns "," tff_term ")"  */
#line 938 "parser.y"
                                                           { (yyval.data) = Tptp_mk_TxfLet_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5350 "parser.tab.c"
    break;

  case 188: /* txf_let_types: tff_atom_typing  */
#line 942 "parser.y"
                  { (yyval.data) = Tptp_mk_TxfLetTypes_tffAtomTyping((yyvsp[0].data)); }
#line 5356 "parser.tab.c"
    break;

  case 189: /* txf_let_types: "[" tff_atom_typing_list "]"  */
#line 943 "parser.y"
                                 { (yyval.data) = Tptp_mk_TxfLetTypes_tffAtomTypingList((yyvsp[-1].data)); }
#line 5362 "parser.tab.c"
    break;

  case 190: /* tff_atom_typing_list: tff_atom_typing  */
#line 947 "parser.y"
                  { (yyval.data) = Tptp_mk_TffAtomTypingList_tffAtomTyping((yyvsp[0].data)); }
#line 5368 "parser.tab.c"
    break;

  case 191: /* tff_atom_typing_list: tff_atom_typing "," tff_atom_typing_list  */
#line 948 "parser.y"
                                             { (yyval.data) = Tptp_mk_TffAtomTypingList_tffAtomTypingTffAtomTypingList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5374 "parser.tab.c"
    break;

  case 192: /* txf_let_defns: txf_let_defn  */
#line 952 "parser.y"
               { (yyval.data) = Tptp_mk_TxfLetDefns_txfLetDefn((yyvsp[0].data)); }
#line 5380 "parser.tab.c"
    break;

  case 193: /* txf_let_defns: "[" txf_let_defn_list "]"  */
#line 953 "parser.y"
                              { (yyval.data) = Tptp_mk_TxfLetDefns_txfLetDefnList((yyvsp[-1].data)); }
#line 5386 "parser.tab.c"
    break;

  case 194: /* txf_let_defn: txf_let_LHS assignment tff_term  */
#line 957 "parser.y"
                                  { (yyval.data) = Tptp_mk_TxfLetDefn_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5392 "parser.tab.c"
    break;

  case 195: /* txf_let_LHS: tff_plain_atomic  */
#line 961 "parser.y"
                   { (yyval.data) = Tptp_mk_TxfLetLHS_tffPlainAtomic((yyvsp[0].data)); }
#line 5398 "parser.tab.c"
    break;

  case 196: /* txf_let_LHS: txf_tuple  */
#line 962 "parser.y"
              { (yyval.data) = Tptp_mk_TxfLetLHS_txfTuple((yyvsp[0].data)); }
#line 5404 "parser.tab.c"
    break;

  case 197: /* txf_let_defn_list: txf_let_defn  */
#line 966 "parser.y"
               { (yyval.data) = Tptp_mk_TxfLetDefnList_txfLetDefn((yyvsp[0].data)); }
#line 5410 "parser.tab.c"
    break;

  case 198: /* txf_let_defn_list: txf_let_defn "," txf_let_defn_list  */
#line 967 "parser.y"
                                       { (yyval.data) = Tptp_mk_TxfLetDefnList_txfLetDefnTxfLetDefnList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5416 "parser.tab.c"
    break;

  case 199: /* nxf_atom: nxf_long_connective "@" "(" tff_arguments ")"  */
#line 971 "parser.y"
                                                { (yyval.data) = Tptp_mk_NxfAtom_mk((yyvsp[-4].data), (yyvsp[-1].data)); }
#line 5422 "parser.tab.c"
    break;

  case 200: /* tff_term: tff_logic_formula  */
#line 975 "parser.y"
                    { (yyval.data) = Tptp_mk_TffTerm_tffLogicFormula((yyvsp[0].data)); }
#line 5428 "parser.tab.c"
    break;

  case 201: /* tff_term: defined_term  */
#line 976 "parser.y"
                 { (yyval.data) = Tptp_mk_TffTerm_definedTerm((yyvsp[0].data)); }
#line 5434 "parser.tab.c"
    break;

  case 202: /* tff_term: txf_tuple  */
#line 977 "parser.y"
              { (yyval.data) = Tptp_mk_TffTerm_txfTuple((yyvsp[0].data)); }
#line 5440 "parser.tab.c"
    break;

  case 203: /* tff_unitary_term: tff_atomic_formula  */
#line 981 "parser.y"
                     { (yyval.data) = Tptp_mk_TffUnitaryTerm_tffAtomicFormula((yyvsp[0].data)); }
#line 5446 "parser.tab.c"
    break;

  case 204: /* tff_unitary_term: defined_term  */
#line 982 "parser.y"
                 { (yyval.data) = Tptp_mk_TffUnitaryTerm_definedTerm((yyvsp[0].data)); }
#line 5452 "parser.tab.c"
    break;

  case 205: /* tff_unitary_term: txf_tuple  */
#line 983 "parser.y"
              { (yyval.data) = Tptp_mk_TffUnitaryTerm_txfTuple((yyvsp[0].data)); }
#line 5458 "parser.tab.c"
    break;

  case 206: /* tff_unitary_term: variable  */
#line 984 "parser.y"
             { (yyval.data) = Tptp_mk_TffUnitaryTerm_variable((yyvsp[0].data)); }
#line 5464 "parser.tab.c"
    break;

  case 207: /* tff_unitary_term: "(" tff_logic_formula ")"  */
#line 985 "parser.y"
                              { (yyval.data) = Tptp_mk_TffUnitaryTerm_tffLogicFormula((yyvsp[-1].data)); }
#line 5470 "parser.tab.c"
    break;

  case 208: /* txf_tuple: "[]"  */
#line 989 "parser.y"
       { (yyval.data) = Tptp_mk_TxfTuple_empty; }
#line 5476 "parser.tab.c"
    break;

  case 209: /* txf_tuple: "[" tff_arguments "]"  */
#line 990 "parser.y"
                          { (yyval.data) = Tptp_mk_TxfTuple_tffArguments((yyvsp[-1].data)); }
#line 5482 "parser.tab.c"
    break;

  case 210: /* tff_arguments: tff_term comma_tff_term_list  */
#line 994 "parser.y"
                               { (yyval.data) = Tptp_mk_TffArguments_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 5488 "parser.tab.c"
    break;

  case 211: /* comma_tff_term_list: %empty  */
#line 998 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 5494 "parser.tab.c"
    break;

  case 212: /* comma_tff_term_list: comma_tff_term_list comma_tff_term  */
#line 999 "parser.y"
                                       { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 5500 "parser.tab.c"
    break;

  case 213: /* comma_tff_term: "," tff_term  */
#line 1003 "parser.y"
               { (yyval.data) = Tptp_mk_CommaTffTerm_mk((yyvsp[0].data)); }
#line 5506 "parser.tab.c"
    break;

  case 214: /* tff_atom_typing: untyped_atom ":" tff_top_level_type  */
#line 1007 "parser.y"
                                      { (yyval.data) = Tptp_mk_TffAtomTyping_untypedAtomTffTopLevelType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5512 "parser.tab.c"
    break;

  case 215: /* tff_atom_typing: "(" tff_atom_typing ")"  */
#line 1008 "parser.y"
                            { (yyval.data) = Tptp_mk_TffAtomTyping_tffAtomTyping((yyvsp[-1].data)); }
#line 5518 "parser.tab.c"
    break;

  case 216: /* tff_top_level_type: tff_atomic_type  */
#line 1012 "parser.y"
                  { (yyval.data) = Tptp_mk_TffTopLevelType_tffAtomicType((yyvsp[0].data)); }
#line 5524 "parser.tab.c"
    break;

  case 217: /* tff_top_level_type: tff_non_atomic_type  */
#line 1013 "parser.y"
                        { (yyval.data) = Tptp_mk_TffTopLevelType_tffNonAtomicType((yyvsp[0].data)); }
#line 5530 "parser.tab.c"
    break;

  case 218: /* tff_non_atomic_type: tff_mapping_type  */
#line 1017 "parser.y"
                   { (yyval.data) = Tptp_mk_TffNonAtomicType_tffMappingType((yyvsp[0].data)); }
#line 5536 "parser.tab.c"
    break;

  case 219: /* tff_non_atomic_type: tf1_quantified_type  */
#line 1018 "parser.y"
                        { (yyval.data) = Tptp_mk_TffNonAtomicType_tf1QuantifiedType((yyvsp[0].data)); }
#line 5542 "parser.tab.c"
    break;

  case 220: /* tff_non_atomic_type: "(" tff_non_atomic_type ")"  */
#line 1019 "parser.y"
                                { (yyval.data) = Tptp_mk_TffNonAtomicType_tffNonAtomicType((yyvsp[-1].data)); }
#line 5548 "parser.tab.c"
    break;

  case 221: /* tf1_quantified_type: type_quantifier "[" tff_variable_list "]" ":" tff_monotype  */
#line 1023 "parser.y"
                                                             { (yyval.data) = Tptp_mk_Tf1QuantifiedType_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[0].data)); }
#line 5554 "parser.tab.c"
    break;

  case 222: /* tff_monotype: tff_atomic_type  */
#line 1027 "parser.y"
                  { (yyval.data) = Tptp_mk_TffMonotype_tffAtomicType((yyvsp[0].data)); }
#line 5560 "parser.tab.c"
    break;

  case 223: /* tff_monotype: "(" tff_mapping_type ")"  */
#line 1028 "parser.y"
                             { (yyval.data) = Tptp_mk_TffMonotype_tffMappingType((yyvsp[-1].data)); }
#line 5566 "parser.tab.c"
    break;

  case 224: /* tff_monotype: tf1_quantified_type  */
#line 1029 "parser.y"
                        { (yyval.data) = Tptp_mk_TffMonotype_tf1QuantifiedType((yyvsp[0].data)); }
#line 5572 "parser.tab.c"
    break;

  case 225: /* tff_unitary_type: tff_atomic_type  */
#line 1033 "parser.y"
                  { (yyval.data) = Tptp_mk_TffUnitaryType_tffAtomicType((yyvsp[0].data)); }
#line 5578 "parser.tab.c"
    break;

  case 226: /* tff_unitary_type: "(" tff_xprod_type ")"  */
#line 1034 "parser.y"
                           { (yyval.data) = Tptp_mk_TffUnitaryType_tffXprodType((yyvsp[-1].data)); }
#line 5584 "parser.tab.c"
    break;

  case 227: /* tff_atomic_type: type_constant  */
#line 1038 "parser.y"
                { (yyval.data) = Tptp_mk_TffAtomicType_typeConstant((yyvsp[0].data)); }
#line 5590 "parser.tab.c"
    break;

  case 228: /* tff_atomic_type: defined_type  */
#line 1039 "parser.y"
                 { (yyval.data) = Tptp_mk_TffAtomicType_definedType((yyvsp[0].data)); }
#line 5596 "parser.tab.c"
    break;

  case 229: /* tff_atomic_type: variable  */
#line 1040 "parser.y"
             { (yyval.data) = Tptp_mk_TffAtomicType_variable((yyvsp[0].data)); }
#line 5602 "parser.tab.c"
    break;

  case 230: /* tff_atomic_type: type_functor "(" tff_type_arguments ")"  */
#line 1041 "parser.y"
                                            { (yyval.data) = Tptp_mk_TffAtomicType_typeFunctorTffTypeArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5608 "parser.tab.c"
    break;

  case 231: /* tff_atomic_type: "(" tff_atomic_type ")"  */
#line 1042 "parser.y"
                            { (yyval.data) = Tptp_mk_TffAtomicType_tffAtomicType((yyvsp[-1].data)); }
#line 5614 "parser.tab.c"
    break;

  case 232: /* tff_atomic_type: txf_tuple_type  */
#line 1043 "parser.y"
                   { (yyval.data) = Tptp_mk_TffAtomicType_txfTupleType((yyvsp[0].data)); }
#line 5620 "parser.tab.c"
    break;

  case 233: /* tff_type_arguments: tff_atomic_type  */
#line 1047 "parser.y"
                  { (yyval.data) = Tptp_mk_TffTypeArguments_tffAtomicType((yyvsp[0].data)); }
#line 5626 "parser.tab.c"
    break;

  case 234: /* tff_type_arguments: tff_atomic_type "," tff_type_arguments  */
#line 1048 "parser.y"
                                           { (yyval.data) = Tptp_mk_TffTypeArguments_tffAtomicTypeTffTypeArguments((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5632 "parser.tab.c"
    break;

  case 235: /* tff_mapping_type: tff_unitary_type ">" tff_atomic_type  */
#line 1052 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffMappingType_mk((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5638 "parser.tab.c"
    break;

  case 236: /* tff_xprod_type: tff_unitary_type "*" tff_atomic_type  */
#line 1056 "parser.y"
                                        { (yyval.data) = Tptp_mk_TffXprodType_tffUnitaryTypeTffAtomicType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5644 "parser.tab.c"
    break;

  case 237: /* tff_xprod_type: tff_xprod_type "*" tff_atomic_type  */
#line 1057 "parser.y"
                                        { (yyval.data) = Tptp_mk_TffXprodType_tffXprodTypeTffAtomicType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5650 "parser.tab.c"
    break;

  case 238: /* txf_tuple_type: "[" tff_type_list "]"  */
#line 1061 "parser.y"
                        { (yyval.data) = Tptp_mk_TxfTupleType_mk((yyvsp[-1].data)); }
#line 5656 "parser.tab.c"
    break;

  case 239: /* tff_type_list: tff_top_level_type  */
#line 1065 "parser.y"
                     { (yyval.data) = Tptp_mk_TffTypeList_tffTopLevelType((yyvsp[0].data)); }
#line 5662 "parser.tab.c"
    break;

  case 240: /* tff_type_list: tff_top_level_type "," tff_type_list  */
#line 1066 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffTypeList_tffTopLevelTypeTffTypeList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5668 "parser.tab.c"
    break;

  case 241: /* tff_subtype: untyped_atom subtype_sign atom  */
#line 1070 "parser.y"
                                 { (yyval.data) = Tptp_mk_TffSubtype_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5674 "parser.tab.c"
    break;

  case 242: /* txf_definition: tff_atomic_formula identical tff_term  */
#line 1074 "parser.y"
                                        { (yyval.data) = Tptp_mk_TxfDefinition_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5680 "parser.tab.c"
    break;

  case 243: /* txf_sequent: txf_tuple gentzen_arrow txf_tuple  */
#line 1078 "parser.y"
                                    { (yyval.data) = Tptp_mk_TxfSequent_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5686 "parser.tab.c"
    break;

  case 244: /* nhf_long_connective: "{" ntf_connective_name "}"  */
#line 1082 "parser.y"
                              { (yyval.data) = Tptp_mk_NhfLongConnective_ntfConnectiveName((yyvsp[-1].data)); }
#line 5692 "parser.tab.c"
    break;

  case 245: /* nhf_long_connective: "{" ntf_connective_name "(" nhf_parameter_list ")}"  */
#line 1083 "parser.y"
                                                        { (yyval.data) = Tptp_mk_NhfLongConnective_ntfConnectiveNameNhfParameterList((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5698 "parser.tab.c"
    break;

  case 246: /* nhf_parameter_list: nhf_parameter  */
#line 1087 "parser.y"
                { (yyval.data) = Tptp_mk_NhfParameterList_nhfParameter((yyvsp[0].data)); }
#line 5704 "parser.tab.c"
    break;

  case 247: /* nhf_parameter_list: nhf_parameter "," nhf_parameter_list  */
#line 1088 "parser.y"
                                         { (yyval.data) = Tptp_mk_NhfParameterList_nhfParameterNhfParameterList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5710 "parser.tab.c"
    break;

  case 248: /* nhf_parameter: ntf_index  */
#line 1092 "parser.y"
            { (yyval.data) = Tptp_mk_NhfParameter_ntfIndex((yyvsp[0].data)); }
#line 5716 "parser.tab.c"
    break;

  case 249: /* nhf_parameter: nhf_key_pair  */
#line 1093 "parser.y"
                 { (yyval.data) = Tptp_mk_NhfParameter_nhfKeyPair((yyvsp[0].data)); }
#line 5722 "parser.tab.c"
    break;

  case 250: /* nhf_key_pair: thf_definition  */
#line 1097 "parser.y"
                 { (yyval.data) = Tptp_mk_NhfKeyPair_mk((yyvsp[0].data)); }
#line 5728 "parser.tab.c"
    break;

  case 251: /* nxf_long_connective: "{" ntf_connective_name "}"  */
#line 1101 "parser.y"
                              { (yyval.data) = Tptp_mk_NxfLongConnective_ntfConnectiveName((yyvsp[-1].data)); }
#line 5734 "parser.tab.c"
    break;

  case 252: /* nxf_long_connective: "{" ntf_connective_name "(" nxf_parameter_list ")}"  */
#line 1102 "parser.y"
                                                        { (yyval.data) = Tptp_mk_NxfLongConnective_ntfConnectiveNameNxfParameterList((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5740 "parser.tab.c"
    break;

  case 253: /* nxf_parameter_list: nxf_parameter  */
#line 1106 "parser.y"
                { (yyval.data) = Tptp_mk_NxfParameterList_nxfParameter((yyvsp[0].data)); }
#line 5746 "parser.tab.c"
    break;

  case 254: /* nxf_parameter_list: nxf_parameter "," nxf_parameter_list  */
#line 1107 "parser.y"
                                         { (yyval.data) = Tptp_mk_NxfParameterList_nxfParameterNxfParameterList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5752 "parser.tab.c"
    break;

  case 255: /* nxf_parameter: ntf_index  */
#line 1111 "parser.y"
            { (yyval.data) = Tptp_mk_NxfParameter_ntfIndex((yyvsp[0].data)); }
#line 5758 "parser.tab.c"
    break;

  case 256: /* nxf_parameter: nxf_key_pair  */
#line 1112 "parser.y"
                 { (yyval.data) = Tptp_mk_NxfParameter_nxfKeyPair((yyvsp[0].data)); }
#line 5764 "parser.tab.c"
    break;

  case 257: /* nxf_key_pair: txf_definition  */
#line 1116 "parser.y"
                 { (yyval.data) = Tptp_mk_NxfKeyPair_mk((yyvsp[0].data)); }
#line 5770 "parser.tab.c"
    break;

  case 258: /* ntf_connective_name: def_or_sys_constant  */
#line 1120 "parser.y"
                      { (yyval.data) = Tptp_mk_NtfConnectiveName_mk((yyvsp[0].data)); }
#line 5776 "parser.tab.c"
    break;

  case 259: /* ntf_index: "#" tff_unitary_term  */
#line 1124 "parser.y"
                        { (yyval.data) = Tptp_mk_NtfIndex_mk((yyvsp[0].data)); }
#line 5782 "parser.tab.c"
    break;

  case 260: /* ntf_short_connective: "[.]"  */
#line 1128 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_bracket); }
#line 5788 "parser.tab.c"
    break;

  case 261: /* ntf_short_connective: "<" "." ">"  */
#line 1129 "parser.y"
                        { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_angle); }
#line 5794 "parser.tab.c"
    break;

  case 262: /* ntf_short_connective: "{.}"  */
#line 1130 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_brace); }
#line 5800 "parser.tab.c"
    break;

  case 263: /* ntf_short_connective: "(.)"  */
#line 1131 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_parens); }
#line 5806 "parser.tab.c"
    break;

  case 264: /* tcf_formula: tcf_logic_formula  */
#line 1135 "parser.y"
                    { (yyval.data) = Tptp_mk_TcfFormula_tcfLogicFormula((yyvsp[0].data)); }
#line 5812 "parser.tab.c"
    break;

  case 265: /* tcf_formula: tff_atom_typing  */
#line 1136 "parser.y"
                    { (yyval.data) = Tptp_mk_TcfFormula_tffAtomTyping((yyvsp[0].data)); }
#line 5818 "parser.tab.c"
    break;

  case 266: /* tcf_logic_formula: tcf_quantified_formula  */
#line 1140 "parser.y"
                         { (yyval.data) = Tptp_mk_TcfLogicFormula_tcfQuantifiedFormula((yyvsp[0].data)); }
#line 5824 "parser.tab.c"
    break;

  case 267: /* tcf_logic_formula: cnf_formula  */
#line 1141 "parser.y"
                { (yyval.data) = Tptp_mk_TcfLogicFormula_cnfFormula((yyvsp[0].data)); }
#line 5830 "parser.tab.c"
    break;

  case 268: /* tcf_quantified_formula: "!" "[" tff_variable_list "]" ":" tcf_logic_formula  */
#line 1145 "parser.y"
                                                      { (yyval.data) = Tptp_mk_TcfQuantifiedFormula_mk((yyvsp[-3].data), (yyvsp[0].data)); }
#line 5836 "parser.tab.c"
    break;

  case 269: /* fof_formula: fof_logic_formula  */
#line 1149 "parser.y"
                    { (yyval.data) = Tptp_mk_FofFormula_fofLogicFormula((yyvsp[0].data)); }
#line 5842 "parser.tab.c"
    break;

  case 270: /* fof_formula: fof_sequent  */
#line 1150 "parser.y"
                { (yyval.data) = Tptp_mk_FofFormula_fofSequent((yyvsp[0].data)); }
#line 5848 "parser.tab.c"
    break;

  case 271: /* fof_logic_formula: fof_binary_formula  */
#line 1154 "parser.y"
                     { (yyval.data) = Tptp_mk_FofLogicFormula_fofBinaryFormula((yyvsp[0].data)); }
#line 5854 "parser.tab.c"
    break;

  case 272: /* fof_logic_formula: fof_unary_formula  */
#line 1155 "parser.y"
                      { (yyval.data) = Tptp_mk_FofLogicFormula_fofUnaryFormula((yyvsp[0].data)); }
#line 5860 "parser.tab.c"
    break;

  case 273: /* fof_logic_formula: fof_unitary_formula  */
#line 1156 "parser.y"
                        { (yyval.data) = Tptp_mk_FofLogicFormula_fofUnitaryFormula((yyvsp[0].data)); }
#line 5866 "parser.tab.c"
    break;

  case 274: /* fof_binary_formula: fof_binary_nonassoc  */
#line 1160 "parser.y"
                      { (yyval.data) = Tptp_mk_FofBinaryFormula_fofBinaryNonassoc((yyvsp[0].data)); }
#line 5872 "parser.tab.c"
    break;

  case 275: /* fof_binary_formula: fof_binary_assoc  */
#line 1161 "parser.y"
                     { (yyval.data) = Tptp_mk_FofBinaryFormula_fofBinaryAssoc((yyvsp[0].data)); }
#line 5878 "parser.tab.c"
    break;

  case 276: /* fof_binary_nonassoc: fof_unit_formula nonassoc_connective fof_unit_formula  */
#line 1165 "parser.y"
                                                        { (yyval.data) = Tptp_mk_FofBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5884 "parser.tab.c"
    break;

  case 277: /* fof_binary_assoc: fof_or_formula  */
#line 1169 "parser.y"
                 { (yyval.data) = Tptp_mk_FofBinaryAssoc_fofOrFormula((yyvsp[0].data)); }
#line 5890 "parser.tab.c"
    break;

  case 278: /* fof_binary_assoc: fof_and_formula  */
#line 1170 "parser.y"
                    { (yyval.data) = Tptp_mk_FofBinaryAssoc_fofAndFormula((yyvsp[0].data)); }
#line 5896 "parser.tab.c"
    break;

  case 279: /* fof_or_formula: fof_unit_formula "|" fof_unit_formula  */
#line 1174 "parser.y"
                                          { (yyval.data) = Tptp_mk_FofOrFormula_fofUnitFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5902 "parser.tab.c"
    break;

  case 280: /* fof_or_formula: fof_or_formula "|" fof_unit_formula  */
#line 1175 "parser.y"
                                          { (yyval.data) = Tptp_mk_FofOrFormula_fofOrFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5908 "parser.tab.c"
    break;

  case 281: /* fof_and_formula: fof_unit_formula "&" fof_unit_formula  */
#line 1179 "parser.y"
                                        { (yyval.data) = Tptp_mk_FofAndFormula_fofUnitFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5914 "parser.tab.c"
    break;

  case 282: /* fof_and_formula: fof_and_formula "&" fof_unit_formula  */
#line 1180 "parser.y"
                                         { (yyval.data) = Tptp_mk_FofAndFormula_fofAndFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5920 "parser.tab.c"
    break;

  case 283: /* fof_unary_formula: unary_connective fof_unit_formula  */
#line 1184 "parser.y"
                                    { (yyval.data) = Tptp_mk_FofUnaryFormula_unaryConnectiveFofUnitFormula((yyvsp[-1].data), (yyvsp[0].data)); }
#line 5926 "parser.tab.c"
    break;

  case 284: /* fof_unary_formula: fof_infix_unary  */
#line 1185 "parser.y"
                    { (yyval.data) = Tptp_mk_FofUnaryFormula_fofInfixUnary((yyvsp[0].data)); }
#line 5932 "parser.tab.c"
    break;

  case 285: /* fof_infix_unary: fof_term infix_inequality fof_term  */
#line 1189 "parser.y"
                                     { (yyval.data) = Tptp_mk_FofInfixUnary_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5938 "parser.tab.c"
    break;

  case 286: /* fof_unit_formula: fof_unitary_formula  */
#line 1193 "parser.y"
                      { (yyval.data) = Tptp_mk_FofUnitFormula_fofUnitaryFormula((yyvsp[0].data)); }
#line 5944 "parser.tab.c"
    break;

  case 287: /* fof_unit_formula: fof_unary_formula  */
#line 1194 "parser.y"
                      { (yyval.data) = Tptp_mk_FofUnitFormula_fofUnaryFormula((yyvsp[0].data)); }
#line 5950 "parser.tab.c"
    break;

  case 288: /* fof_unitary_formula: fof_quantified_formula  */
#line 1198 "parser.y"
                         { (yyval.data) = Tptp_mk_FofUnitaryFormula_fofQuantifiedFormula((yyvsp[0].data)); }
#line 5956 "parser.tab.c"
    break;

  case 289: /* fof_unitary_formula: fof_atomic_formula  */
#line 1199 "parser.y"
                       { (yyval.data) = Tptp_mk_FofUnitaryFormula_fofAtomicFormula((yyvsp[0].data)); }
#line 5962 "parser.tab.c"
    break;

  case 290: /* fof_unitary_formula: "(" fof_logic_formula ")"  */
#line 1200 "parser.y"
                              { (yyval.data) = Tptp_mk_FofUnitaryFormula_fofLogicFormula((yyvsp[-1].data)); }
#line 5968 "parser.tab.c"
    break;

  case 291: /* fof_quantified_formula: fof_quantifier "[" fof_variable_list "]" ":" fof_unit_formula  */
#line 1204 "parser.y"
                                                                { (yyval.data) = Tptp_mk_FofQuantifiedFormula_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[0].data)); }
#line 5974 "parser.tab.c"
    break;

  case 292: /* fof_variable_list: variable  */
#line 1208 "parser.y"
           { (yyval.data) = Tptp_mk_FofVariableList_variable((yyvsp[0].data)); }
#line 5980 "parser.tab.c"
    break;

  case 293: /* fof_variable_list: variable "," fof_variable_list  */
#line 1209 "parser.y"
                                   { (yyval.data) = Tptp_mk_FofVariableList_variableFofVariableList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5986 "parser.tab.c"
    break;

  case 294: /* fof_atomic_formula: fof_plain_atomic_formula  */
#line 1213 "parser.y"
                           { (yyval.data) = Tptp_mk_FofAtomicFormula_fofPlainAtomicFormula((yyvsp[0].data)); }
#line 5992 "parser.tab.c"
    break;

  case 295: /* fof_atomic_formula: fof_defined_atomic_formula  */
#line 1214 "parser.y"
                               { (yyval.data) = Tptp_mk_FofAtomicFormula_fofDefinedAtomicFormula((yyvsp[0].data)); }
#line 5998 "parser.tab.c"
    break;

  case 296: /* fof_atomic_formula: fof_system_atomic_formula  */
#line 1215 "parser.y"
                              { (yyval.data) = Tptp_mk_FofAtomicFormula_fofSystemAtomicFormula((yyvsp[0].data)); }
#line 6004 "parser.tab.c"
    break;

  case 297: /* fof_plain_atomic_formula: fof_plain_term  */
#line 1219 "parser.y"
                 { (yyval.data) = Tptp_mk_FofPlainAtomicFormula_mk((yyvsp[0].data)); }
#line 6010 "parser.tab.c"
    break;

  case 298: /* fof_defined_atomic_formula: fof_defined_plain_formula  */
#line 1223 "parser.y"
                            { (yyval.data) = Tptp_mk_FofDefinedAtomicFormula_fofDefinedPlainFormula((yyvsp[0].data)); }
#line 6016 "parser.tab.c"
    break;

  case 299: /* fof_defined_atomic_formula: fof_defined_infix_formula  */
#line 1224 "parser.y"
                              { (yyval.data) = Tptp_mk_FofDefinedAtomicFormula_fofDefinedInfixFormula((yyvsp[0].data)); }
#line 6022 "parser.tab.c"
    break;

  case 300: /* fof_defined_plain_formula: fof_defined_plain_term  */
#line 1228 "parser.y"
                         { (yyval.data) = Tptp_mk_FofDefinedPlainFormula_mk((yyvsp[0].data)); }
#line 6028 "parser.tab.c"
    break;

  case 301: /* fof_defined_infix_formula: fof_term defined_infix_pred fof_term  */
#line 1232 "parser.y"
                                       { (yyval.data) = Tptp_mk_FofDefinedInfixFormula_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 6034 "parser.tab.c"
    break;

  case 302: /* fof_system_atomic_formula: fof_system_term  */
#line 1236 "parser.y"
                  { (yyval.data) = Tptp_mk_FofSystemAtomicFormula_mk((yyvsp[0].data)); }
#line 6040 "parser.tab.c"
    break;

  case 303: /* fof_plain_term: constant  */
#line 1240 "parser.y"
           { (yyval.data) = Tptp_mk_FofPlainTerm_constant((yyvsp[0].data)); }
#line 6046 "parser.tab.c"
    break;

  case 304: /* fof_plain_term: functor "(" fof_arguments ")"  */
#line 1241 "parser.y"
                                  { (yyval.data) = Tptp_mk_FofPlainTerm_functorFofArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6052 "parser.tab.c"
    break;

  case 305: /* fof_defined_term: defined_term  */
#line 1245 "parser.y"
               { (yyval.data) = Tptp_mk_FofDefinedTerm_definedTerm((yyvsp[0].data)); }
#line 6058 "parser.tab.c"
    break;

  case 306: /* fof_defined_term: fof_defined_atomic_term  */
#line 1246 "parser.y"
                            { (yyval.data) = Tptp_mk_FofDefinedTerm_fofDefinedAtomicTerm((yyvsp[0].data)); }
#line 6064 "parser.tab.c"
    break;

  case 307: /* fof_defined_atomic_term: fof_defined_plain_term  */
#line 1250 "parser.y"
                         { (yyval.data) = Tptp_mk_FofDefinedAtomicTerm_mk((yyvsp[0].data)); }
#line 6070 "parser.tab.c"
    break;

  case 308: /* fof_defined_plain_term: defined_constant  */
#line 1254 "parser.y"
                   { (yyval.data) = Tptp_mk_FofDefinedPlainTerm_definedConstant((yyvsp[0].data)); }
#line 6076 "parser.tab.c"
    break;

  case 309: /* fof_defined_plain_term: defined_functor "(" fof_arguments ")"  */
#line 1255 "parser.y"
                                          { (yyval.data) = Tptp_mk_FofDefinedPlainTerm_definedFunctorFofArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6082 "parser.tab.c"
    break;

  case 310: /* fof_system_term: system_constant  */
#line 1259 "parser.y"
                  { (yyval.data) = Tptp_mk_FofSystemTerm_systemConstant((yyvsp[0].data)); }
#line 6088 "parser.tab.c"
    break;

  case 311: /* fof_system_term: system_functor "(" fof_arguments ")"  */
#line 1260 "parser.y"
                                         { (yyval.data) = Tptp_mk_FofSystemTerm_systemFunctorFofArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6094 "parser.tab.c"
    break;

  case 312: /* fof_arguments: fof_term  */
#line 1264 "parser.y"
           { (yyval.data) = Tptp_mk_FofArguments_fofTerm((yyvsp[0].data)); }
#line 6100 "parser.tab.c"
    break;

  case 313: /* fof_arguments: fof_term "," fof_arguments  */
#line 1265 "parser.y"
                               { (yyval.data) = Tptp_mk_FofArguments_fofTermFofArguments((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6106 "parser.tab.c"
    break;

  case 314: /* fof_term: fof_function_term  */
#line 1269 "parser.y"
                    { (yyval.data) = Tptp_mk_FofTerm_fofFunctionTerm((yyvsp[0].data)); }
#line 6112 "parser.tab.c"
    break;

  case 315: /* fof_term: variable  */
#line 1270 "parser.y"
             { (yyval.data) = Tptp_mk_FofTerm_variable((yyvsp[0].data)); }
#line 6118 "parser.tab.c"
    break;

  case 316: /* fof_function_term: fof_plain_term  */
#line 1274 "parser.y"
                 { (yyval.data) = Tptp_mk_FofFunctionTerm_fofPlainTerm((yyvsp[0].data)); }
#line 6124 "parser.tab.c"
    break;

  case 317: /* fof_function_term: fof_defined_term  */
#line 1275 "parser.y"
                     { (yyval.data) = Tptp_mk_FofFunctionTerm_fofDefinedTerm((yyvsp[0].data)); }
#line 6130 "parser.tab.c"
    break;

  case 318: /* fof_function_term: fof_system_term  */
#line 1276 "parser.y"
                    { (yyval.data) = Tptp_mk_FofFunctionTerm_fofSystemTerm((yyvsp[0].data)); }
#line 6136 "parser.tab.c"
    break;

  case 319: /* fof_sequent: fof_formula_tuple gentzen_arrow fof_formula_tuple  */
#line 1280 "parser.y"
                                                    { (yyval.data) = Tptp_mk_FofSequent_fofFormulaTupleGentzenArrowFofFormulaTuple((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 6142 "parser.tab.c"
    break;

  case 320: /* fof_sequent: "(" fof_sequent ")"  */
#line 1281 "parser.y"
                        { (yyval.data) = Tptp_mk_FofSequent_fofSequent((yyvsp[-1].data)); }
#line 6148 "parser.tab.c"
    break;

  case 321: /* fof_formula_tuple: "[]"  */
#line 1285 "parser.y"
       { (yyval.data) = Tptp_mk_FofFormulaTuple_empty; }
#line 6154 "parser.tab.c"
    break;

  case 322: /* fof_formula_tuple: "[" fof_formula_tuple_list "]"  */
#line 1286 "parser.y"
                                   { (yyval.data) = Tptp_mk_FofFormulaTuple_fofFormulaTupleList((yyvsp[-1].data)); }
#line 6160 "parser.tab.c"
    break;

  case 323: /* fof_formula_tuple_list: fof_logic_formula comma_fof_logic_formula_list  */
#line 1290 "parser.y"
                                                 { (yyval.data) = Tptp_mk_FofFormulaTupleList_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 6166 "parser.tab.c"
    break;

  case 324: /* comma_fof_logic_formula_list: %empty  */
#line 1294 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 6172 "parser.tab.c"
    break;

  case 325: /* comma_fof_logic_formula_list: comma_fof_logic_formula_list comma_fof_logic_formula  */
#line 1295 "parser.y"
                                                         { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6178 "parser.tab.c"
    break;

  case 326: /* comma_fof_logic_formula: "," fof_logic_formula  */
#line 1299 "parser.y"
                        { (yyval.data) = Tptp_mk_CommaFofLogicFormula_mk((yyvsp[0].data)); }
#line 6184 "parser.tab.c"
    break;

  case 327: /* cnf_formula: cnf_disjunction  */
#line 1303 "parser.y"
                  { (yyval.data) = Tptp_mk_CnfFormula_cnfDisjunction((yyvsp[0].data)); }
#line 6190 "parser.tab.c"
    break;

  case 328: /* cnf_formula: "(" cnf_formula ")"  */
#line 1304 "parser.y"
                        { (yyval.data) = Tptp_mk_CnfFormula_cnfFormula((yyvsp[-1].data)); }
#line 6196 "parser.tab.c"
    break;

  case 329: /* cnf_disjunction: cnf_literal  */
#line 1308 "parser.y"
              { (yyval.data) = Tptp_mk_CnfDisjunction_cnfLiteral((yyvsp[0].data)); }
#line 6202 "parser.tab.c"
    break;

  case 330: /* cnf_disjunction: cnf_disjunction "|" cnf_literal  */
#line 1309 "parser.y"
                                      { (yyval.data) = Tptp_mk_CnfDisjunction_cnfDisjunctionCnfLiteral((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6208 "parser.tab.c"
    break;

  case 331: /* cnf_literal: fof_atomic_formula  */
#line 1313 "parser.y"
                     { (yyval.data) = Tptp_mk_CnfLiteral_fofAtomicFormula((yyvsp[0].data)); }
#line 6214 "parser.tab.c"
    break;

  case 332: /* cnf_literal: "~" fof_atomic_formula  */
#line 1314 "parser.y"
                           { (yyval.data) = Tptp_mk_CnfLiteral_fofAtomicFormulaNegated((yyvsp[0].data)); }
#line 6220 "parser.tab.c"
    break;

  case 333: /* cnf_literal: "~" "(" fof_atomic_formula ")"  */
#line 1315 "parser.y"
                                   { (yyval.data) = Tptp_mk_CnfLiteral_fofAtomicFormulaNegated((yyvsp[-1].data)); }
#line 6226 "parser.tab.c"
    break;

  case 334: /* cnf_literal: fof_infix_unary  */
#line 1316 "parser.y"
                    { (yyval.data) = Tptp_mk_CnfLiteral_fofInfixUnary((yyvsp[0].data)); }
#line 6232 "parser.tab.c"
    break;

  case 335: /* thf_quantifier: tff_quantifier  */
#line 1320 "parser.y"
                 { (yyval.data) = Tptp_mk_ThfQuantifier_tffQuantifier((yyvsp[0].data)); }
#line 6238 "parser.tab.c"
    break;

  case 336: /* thf_quantifier: th0_quantifier  */
#line 1321 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfQuantifier_th0Quantifier((yyvsp[0].data)); }
#line 6244 "parser.tab.c"
    break;

  case 337: /* thf_quantifier: type_quantifier  */
#line 1322 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfQuantifier_typeQuantifier((yyvsp[0].data)); }
#line 6250 "parser.tab.c"
    break;

  case 338: /* thf_unary_connective: unary_connective  */
#line 1326 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfUnaryConnective_unaryConnective((yyvsp[0].data)); }
#line 6256 "parser.tab.c"
    break;

  case 339: /* thf_unary_connective: ntf_short_connective  */
#line 1327 "parser.y"
                         { (yyval.data) = Tptp_mk_ThfUnaryConnective_ntfShortConnective((yyvsp[0].data)); }
#line 6262 "parser.tab.c"
    break;

  case 340: /* th0_quantifier: "^"  */
#line 1331 "parser.y"
      { (yyval.data) = TPTP_ENUM(Tptp_mk_Th0Quantifier_caret); }
#line 6268 "parser.tab.c"
    break;

  case 341: /* th0_quantifier: "@+"  */
#line 1332 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th0Quantifier_atPlus); }
#line 6274 "parser.tab.c"
    break;

  case 342: /* th0_quantifier: "@-"  */
#line 1333 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th0Quantifier_atMinus); }
#line 6280 "parser.tab.c"
    break;

  case 343: /* type_quantifier: "!>"  */
#line 1337 "parser.y"
       { (yyval.data) = TPTP_ENUM(Tptp_mk_TypeQuantifier_exclamationArrow); }
#line 6286 "parser.tab.c"
    break;

  case 344: /* type_quantifier: "?*"  */
#line 1338 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_TypeQuantifier_questionStar); }
#line 6292 "parser.tab.c"
    break;

  case 345: /* subtype_sign: "<<"  */
#line 1342 "parser.y"
       { (yyval.data) = Tptp_mk_SubtypeSign_mk; }
#line 6298 "parser.tab.c"
    break;

  case 346: /* tff_unary_connective: unary_connective  */
#line 1346 "parser.y"
                   { (yyval.data) = Tptp_mk_TffUnaryConnective_unaryConnective((yyvsp[0].data)); }
#line 6304 "parser.tab.c"
    break;

  case 347: /* tff_unary_connective: ntf_short_connective  */
#line 1347 "parser.y"
                         { (yyval.data) = Tptp_mk_TffUnaryConnective_ntfShortConnective((yyvsp[0].data)); }
#line 6310 "parser.tab.c"
    break;

  case 348: /* tff_quantifier: fof_quantifier  */
#line 1351 "parser.y"
                 { (yyval.data) = Tptp_mk_TffQuantifier_fofQuantifier((yyvsp[0].data)); }
#line 6316 "parser.tab.c"
    break;

  case 349: /* tff_quantifier: "#"  */
#line 1352 "parser.y"
         { (yyval.data) = Tptp_mk_TffQuantifier_hash; }
#line 6322 "parser.tab.c"
    break;

  case 350: /* fof_quantifier: "!"  */
#line 1356 "parser.y"
      { (yyval.data) = TPTP_ENUM(Tptp_mk_FofQuantifier_exclamation); }
#line 6328 "parser.tab.c"
    break;

  case 351: /* fof_quantifier: "?"  */
#line 1357 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_FofQuantifier_question); }
#line 6334 "parser.tab.c"
    break;

  case 352: /* nonassoc_connective: "<=>"  */
#line 1361 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_iff); }
#line 6340 "parser.tab.c"
    break;

  case 353: /* nonassoc_connective: "=>"  */
#line 1362 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_fi); }
#line 6346 "parser.tab.c"
    break;

  case 354: /* nonassoc_connective: "<="  */
#line 1363 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_if); }
#line 6352 "parser.tab.c"
    break;

  case 355: /* nonassoc_connective: "<~>"  */
#line 1364 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_xor); }
#line 6358 "parser.tab.c"
    break;

  case 356: /* nonassoc_connective: "~" "|"  */
#line 1365 "parser.y"
              { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_nor); }
#line 6364 "parser.tab.c"
    break;

  case 357: /* nonassoc_connective: "~&"  */
#line 1366 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_nand); }
#line 6370 "parser.tab.c"
    break;

  case 358: /* assoc_connective: "|"  */
#line 1370 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_AssocConnective_or); }
#line 6376 "parser.tab.c"
    break;

  case 359: /* assoc_connective: "&"  */
#line 1371 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_AssocConnective_and); }
#line 6382 "parser.tab.c"
    break;

  case 360: /* unary_connective: "~"  */
#line 1375 "parser.y"
      { (yyval.data) = Tptp_mk_UnaryConnective_mk; }
#line 6388 "parser.tab.c"
    break;

  case 361: /* gentzen_arrow: "-->"  */
#line 1379 "parser.y"
        { (yyval.data) = Tptp_mk_GentzenArrow_mk; }
#line 6394 "parser.tab.c"
    break;

  case 362: /* assignment: ":="  */
#line 1383 "parser.y"
       { (yyval.data) = Tptp_mk_Assignment_mk; }
#line 6400 "parser.tab.c"
    break;

  case 363: /* identical: "=="  */
#line 1387 "parser.y"
       { (yyval.data) = Tptp_mk_Identical_mk; }
#line 6406 "parser.tab.c"
    break;

  case 364: /* type_constant: type_functor  */
#line 1391 "parser.y"
               { (yyval.data) = Tptp_mk_TypeConstant_mk((yyvsp[0].data)); }
#line 6412 "parser.tab.c"
    break;

  case 365: /* type_functor: atomic_word  */
#line 1395 "parser.y"
              { (yyval.data) = Tptp_mk_TypeFunctor_mk((yyvsp[0].data)); }
#line 6418 "parser.tab.c"
    break;

  case 366: /* defined_type: atomic_defined_word  */
#line 1399 "parser.y"
                      { (yyval.data) = Tptp_mk_DefinedType_mk((yyvsp[0].data)); }
#line 6424 "parser.tab.c"
    break;

  case 367: /* atom: untyped_atom  */
#line 1403 "parser.y"
               { (yyval.data) = Tptp_mk_Atom_untypedAtom((yyvsp[0].data)); }
#line 6430 "parser.tab.c"
    break;

  case 368: /* atom: defined_constant  */
#line 1404 "parser.y"
                     { (yyval.data) = Tptp_mk_Atom_definedConstant((yyvsp[0].data)); }
#line 6436 "parser.tab.c"
    break;

  case 369: /* untyped_atom: constant  */
#line 1408 "parser.y"
           { (yyval.data) = Tptp_mk_UntypedAtom_constant((yyvsp[0].data)); }
#line 6442 "parser.tab.c"
    break;

  case 370: /* untyped_atom: system_constant  */
#line 1409 "parser.y"
                    { (yyval.data) = Tptp_mk_UntypedAtom_systemConstant((yyvsp[0].data)); }
#line 6448 "parser.tab.c"
    break;

  case 371: /* defined_infix_pred: infix_equality  */
#line 1413 "parser.y"
                 { (yyval.data) = Tptp_mk_DefinedInfixPred_mk((yyvsp[0].data)); }
#line 6454 "parser.tab.c"
    break;

  case 372: /* infix_equality: "="  */
#line 1417 "parser.y"
      { (yyval.data) = Tptp_mk_InfixEquality_mk; }
#line 6460 "parser.tab.c"
    break;

  case 373: /* infix_inequality: "!="  */
#line 1421 "parser.y"
       { (yyval.data) = Tptp_mk_InfixInequality_mk; }
#line 6466 "parser.tab.c"
    break;

  case 374: /* constant: functor  */
#line 1425 "parser.y"
          { (yyval.data) = Tptp_mk_Constant_mk((yyvsp[0].data)); }
#line 6472 "parser.tab.c"
    break;

  case 375: /* functor: atomic_word  */
#line 1429 "parser.y"
              { (yyval.data) = Tptp_mk_Functor_mk((yyvsp[0].data)); }
#line 6478 "parser.tab.c"
    break;

  case 376: /* defined_constant: defined_functor  */
#line 1433 "parser.y"
                  { (yyval.data) = Tptp_mk_DefinedConstant_mk((yyvsp[0].data)); }
#line 6484 "parser.tab.c"
    break;

  case 377: /* defined_functor: atomic_defined_word  */
#line 1437 "parser.y"
                      { (yyval.data) = Tptp_mk_DefinedFunctor_mk((yyvsp[0].data)); }
#line 6490 "parser.tab.c"
    break;

  case 378: /* system_constant: system_functor  */
#line 1441 "parser.y"
                 { (yyval.data) = Tptp_mk_SystemConstant_mk((yyvsp[0].data)); }
#line 6496 "parser.tab.c"
    break;

  case 379: /* system_functor: atomic_system_word  */
#line 1445 "parser.y"
                     { (yyval.data) = Tptp_mk_SystemFunctor_mk((yyvsp[0].data)); }
#line 6502 "parser.tab.c"
    break;

  case 380: /* def_or_sys_constant: defined_constant  */
#line 1449 "parser.y"
                   { (yyval.data) = Tptp_mk_DefOrSysConstant_definedConstant((yyvsp[0].data)); }
#line 6508 "parser.tab.c"
    break;

  case 381: /* def_or_sys_constant: system_constant  */
#line 1450 "parser.y"
                    { (yyval.data) = Tptp_mk_DefOrSysConstant_systemConstant((yyvsp[0].data)); }
#line 6514 "parser.tab.c"
    break;

  case 382: /* th1_defined_term: "!!"  */
#line 1454 "parser.y"
       { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleExclamation); }
#line 6520 "parser.tab.c"
    break;

  case 383: /* th1_defined_term: "??"  */
#line 1455 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleQuestion); }
#line 6526 "parser.tab.c"
    break;

  case 384: /* th1_defined_term: "@@+"  */
#line 1456 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleAtPlus); }
#line 6532 "parser.tab.c"
    break;

  case 385: /* th1_defined_term: "@@-"  */
#line 1457 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleAtMinus); }
#line 6538 "parser.tab.c"
    break;

  case 386: /* th1_defined_term: "@="  */
#line 1458 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_atEquals); }
#line 6544 "parser.tab.c"
    break;

  case 387: /* distinct_object: DISTINCT_OBJECT  */
#line 1462 "parser.y"
                  { (yyval.data) = Tptp_mk_DistinctObject_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 6550 "parser.tab.c"
    break;

  case 388: /* defined_term: number  */
#line 1466 "parser.y"
         { (yyval.data) = Tptp_mk_DefinedTerm_number((yyvsp[0].data)); }
#line 6556 "parser.tab.c"
    break;

  case 389: /* defined_term: distinct_object  */
#line 1467 "parser.y"
                    { (yyval.data) = Tptp_mk_DefinedTerm_distinctObject((yyvsp[0].data)); }
#line 6562 "parser.tab.c"
    break;

  case 390: /* upper_word: UPPER_WORD  */
#line 1471 "parser.y"
             { (yyval.data) = Tptp_mk_UpperWord_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 6568 "parser.tab.c"
    break;

  case 391: /* variable: upper_word  */
#line 1475 "parser.y"
             { (yyval.data) = Tptp_mk_Variable_mk((yyvsp[0].data)); }
#line 6574 "parser.tab.c"
    break;

  case 392: /* source: "unknown"  */
#line 1480 "parser.y"
            { (yyval.data) = Tptp_mk_Source_unknown; }
#line 6580 "parser.tab.c"
    break;

  case 393: /* source: dag_source  */
#line 1481 "parser.y"
               { (yyval.data) = Tptp_mk_Source_dagSource((yyvsp[0].data)); }
#line 6586 "parser.tab.c"
    break;

  case 394: /* source: internal_source  */
#line 1482 "parser.y"
                    { (yyval.data) = Tptp_mk_Source_internalSource((yyvsp[0].data)); }
#line 6592 "parser.tab.c"
    break;

  case 395: /* source: external_source  */
#line 1483 "parser.y"
                    { (yyval.data) = Tptp_mk_Source_externalSource((yyvsp[0].data)); }
#line 6598 "parser.tab.c"
    break;

  case 396: /* source: "[" sources "]"  */
#line 1484 "parser.y"
                    { (yyval.data) = Tptp_mk_Source_sources((yyvsp[-1].data)); }
#line 6604 "parser.tab.c"
    break;

  case 397: /* sources: source  */
#line 1488 "parser.y"
         { (yyval.data) = Tptp_mk_Sources_source((yyvsp[0].data)); }
#line 6610 "parser.tab.c"
    break;

  case 398: /* sources: source "," sources  */
#line 1489 "parser.y"
                       { (yyval.data) = Tptp_mk_Sources_sourceSources((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6616 "parser.tab.c"
    break;

  case 399: /* dag_source: name  */
#line 1493 "parser.y"
       { (yyval.data) = Tptp_mk_DagSource_name((yyvsp[0].data)); }
#line 6622 "parser.tab.c"
    break;

  case 400: /* dag_source: inference_record  */
#line 1494 "parser.y"
                     { (yyval.data) = Tptp_mk_DagSource_inferenceRecord((yyvsp[0].data)); }
#line 6628 "parser.tab.c"
    break;

  case 401: /* inference_record: "inference(" inference_rule "," useful_info "," parents ")"  */
#line 1498 "parser.y"
                                                              { (yyval.data) = Tptp_mk_InferenceRecord_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6634 "parser.tab.c"
    break;

  case 402: /* inference_rule: atomic_word  */
#line 1502 "parser.y"
              { (yyval.data) = Tptp_mk_InferenceRule_mk((yyvsp[0].data)); }
#line 6640 "parser.tab.c"
    break;

  case 403: /* internal_source: "introduced(" intro_type "," useful_info "," parents ")"  */
#line 1506 "parser.y"
                                                           { (yyval.data) = Tptp_mk_InternalSource_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6646 "parser.tab.c"
    break;

  case 404: /* intro_type: atomic_word  */
#line 1510 "parser.y"
              { (yyval.data) = Tptp_mk_IntroType_mk((yyvsp[0].data)); }
#line 6652 "parser.tab.c"
    break;

  case 405: /* external_source: file_source  */
#line 1514 "parser.y"
              { (yyval.data) = Tptp_mk_ExternalSource_fileSource((yyvsp[0].data)); }
#line 6658 "parser.tab.c"
    break;

  case 406: /* external_source: theory  */
#line 1515 "parser.y"
           { (yyval.data) = Tptp_mk_ExternalSource_theory((yyvsp[0].data)); }
#line 6664 "parser.tab.c"
    break;

  case 407: /* external_source: creator_source  */
#line 1516 "parser.y"
                   { (yyval.data) = Tptp_mk_ExternalSource_creatorSource((yyvsp[0].data)); }
#line 6670 "parser.tab.c"
    break;

  case 408: /* file_source: "file(" file_name file_info ")"  */
#line 1520 "parser.y"
                                  { (yyval.data) = Tptp_mk_FileSource_mk((yyvsp[-2].data), (yyvsp[-1].data)); }
#line 6676 "parser.tab.c"
    break;

  case 409: /* file_info: "," name  */
#line 1524 "parser.y"
           { (yyval.data) = Tptp_mk_FileInfo_name((yyvsp[0].data)); }
#line 6682 "parser.tab.c"
    break;

  case 410: /* file_info: %empty  */
#line 1525 "parser.y"
           { (yyval.data) = Tptp_mk_FileInfo_nothing; }
#line 6688 "parser.tab.c"
    break;

  case 411: /* theory: "theory(" theory_name optional_info ")"  */
#line 1529 "parser.y"
                                          { (yyval.data) = Tptp_mk_Theory_mk((yyvsp[-2].data), (yyvsp[-1].data)); }
#line 6694 "parser.tab.c"
    break;

  case 412: /* theory_name: atomic_word  */
#line 1533 "parser.y"
              { (yyval.data) = Tptp_mk_TheoryName_mk((yyvsp[0].data)); }
#line 6700 "parser.tab.c"
    break;

  case 413: /* creator_source: "creator(" creator_name "," useful_info "," parents ")"  */
#line 1537 "parser.y"
                                                          { (yyval.data) = Tptp_mk_CreatorSource_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6706 "parser.tab.c"
    break;

  case 414: /* creator_name: atomic_word  */
#line 1541 "parser.y"
              { (yyval.data) = Tptp_mk_CreatorName_mk((yyvsp[0].data)); }
#line 6712 "parser.tab.c"
    break;

  case 415: /* parents: "[]"  */
#line 1545 "parser.y"
       { (yyval.data) = Tptp_mk_Parents_empty; }
#line 6718 "parser.tab.c"
    break;

  case 416: /* parents: "[" parent_list "]"  */
#line 1546 "parser.y"
                        { (yyval.data) = Tptp_mk_Parents_parentList((yyvsp[-1].data)); }
#line 6724 "parser.tab.c"
    break;

  case 417: /* parent_list: parent_info comma_parent_info_list  */
#line 1550 "parser.y"
                                     { (yyval.data) = Tptp_mk_ParentList_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 6730 "parser.tab.c"
    break;

  case 418: /* comma_parent_info_list: %empty  */
#line 1554 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 6736 "parser.tab.c"
    break;

  case 419: /* comma_parent_info_list: comma_parent_info_list comma_parent_info  */
#line 1555 "parser.y"
                                             { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6742 "parser.tab.c"
    break;

  case 420: /* comma_parent_info: "," parent_info  */
#line 1559 "parser.y"
                  { (yyval.data) = Tptp_mk_CommaParentInfo_mk((yyvsp[0].data)); }
#line 6748 "parser.tab.c"
    break;

  case 421: /* parent_info: source parent_details  */
#line 1563 "parser.y"
                        { (yyval.data) = Tptp_mk_ParentInfo_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6754 "parser.tab.c"
    break;

  case 422: /* parent_details: ":" general_term  */
#line 1567 "parser.y"
                   { (yyval.data) = Tptp_mk_ParentDetails_generalTerm((yyvsp[0].data)); }
#line 6760 "parser.tab.c"
    break;

  case 423: /* parent_details: %empty  */
#line 1568 "parser.y"
           { (yyval.data) = Tptp_mk_ParentDetails_nothing; }
#line 6766 "parser.tab.c"
    break;

  case 424: /* optional_info: "," useful_info  */
#line 1572 "parser.y"
                  { (yyval.data) = Tptp_mk_OptionalInfo_usefulInfo((yyvsp[0].data)); }
#line 6772 "parser.tab.c"
    break;

  case 425: /* optional_info: %empty  */
#line 1573 "parser.y"
           { (yyval.data) = Tptp_mk_OptionalInfo_nothing; }
#line 6778 "parser.tab.c"
    break;

  case 426: /* useful_info: general_list  */
#line 1577 "parser.y"
               { (yyval.data) = Tptp_mk_UsefulInfo_mk((yyvsp[0].data)); }
#line 6784 "parser.tab.c"
    break;

  case 427: /* include: "include(" file_name include_optionals ")."  */
#line 1581 "parser.y"
                                              { (yyval.data) = Tptp_mk_Include_mk((yyvsp[-2].data), (yyvsp[-1].data)); }
#line 6790 "parser.tab.c"
    break;

  case 428: /* include_optionals: %empty  */
#line 1585 "parser.y"
         {(yyval.data) = Tptp_mk_IncludeOptionals_nothing; }
#line 6796 "parser.tab.c"
    break;

  case 429: /* include_optionals: "," formula_selection  */
#line 1586 "parser.y"
                          { (yyval.data) = Tptp_mk_IncludeOptionals_formulaSelection((yyvsp[0].data)); }
#line 6802 "parser.tab.c"
    break;

  case 430: /* include_optionals: "," formula_selection "," space_name  */
#line 1587 "parser.y"
                                         { (yyval.data) = Tptp_mk_IncludeOptionals_formulaSelectionSpaceName((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6808 "parser.tab.c"
    break;

  case 431: /* formula_selection: "[" name_list "]"  */
#line 1591 "parser.y"
                    { (yyval.data) = Tptp_mk_FormulaSelection_nameList((yyvsp[-1].data)); }
#line 6814 "parser.tab.c"
    break;

  case 432: /* formula_selection: "*"  */
#line 1592 "parser.y"
         { (yyval.data) = Tptp_mk_FormulaSelection_star; }
#line 6820 "parser.tab.c"
    break;

  case 433: /* name_list: name  */
#line 1596 "parser.y"
       { (yyval.data) = Tptp_mk_NameList_name((yyvsp[0].data)); }
#line 6826 "parser.tab.c"
    break;

  case 434: /* name_list: name "," name_list  */
#line 1597 "parser.y"
                       { (yyval.data) = Tptp_mk_NameList_nameNameList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6832 "parser.tab.c"
    break;

  case 435: /* space_name: name  */
#line 1601 "parser.y"
       { (yyval.data) = Tptp_mk_SpaceName_mk((yyvsp[0].data)); }
#line 6838 "parser.tab.c"
    break;

  case 436: /* general_term: general_data  */
#line 1605 "parser.y"
               { (yyval.data) = Tptp_mk_GeneralTerm_generalData((yyvsp[0].data)); }
#line 6844 "parser.tab.c"
    break;

  case 437: /* general_term: general_data ":" general_term  */
#line 1606 "parser.y"
                                  { (yyval.data) = Tptp_mk_GeneralTerm_generalDataGeneralTerm((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6850 "parser.tab.c"
    break;

  case 438: /* general_term: general_list  */
#line 1607 "parser.y"
                 { (yyval.data) = Tptp_mk_GeneralTerm_generalList((yyvsp[0].data)); }
#line 6856 "parser.tab.c"
    break;

  case 439: /* general_data: atomic_word  */
#line 1611 "parser.y"
              { (yyval.data) = Tptp_mk_GeneralData_atomicWord((yyvsp[0].data)); }
#line 6862 "parser.tab.c"
    break;

  case 440: /* general_data: general_function  */
#line 1612 "parser.y"
                     { (yyval.data) = Tptp_mk_GeneralData_generalFunction((yyvsp[0].data)); }
#line 6868 "parser.tab.c"
    break;

  case 441: /* general_data: variable  */
#line 1613 "parser.y"
             { (yyval.data) = Tptp_mk_GeneralData_variable((yyvsp[0].data)); }
#line 6874 "parser.tab.c"
    break;

  case 442: /* general_data: number  */
#line 1614 "parser.y"
           { (yyval.data) = Tptp_mk_GeneralData_number((yyvsp[0].data)); }
#line 6880 "parser.tab.c"
    break;

  case 443: /* general_data: distinct_object  */
#line 1615 "parser.y"
                    { (yyval.data) = Tptp_mk_GeneralData_distinctObject((yyvsp[0].data)); }
#line 6886 "parser.tab.c"
    break;

  case 444: /* general_data: formula_data  */
#line 1616 "parser.y"
                 { (yyval.data) = Tptp_mk_GeneralData_formulaData((yyvsp[0].data)); }
#line 6892 "parser.tab.c"
    break;

  case 445: /* general_data: defined_constant  */
#line 1620 "parser.y"
                     { (yyval.data) = Tptp_mk_GeneralData_formulaData(Tptp_mk_FormulaData_fofTerm(
      Tptp_mk_FofTerm_fofFunctionTerm(Tptp_mk_FofFunctionTerm_fofDefinedTerm(
        Tptp_mk_FofDefinedTerm_fofDefinedAtomicTerm(Tptp_mk_FofDefinedAtomicTerm_mk(
          Tptp_mk_FofDefinedPlainTerm_definedConstant((yyvsp[0].data)))))))); }
#line 6901 "parser.tab.c"
    break;

  case 446: /* general_function: atomic_word "(" general_terms ")"  */
#line 1627 "parser.y"
                                    { (yyval.data) = Tptp_mk_GeneralFunction_mk((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6907 "parser.tab.c"
    break;

  case 447: /* formula_data: "$thf(" thf_formula ")"  */
#line 1631 "parser.y"
                          { (yyval.data) = Tptp_mk_FormulaData_thfFormula((yyvsp[-1].data)); }
#line 6913 "parser.tab.c"
    break;

  case 448: /* formula_data: "$tff(" tff_formula ")"  */
#line 1632 "parser.y"
                            { (yyval.data) = Tptp_mk_FormulaData_tffFormula((yyvsp[-1].data)); }
#line 6919 "parser.tab.c"
    break;

  case 449: /* formula_data: "$fof(" fof_formula ")"  */
#line 1633 "parser.y"
                            { (yyval.data) = Tptp_mk_FormulaData_fofFormula((yyvsp[-1].data)); }
#line 6925 "parser.tab.c"
    break;

  case 450: /* formula_data: "$cnf(" cnf_formula ")"  */
#line 1634 "parser.y"
                            { (yyval.data) = Tptp_mk_FormulaData_cnfFormula((yyvsp[-1].data)); }
#line 6931 "parser.tab.c"
    break;

  case 451: /* formula_data: "$fot(" fof_term ")"  */
#line 1635 "parser.y"
                         { (yyval.data) = Tptp_mk_FormulaData_fofTerm((yyvsp[-1].data)); }
#line 6937 "parser.tab.c"
    break;

  case 452: /* general_list: "[]"  */
#line 1639 "parser.y"
       { (yyval.data) = Tptp_mk_GeneralList_empty; }
#line 6943 "parser.tab.c"
    break;

  case 453: /* general_list: "[" general_terms "]"  */
#line 1640 "parser.y"
                          { (yyval.data) = Tptp_mk_GeneralList_generalTerms((yyvsp[-1].data)); }
#line 6949 "parser.tab.c"
    break;

  case 454: /* general_terms: general_term comma_general_term_list  */
#line 1644 "parser.y"
                                       { (yyval.data) = Tptp_mk_GeneralTerms_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 6955 "parser.tab.c"
    break;

  case 455: /* comma_general_term_list: %empty  */
#line 1648 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 6961 "parser.tab.c"
    break;

  case 456: /* comma_general_term_list: comma_general_term_list comma_general_term  */
#line 1649 "parser.y"
                                               { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6967 "parser.tab.c"
    break;

  case 457: /* comma_general_term: "," general_term  */
#line 1653 "parser.y"
                   { (yyval.data) = Tptp_mk_CommaGeneralTerm_mk((yyvsp[0].data)); }
#line 6973 "parser.tab.c"
    break;

  case 458: /* name: atomic_word  */
#line 1657 "parser.y"
              { (yyval.data) = Tptp_mk_Name_atomicWord((yyvsp[0].data)); }
#line 6979 "parser.tab.c"
    break;

  case 459: /* name: integer  */
#line 1658 "parser.y"
            { (yyval.data) = Tptp_mk_Name_integer((yyvsp[0].data)); }
#line 6985 "parser.tab.c"
    break;

  case 460: /* lower_word: "unknown"  */
#line 1662 "parser.y"
          { (yyval.data) = Tptp_mk_LowerWord_mk(lean_mk_string("unknown")); }
#line 6991 "parser.tab.c"
    break;

  case 461: /* lower_word: LOWER_WORD  */
#line 1663 "parser.y"
               { (yyval.data) = Tptp_mk_LowerWord_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 6997 "parser.tab.c"
    break;

  case 462: /* single_quoted: SINGLE_QUOTED  */
#line 1667 "parser.y"
                { (yyval.data) = Tptp_mk_SingleQuoted_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 7003 "parser.tab.c"
    break;

  case 463: /* back_quoted: BACK_QUOTED  */
#line 1671 "parser.y"
              { (yyval.data) = Tptp_mk_BackQuoted_mk(Tptp_mk_UpperWord_mk(lean_mk_string((yyvsp[0].raw)))); free((yyvsp[0].raw)); }
#line 7009 "parser.tab.c"
    break;

  case 464: /* atomic_word: lower_word  */
#line 1675 "parser.y"
             { (yyval.data) = Tptp_mk_AtomicWord_lowerWord((yyvsp[0].data)); }
#line 7015 "parser.tab.c"
    break;

  case 465: /* atomic_word: single_quoted  */
#line 1676 "parser.y"
                  { (yyval.data) = Tptp_mk_AtomicWord_singleQuoted((yyvsp[0].data)); }
#line 7021 "parser.tab.c"
    break;

  case 466: /* atomic_word: back_quoted  */
#line 1677 "parser.y"
                { (yyval.data) = Tptp_mk_AtomicWord_backQuoted((yyvsp[0].data)); }
#line 7027 "parser.tab.c"
    break;

  case 467: /* dollar_word: DOLLAR_WORD  */
#line 1681 "parser.y"
              { (yyval.data) = Tptp_mk_DollarWord_mk(lean_mk_string((yyvsp[0].raw))) ; free((yyvsp[0].raw)); }
#line 7033 "parser.tab.c"
    break;

  case 468: /* dollar_dollar_word: DOLLAR_DOLLAR_WORD  */
#line 1685 "parser.y"
                     { (yyval.data) = Tptp_mk_DollarDollarWord_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 7039 "parser.tab.c"
    break;

  case 469: /* atomic_defined_word: dollar_word  */
#line 1689 "parser.y"
              { (yyval.data) = Tptp_mk_AtomicDefinedWord_mk((yyvsp[0].data)); }
#line 7045 "parser.tab.c"
    break;

  case 470: /* atomic_system_word: dollar_dollar_word  */
#line 1693 "parser.y"
                     { (yyval.data) = Tptp_mk_AtomicSystemWord_mk((yyvsp[0].data)); }
#line 7051 "parser.tab.c"
    break;

  case 471: /* integer: INTEGER  */
#line 1697 "parser.y"
          { (yyval.data) = parse_integer((yyvsp[0].raw)); free((yyvsp[0].raw)); }
#line 7057 "parser.tab.c"
    break;

  case 472: /* rational: RATIONAL  */
#line 1701 "parser.y"
           { (yyval.data) = parse_rational((yyvsp[0].raw)); free((yyvsp[0].raw)); }
#line 7063 "parser.tab.c"
    break;

  case 473: /* real: REAL  */
#line 1705 "parser.y"
       { (yyval.data) = parse_real((yyvsp[0].raw)); free((yyvsp[0].raw)); }
#line 7069 "parser.tab.c"
    break;

  case 474: /* number: integer  */
#line 1709 "parser.y"
          { (yyval.data) = Tptp_mk_Number_integer((yyvsp[0].data)); }
#line 7075 "parser.tab.c"
    break;

  case 475: /* number: rational  */
#line 1710 "parser.y"
             { (yyval.data) = Tptp_mk_Number_rational((yyvsp[0].data)); }
#line 7081 "parser.tab.c"
    break;

  case 476: /* number: real  */
#line 1711 "parser.y"
         { (yyval.data) = Tptp_mk_Number_real((yyvsp[0].data)); }
#line 7087 "parser.tab.c"
    break;

  case 477: /* file_name: atomic_word  */
#line 1715 "parser.y"
              { (yyval.data) = Tptp_mk_FileName_mk((yyvsp[0].data)); }
#line 7093 "parser.tab.c"
    break;


#line 7097 "parser.tab.c"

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

#line 1718 "parser.y"


void yyerror(yyscan_t scanner, TptpParseContext *context, const char *message) {
  (void)scanner;
  (void)message;
  context->error = true;
}
