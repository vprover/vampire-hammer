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

/* Vampire may print the negation constant without parentheses in an
 * application. Give it the same AST as the THF connective term (~). */
static lean_object *thf_negation_unit(lean_object *connective) {
  return Tptp_mk_ThfUnitFormula_thfUnitaryFormula(
    Tptp_mk_ThfUnitaryFormula_thfAtomicFormula(
      Tptp_mk_ThfAtomicFormula_thfDefinedAtomic(
        Tptp_mk_ThfDefinedAtomic_thfConnTerm(
          Tptp_mk_ThfConnTerm_thfUnaryConnective(
            Tptp_mk_ThfUnaryConnective_unaryConnective(connective))))));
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


#line 163 "parser.tab.c"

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
#define YYLAST   3344

/* YYNTOKENS -- Number of terminals.  */
#define YYNTOKENS  80
/* YYNNTS -- Number of nonterminals.  */
#define YYNNTS  249
/* YYNRULES -- Number of rules.  */
#define YYNRULES  480
/* YYNSTATES -- Number of states.  */
#define YYNSTATES  827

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
       0,   469,   469,   473,   477,   478,   482,   483,   487,   488,
     489,   490,   491,   492,   496,   500,   504,   508,   512,   516,
     520,   524,   525,   529,   530,   534,   535,   536,   540,   541,
     542,   543,   544,   545,   549,   550,   551,   555,   558,   559,
     560,   564,   565,   566,   570,   571,   575,   576,   582,   590,
     593,   597,   601,   602,   606,   607,   608,   613,   618,   624,
     625,   629,   630,   631,   632,   636,   640,   644,   648,   649,
     653,   657,   658,   662,   666,   670,   671,   672,   673,   677,
     678,   682,   683,   684,   685,   686,   690,   691,   695,   699,
     703,   707,   708,   712,   713,   717,   718,   722,   726,   727,
     731,   732,   733,   737,   738,   739,   740,   741,   745,   746,
     750,   751,   752,   756,   760,   764,   765,   769,   773,   774,
     778,   779,   780,   784,   788,   792,   793,   794,   798,   799,
     803,   804,   808,   809,   813,   817,   821,   825,   826,   827,
     831,   832,   833,   834,   835,   836,   840,   841,   845,   849,
     850,   854,   855,   859,   860,   864,   865,   866,   871,   876,
     882,   883,   887,   888,   889,   890,   894,   898,   902,   903,
     907,   908,   912,   916,   917,   921,   925,   929,   930,   931,
     935,   936,   940,   944,   945,   946,   947,   951,   955,   956,
     960,   964,   965,   969,   970,   974,   975,   979,   983,   984,
     988,   989,   993,   997,   998,   999,  1003,  1004,  1005,  1006,
    1007,  1011,  1012,  1016,  1020,  1021,  1025,  1029,  1030,  1034,
    1035,  1039,  1040,  1041,  1045,  1049,  1050,  1051,  1055,  1056,
    1060,  1061,  1062,  1063,  1064,  1065,  1069,  1070,  1074,  1078,
    1079,  1083,  1087,  1088,  1092,  1096,  1100,  1104,  1105,  1109,
    1110,  1114,  1115,  1119,  1123,  1124,  1128,  1129,  1133,  1134,
    1138,  1142,  1146,  1150,  1151,  1152,  1153,  1157,  1158,  1162,
    1163,  1167,  1171,  1172,  1176,  1177,  1178,  1182,  1183,  1187,
    1191,  1192,  1196,  1197,  1201,  1202,  1206,  1207,  1211,  1215,
    1216,  1220,  1221,  1222,  1226,  1230,  1231,  1235,  1236,  1237,
    1241,  1245,  1246,  1250,  1254,  1258,  1262,  1263,  1267,  1268,
    1272,  1276,  1277,  1281,  1282,  1286,  1287,  1291,  1292,  1296,
    1297,  1298,  1302,  1303,  1307,  1308,  1312,  1316,  1317,  1321,
    1325,  1326,  1330,  1331,  1335,  1336,  1337,  1338,  1342,  1343,
    1344,  1348,  1349,  1353,  1354,  1355,  1359,  1360,  1364,  1368,
    1369,  1373,  1374,  1378,  1379,  1383,  1384,  1385,  1386,  1387,
    1388,  1392,  1393,  1397,  1401,  1405,  1409,  1413,  1417,  1421,
    1425,  1426,  1430,  1431,  1435,  1439,  1443,  1447,  1451,  1455,
    1459,  1463,  1467,  1471,  1472,  1476,  1477,  1478,  1479,  1480,
    1484,  1488,  1489,  1493,  1497,  1502,  1503,  1504,  1505,  1506,
    1510,  1511,  1515,  1516,  1520,  1524,  1528,  1532,  1536,  1537,
    1538,  1542,  1546,  1547,  1551,  1555,  1559,  1563,  1567,  1568,
    1572,  1576,  1577,  1581,  1585,  1589,  1590,  1594,  1595,  1599,
    1603,  1607,  1608,  1609,  1613,  1614,  1618,  1619,  1623,  1627,
    1628,  1629,  1633,  1634,  1635,  1636,  1637,  1638,  1642,  1649,
    1653,  1654,  1655,  1656,  1657,  1661,  1662,  1666,  1670,  1671,
    1675,  1679,  1680,  1684,  1685,  1689,  1693,  1697,  1698,  1699,
    1703,  1707,  1711,  1715,  1719,  1723,  1727,  1731,  1732,  1733,
    1737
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

#define YYPACT_NINF (-496)

#define yypact_value_is_default(Yyn) \
  ((Yyn) == YYPACT_NINF)

#define YYTABLE_NINF (-374)

#define yytable_value_is_error(Yyn) \
  0

/* YYPACT[STATE-NUM] -- Index in YYTABLE of the portion describing
   STATE-NUM.  */
static const yytype_int16 yypact[] =
{
    -496,    88,  -496,   856,  -496,   723,   723,   159,   723,   723,
     723,   723,  -496,  -496,  -496,  -496,  -496,  -496,  -496,  -496,
    -496,  -496,  -496,  -496,  -496,  -496,    48,  -496,  -496,  -496,
    -496,  -496,   131,  -496,   162,   166,   175,   181,   210,   101,
     101,    77,   143,   101,   101,   101,   101,   215,   158,   224,
     723,  -496,   242,  -496,   247,   250,   259,   270,   972,  1488,
    1746,   265,   303,   723,  1669,  3121,  2909,  1746,  -496,  -496,
    -496,  -496,  -496,  -496,   972,  1194,  -496,  -496,  -496,  -496,
    -496,  -496,  -496,   122,  -496,  -496,   241,   302,   340,  -496,
     317,   280,  -496,  -496,   344,  -496,   379,  -496,   443,  -496,
    -496,  -496,  -496,  -496,  -496,  -496,  -496,  -496,  -496,  -496,
    -496,  -496,   972,  1746,  1338,  3121,  2909,  1488,  -496,  -496,
    -496,  -496,  -496,  -496,   349,  -496,  -496,  -496,   449,  -496,
    -496,  1746,  -496,  1392,  -496,  -496,   317,  -496,  -496,  -496,
    -496,   370,   456,   392,  -496,  1072,   553,  -496,  -496,  -496,
     454,   448,  1392,  -496,   723,  -496,  -496,   484,  1993,  -496,
     317,  -496,  -496,  -496,   510,   518,   522,   468,  3121,  -496,
    3198,  -496,  -496,   354,  -496,   526,  -496,   317,  -496,  -496,
    -496,  -496,   490,   544,  1351,   598,  -496,  -496,   753,  -496,
    -496,   138,  -496,  -496,  -496,   877,  -496,  -496,  -496,   340,
     454,  -496,  -496,  -496,  -496,   531,  -496,  3198,   524,  -496,
    -496,   141,   154,   554,  -496,   563,   382,   564,  -496,   374,
    -496,  -496,   530,  2332,  -496,  -496,  -496,  -496,  -496,  -496,
    -496,  -496,  2986,  -496,  -496,   354,   317,  -496,  -496,  -496,
    -496,   517,   569,   512,  1098,   731,  -496,  2986,   358,  -496,
    -496,   297,  -496,  -496,  -496,   815,  -496,  -496,   340,   454,
    -496,  -496,   212,  -496,  -496,   520,   534,  -496,  -496,  -496,
    -496,  -496,   557,  2595,  -496,  -496,  -496,   568,   403,   573,
     154,   595,  -496,   597,   382,   599,  -496,  -496,   384,   317,
    -496,   605,  1338,  -496,   594,  -496,  1338,  -496,  1338,  2044,
     610,  1694,  1338,  1338,  1338,   618,   620,  -496,  -496,  -496,
     622,   623,   628,  -496,   603,  1488,  1488,   633,   634,  1392,
    -496,   612,   642,  1392,  1392,  1392,  -496,  -496,  -496,  -496,
     600,  -496,  1392,  1392,  -496,   413,   663,  -496,  -496,  -496,
    -496,   663,   646,   649,  1216,   562,   562,   652,  -496,  -496,
    -496,  -496,  -496,   660,  3198,  -496,  -496,   128,   624,  -496,
    -496,   420,   109,  -496,  -496,  -496,   619,   671,  3198,  3198,
    3198,  3198,  3198,  -496,  3198,  2015,  2015,   455,   684,  -496,
    -496,  -496,  -496,   422,  -496,  -496,   663,  -496,   402,  3198,
    3198,  3198,   661,   661,   683,  -496,   682,  -496,   600,  -496,
     688,   695,   697,  2595,  -496,  -496,   573,  -496,  2692,  -496,
     656,  -496,  -496,   110,   698,  2595,  2595,  2595,  2986,  2595,
    2595,  2595,  2986,   679,   693,  -496,  -496,   435,  -496,  -496,
    2986,  3275,  3275,   471,  1824,  1824,  1824,  1824,  1824,   663,
    -496,  -496,  -496,  -496,  -496,  -496,  2595,  2986,   402,  2595,
    2986,  2986,  2986,   712,  -496,   714,  -496,  -496,  2044,   159,
     159,   159,   159,   159,  -496,   716,  -496,  -496,  -496,  -496,
    -496,  -496,  -496,  -496,  -496,  -496,   715,   719,   717,   724,
    -496,  -496,  -496,  -496,  -496,   722,  -496,  -496,   726,  -496,
    -496,   725,  -496,  -496,  -496,  -496,  -496,  -496,  -496,  -496,
    -496,   702,   740,   721,   742,  -496,   751,  -496,  -496,  1216,
    1216,  -496,  -496,  -496,   718,   728,  -496,  -496,   739,  -496,
     770,  -496,  -496,  -496,  -496,   743,   767,   255,   463,   772,
    -496,   818,  -496,  -496,  -496,  -496,  -496,  -496,  -496,  -496,
    -496,  -496,  -496,  -496,  3198,  -496,  -496,  -496,  -496,  -496,
    3198,   745,  -496,  -496,  -496,   778,   779,   787,   760,   794,
    3068,   502,  -496,  -496,   799,  -496,   477,  -496,  -496,  -496,
    -496,  -496,   784,   679,   693,  -496,  -496,   786,  -496,   679,
     693,  -496,  2692,  -496,  -496,  -496,  -496,  -496,  2692,  -496,
    -496,   757,  -496,  -496,  -496,  -496,  -496,  -496,   781,   804,
     806,  -496,   679,   693,   792,  -496,   757,  -496,  -496,  -496,
    -496,   814,  -496,   820,   822,  -496,  -496,   821,   798,   824,
    -496,   825,   827,  -496,   828,  -496,   716,  -496,   478,  -496,
    -496,  1338,  -496,  -496,  1488,  -496,  -496,  1392,  -496,   833,
     663,   834,   663,   439,   844,   486,   849,    81,   853,   829,
     439,   663,   439,  -496,   562,  3198,  -496,   860,  -496,   851,
    -496,  3198,  -496,  2015,   854,  -496,   865,   867,  -496,  -496,
     872,   876,   874,  -496,  -496,  -496,  -496,   661,  2986,   851,
     882,  -496,  2986,  -496,  1213,   854,  -496,   885,   888,  -496,
    -496,  2595,  2595,   895,   901,   881,   663,  2986,  -496,  -496,
    -496,  2044,  -496,   478,   723,   908,   478,   478,   911,  -496,
    -496,  -496,  -496,  -496,  1392,  -496,  1903,  -496,   439,  -496,
    -496,   439,  -496,  -496,   439,  1216,  -496,  -496,   889,   920,
     927,  -496,   921,   928,   904,   648,  3198,  -496,  3198,  -496,
    -496,  -496,   818,  -496,  -496,  3198,  -496,   851,   931,   907,
    2986,  2986,  -496,  -496,  -496,  -496,   477,  -496,  -496,  -496,
    -496,  -496,  -496,  -496,  -496,   934,  -496,  -496,   939,   940,
    -496,  -496,  -496,   849,  -496,  -496,  -496,   937,   439,  -496,
     491,  -496,   946,  -496,  -496,  -496,  2986,  -496,  -496,   947,
    -496,   521,   521,   521,  2220,  -496,  -496,  -496,  -496,  -496,
    2044,  -496,   961,   962,   964,  1463,  -496,  -496,  -496,   959,
     943,  -496,  -496,  -496,  -496,  1463,   968,  1488,  -496,  -496,
     969,   923,  -496,  -496,  2044,  -496,  -496
};

/* YYDEFACT[STATE-NUM] -- Default reduction number in state STATE-NUM.
   Performed when YYTABLE does not specify something else to do.  Zero
   means the default is an error.  */
static const yytype_int16 yydefact[] =
{
       4,     0,     2,     3,     1,     0,     0,     0,     0,     0,
       0,     0,     5,     6,    13,     8,     9,    10,    11,    12,
       7,   465,   466,   464,   474,   463,     0,   467,   468,   469,
     461,   462,     0,   480,   431,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,    23,     0,
       0,   435,   432,   430,     0,     0,     0,     0,     0,     0,
       0,     0,   436,     0,     0,     0,     0,     0,   390,   470,
     471,   393,   476,   475,     0,     0,   337,   334,   297,   298,
     301,   302,   299,   300,   320,   309,   303,   305,     0,   317,
      22,   330,   332,   306,   377,   311,   379,   313,   381,   392,
     308,   394,   318,   378,   472,   473,   380,   382,   477,   478,
     479,   391,     0,     0,     0,     0,     0,     0,   455,   448,
     379,   446,   444,    24,   439,   443,   447,   441,   442,   445,
     353,     0,   354,     0,   324,   363,    22,   272,   274,   277,
     278,   280,   281,   290,   287,     0,   289,   291,   292,   273,
       0,     0,     0,   434,     0,   433,   438,     0,     0,   268,
      22,   267,   269,   270,     0,   306,   313,     0,     0,   266,
       0,   263,   211,     0,   265,     0,   352,    22,   137,   142,
     146,   147,   149,   150,     0,   155,   164,   162,   156,   173,
     174,   163,   177,   178,   182,   157,   179,   186,   185,     0,
     208,   138,   139,   144,   145,     0,   350,     0,     0,   351,
     349,     0,   180,   377,   183,   379,   188,   381,   207,   166,
     385,   346,     0,     0,   375,   347,   386,   344,   345,   389,
     387,   388,     0,   108,   343,     0,    22,    25,    30,    34,
      35,    41,    42,    43,     0,    54,    61,     0,    55,    71,
      72,    62,    75,    76,    82,    56,    77,    85,     0,    80,
      78,    26,     0,    36,   125,   126,   127,    27,    32,    33,
      84,   342,     0,     0,   339,   340,   338,   341,     0,     0,
      79,   377,    81,   379,    89,   381,    87,    86,    63,    22,
      15,     0,     0,   335,     0,   376,     0,   374,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   319,   310,   321,
       0,     0,     0,   458,     0,     0,     0,     0,     0,     0,
     327,     0,     0,     0,     0,     0,   357,   355,   358,   356,
       0,   360,     0,     0,   364,     0,     0,   290,   286,   289,
     437,     0,     0,     0,     0,     0,     0,     0,   191,   372,
     377,   373,   381,     0,     0,   203,   214,   205,     0,   180,
     188,   204,     0,   383,   384,   261,     0,     0,     0,     0,
       0,     0,     0,   366,     0,     0,     0,     0,     0,   175,
     160,   161,   159,   163,   158,   208,     0,   348,     0,     0,
       0,     0,     0,     0,     0,    91,     0,   362,   363,   361,
       0,     0,     0,   107,   103,   104,   105,   106,     0,   115,
       0,    79,    89,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,    66,    65,    54,    55,    62,    56,    80,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
      73,    59,    60,    58,    57,   341,     0,     0,     0,     0,
       0,     0,     0,     0,   331,     0,   304,   288,     0,     0,
       0,     0,     0,     0,   395,   428,   396,   403,   397,   398,
     408,   409,   410,   402,    20,   333,     0,   315,     0,     0,
     453,   452,   454,   451,   450,   457,   456,   440,     0,   293,
     323,   326,   325,    19,   283,   285,   284,   359,   282,   279,
     322,     0,   295,     0,   168,   170,   171,   218,    18,     0,
       0,   217,   220,   222,     0,   219,   221,   235,     0,   230,
     367,   231,   232,   368,   369,     0,   193,     0,   165,   213,
     212,     0,   254,   264,    17,   152,   155,   156,   157,   154,
     153,   151,   148,   245,     0,   206,   187,   209,   176,   246,
       0,     0,   244,   370,   371,     0,     0,     0,     0,    93,
       0,    64,    83,   119,   114,   109,     0,   247,    16,    45,
      47,    53,   341,    40,    38,    46,    52,   341,    44,    39,
      37,   135,     0,   100,    88,   101,    74,   136,     0,   123,
      62,   128,   129,    63,   130,   132,   131,   133,     0,    68,
       0,    49,   124,     0,   123,   118,   120,   122,   121,   134,
      48,     0,   113,     0,     0,    14,   336,   400,     0,     0,
     417,   413,     0,   405,     0,   407,   428,   415,     0,    21,
     307,     0,   312,   314,     0,   459,   449,     0,   328,     0,
       0,     0,     0,     0,     0,     0,   228,     0,   242,     0,
       0,     0,     0,   192,     0,     0,   198,     0,   195,     0,
     199,     0,   215,     0,     0,   260,     0,   256,   259,   258,
       0,     0,     0,   181,   184,   189,    92,     0,     0,     0,
       0,    95,     0,   116,     0,     0,   253,     0,   249,   252,
     251,     0,     0,     0,     0,     0,     0,     0,   110,   111,
     112,     0,   399,     0,     0,     0,     0,     0,     0,   427,
     429,   316,   460,   329,     0,   296,     0,   169,     0,   172,
     223,     0,   234,   229,     0,     0,   241,   238,     0,   236,
       0,   194,   177,   200,     0,   205,     0,   365,     0,   216,
     262,   255,     0,   210,   202,     0,    94,   115,    98,     0,
       0,     0,   117,   107,   105,   248,     0,    51,    50,   102,
      64,    67,    69,    70,   401,     0,   412,   411,     0,     0,
     414,   294,   271,     0,   239,   240,   243,     0,     0,   233,
       0,   196,     0,   197,   257,   167,     0,    96,    97,     0,
     250,     0,     0,     0,     0,   237,   201,   190,    99,    90,
       0,   418,     0,     0,     0,     0,   227,   224,   225,   426,
       0,   421,   416,   404,   406,     0,     0,     0,   424,   419,
     420,     0,   226,   425,     0,   422,   423
};

/* YYPGOTO[NTERM-NUM].  */
static const yytype_int16 yypgoto[] =
{
    -496,  -496,  -496,  -496,  -496,  -496,  -496,  -496,  -496,  -496,
    -496,  -496,  -496,   145,   819,   887,   -20,  -496,  -496,  -496,
    -496,  -496,  -199,   746,  -496,   681,  -496,  -496,   312,  -496,
     878,  -167,  -165,  1830,  -496,  -496,  -496,   738,  -496,  -496,
    -496,   332,  -496,   452,   228,    -2,  -496,   -50,  -496,     0,
    -202,  -496,  -496,  -184,   318,  -290,  -496,  -496,  -331,  -496,
    -496,  -496,  -441,  -496,   902,   -33,  -496,  -496,  -496,  -496,
    -496,  -249,  -496,  -172,  -496,  -496,  -349,  -496,  -496,  -230,
     813,   823,  -103,  -476,  -496,  -496,  -140,  -496,  -496,  -496,
     367,  -496,   498,  -496,   249,  -496,  -305,  -292,    50,  -296,
    -496,  -496,   -37,   689,   525,   243,  -496,  -462,   238,   260,
     234,  -496,  -496,   316,  -496,  -495,  -496,  -496,   286,  -496,
    -496,  -496,   308,  -496,  -496,   817,  -440,   677,  -496,   338,
    -496,    38,   -42,  -496,  -496,  -496,  -496,  -496,  -131,   -49,
    -111,  -108,  -496,   415,     6,  -496,  -496,  -496,  -496,  -496,
     -61,  -496,  -496,    61,    71,  -261,    22,  -496,   925,   727,
    -496,  -496,  -496,   304,  -496,   758,  -496,  -168,  -496,  -276,
     780,  -496,  1355,    19,   -60,  -496,   858,   -48,   401,  -220,
    -496,  -496,  -496,   613,   -16,   -86,   -68,   -13,  1295,  1415,
     576,   703,  1822,  2142,  -496,  -496,   -30,  2520,  -496,   -41,
    -277,   362,  -496,  -496,  -496,  -496,  -496,  -496,  -496,  -496,
    -496,  -496,  -496,  -496,  -280,  -496,  -496,  -496,   240,  -496,
     444,  -457,  -496,  -496,  -496,   915,  -496,   -45,  -496,  -496,
    -496,  -281,   749,  -496,  -496,    51,   896,  -496,  -496,    -5,
    -496,  -496,   208,  -496,     2,  -496,  -496,   -19,   616
};

/* YYDEFGOTO[NTERM-NUM].  */
static const yytype_int16 yydefgoto[] =
{
       0,     1,     2,     3,    12,    13,    14,   289,    15,    16,
      17,    18,    19,   300,    47,   236,   409,   238,   239,   240,
     241,   242,   243,   244,   440,   245,   246,   247,   598,   599,
     248,   249,   250,   251,   252,   253,   254,   255,   256,   257,
     394,   558,   680,   748,   749,   258,   401,   429,   260,   611,
     612,   564,   683,   261,   605,   262,   607,   263,   264,   265,
     266,   267,   268,   269,   177,   355,   179,   180,   181,   182,
     183,   184,   379,   185,   186,   187,   503,   504,   505,   188,
     189,   190,   191,   192,   193,   194,   195,   196,   197,   347,
     525,   657,   733,   659,   734,   198,   356,   199,   385,   358,
     529,   662,   342,   648,   512,   513,   807,   514,   515,   730,
     516,   647,   517,   649,   202,   203,   204,   270,   687,   688,
     689,   205,   666,   667,   668,   362,   669,   271,   160,   161,
     162,   136,   137,   138,   139,   140,   141,   142,   143,   144,
     145,   146,   147,   501,   148,    78,    79,    80,    81,    82,
      83,    84,    85,    86,    87,   476,    88,    89,   149,   150,
     321,   491,   638,   163,    91,    92,   272,   273,   274,   275,
     388,   207,   276,   209,   404,   405,   210,   377,   750,   374,
     519,   520,   521,   552,   164,   296,   279,   407,   411,   281,
     282,   283,   412,   285,   365,   286,    99,   287,   101,   288,
     617,   618,   466,   467,   622,   468,   624,   469,   470,   705,
     471,   626,   472,   619,   802,   810,   820,   825,   811,   818,
     629,   709,    20,    42,    52,    61,   155,   313,   124,   125,
     126,   127,   314,   485,   635,   473,    27,    28,    29,   103,
     104,   105,   106,   107,   108,   109,   110,   111,    34
};

/* YYTABLE[YYPACT[STATE-NUM]] -- What to do in state STATE-NUM.  If
   positive, shift that token.  If negative, reduce the rule whose
   number is the opposite.  If YYTABLE_NINF, syntax error.  */
static const yytype_int16 yytable[] =
{
      30,    30,    33,    30,    30,    30,    30,    31,    31,    76,
      31,    31,    31,    31,   123,    76,   259,   102,   122,   102,
     297,   337,   465,   102,   219,    76,   102,   159,   201,   121,
     410,   430,   178,   102,   102,   380,   665,   551,   395,   402,
     129,   338,   478,   479,   339,    30,   237,   645,   423,   211,
     278,   656,    31,   307,   128,   403,    26,    32,    30,    35,
      36,    37,    38,    76,    77,    31,   259,   384,   518,   543,
      77,   102,   102,   102,   219,   298,   122,    39,   201,   151,
      77,   293,   178,   546,   548,   333,   151,   121,     4,   317,
     102,   320,   102,   555,   556,   557,   237,   294,   129,   211,
     278,    62,   335,   592,   383,   290,   442,   723,   443,    76,
      23,   102,   128,   375,   156,   200,   608,   102,    77,   535,
     539,   540,   541,   542,   372,   686,   690,   219,    50,   219,
     348,   297,   151,   531,   566,   353,   310,  -319,   537,   537,
     537,   537,   537,  -208,   591,   594,   595,   596,   597,    30,
     151,   306,   151,  -206,    51,   406,    31,   606,   724,   334,
      40,  -319,    21,    22,    77,   200,   219,  -208,    23,    25,
      53,   151,   431,   259,   344,   308,   387,  -206,   373,   732,
     532,   567,   259,   418,   422,   309,   376,  -372,    59,  -372,
     297,    41,   337,   337,   337,    43,   536,   536,   536,   536,
     536,   337,   337,   400,    44,    62,   396,   396,   402,   559,
      45,   433,   494,   495,   496,   339,   339,   339,   200,   573,
     357,   498,   499,   579,   339,   339,   297,    25,   538,   538,
     538,   538,   538,   518,   518,   307,   442,   307,   443,    46,
     403,   307,   307,   307,    58,   432,   765,   665,   602,   768,
     769,   102,    76,    60,   671,   102,  -310,   102,    21,    22,
     102,   102,   102,   102,    23,   383,   383,   383,   383,   383,
     487,    63,   545,   545,   122,   122,    64,   317,   102,    65,
    -310,   322,   102,   102,   102,   121,   121,   434,    66,   435,
     436,   102,   102,   717,    30,   502,   129,   129,   455,    67,
     506,    31,   728,   522,   656,   343,   655,    77,   172,   526,
     128,   128,  -100,   219,   294,   686,   690,  -321,   456,   153,
     457,   353,   367,    25,   477,   477,   477,   219,   219,   219,
     219,   219,   154,   219,   547,   547,  -100,   373,   151,   523,
     406,  -321,   151,   151,   151,   506,   299,   710,   219,   219,
     219,   151,   151,   821,   301,   295,   739,   308,   259,   308,
      69,    70,    90,   308,   308,   308,   608,   309,   302,   309,
     711,   740,   553,   309,   309,   309,   396,   396,   291,   224,
     259,   414,   315,   587,   -29,   -29,   -29,   -29,   400,  -209,
     585,   585,   -29,   593,   593,   593,   593,   593,   600,  -101,
     259,   259,   259,   303,   200,    21,    22,   606,    69,    70,
     581,    23,   -29,  -209,   403,  -373,   305,  -373,  -275,  -275,
     403,  -275,   710,  -101,   357,   710,   710,   549,   664,   584,
     586,   782,   553,   783,   453,  -207,   447,  -206,   387,   357,
     357,   357,    21,    22,   323,    69,  -275,    71,    23,   518,
    -100,   613,   614,    30,   620,    33,   623,   625,   627,  -207,
      31,  -206,   291,   718,   133,   430,   134,   304,   522,   522,
      25,    21,    22,   316,  -100,    70,   410,    23,  -210,   324,
      21,    22,    68,    69,    70,   334,    23,    72,    73,    24,
     510,   220,   345,   559,    21,    22,   785,   222,   602,   336,
      23,   684,  -210,   219,   523,   523,   170,    25,   172,   219,
     259,   670,   803,   804,   406,   537,   753,  -102,   518,   346,
     406,   226,   232,   809,   233,   229,   230,   231,   232,   117,
     233,   118,   259,    21,    22,   341,    25,    70,   259,    23,
     679,  -102,   170,   344,   172,    25,   235,   809,   326,   327,
     328,  -372,   524,   329,   392,  -373,   663,   417,   366,    25,
     545,   650,   693,   721,   368,    21,    22,   369,   694,    70,
     307,    23,   800,   536,   801,   386,   378,   660,   389,  -276,
    -276,   393,  -276,   337,   330,   331,   345,   390,   391,   712,
     102,   415,   416,   122,   200,   713,   102,   437,    25,   502,
     357,   506,   522,   771,   121,   538,   339,  -276,   439,   522,
     506,   522,   438,   446,   219,   129,   754,   526,   449,   450,
     219,   451,   547,   452,  -140,  -140,  -140,  -140,   259,   128,
      25,   454,   259,   224,    95,   119,    95,   474,   523,   664,
      95,   214,   383,    95,   480,   523,   481,   523,   482,   483,
      95,    95,  -140,   477,   484,   600,   151,   486,   747,   489,
     490,   396,   752,  -208,    21,    22,   492,    76,    70,   493,
      23,    71,   507,   102,   497,   102,   508,   522,   530,   334,
     522,   527,  -199,   522,   522,   392,   528,  -208,    95,    95,
      95,   214,   308,   119,   533,   219,    30,   219,   534,    30,
     259,   259,   309,    31,   219,   735,    31,    95,   550,    95,
     565,   357,   560,   523,   561,   447,   523,   524,   524,   523,
     523,   562,    77,   563,   417,   568,    21,    22,    95,    25,
     788,   789,    23,   151,    95,    24,   259,   522,   420,   615,
     616,   630,   206,   632,   214,   628,   214,   646,   631,   363,
     633,   634,   636,   522,   637,   766,   639,   -28,   -28,   -28,
     -28,    96,   120,    96,   522,   -28,   679,    96,   215,   640,
      96,   642,   823,   523,   522,   641,   122,    96,    96,  -141,
    -141,  -141,  -141,   214,   643,   -28,   357,   121,   357,   523,
     651,    25,   206,   650,   652,    30,   654,   653,   129,   672,
     523,   661,    31,  -228,   673,   674,  -123,  -141,  -123,  -123,
     523,   363,   128,   675,   676,    96,    96,    96,   215,    30,
     120,    21,    22,   677,    69,    70,    31,    23,   682,   691,
     660,   692,   434,   696,    96,   695,    96,   -54,   167,   697,
     698,   -31,   -31,   -31,   -31,   206,   699,   206,   700,   -31,
     701,   524,   702,   703,   704,    96,   706,   707,   524,    49,
     524,    96,    54,    55,    56,    57,   714,   716,    95,   -31,
     720,   215,    95,   215,    95,   722,   120,    95,    95,    95,
      95,   719,   725,   726,   206,   737,    25,   173,   727,   736,
     729,   119,   119,   741,   373,    95,   742,   663,   743,    95,
      95,    95,   744,  -143,  -143,  -143,  -143,   745,    95,    95,
     215,   751,     5,   755,   761,     6,     7,   756,   152,     8,
       9,   759,    10,    11,   277,   152,   524,   760,   425,   524,
     214,  -143,   524,   524,   767,    48,    48,   770,   120,    48,
      48,    48,    48,   777,   214,   214,   214,   214,   214,   778,
     214,   214,   214,   779,   441,  -198,   773,   780,   781,   774,
     786,   787,   775,   791,   554,   214,   214,   214,   792,   793,
     794,   152,   797,   799,   277,    21,    22,    68,    69,    70,
      71,    23,    72,    73,    24,   428,   524,   812,   813,   152,
     814,   152,   817,   424,   822,    96,    74,   819,   824,    96,
     721,    96,   524,   312,    96,    96,    96,    96,   762,   746,
     152,   444,   681,   524,   798,   763,   729,   311,   120,   120,
     381,   731,    96,   524,   554,   658,    96,    96,    96,   796,
     382,   206,   808,   511,   644,    96,    96,   806,   795,   816,
      25,   776,   790,   646,    75,   206,   206,   206,   206,   206,
     784,   206,   413,   646,   772,   715,   318,   215,   448,   475,
     738,   609,   500,   764,   826,   488,   206,   206,   206,   340,
     708,   215,   215,   215,   215,   215,   621,   215,   215,   215,
       0,   277,     0,     0,   441,     0,     0,     0,     0,     0,
     277,   120,   215,   215,   215,   325,   425,   425,   425,   425,
     425,   425,   425,   425,     0,   277,     0,   214,   326,   327,
     328,     0,     0,   329,     0,   589,   589,   589,   589,   589,
     214,   419,     0,     0,     0,   426,   214,   425,   604,     0,
     425,   445,     0,     0,   326,   327,   328,     0,     0,   329,
       0,   444,     0,   420,   330,   331,   332,     0,     0,     0,
       0,   120,     0,   428,   428,   428,   428,   428,   428,   428,
     428,   569,   570,   571,   574,   575,   576,   578,   580,     0,
     330,   331,   421,     0,     0,     0,     0,   152,     0,     0,
       0,   152,   152,   152,   428,   428,     0,   428,     0,     0,
     152,   152,   601,   603,     0,   610,     0,    21,    22,    68,
      69,    70,    71,    23,    72,    73,    24,    95,     0,     0,
     119,     0,     0,    95,     0,     0,     0,     0,   292,    21,
      22,   206,    69,     0,    71,    23,     0,   206,   295,     0,
       0,   214,   221,     0,   215,     0,   397,   214,   169,   214,
     509,     0,     0,     0,     0,     0,     0,   215,     0,   326,
     327,   328,   224,   215,   329,     0,     0,     0,     0,   225,
       0,   445,    25,     0,     0,   171,   277,   510,     0,     0,
       0,     0,     0,   445,   445,   572,   277,   445,   577,   445,
     277,     0,     0,   174,    25,   398,   331,   399,   277,   175,
      95,     0,    95,   426,   426,   426,   426,   426,   426,   426,
     426,     0,     0,     0,   445,   277,     0,   445,   277,   277,
     277,     0,   214,     0,   214,     0,     0,     0,   214,     0,
       0,   214,     0,     0,   426,   426,     0,   426,     0,     0,
       0,     0,   206,     0,    96,     0,     0,   120,   206,     0,
      96,    21,    22,    68,    69,    70,    71,    23,    72,    73,
      24,     0,     0,    93,     0,    93,     0,     0,   215,   165,
     212,   280,    93,     0,   215,     0,   215,     0,     0,    93,
      93,     0,   425,   425,   370,     0,     0,     0,   604,     0,
       0,     0,     0,     0,     0,     0,     0,   326,   327,   328,
       0,     0,   329,   119,     0,    21,    22,    68,    69,    70,
      71,    23,    72,    73,    24,   130,    25,    93,    93,    93,
     212,   280,     0,   206,     0,   206,   319,    96,   277,    96,
     208,     0,   206,   330,   331,   371,    93,     0,    93,   428,
     428,     0,     0,     0,   132,   428,     0,   757,   758,   215,
     277,   215,     0,   603,     0,   215,   277,    93,   215,     0,
       0,     0,     0,   165,     0,     0,     0,     0,     0,     0,
      25,     0,   349,   212,   135,   359,    21,    22,     0,    69,
     208,    71,    23,    94,     0,    94,     0,     0,     0,    94,
     213,     0,    94,     0,     0,     0,     0,   815,     0,    94,
      94,    21,    22,    68,    69,   152,    71,    23,    72,    73,
      24,     0,   359,     0,     0,   112,   113,   114,     0,   115,
     116,     0,     0,     0,   510,     0,     0,   349,   280,     0,
     120,     0,     0,   208,     0,   208,     0,    94,    94,    94,
     213,    25,     0,     0,     0,     0,   277,     0,     0,   117,
     277,   118,   445,     0,     0,     0,    94,     0,    94,   445,
     445,     0,     0,     0,     0,   277,    25,     0,     0,     0,
       0,     0,   208,     0,     0,     0,     0,    94,     0,   426,
     426,     0,   152,    94,     0,   426,     0,     0,     0,     0,
       0,     0,   350,   213,     0,   213,     0,    93,     0,     0,
       0,    93,     0,    93,     0,     0,    93,    93,    93,    93,
       0,     0,     0,     0,     0,     0,     0,     0,   277,   277,
       0,     0,     0,     0,    93,     0,     0,     0,    93,    93,
      93,     0,   213,     0,     0,     0,     0,    93,    93,     0,
       0,     0,     0,     0,     0,     0,     0,   350,     0,     0,
     349,   349,     0,     0,   277,     0,     0,     0,     0,   359,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,   359,   359,   359,   359,   359,     0,   359,
     359,   359,    21,    22,    68,    69,    70,    71,    23,    72,
      73,    24,   157,   349,   359,   359,   359,   349,   349,     0,
       0,     0,     0,   158,     0,     0,     0,    21,    22,    68,
      69,    70,    71,    23,    72,    73,    24,    94,     0,   208,
       0,    94,     0,    94,     0,     0,    94,    94,    94,    94,
       0,     0,     0,   208,   208,   208,   208,   208,     0,   208,
       0,     0,     0,     0,    94,     0,     0,    25,    94,    94,
      94,    75,     0,   349,   208,   208,   208,    94,    94,    21,
      22,    68,    69,    70,    71,    23,    72,    73,    24,   130,
     350,   350,    25,     0,     0,     0,    75,     0,     0,   213,
     131,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,   213,   213,   213,   213,   213,   132,   213,
     213,   213,     0,     0,     0,     0,     0,   133,     0,   134,
       0,     0,     0,   350,   213,   213,   213,   350,   350,     0,
       0,     0,     0,     0,    25,     0,     0,     0,   135,     0,
       0,     0,   359,     0,     0,     0,   359,    21,    22,    68,
      69,    70,    71,    23,    72,    73,    24,   130,   220,   359,
     221,     0,     0,     0,   222,   359,     0,     0,   588,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,   350,     0,     0,   132,   225,   226,     0,
     227,   228,   229,   230,   231,   232,     0,   233,     0,   234,
      97,     0,    97,     0,     0,     0,   166,   216,   284,    97,
       0,     0,    25,   235,     0,     0,    97,    97,     0,   208,
       0,     0,     0,   176,     0,   208,    21,    22,    68,    69,
      70,    71,    23,    72,    73,    24,   157,     0,     0,     0,
       0,     0,     0,     0,     0,     0,    93,    74,     0,     0,
       0,     0,    93,     0,    97,    97,    97,   216,   284,     0,
       0,     0,   213,     0,     0,     0,   213,     0,     0,   349,
     359,     0,     0,    97,     0,    97,   359,     0,   359,   213,
       0,     0,     0,     0,     0,   213,     0,     0,     0,     0,
       0,    25,   349,     0,    97,    75,     0,     0,     0,     0,
     166,     0,     0,     0,     0,     0,     0,     0,     0,   351,
     216,     0,   360,     0,     0,   364,    21,    22,    68,    69,
      70,    71,    23,    72,    73,    24,     0,     0,     0,    93,
     208,    93,     0,     0,     0,     0,   208,   158,    21,    22,
      68,    69,    70,    71,    23,    72,    73,    24,     0,   360,
       0,   359,     0,   359,     0,   167,     0,   359,     0,   544,
     359,     0,     0,     0,   351,   284,    94,    21,    22,     0,
       0,     0,    94,    23,     0,     0,    24,   364,     0,     0,
       0,    25,     0,     0,     0,    75,   170,     0,   172,   350,
     213,     0,     0,     0,     0,   359,   213,   427,   213,     0,
       0,     0,     0,    25,   173,     0,     0,     0,     0,     0,
       0,   208,   350,   208,     0,   458,     0,     0,     0,     0,
     208,   459,   460,   427,     0,   461,   462,     0,     0,   463,
       0,     0,   464,     0,    97,     0,     0,     0,    97,     0,
      97,     0,     0,    97,    97,    97,    97,     0,     0,    94,
       0,    94,     0,     0,     0,     0,     0,     0,     0,     0,
       0,    97,     0,     0,     0,    97,    97,    97,     0,     0,
       0,   213,     0,   213,    97,    97,     0,   213,     0,     0,
     213,     0,     0,     0,     0,     0,     0,   351,   351,     0,
       0,     0,     0,     0,     0,     0,   360,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
     360,   360,   360,   360,   360,   213,   360,   360,   360,     0,
      98,     0,    98,     0,     0,     0,    98,   217,     0,    98,
     351,   360,   360,   360,   351,   351,    98,    98,     0,     0,
       0,     0,     0,    21,    22,     0,    69,     0,    71,    23,
       0,     0,     0,   427,     0,     0,   221,     0,     0,     0,
       0,     0,     0,     0,   805,   427,   427,   427,   427,   427,
     427,   427,   427,     0,    98,    98,    98,   217,     0,     0,
       0,   583,   583,   225,   590,   590,   590,   590,   590,     0,
     351,   510,     0,    98,     0,    98,   427,   427,     0,   427,
       0,     0,     0,     0,     0,     0,     0,     0,    25,     0,
       0,     0,     0,     0,    98,     0,     0,     0,     0,     0,
      98,     0,     0,     0,     0,     0,     0,     0,     0,   352,
     217,     0,   217,     0,     0,   352,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,    21,    22,    68,    69,    70,
      71,    23,    72,    73,    24,   130,   220,   295,   221,   217,
       0,     0,   222,   360,     0,   397,   223,   169,     0,     0,
       0,     0,     0,     0,   352,     0,   360,     0,   326,   327,
     328,   224,   360,   329,   132,   225,   226,   352,   227,   228,
     229,   230,   231,   232,   171,   233,     0,   234,     0,     0,
       0,     0,     0,     0,     0,     0,   685,     0,     0,     0,
      25,   235,   174,     0,   398,   331,   399,     0,   175,     0,
       0,   176,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,    98,     0,     0,     0,    98,     0,
      98,     0,     0,    98,    98,    98,    98,     0,     0,     0,
       0,     0,     0,    97,     0,     0,     0,     0,     0,    97,
       0,    98,     0,     0,     0,    98,    98,    98,     0,     0,
       0,     0,     0,     0,    98,    98,   351,   360,     0,     0,
       0,     0,     0,   360,     0,   360,     0,   352,   352,     0,
       0,     0,     0,     0,     0,     0,   217,     0,     0,   351,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
     217,   217,   217,   217,   217,     0,   217,   217,   217,     0,
       0,   427,   427,     0,     0,     0,     0,   427,     0,     0,
     352,   217,   217,   217,   352,   352,    97,     0,    97,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,   360,     0,
     360,     0,     0,     0,   360,     0,     0,   360,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,   100,     0,
     100,     0,     0,     0,   100,   218,   685,   100,     0,     0,
     352,     0,     0,     0,   100,   100,     0,     0,    21,    22,
      68,    69,    70,    71,    23,    72,    73,    24,   130,   220,
       0,   221,     0,     0,     0,   222,     0,     0,     0,   408,
     169,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,   100,   100,   100,   218,     0,   132,   225,   226,
       0,   227,   228,   229,   230,   231,   232,   171,   233,     0,
     234,   100,     0,   100,     0,     0,     0,     0,     0,     0,
       0,     0,     0,    25,   235,   174,     0,   135,     0,     0,
       0,   175,   100,   217,   176,     0,     0,     0,   100,     0,
       0,     0,     0,     0,     0,     0,   217,     0,   218,     0,
     361,     0,   217,     0,     0,    21,    22,    68,    69,    70,
      71,    23,    72,    73,    24,   130,   220,   295,   221,     0,
       0,     0,   222,     0,     0,   397,   408,   169,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   218,   326,   327,
     328,   224,     0,   329,   132,   225,   226,     0,   227,   228,
     229,   230,   231,   232,   171,   233,     0,   234,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
      25,   235,   174,     0,   398,   331,   399,     0,   175,     0,
       0,   176,     0,    98,     0,     0,     0,     0,     0,    98,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   352,   217,     0,     0,
       0,     0,     0,   217,     0,   217,     0,     0,     0,     0,
       0,     0,   100,     0,     0,     0,   100,     0,   100,   352,
       0,   100,   100,   100,   100,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,   100,
       0,     0,     0,   100,   100,   100,     0,     0,     0,     0,
       0,     0,   100,   100,     0,     0,    98,     0,    98,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,   218,     0,     0,     0,   217,     0,
     217,     0,     0,     0,   217,     0,     0,   217,   218,   218,
     218,   218,   218,     0,   361,   218,   218,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,   361,
     361,   361,    21,    22,    68,    69,    70,    71,    23,    72,
      73,    24,   130,   220,     0,   221,     0,     0,     0,   222,
       0,     0,     0,   223,   169,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,   224,     0,
       0,   132,   225,   226,     0,   227,   228,   229,   230,   231,
     232,   171,   233,     0,   234,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,    25,   235,   174,
       0,   135,     0,     0,     0,   175,     0,     0,   176,    21,
      22,    68,    69,    70,    71,    23,    72,    73,    24,   130,
     220,     0,   221,     0,     0,     0,   222,     0,     0,     0,
     408,   169,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,   224,     0,     0,   132,   225,
     226,     0,   227,   228,   229,   230,   231,   232,   171,   233,
       0,   234,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,    25,   235,   174,     0,   135,     0,
       0,     0,   175,     0,   218,   176,     0,     0,     0,     0,
     361,    21,    22,    68,    69,    70,    71,    23,    72,    73,
      24,   130,   220,     0,   221,     0,     0,     0,   222,     0,
       0,     0,   408,   169,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   224,     0,     0,
     132,   225,   226,     0,   227,   228,   229,   230,   231,   678,
     171,   233,     0,   234,    21,    22,    68,    69,    70,    71,
      23,    72,    73,    24,   130,     0,    25,   235,   174,     0,
     135,   167,     0,     0,   175,   168,   169,   176,     0,     0,
       0,   100,     0,     0,     0,     0,     0,   100,     0,     0,
       0,     0,     0,   132,     0,     0,     0,     0,     0,     0,
       0,     0,   170,   171,   172,   361,     0,     0,     0,     0,
       0,   361,     0,   218,     0,     0,     0,     0,     0,    25,
     173,   174,     0,   135,     0,     0,     0,   175,     0,     0,
     176,    21,    22,    68,    69,    70,    71,    23,    72,    73,
      24,   130,     0,     0,     0,     0,     0,     0,   167,     0,
       0,     0,   354,   169,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,   100,     0,   100,     0,     0,     0,
     132,     0,     0,     0,     0,     0,     0,     0,     0,   170,
     171,   172,     0,     0,     0,     0,   361,     0,   361,     0,
       0,     0,     0,     0,     0,   218,    25,   173,   174,     0,
     135,     0,     0,     0,   175,     0,     0,   176,    21,    22,
      68,    69,    70,    71,    23,    72,    73,    24,     0,   220,
       0,     0,     0,     0,     0,   222,     0,     0,     0,   582,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,   226,
       0,     0,     0,   229,   230,   231,   232,     0,   233,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,    25,   235
};

static const yytype_int16 yycheck[] =
{
       5,     6,     7,     8,     9,    10,    11,     5,     6,    58,
       8,     9,    10,    11,    59,    64,    66,    58,    59,    60,
      88,   152,   299,    64,    65,    74,    67,    64,    65,    59,
     232,   251,    65,    74,    75,   207,   531,   386,   222,   223,
      59,   152,   303,   304,   152,    50,    66,   509,   247,    65,
      66,   527,    50,   114,    59,   223,     5,     6,    63,     8,
       9,    10,    11,   112,    58,    63,   116,   207,   344,   374,
      64,   112,   113,   114,   115,    88,   117,    29,   115,    60,
      74,    75,   115,   375,   376,   145,    67,   117,     0,   131,
     131,   133,   133,   389,   390,   391,   116,    75,   117,   115,
     116,    50,   150,   434,   207,    67,   273,    26,   273,   158,
       9,   152,   117,   199,    63,    65,   447,   158,   112,   368,
     369,   370,   371,   372,   184,   566,   566,   168,    51,   170,
     167,   199,   113,    24,    24,   168,   114,    15,   368,   369,
     370,   371,   372,    15,   434,   435,   436,   437,   438,   154,
     131,   113,   133,    15,    77,   223,   154,   447,    77,    31,
      29,    39,     3,     4,   158,   115,   207,    39,     9,    68,
      27,   152,   258,   223,    33,   114,    35,    39,    40,   655,
      71,    71,   232,   243,   244,   114,   199,    33,    30,    35,
     258,    29,   323,   324,   325,    29,   368,   369,   370,   371,
     372,   332,   333,   223,    29,   154,   222,   223,   392,   393,
      29,   259,   323,   324,   325,   323,   324,   325,   168,   418,
     170,   332,   333,   422,   332,   333,   294,    68,   368,   369,
     370,   371,   372,   509,   510,   296,   403,   298,   403,    29,
     408,   302,   303,   304,    29,   258,   703,   742,   447,   706,
     707,   292,   301,    29,   550,   296,    15,   298,     3,     4,
     301,   302,   303,   304,     9,   368,   369,   370,   371,   372,
     315,    29,   375,   376,   315,   316,    29,   319,   319,    29,
      39,   136,   323,   324,   325,   315,   316,    75,    29,    77,
      78,   332,   333,   642,   299,   336,   315,   316,   292,    29,
     341,   299,   651,   344,   780,   160,    51,   301,    53,   346,
     315,   316,    15,   354,   292,   756,   756,    15,   296,    54,
     298,   354,   177,    68,   302,   303,   304,   368,   369,   370,
     371,   372,    29,   374,   375,   376,    39,    40,   319,   344,
     408,    39,   323,   324,   325,   386,    29,   628,   389,   390,
     391,   332,   333,   815,    74,    15,   661,   296,   408,   298,
       6,     7,    58,   302,   303,   304,   697,   296,    24,   298,
     631,   663,   388,   302,   303,   304,   392,   393,    74,    39,
     430,   236,    33,   433,    26,    27,    28,    29,   408,    15,
     431,   432,    34,   434,   435,   436,   437,   438,   439,    15,
     450,   451,   452,    24,   354,     3,     4,   697,     6,     7,
     430,     9,    54,    39,   582,    33,   112,    35,    26,    27,
     588,    29,   703,    39,   374,   706,   707,   377,   531,   431,
     432,   736,   448,   738,   289,    15,    33,    15,    35,   389,
     390,   391,     3,     4,    74,     6,    54,     8,     9,   725,
      15,   451,   452,   458,   459,   460,   461,   462,   463,    39,
     458,    39,   158,    24,    51,   685,    53,    24,   509,   510,
      68,     3,     4,    24,    39,     7,   678,     9,    15,    23,
       3,     4,     5,     6,     7,    31,     9,    10,    11,    12,
      51,    14,    24,   677,     3,     4,   745,    20,   697,    51,
       9,    24,    39,   544,   509,   510,    51,    68,    53,   550,
     560,   544,   792,   793,   582,   745,   684,    15,   794,    51,
     588,    44,    51,   800,    53,    48,    49,    50,    51,    51,
      53,    53,   582,     3,     4,    51,    68,     7,   588,     9,
     560,    39,    51,    33,    53,    68,    69,   824,    36,    37,
      38,    33,   344,    41,    24,    33,    79,    45,    32,    68,
     663,    75,   582,    77,    74,     3,     4,    23,   588,     7,
     631,     9,    51,   745,    53,    51,    45,   527,    24,    26,
      27,    51,    29,   714,    72,    73,    24,    24,    24,   634,
     631,    74,    23,   634,   544,   637,   637,    77,    68,   640,
     550,   642,   643,   714,   634,   745,   714,    54,    51,   650,
     651,   652,    78,    45,   655,   634,   684,   654,    45,    24,
     661,    24,   663,    24,    26,    27,    28,    29,   678,   634,
      68,    26,   682,    39,    58,    59,    60,    27,   643,   742,
      64,    65,   745,    67,    26,   650,    26,   652,    26,    26,
      74,    75,    54,   631,    26,   696,   637,    54,   678,    26,
      26,   677,   682,    15,     3,     4,    54,   716,     7,    27,
       9,     8,    26,   714,    74,   716,    27,   718,    54,    31,
     721,    29,    34,   724,   725,    24,    26,    39,   112,   113,
     114,   115,   631,   117,    75,   736,   701,   738,    27,   704,
     750,   751,   631,   701,   745,   655,   704,   131,    24,   133,
      54,   661,    29,   718,    26,    33,   721,   509,   510,   724,
     725,    26,   716,    26,    45,    27,     3,     4,   152,    68,
     750,   751,     9,   714,   158,    12,   786,   778,    45,    27,
      26,    26,    65,    26,   168,    29,   170,   509,    29,   173,
      26,    29,    26,   794,    29,   704,    54,    26,    27,    28,
      29,    58,    59,    60,   805,    34,   786,    64,    65,    29,
      67,    29,   817,   778,   815,    54,   817,    74,    75,    26,
      27,    28,    29,   207,    33,    54,   736,   817,   738,   794,
      51,    68,   115,    75,    24,   800,    29,    54,   817,    54,
     805,    29,   800,    75,    26,    26,    75,    54,    77,    78,
     815,   235,   817,    26,    54,   112,   113,   114,   115,   824,
     117,     3,     4,    29,     6,     7,   824,     9,    29,    45,
     780,    45,    75,    29,   131,    54,   133,    45,    20,    33,
      26,    26,    27,    28,    29,   168,    26,   170,    26,    34,
      29,   643,    54,    29,    29,   152,    29,    29,   650,    40,
     652,   158,    43,    44,    45,    46,    33,    33,   292,    54,
      26,   168,   296,   170,   298,    26,   173,   301,   302,   303,
     304,   643,    29,    54,   207,    34,    68,    69,   650,    29,
     652,   315,   316,    28,    40,   319,    29,    79,    26,   323,
     324,   325,    26,    26,    27,    28,    29,    33,   332,   333,
     207,    29,    56,    28,    33,    59,    60,    29,    60,    63,
      64,    26,    66,    67,    66,    67,   718,    26,   247,   721,
     354,    54,   724,   725,    26,    39,    40,    26,   235,    43,
      44,    45,    46,    54,   368,   369,   370,   371,   372,    29,
     374,   375,   376,    26,   273,    34,   718,    29,    54,   721,
      29,    54,   724,    29,   388,   389,   390,   391,    29,    29,
      33,   113,    26,    26,   116,     3,     4,     5,     6,     7,
       8,     9,    10,    11,    12,   247,   778,    26,    26,   131,
      26,   133,    33,   247,    26,   292,    24,    54,    29,   296,
      77,   298,   794,   116,   301,   302,   303,   304,   696,   677,
     152,   273,   560,   805,   786,   697,   778,   115,   315,   316,
     207,   654,   319,   815,   448,   527,   323,   324,   325,   780,
     207,   354,   794,   344,   509,   332,   333,   794,   778,   805,
      68,   725,   756,   805,    72,   368,   369,   370,   371,   372,
     742,   374,   235,   815,   716,   640,   131,   354,   278,   301,
     659,   448,   335,   701,   824,   316,   389,   390,   391,   154,
     626,   368,   369,   370,   371,   372,   460,   374,   375,   376,
      -1,   223,    -1,    -1,   403,    -1,    -1,    -1,    -1,    -1,
     232,   388,   389,   390,   391,    23,   415,   416,   417,   418,
     419,   420,   421,   422,    -1,   247,    -1,   531,    36,    37,
      38,    -1,    -1,    41,    -1,   434,   435,   436,   437,   438,
     544,    23,    -1,    -1,    -1,   247,   550,   446,   447,    -1,
     449,   273,    -1,    -1,    36,    37,    38,    -1,    -1,    41,
      -1,   403,    -1,    45,    72,    73,    74,    -1,    -1,    -1,
      -1,   448,    -1,   415,   416,   417,   418,   419,   420,   421,
     422,   415,   416,   417,   418,   419,   420,   421,   422,    -1,
      72,    73,    74,    -1,    -1,    -1,    -1,   319,    -1,    -1,
      -1,   323,   324,   325,   446,   447,    -1,   449,    -1,    -1,
     332,   333,   446,   447,    -1,   449,    -1,     3,     4,     5,
       6,     7,     8,     9,    10,    11,    12,   631,    -1,    -1,
     634,    -1,    -1,   637,    -1,    -1,    -1,    -1,    24,     3,
       4,   544,     6,    -1,     8,     9,    -1,   550,    15,    -1,
      -1,   655,    16,    -1,   531,    -1,    23,   661,    25,   663,
      24,    -1,    -1,    -1,    -1,    -1,    -1,   544,    -1,    36,
      37,    38,    39,   550,    41,    -1,    -1,    -1,    -1,    43,
      -1,   403,    68,    -1,    -1,    52,   408,    51,    -1,    -1,
      -1,    -1,    -1,   415,   416,   417,   418,   419,   420,   421,
     422,    -1,    -1,    70,    68,    72,    73,    74,   430,    76,
     714,    -1,   716,   415,   416,   417,   418,   419,   420,   421,
     422,    -1,    -1,    -1,   446,   447,    -1,   449,   450,   451,
     452,    -1,   736,    -1,   738,    -1,    -1,    -1,   742,    -1,
      -1,   745,    -1,    -1,   446,   447,    -1,   449,    -1,    -1,
      -1,    -1,   655,    -1,   631,    -1,    -1,   634,   661,    -1,
     637,     3,     4,     5,     6,     7,     8,     9,    10,    11,
      12,    -1,    -1,    58,    -1,    60,    -1,    -1,   655,    64,
      65,    66,    67,    -1,   661,    -1,   663,    -1,    -1,    74,
      75,    -1,   691,   692,    23,    -1,    -1,    -1,   697,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    36,    37,    38,
      -1,    -1,    41,   817,    -1,     3,     4,     5,     6,     7,
       8,     9,    10,    11,    12,    13,    68,   112,   113,   114,
     115,   116,    -1,   736,    -1,   738,    24,   714,   560,   716,
      65,    -1,   745,    72,    73,    74,   131,    -1,   133,   691,
     692,    -1,    -1,    -1,    42,   697,    -1,   691,   692,   736,
     582,   738,    -1,   697,    -1,   742,   588,   152,   745,    -1,
      -1,    -1,    -1,   158,    -1,    -1,    -1,    -1,    -1,    -1,
      68,    -1,   167,   168,    72,   170,     3,     4,    -1,     6,
     115,     8,     9,    58,    -1,    60,    -1,    -1,    -1,    64,
      65,    -1,    67,    -1,    -1,    -1,    -1,    24,    -1,    74,
      75,     3,     4,     5,     6,   637,     8,     9,    10,    11,
      12,    -1,   207,    -1,    -1,    17,    18,    19,    -1,    21,
      22,    -1,    -1,    -1,    51,    -1,    -1,   222,   223,    -1,
     817,    -1,    -1,   168,    -1,   170,    -1,   112,   113,   114,
     115,    68,    -1,    -1,    -1,    -1,   678,    -1,    -1,    51,
     682,    53,   684,    -1,    -1,    -1,   131,    -1,   133,   691,
     692,    -1,    -1,    -1,    -1,   697,    68,    -1,    -1,    -1,
      -1,    -1,   207,    -1,    -1,    -1,    -1,   152,    -1,   691,
     692,    -1,   714,   158,    -1,   697,    -1,    -1,    -1,    -1,
      -1,    -1,   167,   168,    -1,   170,    -1,   292,    -1,    -1,
      -1,   296,    -1,   298,    -1,    -1,   301,   302,   303,   304,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   750,   751,
      -1,    -1,    -1,    -1,   319,    -1,    -1,    -1,   323,   324,
     325,    -1,   207,    -1,    -1,    -1,    -1,   332,   333,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,   222,    -1,    -1,
     345,   346,    -1,    -1,   786,    -1,    -1,    -1,    -1,   354,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,   368,   369,   370,   371,   372,    -1,   374,
     375,   376,     3,     4,     5,     6,     7,     8,     9,    10,
      11,    12,    13,   388,   389,   390,   391,   392,   393,    -1,
      -1,    -1,    -1,    24,    -1,    -1,    -1,     3,     4,     5,
       6,     7,     8,     9,    10,    11,    12,   292,    -1,   354,
      -1,   296,    -1,   298,    -1,    -1,   301,   302,   303,   304,
      -1,    -1,    -1,   368,   369,   370,   371,   372,    -1,   374,
      -1,    -1,    -1,    -1,   319,    -1,    -1,    68,   323,   324,
     325,    72,    -1,   448,   389,   390,   391,   332,   333,     3,
       4,     5,     6,     7,     8,     9,    10,    11,    12,    13,
     345,   346,    68,    -1,    -1,    -1,    72,    -1,    -1,   354,
      24,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,   368,   369,   370,   371,   372,    42,   374,
     375,   376,    -1,    -1,    -1,    -1,    -1,    51,    -1,    53,
      -1,    -1,    -1,   388,   389,   390,   391,   392,   393,    -1,
      -1,    -1,    -1,    -1,    68,    -1,    -1,    -1,    72,    -1,
      -1,    -1,   527,    -1,    -1,    -1,   531,     3,     4,     5,
       6,     7,     8,     9,    10,    11,    12,    13,    14,   544,
      16,    -1,    -1,    -1,    20,   550,    -1,    -1,    24,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,   448,    -1,    -1,    42,    43,    44,    -1,
      46,    47,    48,    49,    50,    51,    -1,    53,    -1,    55,
      58,    -1,    60,    -1,    -1,    -1,    64,    65,    66,    67,
      -1,    -1,    68,    69,    -1,    -1,    74,    75,    -1,   544,
      -1,    -1,    -1,    79,    -1,   550,     3,     4,     5,     6,
       7,     8,     9,    10,    11,    12,    13,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   631,    24,    -1,    -1,
      -1,    -1,   637,    -1,   112,   113,   114,   115,   116,    -1,
      -1,    -1,   527,    -1,    -1,    -1,   531,    -1,    -1,   654,
     655,    -1,    -1,   131,    -1,   133,   661,    -1,   663,   544,
      -1,    -1,    -1,    -1,    -1,   550,    -1,    -1,    -1,    -1,
      -1,    68,   677,    -1,   152,    72,    -1,    -1,    -1,    -1,
     158,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   167,
     168,    -1,   170,    -1,    -1,   173,     3,     4,     5,     6,
       7,     8,     9,    10,    11,    12,    -1,    -1,    -1,   714,
     655,   716,    -1,    -1,    -1,    -1,   661,    24,     3,     4,
       5,     6,     7,     8,     9,    10,    11,    12,    -1,   207,
      -1,   736,    -1,   738,    -1,    20,    -1,   742,    -1,    24,
     745,    -1,    -1,    -1,   222,   223,   631,     3,     4,    -1,
      -1,    -1,   637,     9,    -1,    -1,    12,   235,    -1,    -1,
      -1,    68,    -1,    -1,    -1,    72,    51,    -1,    53,   654,
     655,    -1,    -1,    -1,    -1,   780,   661,   247,   663,    -1,
      -1,    -1,    -1,    68,    69,    -1,    -1,    -1,    -1,    -1,
      -1,   736,   677,   738,    -1,    51,    -1,    -1,    -1,    -1,
     745,    57,    58,   273,    -1,    61,    62,    -1,    -1,    65,
      -1,    -1,    68,    -1,   292,    -1,    -1,    -1,   296,    -1,
     298,    -1,    -1,   301,   302,   303,   304,    -1,    -1,   714,
      -1,   716,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,   319,    -1,    -1,    -1,   323,   324,   325,    -1,    -1,
      -1,   736,    -1,   738,   332,   333,    -1,   742,    -1,    -1,
     745,    -1,    -1,    -1,    -1,    -1,    -1,   345,   346,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   354,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
     368,   369,   370,   371,   372,   780,   374,   375,   376,    -1,
      58,    -1,    60,    -1,    -1,    -1,    64,    65,    -1,    67,
     388,   389,   390,   391,   392,   393,    74,    75,    -1,    -1,
      -1,    -1,    -1,     3,     4,    -1,     6,    -1,     8,     9,
      -1,    -1,    -1,   403,    -1,    -1,    16,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    24,   415,   416,   417,   418,   419,
     420,   421,   422,    -1,   112,   113,   114,   115,    -1,    -1,
      -1,   431,   432,    43,   434,   435,   436,   437,   438,    -1,
     448,    51,    -1,   131,    -1,   133,   446,   447,    -1,   449,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    68,    -1,
      -1,    -1,    -1,    -1,   152,    -1,    -1,    -1,    -1,    -1,
     158,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   167,
     168,    -1,   170,    -1,    -1,   173,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,     3,     4,     5,     6,     7,
       8,     9,    10,    11,    12,    13,    14,    15,    16,   207,
      -1,    -1,    20,   531,    -1,    23,    24,    25,    -1,    -1,
      -1,    -1,    -1,    -1,   222,    -1,   544,    -1,    36,    37,
      38,    39,   550,    41,    42,    43,    44,   235,    46,    47,
      48,    49,    50,    51,    52,    53,    -1,    55,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   566,    -1,    -1,    -1,
      68,    69,    70,    -1,    72,    73,    74,    -1,    76,    -1,
      -1,    79,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   292,    -1,    -1,    -1,   296,    -1,
     298,    -1,    -1,   301,   302,   303,   304,    -1,    -1,    -1,
      -1,    -1,    -1,   631,    -1,    -1,    -1,    -1,    -1,   637,
      -1,   319,    -1,    -1,    -1,   323,   324,   325,    -1,    -1,
      -1,    -1,    -1,    -1,   332,   333,   654,   655,    -1,    -1,
      -1,    -1,    -1,   661,    -1,   663,    -1,   345,   346,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   354,    -1,    -1,   677,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
     368,   369,   370,   371,   372,    -1,   374,   375,   376,    -1,
      -1,   691,   692,    -1,    -1,    -1,    -1,   697,    -1,    -1,
     388,   389,   390,   391,   392,   393,   714,    -1,   716,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   736,    -1,
     738,    -1,    -1,    -1,   742,    -1,    -1,   745,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    58,    -1,
      60,    -1,    -1,    -1,    64,    65,   756,    67,    -1,    -1,
     448,    -1,    -1,    -1,    74,    75,    -1,    -1,     3,     4,
       5,     6,     7,     8,     9,    10,    11,    12,    13,    14,
      -1,    16,    -1,    -1,    -1,    20,    -1,    -1,    -1,    24,
      25,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,   112,   113,   114,   115,    -1,    42,    43,    44,
      -1,    46,    47,    48,    49,    50,    51,    52,    53,    -1,
      55,   131,    -1,   133,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    68,    69,    70,    -1,    72,    -1,    -1,
      -1,    76,   152,   531,    79,    -1,    -1,    -1,   158,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   544,    -1,   168,    -1,
     170,    -1,   550,    -1,    -1,     3,     4,     5,     6,     7,
       8,     9,    10,    11,    12,    13,    14,    15,    16,    -1,
      -1,    -1,    20,    -1,    -1,    23,    24,    25,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,   207,    36,    37,
      38,    39,    -1,    41,    42,    43,    44,    -1,    46,    47,
      48,    49,    50,    51,    52,    53,    -1,    55,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      68,    69,    70,    -1,    72,    73,    74,    -1,    76,    -1,
      -1,    79,    -1,   631,    -1,    -1,    -1,    -1,    -1,   637,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   654,   655,    -1,    -1,
      -1,    -1,    -1,   661,    -1,   663,    -1,    -1,    -1,    -1,
      -1,    -1,   292,    -1,    -1,    -1,   296,    -1,   298,   677,
      -1,   301,   302,   303,   304,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   319,
      -1,    -1,    -1,   323,   324,   325,    -1,    -1,    -1,    -1,
      -1,    -1,   332,   333,    -1,    -1,   714,    -1,   716,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   354,    -1,    -1,    -1,   736,    -1,
     738,    -1,    -1,    -1,   742,    -1,    -1,   745,   368,   369,
     370,   371,   372,    -1,   374,   375,   376,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   389,
     390,   391,     3,     4,     5,     6,     7,     8,     9,    10,
      11,    12,    13,    14,    -1,    16,    -1,    -1,    -1,    20,
      -1,    -1,    -1,    24,    25,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    39,    -1,
      -1,    42,    43,    44,    -1,    46,    47,    48,    49,    50,
      51,    52,    53,    -1,    55,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    68,    69,    70,
      -1,    72,    -1,    -1,    -1,    76,    -1,    -1,    79,     3,
       4,     5,     6,     7,     8,     9,    10,    11,    12,    13,
      14,    -1,    16,    -1,    -1,    -1,    20,    -1,    -1,    -1,
      24,    25,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    39,    -1,    -1,    42,    43,
      44,    -1,    46,    47,    48,    49,    50,    51,    52,    53,
      -1,    55,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    68,    69,    70,    -1,    72,    -1,
      -1,    -1,    76,    -1,   544,    79,    -1,    -1,    -1,    -1,
     550,     3,     4,     5,     6,     7,     8,     9,    10,    11,
      12,    13,    14,    -1,    16,    -1,    -1,    -1,    20,    -1,
      -1,    -1,    24,    25,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    39,    -1,    -1,
      42,    43,    44,    -1,    46,    47,    48,    49,    50,    51,
      52,    53,    -1,    55,     3,     4,     5,     6,     7,     8,
       9,    10,    11,    12,    13,    -1,    68,    69,    70,    -1,
      72,    20,    -1,    -1,    76,    24,    25,    79,    -1,    -1,
      -1,   631,    -1,    -1,    -1,    -1,    -1,   637,    -1,    -1,
      -1,    -1,    -1,    42,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    51,    52,    53,   655,    -1,    -1,    -1,    -1,
      -1,   661,    -1,   663,    -1,    -1,    -1,    -1,    -1,    68,
      69,    70,    -1,    72,    -1,    -1,    -1,    76,    -1,    -1,
      79,     3,     4,     5,     6,     7,     8,     9,    10,    11,
      12,    13,    -1,    -1,    -1,    -1,    -1,    -1,    20,    -1,
      -1,    -1,    24,    25,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   714,    -1,   716,    -1,    -1,    -1,
      42,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    51,
      52,    53,    -1,    -1,    -1,    -1,   736,    -1,   738,    -1,
      -1,    -1,    -1,    -1,    -1,   745,    68,    69,    70,    -1,
      72,    -1,    -1,    -1,    76,    -1,    -1,    79,     3,     4,
       5,     6,     7,     8,     9,    10,    11,    12,    -1,    14,
      -1,    -1,    -1,    -1,    -1,    20,    -1,    -1,    -1,    24,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    44,
      -1,    -1,    -1,    48,    49,    50,    51,    -1,    53,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    68,    69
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
     104,   105,   111,   112,   117,   256,    45,    33,   250,    45,
      24,    24,    24,    93,    26,   224,   236,   236,    51,    57,
      58,    61,    62,    65,    68,   280,   282,   283,   285,   287,
     288,   290,   292,   315,    27,   245,   235,   236,   235,   235,
      26,    26,    26,    26,    26,   313,    54,   307,   312,    26,
      26,   241,    54,    27,   220,   220,   220,    74,   220,   220,
     239,   223,   279,   156,   157,   158,   279,    26,    27,    24,
      51,   183,   184,   185,   187,   188,   190,   192,   249,   260,
     261,   262,   279,   319,   322,   170,   182,    29,    26,   180,
      54,    24,    71,    75,    27,   151,   153,   159,   166,   151,
     151,   151,   151,   176,    24,   162,   177,   279,   177,   178,
      24,   156,   263,   264,   270,   179,   179,   179,   121,   133,
      29,    26,    26,    26,   131,    54,    24,    71,    27,   103,
     103,   103,   256,   102,   103,   103,   103,   256,   103,   102,
     103,    96,    24,   113,   125,   279,   125,   127,    24,   105,
     113,   135,   138,   279,   135,   135,   135,   135,   108,   109,
     279,   103,   102,   103,   105,   134,   135,   136,   138,   263,
     103,   129,   130,   129,   129,    27,    26,   280,   281,   293,
     319,   328,   284,   319,   286,   319,   291,   319,    29,   300,
      26,    29,    26,    26,    29,   314,    26,    29,   242,    54,
      29,    54,    29,    33,   184,   187,   188,   191,   183,   193,
      75,    51,    24,    54,    29,    51,   163,   171,   172,   173,
     178,    29,   181,    79,   162,   195,   202,   203,   204,   206,
     145,   179,    54,    26,    26,    26,    54,    29,    51,    96,
     122,   123,    29,   132,    24,   113,   142,   198,   199,   200,
     206,    45,    45,    96,    96,    54,    29,    33,    26,    26,
      26,    29,    54,    29,    29,   289,    29,    29,   300,   301,
     311,   235,   307,   212,    33,   223,    33,   156,    24,   188,
      26,    77,    26,    26,    77,    29,    54,   188,   156,   188,
     189,   170,   163,   172,   174,   178,    29,    34,   258,   176,
     177,    28,    29,    26,    26,    33,   121,    96,   123,   124,
     258,    29,    96,   247,   266,    28,    29,   103,   103,    26,
      26,    33,   108,   134,   281,   301,   315,    26,   301,   301,
      26,   220,   209,   188,   188,   188,   193,    54,    29,    26,
      29,    54,   176,   176,   202,   151,    29,    54,    96,    96,
     198,    29,    29,    29,    33,   189,   174,    26,   124,    26,
      51,    53,   294,   294,   294,    24,   185,   186,   188,   280,
     295,   298,    26,    26,    26,    24,   190,    33,   299,    54,
     296,   187,    26,   307,    29,   297,   298
};

/* YYR1[RULE-NUM] -- Symbol kind of the left-hand side of rule RULE-NUM.  */
static const yytype_int16 yyr1[] =
{
       0,    80,    81,    82,    83,    83,    84,    84,    85,    85,
      85,    85,    85,    85,    86,    87,    88,    89,    90,    91,
      92,    93,    93,    94,    94,    95,    95,    95,    96,    96,
      96,    96,    96,    96,    97,    97,    97,    98,    98,    98,
      98,    99,    99,    99,   100,   100,   101,   101,   102,   102,
     102,   102,   102,   102,   103,   103,   103,   104,   104,   104,
     104,   105,   105,   105,   105,   106,   106,   107,   108,   108,
     109,   110,   110,   111,   112,   113,   113,   113,   113,   114,
     114,   115,   115,   115,   115,   115,   116,   116,   117,   118,
     119,   120,   120,   121,   121,   122,   122,   123,   124,   124,
     125,   125,   125,   126,   126,   126,   126,   126,   127,   127,
     128,   128,   128,   129,   130,   131,   131,   132,   133,   133,
     134,   134,   134,   135,   136,   137,   137,   137,   138,   138,
     139,   139,   140,   140,   141,   142,   143,   144,   144,   144,
     145,   145,   145,   145,   145,   145,   146,   146,   147,   148,
     148,   149,   149,   150,   150,   151,   151,   151,   152,   152,
     152,   152,   153,   153,   153,   153,   154,   155,   156,   156,
     157,   157,   158,   159,   159,   160,   161,   162,   162,   162,
     163,   163,   164,   165,   165,   165,   165,   166,   167,   167,
     168,   169,   169,   170,   170,   171,   171,   172,   173,   173,
     174,   174,   175,   176,   176,   176,   177,   177,   177,   177,
     177,   178,   178,   179,   180,   180,   181,   182,   182,   183,
     183,   184,   184,   184,   185,   186,   186,   186,   187,   187,
     188,   188,   188,   188,   188,   188,   189,   189,   190,   191,
     191,   192,   193,   193,   194,   195,   196,   197,   197,   198,
     198,   199,   199,   200,   201,   201,   202,   202,   203,   203,
     204,   205,   206,   207,   207,   207,   207,   208,   208,   209,
     209,   210,   211,   211,   212,   212,   212,   213,   213,   214,
     215,   215,   216,   216,   217,   217,   218,   218,   219,   220,
     220,   221,   221,   221,   222,   223,   223,   224,   224,   224,
     225,   226,   226,   227,   228,   229,   230,   230,   231,   231,
     232,   233,   233,   234,   234,   235,   235,   236,   236,   237,
     237,   237,   238,   238,   239,   239,   240,   241,   241,   242,
     243,   243,   244,   244,   245,   245,   245,   245,   246,   246,
     246,   247,   247,   248,   248,   248,   249,   249,   250,   251,
     251,   252,   252,   253,   253,   254,   254,   254,   254,   254,
     254,   255,   255,   256,   257,   258,   259,   260,   261,   262,
     263,   263,   264,   264,   265,   266,   267,   268,   269,   270,
     271,   272,   273,   274,   274,   275,   275,   275,   275,   275,
     276,   277,   277,   278,   279,   280,   280,   280,   280,   280,
     281,   281,   282,   282,   283,   284,   285,   286,   287,   287,
     287,   288,   289,   289,   290,   291,   292,   293,   294,   294,
     295,   296,   296,   297,   298,   299,   299,   300,   300,   301,
     302,   303,   303,   303,   304,   304,   305,   305,   306,   307,
     307,   307,   308,   308,   308,   308,   308,   308,   308,   309,
     310,   310,   310,   310,   310,   311,   311,   312,   313,   313,
     314,   315,   315,   316,   316,   317,   318,   319,   319,   319,
     320,   321,   322,   323,   324,   325,   326,   327,   327,   327,
     328
};

/* YYR2[RULE-NUM] -- Number of symbols on the right-hand side of rule RULE-NUM.  */
static const yytype_int8 yyr2[] =
{
       0,     2,     1,     1,     0,     2,     1,     1,     1,     1,
       1,     1,     1,     1,     8,     1,     8,     8,     8,     8,
       8,     3,     0,     1,     3,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     3,     3,     3,
       3,     1,     1,     1,     3,     3,     3,     3,     3,     3,
       5,     5,     3,     3,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     3,     2,     2,     5,     1,     3,
       3,     1,     1,     2,     3,     1,     1,     1,     1,     1,
       1,     1,     1,     3,     1,     1,     1,     1,     3,     1,
       7,     1,     3,     1,     3,     1,     3,     3,     1,     3,
       1,     1,     3,     1,     1,     1,     1,     1,     1,     3,
       4,     4,     4,     1,     2,     0,     2,     2,     3,     3,
       1,     1,     1,     1,     1,     1,     1,     1,     3,     3,
       3,     3,     3,     3,     3,     3,     3,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     3,     1,
       1,     3,     3,     3,     3,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     3,     1,     6,     1,     3,
       1,     1,     3,     1,     1,     2,     3,     1,     1,     1,
       1,     4,     1,     1,     4,     1,     1,     3,     1,     4,
       7,     1,     3,     1,     3,     1,     3,     3,     1,     1,
       1,     3,     5,     1,     1,     1,     1,     1,     1,     1,
       3,     1,     3,     2,     0,     2,     2,     3,     3,     1,
       1,     1,     1,     3,     6,     1,     3,     1,     1,     3,
       1,     1,     1,     4,     3,     1,     1,     3,     3,     3,
       3,     3,     1,     3,     3,     3,     3,     3,     5,     1,
       3,     1,     1,     1,     3,     5,     1,     3,     1,     1,
       1,     1,     2,     1,     3,     1,     1,     1,     1,     1,
       1,     6,     1,     1,     1,     1,     1,     1,     1,     3,
       1,     1,     3,     3,     3,     3,     2,     1,     3,     1,
       1,     1,     1,     3,     6,     1,     3,     1,     1,     1,
       1,     1,     1,     1,     3,     1,     1,     4,     1,     1,
       1,     1,     4,     1,     4,     1,     3,     1,     1,     1,
       1,     1,     3,     3,     1,     3,     2,     0,     2,     2,
       1,     3,     1,     3,     1,     2,     4,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     2,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     3,
       1,     3,     1,     1,     7,     1,     7,     1,     1,     1,
       1,     4,     2,     0,     4,     1,     7,     1,     1,     3,
       2,     0,     2,     2,     2,     2,     0,     2,     0,     1,
       4,     0,     2,     4,     3,     1,     1,     3,     1,     1,
       3,     1,     1,     1,     1,     1,     1,     1,     1,     4,
       3,     3,     3,     3,     3,     1,     3,     2,     0,     2,
       2,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1,     1,     1,     1,     1,     1,     1,     1,     1,     1,
       1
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
#line 460 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2406 "parser.tab.c"
        break;

    case YYSYMBOL_BACK_QUOTED: /* BACK_QUOTED  */
#line 460 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2412 "parser.tab.c"
        break;

    case YYSYMBOL_DISTINCT_OBJECT: /* DISTINCT_OBJECT  */
#line 460 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2418 "parser.tab.c"
        break;

    case YYSYMBOL_DOLLAR_WORD: /* DOLLAR_WORD  */
#line 460 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2424 "parser.tab.c"
        break;

    case YYSYMBOL_DOLLAR_DOLLAR_WORD: /* DOLLAR_DOLLAR_WORD  */
#line 460 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2430 "parser.tab.c"
        break;

    case YYSYMBOL_UPPER_WORD: /* UPPER_WORD  */
#line 460 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2436 "parser.tab.c"
        break;

    case YYSYMBOL_LOWER_WORD: /* LOWER_WORD  */
#line 460 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2442 "parser.tab.c"
        break;

    case YYSYMBOL_REAL: /* REAL  */
#line 460 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2448 "parser.tab.c"
        break;

    case YYSYMBOL_RATIONAL: /* RATIONAL  */
#line 460 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2454 "parser.tab.c"
        break;

    case YYSYMBOL_INTEGER: /* INTEGER  */
#line 460 "parser.y"
            { free(((*yyvaluep).raw)); }
#line 2460 "parser.tab.c"
        break;

    case YYSYMBOL_tptp_file: /* tptp_file  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2466 "parser.tab.c"
        break;

    case YYSYMBOL_tptp_input_list: /* tptp_input_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2472 "parser.tab.c"
        break;

    case YYSYMBOL_tptp_input: /* tptp_input  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2478 "parser.tab.c"
        break;

    case YYSYMBOL_annotated_formula: /* annotated_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2484 "parser.tab.c"
        break;

    case YYSYMBOL_tpi_annotated: /* tpi_annotated  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2490 "parser.tab.c"
        break;

    case YYSYMBOL_tpi_formula: /* tpi_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2496 "parser.tab.c"
        break;

    case YYSYMBOL_thf_annotated: /* thf_annotated  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2502 "parser.tab.c"
        break;

    case YYSYMBOL_tff_annotated: /* tff_annotated  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2508 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_annotated: /* tcf_annotated  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2514 "parser.tab.c"
        break;

    case YYSYMBOL_fof_annotated: /* fof_annotated  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2520 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_annotated: /* cnf_annotated  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2526 "parser.tab.c"
        break;

    case YYSYMBOL_annotations: /* annotations  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2532 "parser.tab.c"
        break;

    case YYSYMBOL_formula_role: /* formula_role  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2538 "parser.tab.c"
        break;

    case YYSYMBOL_thf_formula: /* thf_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2544 "parser.tab.c"
        break;

    case YYSYMBOL_thf_logic_formula: /* thf_logic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2550 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_formula: /* thf_binary_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2556 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_nonassoc: /* thf_binary_nonassoc  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2562 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_assoc: /* thf_binary_assoc  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2568 "parser.tab.c"
        break;

    case YYSYMBOL_thf_or_formula: /* thf_or_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2574 "parser.tab.c"
        break;

    case YYSYMBOL_thf_and_formula: /* thf_and_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2580 "parser.tab.c"
        break;

    case YYSYMBOL_thf_apply_formula: /* thf_apply_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2586 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unit_formula: /* thf_unit_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2592 "parser.tab.c"
        break;

    case YYSYMBOL_thf_preunit_formula: /* thf_preunit_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2598 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unitary_formula: /* thf_unitary_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2604 "parser.tab.c"
        break;

    case YYSYMBOL_thf_quantified_formula: /* thf_quantified_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2610 "parser.tab.c"
        break;

    case YYSYMBOL_thf_quantification: /* thf_quantification  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2616 "parser.tab.c"
        break;

    case YYSYMBOL_thf_variable_list: /* thf_variable_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2622 "parser.tab.c"
        break;

    case YYSYMBOL_thf_typed_variable: /* thf_typed_variable  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2628 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unary_formula: /* thf_unary_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2634 "parser.tab.c"
        break;

    case YYSYMBOL_thf_prefix_unary: /* thf_prefix_unary  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2640 "parser.tab.c"
        break;

    case YYSYMBOL_thf_infix_unary: /* thf_infix_unary  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2646 "parser.tab.c"
        break;

    case YYSYMBOL_thf_atomic_formula: /* thf_atomic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2652 "parser.tab.c"
        break;

    case YYSYMBOL_thf_plain_atomic: /* thf_plain_atomic  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2658 "parser.tab.c"
        break;

    case YYSYMBOL_thf_defined_atomic: /* thf_defined_atomic  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2664 "parser.tab.c"
        break;

    case YYSYMBOL_thf_defined_term: /* thf_defined_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2670 "parser.tab.c"
        break;

    case YYSYMBOL_thf_defined_infix: /* thf_defined_infix  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2676 "parser.tab.c"
        break;

    case YYSYMBOL_thf_system_atomic: /* thf_system_atomic  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2682 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let: /* thf_let  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2688 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_types: /* thf_let_types  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2694 "parser.tab.c"
        break;

    case YYSYMBOL_thf_atom_typing_list: /* thf_atom_typing_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2700 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_defns: /* thf_let_defns  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2706 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_defn: /* thf_let_defn  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2712 "parser.tab.c"
        break;

    case YYSYMBOL_thf_let_defn_list: /* thf_let_defn_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2718 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unitary_term: /* thf_unitary_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2724 "parser.tab.c"
        break;

    case YYSYMBOL_thf_conn_term: /* thf_conn_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2730 "parser.tab.c"
        break;

    case YYSYMBOL_thf_tuple: /* thf_tuple  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2736 "parser.tab.c"
        break;

    case YYSYMBOL_thf_fof_function: /* thf_fof_function  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2742 "parser.tab.c"
        break;

    case YYSYMBOL_thf_arguments: /* thf_arguments  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2748 "parser.tab.c"
        break;

    case YYSYMBOL_thf_formula_list: /* thf_formula_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2754 "parser.tab.c"
        break;

    case YYSYMBOL_comma_thf_logic_formula_list: /* comma_thf_logic_formula_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2760 "parser.tab.c"
        break;

    case YYSYMBOL_comma_thf_logic_formula: /* comma_thf_logic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2766 "parser.tab.c"
        break;

    case YYSYMBOL_thf_atom_typing: /* thf_atom_typing  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2772 "parser.tab.c"
        break;

    case YYSYMBOL_thf_top_level_type: /* thf_top_level_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2778 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unitary_type: /* thf_unitary_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2784 "parser.tab.c"
        break;

    case YYSYMBOL_thf_apply_type: /* thf_apply_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2790 "parser.tab.c"
        break;

    case YYSYMBOL_thf_binary_type: /* thf_binary_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2796 "parser.tab.c"
        break;

    case YYSYMBOL_thf_mapping_type: /* thf_mapping_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2802 "parser.tab.c"
        break;

    case YYSYMBOL_thf_xprod_type: /* thf_xprod_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2808 "parser.tab.c"
        break;

    case YYSYMBOL_thf_union_type: /* thf_union_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2814 "parser.tab.c"
        break;

    case YYSYMBOL_thf_subtype: /* thf_subtype  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2820 "parser.tab.c"
        break;

    case YYSYMBOL_thf_definition: /* thf_definition  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2826 "parser.tab.c"
        break;

    case YYSYMBOL_thf_sequent: /* thf_sequent  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2832 "parser.tab.c"
        break;

    case YYSYMBOL_tff_formula: /* tff_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2838 "parser.tab.c"
        break;

    case YYSYMBOL_tff_logic_formula: /* tff_logic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2844 "parser.tab.c"
        break;

    case YYSYMBOL_tff_binary_formula: /* tff_binary_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2850 "parser.tab.c"
        break;

    case YYSYMBOL_tff_binary_nonassoc: /* tff_binary_nonassoc  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2856 "parser.tab.c"
        break;

    case YYSYMBOL_tff_binary_assoc: /* tff_binary_assoc  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2862 "parser.tab.c"
        break;

    case YYSYMBOL_tff_or_formula: /* tff_or_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2868 "parser.tab.c"
        break;

    case YYSYMBOL_tff_and_formula: /* tff_and_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2874 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unit_formula: /* tff_unit_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2880 "parser.tab.c"
        break;

    case YYSYMBOL_tff_preunit_formula: /* tff_preunit_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2886 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unitary_formula: /* tff_unitary_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2892 "parser.tab.c"
        break;

    case YYSYMBOL_txf_unitary_formula: /* txf_unitary_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2898 "parser.tab.c"
        break;

    case YYSYMBOL_tff_quantified_formula: /* tff_quantified_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2904 "parser.tab.c"
        break;

    case YYSYMBOL_tff_variable_list: /* tff_variable_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2910 "parser.tab.c"
        break;

    case YYSYMBOL_tff_variable: /* tff_variable  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2916 "parser.tab.c"
        break;

    case YYSYMBOL_tff_typed_variable: /* tff_typed_variable  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2922 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unary_formula: /* tff_unary_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2928 "parser.tab.c"
        break;

    case YYSYMBOL_tff_prefix_unary: /* tff_prefix_unary  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2934 "parser.tab.c"
        break;

    case YYSYMBOL_tff_infix_unary: /* tff_infix_unary  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2940 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atomic_formula: /* tff_atomic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2946 "parser.tab.c"
        break;

    case YYSYMBOL_tff_plain_atomic: /* tff_plain_atomic  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2952 "parser.tab.c"
        break;

    case YYSYMBOL_tff_defined_atomic: /* tff_defined_atomic  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2958 "parser.tab.c"
        break;

    case YYSYMBOL_tff_defined_plain: /* tff_defined_plain  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2964 "parser.tab.c"
        break;

    case YYSYMBOL_tff_defined_infix: /* tff_defined_infix  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2970 "parser.tab.c"
        break;

    case YYSYMBOL_tff_system_atomic: /* tff_system_atomic  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2976 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let: /* txf_let  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2982 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_types: /* txf_let_types  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2988 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atom_typing_list: /* tff_atom_typing_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 2994 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_defns: /* txf_let_defns  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3000 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_defn: /* txf_let_defn  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3006 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_LHS: /* txf_let_LHS  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3012 "parser.tab.c"
        break;

    case YYSYMBOL_txf_let_defn_list: /* txf_let_defn_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3018 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_atom: /* nxf_atom  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3024 "parser.tab.c"
        break;

    case YYSYMBOL_tff_term: /* tff_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3030 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unitary_term: /* tff_unitary_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3036 "parser.tab.c"
        break;

    case YYSYMBOL_txf_tuple: /* txf_tuple  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3042 "parser.tab.c"
        break;

    case YYSYMBOL_tff_arguments: /* tff_arguments  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3048 "parser.tab.c"
        break;

    case YYSYMBOL_comma_tff_term_list: /* comma_tff_term_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3054 "parser.tab.c"
        break;

    case YYSYMBOL_comma_tff_term: /* comma_tff_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3060 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atom_typing: /* tff_atom_typing  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3066 "parser.tab.c"
        break;

    case YYSYMBOL_tff_top_level_type: /* tff_top_level_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3072 "parser.tab.c"
        break;

    case YYSYMBOL_tff_non_atomic_type: /* tff_non_atomic_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3078 "parser.tab.c"
        break;

    case YYSYMBOL_tf1_quantified_type: /* tf1_quantified_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3084 "parser.tab.c"
        break;

    case YYSYMBOL_tff_monotype: /* tff_monotype  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3090 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unitary_type: /* tff_unitary_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3096 "parser.tab.c"
        break;

    case YYSYMBOL_tff_atomic_type: /* tff_atomic_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3102 "parser.tab.c"
        break;

    case YYSYMBOL_tff_type_arguments: /* tff_type_arguments  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3108 "parser.tab.c"
        break;

    case YYSYMBOL_tff_mapping_type: /* tff_mapping_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3114 "parser.tab.c"
        break;

    case YYSYMBOL_tff_xprod_type: /* tff_xprod_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3120 "parser.tab.c"
        break;

    case YYSYMBOL_txf_tuple_type: /* txf_tuple_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3126 "parser.tab.c"
        break;

    case YYSYMBOL_tff_type_list: /* tff_type_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3132 "parser.tab.c"
        break;

    case YYSYMBOL_tff_subtype: /* tff_subtype  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3138 "parser.tab.c"
        break;

    case YYSYMBOL_txf_definition: /* txf_definition  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3144 "parser.tab.c"
        break;

    case YYSYMBOL_txf_sequent: /* txf_sequent  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3150 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_long_connective: /* nhf_long_connective  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3156 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_parameter_list: /* nhf_parameter_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3162 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_parameter: /* nhf_parameter  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3168 "parser.tab.c"
        break;

    case YYSYMBOL_nhf_key_pair: /* nhf_key_pair  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3174 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_long_connective: /* nxf_long_connective  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3180 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_parameter_list: /* nxf_parameter_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3186 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_parameter: /* nxf_parameter  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3192 "parser.tab.c"
        break;

    case YYSYMBOL_nxf_key_pair: /* nxf_key_pair  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3198 "parser.tab.c"
        break;

    case YYSYMBOL_ntf_connective_name: /* ntf_connective_name  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3204 "parser.tab.c"
        break;

    case YYSYMBOL_ntf_index: /* ntf_index  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3210 "parser.tab.c"
        break;

    case YYSYMBOL_ntf_short_connective: /* ntf_short_connective  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3216 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_formula: /* tcf_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3222 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_logic_formula: /* tcf_logic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3228 "parser.tab.c"
        break;

    case YYSYMBOL_tcf_quantified_formula: /* tcf_quantified_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3234 "parser.tab.c"
        break;

    case YYSYMBOL_fof_formula: /* fof_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3240 "parser.tab.c"
        break;

    case YYSYMBOL_fof_logic_formula: /* fof_logic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3246 "parser.tab.c"
        break;

    case YYSYMBOL_fof_binary_formula: /* fof_binary_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3252 "parser.tab.c"
        break;

    case YYSYMBOL_fof_binary_nonassoc: /* fof_binary_nonassoc  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3258 "parser.tab.c"
        break;

    case YYSYMBOL_fof_binary_assoc: /* fof_binary_assoc  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3264 "parser.tab.c"
        break;

    case YYSYMBOL_fof_or_formula: /* fof_or_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3270 "parser.tab.c"
        break;

    case YYSYMBOL_fof_and_formula: /* fof_and_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3276 "parser.tab.c"
        break;

    case YYSYMBOL_fof_unary_formula: /* fof_unary_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3282 "parser.tab.c"
        break;

    case YYSYMBOL_fof_infix_unary: /* fof_infix_unary  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3288 "parser.tab.c"
        break;

    case YYSYMBOL_fof_unit_formula: /* fof_unit_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3294 "parser.tab.c"
        break;

    case YYSYMBOL_fof_unitary_formula: /* fof_unitary_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3300 "parser.tab.c"
        break;

    case YYSYMBOL_fof_quantified_formula: /* fof_quantified_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3306 "parser.tab.c"
        break;

    case YYSYMBOL_fof_variable_list: /* fof_variable_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3312 "parser.tab.c"
        break;

    case YYSYMBOL_fof_atomic_formula: /* fof_atomic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3318 "parser.tab.c"
        break;

    case YYSYMBOL_fof_plain_atomic_formula: /* fof_plain_atomic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3324 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_atomic_formula: /* fof_defined_atomic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3330 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_plain_formula: /* fof_defined_plain_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3336 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_infix_formula: /* fof_defined_infix_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3342 "parser.tab.c"
        break;

    case YYSYMBOL_fof_system_atomic_formula: /* fof_system_atomic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3348 "parser.tab.c"
        break;

    case YYSYMBOL_fof_plain_term: /* fof_plain_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3354 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_term: /* fof_defined_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3360 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_atomic_term: /* fof_defined_atomic_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3366 "parser.tab.c"
        break;

    case YYSYMBOL_fof_defined_plain_term: /* fof_defined_plain_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3372 "parser.tab.c"
        break;

    case YYSYMBOL_fof_system_term: /* fof_system_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3378 "parser.tab.c"
        break;

    case YYSYMBOL_fof_arguments: /* fof_arguments  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3384 "parser.tab.c"
        break;

    case YYSYMBOL_fof_term: /* fof_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3390 "parser.tab.c"
        break;

    case YYSYMBOL_fof_function_term: /* fof_function_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3396 "parser.tab.c"
        break;

    case YYSYMBOL_fof_sequent: /* fof_sequent  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3402 "parser.tab.c"
        break;

    case YYSYMBOL_fof_formula_tuple: /* fof_formula_tuple  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3408 "parser.tab.c"
        break;

    case YYSYMBOL_fof_formula_tuple_list: /* fof_formula_tuple_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3414 "parser.tab.c"
        break;

    case YYSYMBOL_comma_fof_logic_formula_list: /* comma_fof_logic_formula_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3420 "parser.tab.c"
        break;

    case YYSYMBOL_comma_fof_logic_formula: /* comma_fof_logic_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3426 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_formula: /* cnf_formula  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3432 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_disjunction: /* cnf_disjunction  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3438 "parser.tab.c"
        break;

    case YYSYMBOL_cnf_literal: /* cnf_literal  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3444 "parser.tab.c"
        break;

    case YYSYMBOL_thf_quantifier: /* thf_quantifier  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3450 "parser.tab.c"
        break;

    case YYSYMBOL_thf_unary_connective: /* thf_unary_connective  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3456 "parser.tab.c"
        break;

    case YYSYMBOL_th0_quantifier: /* th0_quantifier  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3462 "parser.tab.c"
        break;

    case YYSYMBOL_type_quantifier: /* type_quantifier  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3468 "parser.tab.c"
        break;

    case YYSYMBOL_subtype_sign: /* subtype_sign  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3474 "parser.tab.c"
        break;

    case YYSYMBOL_tff_unary_connective: /* tff_unary_connective  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3480 "parser.tab.c"
        break;

    case YYSYMBOL_tff_quantifier: /* tff_quantifier  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3486 "parser.tab.c"
        break;

    case YYSYMBOL_fof_quantifier: /* fof_quantifier  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3492 "parser.tab.c"
        break;

    case YYSYMBOL_nonassoc_connective: /* nonassoc_connective  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3498 "parser.tab.c"
        break;

    case YYSYMBOL_assoc_connective: /* assoc_connective  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3504 "parser.tab.c"
        break;

    case YYSYMBOL_unary_connective: /* unary_connective  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3510 "parser.tab.c"
        break;

    case YYSYMBOL_gentzen_arrow: /* gentzen_arrow  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3516 "parser.tab.c"
        break;

    case YYSYMBOL_assignment: /* assignment  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3522 "parser.tab.c"
        break;

    case YYSYMBOL_identical: /* identical  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3528 "parser.tab.c"
        break;

    case YYSYMBOL_type_constant: /* type_constant  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3534 "parser.tab.c"
        break;

    case YYSYMBOL_type_functor: /* type_functor  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3540 "parser.tab.c"
        break;

    case YYSYMBOL_defined_type: /* defined_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3546 "parser.tab.c"
        break;

    case YYSYMBOL_atom: /* atom  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3552 "parser.tab.c"
        break;

    case YYSYMBOL_untyped_atom: /* untyped_atom  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3558 "parser.tab.c"
        break;

    case YYSYMBOL_defined_infix_pred: /* defined_infix_pred  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3564 "parser.tab.c"
        break;

    case YYSYMBOL_infix_equality: /* infix_equality  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3570 "parser.tab.c"
        break;

    case YYSYMBOL_infix_inequality: /* infix_inequality  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3576 "parser.tab.c"
        break;

    case YYSYMBOL_constant: /* constant  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3582 "parser.tab.c"
        break;

    case YYSYMBOL_functor: /* functor  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3588 "parser.tab.c"
        break;

    case YYSYMBOL_defined_constant: /* defined_constant  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3594 "parser.tab.c"
        break;

    case YYSYMBOL_defined_functor: /* defined_functor  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3600 "parser.tab.c"
        break;

    case YYSYMBOL_system_constant: /* system_constant  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3606 "parser.tab.c"
        break;

    case YYSYMBOL_system_functor: /* system_functor  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3612 "parser.tab.c"
        break;

    case YYSYMBOL_def_or_sys_constant: /* def_or_sys_constant  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3618 "parser.tab.c"
        break;

    case YYSYMBOL_th1_defined_term: /* th1_defined_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3624 "parser.tab.c"
        break;

    case YYSYMBOL_distinct_object: /* distinct_object  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3630 "parser.tab.c"
        break;

    case YYSYMBOL_defined_term: /* defined_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3636 "parser.tab.c"
        break;

    case YYSYMBOL_upper_word: /* upper_word  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3642 "parser.tab.c"
        break;

    case YYSYMBOL_variable: /* variable  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3648 "parser.tab.c"
        break;

    case YYSYMBOL_source: /* source  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3654 "parser.tab.c"
        break;

    case YYSYMBOL_sources: /* sources  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3660 "parser.tab.c"
        break;

    case YYSYMBOL_dag_source: /* dag_source  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3666 "parser.tab.c"
        break;

    case YYSYMBOL_inference_record: /* inference_record  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3672 "parser.tab.c"
        break;

    case YYSYMBOL_inference_rule: /* inference_rule  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3678 "parser.tab.c"
        break;

    case YYSYMBOL_internal_source: /* internal_source  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3684 "parser.tab.c"
        break;

    case YYSYMBOL_intro_type: /* intro_type  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3690 "parser.tab.c"
        break;

    case YYSYMBOL_external_source: /* external_source  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3696 "parser.tab.c"
        break;

    case YYSYMBOL_file_source: /* file_source  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3702 "parser.tab.c"
        break;

    case YYSYMBOL_file_info: /* file_info  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3708 "parser.tab.c"
        break;

    case YYSYMBOL_theory: /* theory  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3714 "parser.tab.c"
        break;

    case YYSYMBOL_theory_name: /* theory_name  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3720 "parser.tab.c"
        break;

    case YYSYMBOL_creator_source: /* creator_source  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3726 "parser.tab.c"
        break;

    case YYSYMBOL_creator_name: /* creator_name  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3732 "parser.tab.c"
        break;

    case YYSYMBOL_parents: /* parents  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3738 "parser.tab.c"
        break;

    case YYSYMBOL_parent_list: /* parent_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3744 "parser.tab.c"
        break;

    case YYSYMBOL_comma_parent_info_list: /* comma_parent_info_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3750 "parser.tab.c"
        break;

    case YYSYMBOL_comma_parent_info: /* comma_parent_info  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3756 "parser.tab.c"
        break;

    case YYSYMBOL_parent_info: /* parent_info  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3762 "parser.tab.c"
        break;

    case YYSYMBOL_parent_details: /* parent_details  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3768 "parser.tab.c"
        break;

    case YYSYMBOL_optional_info: /* optional_info  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3774 "parser.tab.c"
        break;

    case YYSYMBOL_useful_info: /* useful_info  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3780 "parser.tab.c"
        break;

    case YYSYMBOL_include: /* include  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3786 "parser.tab.c"
        break;

    case YYSYMBOL_include_optionals: /* include_optionals  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3792 "parser.tab.c"
        break;

    case YYSYMBOL_formula_selection: /* formula_selection  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3798 "parser.tab.c"
        break;

    case YYSYMBOL_name_list: /* name_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3804 "parser.tab.c"
        break;

    case YYSYMBOL_space_name: /* space_name  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3810 "parser.tab.c"
        break;

    case YYSYMBOL_general_term: /* general_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3816 "parser.tab.c"
        break;

    case YYSYMBOL_general_data: /* general_data  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3822 "parser.tab.c"
        break;

    case YYSYMBOL_general_function: /* general_function  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3828 "parser.tab.c"
        break;

    case YYSYMBOL_formula_data: /* formula_data  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3834 "parser.tab.c"
        break;

    case YYSYMBOL_general_list: /* general_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3840 "parser.tab.c"
        break;

    case YYSYMBOL_general_terms: /* general_terms  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3846 "parser.tab.c"
        break;

    case YYSYMBOL_comma_general_term_list: /* comma_general_term_list  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3852 "parser.tab.c"
        break;

    case YYSYMBOL_comma_general_term: /* comma_general_term  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3858 "parser.tab.c"
        break;

    case YYSYMBOL_name: /* name  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3864 "parser.tab.c"
        break;

    case YYSYMBOL_lower_word: /* lower_word  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3870 "parser.tab.c"
        break;

    case YYSYMBOL_single_quoted: /* single_quoted  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3876 "parser.tab.c"
        break;

    case YYSYMBOL_back_quoted: /* back_quoted  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3882 "parser.tab.c"
        break;

    case YYSYMBOL_atomic_word: /* atomic_word  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3888 "parser.tab.c"
        break;

    case YYSYMBOL_dollar_word: /* dollar_word  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3894 "parser.tab.c"
        break;

    case YYSYMBOL_dollar_dollar_word: /* dollar_dollar_word  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3900 "parser.tab.c"
        break;

    case YYSYMBOL_atomic_defined_word: /* atomic_defined_word  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3906 "parser.tab.c"
        break;

    case YYSYMBOL_atomic_system_word: /* atomic_system_word  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3912 "parser.tab.c"
        break;

    case YYSYMBOL_integer: /* integer  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3918 "parser.tab.c"
        break;

    case YYSYMBOL_rational: /* rational  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3924 "parser.tab.c"
        break;

    case YYSYMBOL_real: /* real  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3930 "parser.tab.c"
        break;

    case YYSYMBOL_number: /* number  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3936 "parser.tab.c"
        break;

    case YYSYMBOL_file_name: /* file_name  */
#line 462 "parser.y"
            { if ((uintptr_t)((*yyvaluep).data) > TPTP_ENUM_MAX) lean_dec(((*yyvaluep).data)); }
#line 3942 "parser.tab.c"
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
#line 469 "parser.y"
            { context->result = (yyvsp[0].data); }
#line 4218 "parser.tab.c"
    break;

  case 3: /* tptp_file: tptp_input_list  */
#line 473 "parser.y"
                  { (yyval.data) = Tptp_mk_TptpFile_mk(lean_array_to_list((yyvsp[0].data))); }
#line 4224 "parser.tab.c"
    break;

  case 4: /* tptp_input_list: %empty  */
#line 477 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 4230 "parser.tab.c"
    break;

  case 5: /* tptp_input_list: tptp_input_list tptp_input  */
#line 478 "parser.y"
                               { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4236 "parser.tab.c"
    break;

  case 6: /* tptp_input: annotated_formula  */
#line 482 "parser.y"
                    { (yyval.data) = Tptp_mk_TptpInput_annotatedFormula((yyvsp[0].data)); }
#line 4242 "parser.tab.c"
    break;

  case 7: /* tptp_input: include  */
#line 483 "parser.y"
            { (yyval.data) = Tptp_mk_TptpInput_include((yyvsp[0].data)); }
#line 4248 "parser.tab.c"
    break;

  case 8: /* annotated_formula: thf_annotated  */
#line 487 "parser.y"
                { (yyval.data) = Tptp_mk_AnnotatedFormula_thfAnnotated((yyvsp[0].data)); }
#line 4254 "parser.tab.c"
    break;

  case 9: /* annotated_formula: tff_annotated  */
#line 488 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_tffAnnotated((yyvsp[0].data)); }
#line 4260 "parser.tab.c"
    break;

  case 10: /* annotated_formula: tcf_annotated  */
#line 489 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_tcfAnnotated((yyvsp[0].data)); }
#line 4266 "parser.tab.c"
    break;

  case 11: /* annotated_formula: fof_annotated  */
#line 490 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_fofAnnotated((yyvsp[0].data)); }
#line 4272 "parser.tab.c"
    break;

  case 12: /* annotated_formula: cnf_annotated  */
#line 491 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_cnfAnnotated((yyvsp[0].data)); }
#line 4278 "parser.tab.c"
    break;

  case 13: /* annotated_formula: tpi_annotated  */
#line 492 "parser.y"
                  { (yyval.data) = Tptp_mk_AnnotatedFormula_tpiAnnotated((yyvsp[0].data)); }
#line 4284 "parser.tab.c"
    break;

  case 14: /* tpi_annotated: "tpi(" name "," formula_role "," tpi_formula annotations ")."  */
#line 496 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TpiAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4290 "parser.tab.c"
    break;

  case 15: /* tpi_formula: fof_formula  */
#line 500 "parser.y"
              { (yyval.data) = Tptp_mk_TpiFormula_mk((yyvsp[0].data)); }
#line 4296 "parser.tab.c"
    break;

  case 16: /* thf_annotated: "thf(" name "," formula_role "," thf_formula annotations ")."  */
#line 504 "parser.y"
                                                                { (yyval.data) = Tptp_mk_ThfAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4302 "parser.tab.c"
    break;

  case 17: /* tff_annotated: "tff(" name "," formula_role "," tff_formula annotations ")."  */
#line 508 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TffAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4308 "parser.tab.c"
    break;

  case 18: /* tcf_annotated: "tcf(" name "," formula_role "," tcf_formula annotations ")."  */
#line 512 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TcfAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4314 "parser.tab.c"
    break;

  case 19: /* fof_annotated: "fof(" name "," formula_role "," fof_formula annotations ")."  */
#line 516 "parser.y"
                                                                { (yyval.data) = Tptp_mk_FofAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4320 "parser.tab.c"
    break;

  case 20: /* cnf_annotated: "cnf(" name "," formula_role "," cnf_formula annotations ")."  */
#line 520 "parser.y"
                                                                { (yyval.data) = Tptp_mk_CnfAnnotated_mk((yyvsp[-6].data), (yyvsp[-4].data), (yyvsp[-2].data), (yyvsp[-1].data)); }
#line 4326 "parser.tab.c"
    break;

  case 21: /* annotations: "," source optional_info  */
#line 524 "parser.y"
                           { (yyval.data) = Tptp_mk_Annotations_sourceOptionalInfo((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4332 "parser.tab.c"
    break;

  case 22: /* annotations: %empty  */
#line 525 "parser.y"
           { (yyval.data) = Tptp_mk_Annotations_nothing; }
#line 4338 "parser.tab.c"
    break;

  case 23: /* formula_role: lower_word  */
#line 529 "parser.y"
             { (yyval.data) = Tptp_mk_FormulaRole_lowerWord((yyvsp[0].data)); }
#line 4344 "parser.tab.c"
    break;

  case 24: /* formula_role: lower_word "-" general_term  */
#line 530 "parser.y"
                                { (yyval.data) = Tptp_mk_FormulaRole_lowerWordGeneralTerm((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4350 "parser.tab.c"
    break;

  case 25: /* thf_formula: thf_logic_formula  */
#line 534 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfFormula_thfLogicFormula((yyvsp[0].data)); }
#line 4356 "parser.tab.c"
    break;

  case 26: /* thf_formula: thf_atom_typing  */
#line 535 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfFormula_thfAtomTyping((yyvsp[0].data)); }
#line 4362 "parser.tab.c"
    break;

  case 27: /* thf_formula: thf_subtype  */
#line 536 "parser.y"
                { (yyval.data) = Tptp_mk_ThfFormula_thfSubtype((yyvsp[0].data)); }
#line 4368 "parser.tab.c"
    break;

  case 28: /* thf_logic_formula: thf_unitary_formula  */
#line 540 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfLogicFormula_thfUnitaryFormula((yyvsp[0].data)); }
#line 4374 "parser.tab.c"
    break;

  case 29: /* thf_logic_formula: thf_unary_formula  */
#line 541 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfLogicFormula_thfUnaryFormula((yyvsp[0].data)); }
#line 4380 "parser.tab.c"
    break;

  case 30: /* thf_logic_formula: thf_binary_formula  */
#line 542 "parser.y"
                       { (yyval.data) = Tptp_mk_ThfLogicFormula_thfBinaryFormula((yyvsp[0].data)); }
#line 4386 "parser.tab.c"
    break;

  case 31: /* thf_logic_formula: thf_defined_infix  */
#line 543 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfLogicFormula_thfDefinedInfix((yyvsp[0].data)); }
#line 4392 "parser.tab.c"
    break;

  case 32: /* thf_logic_formula: thf_definition  */
#line 544 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfLogicFormula_thfDefinition((yyvsp[0].data)); }
#line 4398 "parser.tab.c"
    break;

  case 33: /* thf_logic_formula: thf_sequent  */
#line 545 "parser.y"
                { (yyval.data) = Tptp_mk_ThfLogicFormula_thfSequent((yyvsp[0].data)); }
#line 4404 "parser.tab.c"
    break;

  case 34: /* thf_binary_formula: thf_binary_nonassoc  */
#line 549 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfBinaryFormula_thfBinaryNonassoc((yyvsp[0].data)); }
#line 4410 "parser.tab.c"
    break;

  case 35: /* thf_binary_formula: thf_binary_assoc  */
#line 550 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfBinaryFormula_thfBinaryAssoc((yyvsp[0].data)); }
#line 4416 "parser.tab.c"
    break;

  case 36: /* thf_binary_formula: thf_binary_type  */
#line 551 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfBinaryFormula_thfBinaryType((yyvsp[0].data)); }
#line 4422 "parser.tab.c"
    break;

  case 37: /* thf_binary_nonassoc: thf_unit_formula nonassoc_connective thf_unit_formula  */
#line 555 "parser.y"
                                                        { (yyval.data) = Tptp_mk_ThfBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4428 "parser.tab.c"
    break;

  case 38: /* thf_binary_nonassoc: thf_apply_formula nonassoc_connective thf_unit_formula  */
#line 558 "parser.y"
                                                           { (yyval.data) = Tptp_mk_ThfBinaryNonassoc_mk(thf_apply_unit((yyvsp[-2].data)), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4434 "parser.tab.c"
    break;

  case 39: /* thf_binary_nonassoc: thf_unit_formula nonassoc_connective thf_apply_formula  */
#line 559 "parser.y"
                                                           { (yyval.data) = Tptp_mk_ThfBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), thf_apply_unit((yyvsp[0].data))); }
#line 4440 "parser.tab.c"
    break;

  case 40: /* thf_binary_nonassoc: thf_apply_formula nonassoc_connective thf_apply_formula  */
#line 560 "parser.y"
                                                            { (yyval.data) = Tptp_mk_ThfBinaryNonassoc_mk(thf_apply_unit((yyvsp[-2].data)), (yyvsp[-1].data), thf_apply_unit((yyvsp[0].data))); }
#line 4446 "parser.tab.c"
    break;

  case 41: /* thf_binary_assoc: thf_or_formula  */
#line 564 "parser.y"
                 { (yyval.data) = Tptp_mk_ThfBinaryAssoc_thfOrFormula((yyvsp[0].data)); }
#line 4452 "parser.tab.c"
    break;

  case 42: /* thf_binary_assoc: thf_and_formula  */
#line 565 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfBinaryAssoc_thfAndFormula((yyvsp[0].data)); }
#line 4458 "parser.tab.c"
    break;

  case 43: /* thf_binary_assoc: thf_apply_formula  */
#line 566 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfBinaryAssoc_thfApplyFormula((yyvsp[0].data)); }
#line 4464 "parser.tab.c"
    break;

  case 44: /* thf_or_formula: thf_unit_formula "|" thf_unit_formula  */
#line 570 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfOrFormula_thfUnitFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4470 "parser.tab.c"
    break;

  case 45: /* thf_or_formula: thf_or_formula "|" thf_unit_formula  */
#line 571 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfOrFormula_thfOrFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4476 "parser.tab.c"
    break;

  case 46: /* thf_and_formula: thf_unit_formula "&" thf_unit_formula  */
#line 575 "parser.y"
                                        { (yyval.data) = Tptp_mk_ThfAndFormula_thfUnitFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4482 "parser.tab.c"
    break;

  case 47: /* thf_and_formula: thf_and_formula "&" thf_unit_formula  */
#line 576 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfAndFormula_thfAndFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4488 "parser.tab.c"
    break;

  case 48: /* thf_apply_formula: infix_equality "@" thf_unit_formula  */
#line 582 "parser.y"
                                      {
    lean_object *head = Tptp_mk_ThfUnitFormula_thfUnitaryFormula(
      Tptp_mk_ThfUnitaryFormula_thfAtomicFormula(
        Tptp_mk_ThfAtomicFormula_thfDefinedAtomic(
          Tptp_mk_ThfDefinedAtomic_thfConnTerm(
            Tptp_mk_ThfConnTerm_infixEquality((yyvsp[-2].data))))));
    (yyval.data) = Tptp_mk_ThfApplyFormula_thfUnitFormulaThfUnitFormula(head, (yyvsp[0].data));
  }
#line 4501 "parser.tab.c"
    break;

  case 49: /* thf_apply_formula: unary_connective "@" thf_unit_formula  */
#line 590 "parser.y"
                                          {
    (yyval.data) = Tptp_mk_ThfApplyFormula_thfUnitFormulaThfUnitFormula(thf_negation_unit((yyvsp[-2].data)), (yyvsp[0].data));
  }
#line 4509 "parser.tab.c"
    break;

  case 50: /* thf_apply_formula: thf_unit_formula "@" unary_connective "@" thf_unit_formula  */
#line 593 "parser.y"
                                                               {
    lean_object *applied = Tptp_mk_ThfApplyFormula_thfUnitFormulaThfUnitFormula((yyvsp[-4].data), thf_negation_unit((yyvsp[-2].data)));
    (yyval.data) = Tptp_mk_ThfApplyFormula_thfApplyFormulaThfUnitFormula(applied, (yyvsp[0].data));
  }
#line 4518 "parser.tab.c"
    break;

  case 51: /* thf_apply_formula: thf_apply_formula "@" unary_connective "@" thf_unit_formula  */
#line 597 "parser.y"
                                                                {
    lean_object *applied = Tptp_mk_ThfApplyFormula_thfApplyFormulaThfUnitFormula((yyvsp[-4].data), thf_negation_unit((yyvsp[-2].data)));
    (yyval.data) = Tptp_mk_ThfApplyFormula_thfApplyFormulaThfUnitFormula(applied, (yyvsp[0].data));
  }
#line 4527 "parser.tab.c"
    break;

  case 52: /* thf_apply_formula: thf_unit_formula "@" thf_unit_formula  */
#line 601 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfApplyFormula_thfUnitFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4533 "parser.tab.c"
    break;

  case 53: /* thf_apply_formula: thf_apply_formula "@" thf_unit_formula  */
#line 602 "parser.y"
                                           { (yyval.data) = Tptp_mk_ThfApplyFormula_thfApplyFormulaThfUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4539 "parser.tab.c"
    break;

  case 54: /* thf_unit_formula: thf_unitary_formula  */
#line 606 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitFormula_thfUnitaryFormula((yyvsp[0].data)); }
#line 4545 "parser.tab.c"
    break;

  case 55: /* thf_unit_formula: thf_unary_formula  */
#line 607 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitFormula_thfUnaryFormula((yyvsp[0].data)); }
#line 4551 "parser.tab.c"
    break;

  case 56: /* thf_unit_formula: thf_defined_infix  */
#line 608 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitFormula_thfDefinedInfix((yyvsp[0].data)); }
#line 4557 "parser.tab.c"
    break;

  case 57: /* thf_preunit_formula: thf_defined_infix  */
#line 613 "parser.y"
                    {
    (yyval.data) = Tptp_mk_ThfPreunitFormula_thfUnitaryFormula(
      Tptp_mk_ThfUnitaryFormula_thfLogicFormula(
        Tptp_mk_ThfLogicFormula_thfDefinedInfix((yyvsp[0].data))));
  }
#line 4567 "parser.tab.c"
    break;

  case 58: /* thf_preunit_formula: thf_infix_unary  */
#line 618 "parser.y"
                    {
    (yyval.data) = Tptp_mk_ThfPreunitFormula_thfUnitaryFormula(
      Tptp_mk_ThfUnitaryFormula_thfLogicFormula(
        Tptp_mk_ThfLogicFormula_thfUnaryFormula(
          Tptp_mk_ThfUnaryFormula_thfInfixUnary((yyvsp[0].data)))));
  }
#line 4578 "parser.tab.c"
    break;

  case 59: /* thf_preunit_formula: thf_unitary_formula  */
#line 624 "parser.y"
                        { (yyval.data) = Tptp_mk_ThfPreunitFormula_thfUnitaryFormula((yyvsp[0].data)); }
#line 4584 "parser.tab.c"
    break;

  case 60: /* thf_preunit_formula: thf_prefix_unary  */
#line 625 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfPreunitFormula_thfPrefixUnary((yyvsp[0].data)); }
#line 4590 "parser.tab.c"
    break;

  case 61: /* thf_unitary_formula: thf_quantified_formula  */
#line 629 "parser.y"
                         { (yyval.data) = Tptp_mk_ThfUnitaryFormula_thfQuantifiedFormula((yyvsp[0].data)); }
#line 4596 "parser.tab.c"
    break;

  case 62: /* thf_unitary_formula: thf_atomic_formula  */
#line 630 "parser.y"
                       { (yyval.data) = Tptp_mk_ThfUnitaryFormula_thfAtomicFormula((yyvsp[0].data)); }
#line 4602 "parser.tab.c"
    break;

  case 63: /* thf_unitary_formula: variable  */
#line 631 "parser.y"
             { (yyval.data) = Tptp_mk_ThfUnitaryFormula_variable((yyvsp[0].data)); }
#line 4608 "parser.tab.c"
    break;

  case 64: /* thf_unitary_formula: "(" thf_logic_formula ")"  */
#line 632 "parser.y"
                              { (yyval.data) = Tptp_mk_ThfUnitaryFormula_thfLogicFormula((yyvsp[-1].data)); }
#line 4614 "parser.tab.c"
    break;

  case 65: /* thf_quantified_formula: thf_quantification thf_unit_formula  */
#line 636 "parser.y"
                                      { (yyval.data) = Tptp_mk_ThfQuantifiedFormula_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4620 "parser.tab.c"
    break;

  case 66: /* thf_quantified_formula: thf_quantification thf_apply_formula  */
#line 640 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfQuantifiedFormula_mk((yyvsp[-1].data), thf_apply_unit((yyvsp[0].data))); }
#line 4626 "parser.tab.c"
    break;

  case 67: /* thf_quantification: thf_quantifier "[" thf_variable_list "]" ":"  */
#line 644 "parser.y"
                                               { (yyval.data) = Tptp_mk_ThfQuantification_mk((yyvsp[-4].data), (yyvsp[-2].data)); }
#line 4632 "parser.tab.c"
    break;

  case 68: /* thf_variable_list: thf_typed_variable  */
#line 648 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfVariableList_thfTypedVariable((yyvsp[0].data)); }
#line 4638 "parser.tab.c"
    break;

  case 69: /* thf_variable_list: thf_typed_variable "," thf_variable_list  */
#line 649 "parser.y"
                                             { (yyval.data) = Tptp_mk_ThfVariableList_thfTypedVariableThfVariableList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4644 "parser.tab.c"
    break;

  case 70: /* thf_typed_variable: variable ":" thf_top_level_type  */
#line 653 "parser.y"
                                  { (yyval.data) = Tptp_mk_ThfTypedVariable_mk((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4650 "parser.tab.c"
    break;

  case 71: /* thf_unary_formula: thf_prefix_unary  */
#line 657 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfUnaryFormula_thfPrefixUnary((yyvsp[0].data)); }
#line 4656 "parser.tab.c"
    break;

  case 72: /* thf_unary_formula: thf_infix_unary  */
#line 658 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfUnaryFormula_thfInfixUnary((yyvsp[0].data)); }
#line 4662 "parser.tab.c"
    break;

  case 73: /* thf_prefix_unary: thf_unary_connective thf_preunit_formula  */
#line 662 "parser.y"
                                           { (yyval.data) = Tptp_mk_ThfPrefixUnary_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4668 "parser.tab.c"
    break;

  case 74: /* thf_infix_unary: thf_unitary_term infix_inequality thf_unitary_term  */
#line 666 "parser.y"
                                                     { (yyval.data) = Tptp_mk_ThfInfixUnary_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4674 "parser.tab.c"
    break;

  case 75: /* thf_atomic_formula: thf_plain_atomic  */
#line 670 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfPlainAtomic((yyvsp[0].data)); }
#line 4680 "parser.tab.c"
    break;

  case 76: /* thf_atomic_formula: thf_defined_atomic  */
#line 671 "parser.y"
                       { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfDefinedAtomic((yyvsp[0].data)); }
#line 4686 "parser.tab.c"
    break;

  case 77: /* thf_atomic_formula: thf_system_atomic  */
#line 672 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfSystemAtomic((yyvsp[0].data)); }
#line 4692 "parser.tab.c"
    break;

  case 78: /* thf_atomic_formula: thf_fof_function  */
#line 673 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfAtomicFormula_thfFofFunction((yyvsp[0].data)); }
#line 4698 "parser.tab.c"
    break;

  case 79: /* thf_plain_atomic: constant  */
#line 677 "parser.y"
           { (yyval.data) = Tptp_mk_ThfPlainAtomic_constant((yyvsp[0].data)); }
#line 4704 "parser.tab.c"
    break;

  case 80: /* thf_plain_atomic: thf_tuple  */
#line 678 "parser.y"
              { (yyval.data) = Tptp_mk_ThfPlainAtomic_thfTuple((yyvsp[0].data)); }
#line 4710 "parser.tab.c"
    break;

  case 81: /* thf_defined_atomic: defined_constant  */
#line 682 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfDefinedAtomic_definedConstant((yyvsp[0].data)); }
#line 4716 "parser.tab.c"
    break;

  case 82: /* thf_defined_atomic: thf_defined_term  */
#line 683 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfDefinedAtomic_thfDefinedTerm((yyvsp[0].data)); }
#line 4722 "parser.tab.c"
    break;

  case 83: /* thf_defined_atomic: "(" thf_conn_term ")"  */
#line 684 "parser.y"
                          { (yyval.data) = Tptp_mk_ThfDefinedAtomic_thfConnTerm((yyvsp[-1].data)); }
#line 4728 "parser.tab.c"
    break;

  case 84: /* thf_defined_atomic: nhf_long_connective  */
#line 685 "parser.y"
                        { (yyval.data) = Tptp_mk_ThfDefinedAtomic_nhfLongConnective((yyvsp[0].data)); }
#line 4734 "parser.tab.c"
    break;

  case 85: /* thf_defined_atomic: thf_let  */
#line 686 "parser.y"
            { (yyval.data) = Tptp_mk_ThfDefinedAtomic_thfLet((yyvsp[0].data)); }
#line 4740 "parser.tab.c"
    break;

  case 86: /* thf_defined_term: defined_term  */
#line 690 "parser.y"
               { (yyval.data) = Tptp_mk_ThfDefinedTerm_definedTerm((yyvsp[0].data)); }
#line 4746 "parser.tab.c"
    break;

  case 87: /* thf_defined_term: th1_defined_term  */
#line 691 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfDefinedTerm_th1DefinedTerm((yyvsp[0].data)); }
#line 4752 "parser.tab.c"
    break;

  case 88: /* thf_defined_infix: thf_unitary_term defined_infix_pred thf_unitary_term  */
#line 695 "parser.y"
                                                       { (yyval.data) = Tptp_mk_ThfDefinedInfix_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4758 "parser.tab.c"
    break;

  case 89: /* thf_system_atomic: system_constant  */
#line 699 "parser.y"
                  { (yyval.data) = Tptp_mk_ThfSystemAtomic_mk((yyvsp[0].data)); }
#line 4764 "parser.tab.c"
    break;

  case 90: /* thf_let: "$let(" thf_let_types "," thf_let_defns "," thf_logic_formula ")"  */
#line 703 "parser.y"
                                                                    { (yyval.data) = Tptp_mk_ThfLet_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4770 "parser.tab.c"
    break;

  case 91: /* thf_let_types: thf_atom_typing  */
#line 707 "parser.y"
                  { (yyval.data) = Tptp_mk_ThfLetTypes_thfAtomTyping((yyvsp[0].data)); }
#line 4776 "parser.tab.c"
    break;

  case 92: /* thf_let_types: "[" thf_atom_typing_list "]"  */
#line 708 "parser.y"
                                 { (yyval.data) = Tptp_mk_ThfLetTypes_thfAtomTypingList((yyvsp[-1].data)); }
#line 4782 "parser.tab.c"
    break;

  case 93: /* thf_atom_typing_list: thf_atom_typing  */
#line 712 "parser.y"
                  { (yyval.data) = Tptp_mk_ThfAtomTypingList_thfAtomTyping((yyvsp[0].data)); }
#line 4788 "parser.tab.c"
    break;

  case 94: /* thf_atom_typing_list: thf_atom_typing "," thf_atom_typing_list  */
#line 713 "parser.y"
                                             { (yyval.data) = Tptp_mk_ThfAtomTypingList_thfAtomTypingThfAtomTypingList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4794 "parser.tab.c"
    break;

  case 95: /* thf_let_defns: thf_let_defn  */
#line 717 "parser.y"
               { (yyval.data) = Tptp_mk_ThfLetDefns_thfLetDefn((yyvsp[0].data)); }
#line 4800 "parser.tab.c"
    break;

  case 96: /* thf_let_defns: "[" thf_let_defn_list "]"  */
#line 718 "parser.y"
                              { (yyval.data) = Tptp_mk_ThfLetDefns_thfLetDefnList((yyvsp[-1].data)); }
#line 4806 "parser.tab.c"
    break;

  case 97: /* thf_let_defn: thf_logic_formula assignment thf_logic_formula  */
#line 722 "parser.y"
                                                 { (yyval.data) = Tptp_mk_ThfLetDefn_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 4812 "parser.tab.c"
    break;

  case 98: /* thf_let_defn_list: thf_let_defn  */
#line 726 "parser.y"
               { (yyval.data) = Tptp_mk_ThfLetDefnList_thfLetDefn((yyvsp[0].data)); }
#line 4818 "parser.tab.c"
    break;

  case 99: /* thf_let_defn_list: thf_let_defn "," thf_let_defn_list  */
#line 727 "parser.y"
                                       { (yyval.data) = Tptp_mk_ThfLetDefnList_thfLetDefnThfLetDefnList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4824 "parser.tab.c"
    break;

  case 100: /* thf_unitary_term: thf_atomic_formula  */
#line 731 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfUnitaryTerm_thfAtomicFormula((yyvsp[0].data)); }
#line 4830 "parser.tab.c"
    break;

  case 101: /* thf_unitary_term: variable  */
#line 732 "parser.y"
             { (yyval.data) = Tptp_mk_ThfUnitaryTerm_variable((yyvsp[0].data)); }
#line 4836 "parser.tab.c"
    break;

  case 102: /* thf_unitary_term: "(" thf_logic_formula ")"  */
#line 733 "parser.y"
                              { (yyval.data) = Tptp_mk_ThfUnitaryTerm_thfLogicFormula((yyvsp[-1].data)); }
#line 4842 "parser.tab.c"
    break;

  case 103: /* thf_conn_term: nonassoc_connective  */
#line 737 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfConnTerm_nonassocConnective((yyvsp[0].data)); }
#line 4848 "parser.tab.c"
    break;

  case 104: /* thf_conn_term: assoc_connective  */
#line 738 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfConnTerm_assocConnective((yyvsp[0].data)); }
#line 4854 "parser.tab.c"
    break;

  case 105: /* thf_conn_term: infix_equality  */
#line 739 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfConnTerm_infixEquality((yyvsp[0].data)); }
#line 4860 "parser.tab.c"
    break;

  case 106: /* thf_conn_term: infix_inequality  */
#line 740 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfConnTerm_infixInequality((yyvsp[0].data)); }
#line 4866 "parser.tab.c"
    break;

  case 107: /* thf_conn_term: thf_unary_connective  */
#line 741 "parser.y"
                         { (yyval.data) = Tptp_mk_ThfConnTerm_thfUnaryConnective((yyvsp[0].data)); }
#line 4872 "parser.tab.c"
    break;

  case 108: /* thf_tuple: "[]"  */
#line 745 "parser.y"
       { (yyval.data) = Tptp_mk_ThfTuple_empty; }
#line 4878 "parser.tab.c"
    break;

  case 109: /* thf_tuple: "[" thf_formula_list "]"  */
#line 746 "parser.y"
                             { (yyval.data) = Tptp_mk_ThfTuple_thfFormulaList((yyvsp[-1].data)); }
#line 4884 "parser.tab.c"
    break;

  case 110: /* thf_fof_function: functor "(" thf_arguments ")"  */
#line 750 "parser.y"
                                { (yyval.data) = Tptp_mk_ThfFofFunction_functorThfArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4890 "parser.tab.c"
    break;

  case 111: /* thf_fof_function: defined_functor "(" thf_arguments ")"  */
#line 751 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfFofFunction_definedFunctorThfArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4896 "parser.tab.c"
    break;

  case 112: /* thf_fof_function: system_functor "(" thf_arguments ")"  */
#line 752 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfFofFunction_systemFunctorThfArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 4902 "parser.tab.c"
    break;

  case 113: /* thf_arguments: thf_formula_list  */
#line 756 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfArguments_mk((yyvsp[0].data)); }
#line 4908 "parser.tab.c"
    break;

  case 114: /* thf_formula_list: thf_logic_formula comma_thf_logic_formula_list  */
#line 760 "parser.y"
                                                 { (yyval.data) = Tptp_mk_ThfFormulaList_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 4914 "parser.tab.c"
    break;

  case 115: /* comma_thf_logic_formula_list: %empty  */
#line 764 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 4920 "parser.tab.c"
    break;

  case 116: /* comma_thf_logic_formula_list: comma_thf_logic_formula_list comma_thf_logic_formula  */
#line 765 "parser.y"
                                                         { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 4926 "parser.tab.c"
    break;

  case 117: /* comma_thf_logic_formula: "," thf_logic_formula  */
#line 769 "parser.y"
                        { (yyval.data) = Tptp_mk_CommaThfLogicFormula_mk((yyvsp[0].data)); }
#line 4932 "parser.tab.c"
    break;

  case 118: /* thf_atom_typing: untyped_atom ":" thf_top_level_type  */
#line 773 "parser.y"
                                      { (yyval.data) = Tptp_mk_ThfAtomTyping_untypedAtomThfTopLevelType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4938 "parser.tab.c"
    break;

  case 119: /* thf_atom_typing: "(" thf_atom_typing ")"  */
#line 774 "parser.y"
                            { (yyval.data) = Tptp_mk_ThfAtomTyping_thfAtomTyping((yyvsp[-1].data)); }
#line 4944 "parser.tab.c"
    break;

  case 120: /* thf_top_level_type: thf_unitary_type  */
#line 778 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfTopLevelType_thfUnitaryType((yyvsp[0].data)); }
#line 4950 "parser.tab.c"
    break;

  case 121: /* thf_top_level_type: thf_mapping_type  */
#line 779 "parser.y"
                     { (yyval.data) = Tptp_mk_ThfTopLevelType_thfMappingType((yyvsp[0].data)); }
#line 4956 "parser.tab.c"
    break;

  case 122: /* thf_top_level_type: thf_apply_type  */
#line 780 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfTopLevelType_thfApplyType((yyvsp[0].data)); }
#line 4962 "parser.tab.c"
    break;

  case 123: /* thf_unitary_type: thf_unitary_formula  */
#line 784 "parser.y"
                      { (yyval.data) = Tptp_mk_ThfUnitaryType_mk((yyvsp[0].data)); }
#line 4968 "parser.tab.c"
    break;

  case 124: /* thf_apply_type: thf_apply_formula  */
#line 788 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfApplyType_mk((yyvsp[0].data)); }
#line 4974 "parser.tab.c"
    break;

  case 125: /* thf_binary_type: thf_mapping_type  */
#line 792 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfBinaryType_thfMappingType((yyvsp[0].data)); }
#line 4980 "parser.tab.c"
    break;

  case 126: /* thf_binary_type: thf_xprod_type  */
#line 793 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfBinaryType_thfXprodType((yyvsp[0].data)); }
#line 4986 "parser.tab.c"
    break;

  case 127: /* thf_binary_type: thf_union_type  */
#line 794 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfBinaryType_thfUnionType((yyvsp[0].data)); }
#line 4992 "parser.tab.c"
    break;

  case 128: /* thf_mapping_type: thf_unitary_type ">" thf_unitary_type  */
#line 798 "parser.y"
                                          { (yyval.data) = Tptp_mk_ThfMappingType_thfUnitaryTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 4998 "parser.tab.c"
    break;

  case 129: /* thf_mapping_type: thf_unitary_type ">" thf_mapping_type  */
#line 799 "parser.y"
                                            { (yyval.data) = Tptp_mk_ThfMappingType_thfUnitaryTypeThfMappingType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5004 "parser.tab.c"
    break;

  case 130: /* thf_xprod_type: thf_unitary_type "*" thf_unitary_type  */
#line 803 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfXprodType_thfUnitaryTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5010 "parser.tab.c"
    break;

  case 131: /* thf_xprod_type: thf_xprod_type "*" thf_unitary_type  */
#line 804 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfXprodType_thfXprodTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5016 "parser.tab.c"
    break;

  case 132: /* thf_union_type: thf_unitary_type "+" thf_unitary_type  */
#line 808 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfUnionType_thfUnitaryTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5022 "parser.tab.c"
    break;

  case 133: /* thf_union_type: thf_union_type "+" thf_unitary_type  */
#line 809 "parser.y"
                                         { (yyval.data) = Tptp_mk_ThfUnionType_thfUnionTypeThfUnitaryType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5028 "parser.tab.c"
    break;

  case 134: /* thf_subtype: untyped_atom subtype_sign atom  */
#line 813 "parser.y"
                                 { (yyval.data) = Tptp_mk_ThfSubtype_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5034 "parser.tab.c"
    break;

  case 135: /* thf_definition: thf_atomic_formula identical thf_logic_formula  */
#line 817 "parser.y"
                                                 { (yyval.data) = Tptp_mk_ThfDefinition_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5040 "parser.tab.c"
    break;

  case 136: /* thf_sequent: thf_tuple gentzen_arrow thf_tuple  */
#line 821 "parser.y"
                                    { (yyval.data) = Tptp_mk_ThfSequent_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5046 "parser.tab.c"
    break;

  case 137: /* tff_formula: tff_logic_formula  */
#line 825 "parser.y"
                    { (yyval.data) = Tptp_mk_TffFormula_tffLogicFormula((yyvsp[0].data)); }
#line 5052 "parser.tab.c"
    break;

  case 138: /* tff_formula: tff_atom_typing  */
#line 826 "parser.y"
                    { (yyval.data) = Tptp_mk_TffFormula_tffAtomTyping((yyvsp[0].data)); }
#line 5058 "parser.tab.c"
    break;

  case 139: /* tff_formula: tff_subtype  */
#line 827 "parser.y"
                { (yyval.data) = Tptp_mk_TffFormula_tffSubtype((yyvsp[0].data)); }
#line 5064 "parser.tab.c"
    break;

  case 140: /* tff_logic_formula: tff_unitary_formula  */
#line 831 "parser.y"
                      { (yyval.data) = Tptp_mk_TffLogicFormula_tffUnitaryFormula((yyvsp[0].data)); }
#line 5070 "parser.tab.c"
    break;

  case 141: /* tff_logic_formula: tff_unary_formula  */
#line 832 "parser.y"
                      { (yyval.data) = Tptp_mk_TffLogicFormula_tffUnaryFormula((yyvsp[0].data)); }
#line 5076 "parser.tab.c"
    break;

  case 142: /* tff_logic_formula: tff_binary_formula  */
#line 833 "parser.y"
                       { (yyval.data) = Tptp_mk_TffLogicFormula_tffBinaryFormula((yyvsp[0].data)); }
#line 5082 "parser.tab.c"
    break;

  case 143: /* tff_logic_formula: tff_defined_infix  */
#line 834 "parser.y"
                      { (yyval.data) = Tptp_mk_TffLogicFormula_tffDefinedInfix((yyvsp[0].data)); }
#line 5088 "parser.tab.c"
    break;

  case 144: /* tff_logic_formula: txf_definition  */
#line 835 "parser.y"
                   { (yyval.data) = Tptp_mk_TffLogicFormula_txfDefinition((yyvsp[0].data)); }
#line 5094 "parser.tab.c"
    break;

  case 145: /* tff_logic_formula: txf_sequent  */
#line 836 "parser.y"
                { (yyval.data) = Tptp_mk_TffLogicFormula_txfSequent((yyvsp[0].data)); }
#line 5100 "parser.tab.c"
    break;

  case 146: /* tff_binary_formula: tff_binary_nonassoc  */
#line 840 "parser.y"
                      { (yyval.data) = Tptp_mk_TffBinaryFormula_tffBinaryNonassoc((yyvsp[0].data)); }
#line 5106 "parser.tab.c"
    break;

  case 147: /* tff_binary_formula: tff_binary_assoc  */
#line 841 "parser.y"
                     { (yyval.data) = Tptp_mk_TffBinaryFormula_tffBinaryAssoc((yyvsp[0].data)); }
#line 5112 "parser.tab.c"
    break;

  case 148: /* tff_binary_nonassoc: tff_unit_formula nonassoc_connective tff_unit_formula  */
#line 845 "parser.y"
                                                        { (yyval.data) = Tptp_mk_TffBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5118 "parser.tab.c"
    break;

  case 149: /* tff_binary_assoc: tff_or_formula  */
#line 849 "parser.y"
                 { (yyval.data) = Tptp_mk_TffBinaryAssoc_tffOrFormula((yyvsp[0].data)); }
#line 5124 "parser.tab.c"
    break;

  case 150: /* tff_binary_assoc: tff_and_formula  */
#line 850 "parser.y"
                    { (yyval.data) = Tptp_mk_TffBinaryAssoc_tffAndFormula((yyvsp[0].data)); }
#line 5130 "parser.tab.c"
    break;

  case 151: /* tff_or_formula: tff_unit_formula "|" tff_unit_formula  */
#line 854 "parser.y"
                                          { (yyval.data) = Tptp_mk_TffOrFormula_tffUnitFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5136 "parser.tab.c"
    break;

  case 152: /* tff_or_formula: tff_or_formula "|" tff_unit_formula  */
#line 855 "parser.y"
                                          { (yyval.data) = Tptp_mk_TffOrFormula_tffOrFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5142 "parser.tab.c"
    break;

  case 153: /* tff_and_formula: tff_unit_formula "&" tff_unit_formula  */
#line 859 "parser.y"
                                        { (yyval.data) = Tptp_mk_TffAndFormula_tffUnitFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5148 "parser.tab.c"
    break;

  case 154: /* tff_and_formula: tff_and_formula "&" tff_unit_formula  */
#line 860 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffAndFormula_tffAndFormulaTffUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5154 "parser.tab.c"
    break;

  case 155: /* tff_unit_formula: tff_unitary_formula  */
#line 864 "parser.y"
                      { (yyval.data) = Tptp_mk_TffUnitFormula_tffUnitaryFormula((yyvsp[0].data)); }
#line 5160 "parser.tab.c"
    break;

  case 156: /* tff_unit_formula: tff_unary_formula  */
#line 865 "parser.y"
                      { (yyval.data) = Tptp_mk_TffUnitFormula_tffUnaryFormula((yyvsp[0].data)); }
#line 5166 "parser.tab.c"
    break;

  case 157: /* tff_unit_formula: tff_defined_infix  */
#line 866 "parser.y"
                      { (yyval.data) = Tptp_mk_TffUnitFormula_tffDefinedInfix((yyvsp[0].data)); }
#line 5172 "parser.tab.c"
    break;

  case 158: /* tff_preunit_formula: tff_defined_infix  */
#line 871 "parser.y"
                    {
    (yyval.data) = Tptp_mk_TffPreunitFormula_tffUnitaryFormula(
      Tptp_mk_TffUnitaryFormula_tffLogicFormula(
        Tptp_mk_TffLogicFormula_tffDefinedInfix((yyvsp[0].data))));
  }
#line 5182 "parser.tab.c"
    break;

  case 159: /* tff_preunit_formula: tff_infix_unary  */
#line 876 "parser.y"
                    {
    (yyval.data) = Tptp_mk_TffPreunitFormula_tffUnitaryFormula(
      Tptp_mk_TffUnitaryFormula_tffLogicFormula(
        Tptp_mk_TffLogicFormula_tffUnaryFormula(
          Tptp_mk_TffUnaryFormula_tffInfixUnary((yyvsp[0].data)))));
  }
#line 5193 "parser.tab.c"
    break;

  case 160: /* tff_preunit_formula: tff_unitary_formula  */
#line 882 "parser.y"
                        { (yyval.data) = Tptp_mk_TffPreunitFormula_tffUnitaryFormula((yyvsp[0].data)); }
#line 5199 "parser.tab.c"
    break;

  case 161: /* tff_preunit_formula: tff_prefix_unary  */
#line 883 "parser.y"
                     { (yyval.data) = Tptp_mk_TffPreunitFormula_tffPrefixUnary((yyvsp[0].data)); }
#line 5205 "parser.tab.c"
    break;

  case 162: /* tff_unitary_formula: tff_quantified_formula  */
#line 887 "parser.y"
                         { (yyval.data) = Tptp_mk_TffUnitaryFormula_tffQuantifiedFormula((yyvsp[0].data)); }
#line 5211 "parser.tab.c"
    break;

  case 163: /* tff_unitary_formula: tff_atomic_formula  */
#line 888 "parser.y"
                       { (yyval.data) = Tptp_mk_TffUnitaryFormula_tffAtomicFormula((yyvsp[0].data)); }
#line 5217 "parser.tab.c"
    break;

  case 164: /* tff_unitary_formula: txf_unitary_formula  */
#line 889 "parser.y"
                        { (yyval.data) = Tptp_mk_TffUnitaryFormula_txfUnitaryFormula((yyvsp[0].data)); }
#line 5223 "parser.tab.c"
    break;

  case 165: /* tff_unitary_formula: "(" tff_logic_formula ")"  */
#line 890 "parser.y"
                              { (yyval.data) = Tptp_mk_TffUnitaryFormula_tffLogicFormula((yyvsp[-1].data)); }
#line 5229 "parser.tab.c"
    break;

  case 166: /* txf_unitary_formula: variable  */
#line 894 "parser.y"
           { (yyval.data) = Tptp_mk_TxfUnitaryFormula_mk((yyvsp[0].data)); }
#line 5235 "parser.tab.c"
    break;

  case 167: /* tff_quantified_formula: tff_quantifier "[" tff_variable_list "]" ":" tff_unit_formula  */
#line 898 "parser.y"
                                                                { (yyval.data) = Tptp_mk_TffQuantifiedFormula_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[0].data)); }
#line 5241 "parser.tab.c"
    break;

  case 168: /* tff_variable_list: tff_variable  */
#line 902 "parser.y"
               { (yyval.data) = Tptp_mk_TffVariableList_tffVariable((yyvsp[0].data)); }
#line 5247 "parser.tab.c"
    break;

  case 169: /* tff_variable_list: tff_variable "," tff_variable_list  */
#line 903 "parser.y"
                                       { (yyval.data) = Tptp_mk_TffVariableList_tffVariableTffVariableList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5253 "parser.tab.c"
    break;

  case 170: /* tff_variable: tff_typed_variable  */
#line 907 "parser.y"
                     { (yyval.data) = Tptp_mk_TffVariable_tffTypedVariable((yyvsp[0].data)); }
#line 5259 "parser.tab.c"
    break;

  case 171: /* tff_variable: variable  */
#line 908 "parser.y"
             { (yyval.data) = Tptp_mk_TffVariable_variable((yyvsp[0].data)); }
#line 5265 "parser.tab.c"
    break;

  case 172: /* tff_typed_variable: variable ":" tff_atomic_type  */
#line 912 "parser.y"
                               { (yyval.data) = Tptp_mk_TffTypedVariable_mk((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5271 "parser.tab.c"
    break;

  case 173: /* tff_unary_formula: tff_prefix_unary  */
#line 916 "parser.y"
                   { (yyval.data) = Tptp_mk_TffUnaryFormula_tffPrefixUnary((yyvsp[0].data)); }
#line 5277 "parser.tab.c"
    break;

  case 174: /* tff_unary_formula: tff_infix_unary  */
#line 917 "parser.y"
                    { (yyval.data) = Tptp_mk_TffUnaryFormula_tffInfixUnary((yyvsp[0].data)); }
#line 5283 "parser.tab.c"
    break;

  case 175: /* tff_prefix_unary: tff_unary_connective tff_preunit_formula  */
#line 921 "parser.y"
                                           { (yyval.data) = Tptp_mk_TffPrefixUnary_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 5289 "parser.tab.c"
    break;

  case 176: /* tff_infix_unary: tff_unitary_term infix_inequality tff_unitary_term  */
#line 925 "parser.y"
                                                     { (yyval.data) = Tptp_mk_TffInfixUnary_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5295 "parser.tab.c"
    break;

  case 177: /* tff_atomic_formula: tff_plain_atomic  */
#line 929 "parser.y"
                   { (yyval.data) = Tptp_mk_TffAtomicFormula_tffPlainAtomic((yyvsp[0].data)); }
#line 5301 "parser.tab.c"
    break;

  case 178: /* tff_atomic_formula: tff_defined_atomic  */
#line 930 "parser.y"
                       { (yyval.data) = Tptp_mk_TffAtomicFormula_tffDefinedAtomic((yyvsp[0].data)); }
#line 5307 "parser.tab.c"
    break;

  case 179: /* tff_atomic_formula: tff_system_atomic  */
#line 931 "parser.y"
                      { (yyval.data) = Tptp_mk_TffAtomicFormula_tffSystemAtomic((yyvsp[0].data)); }
#line 5313 "parser.tab.c"
    break;

  case 180: /* tff_plain_atomic: constant  */
#line 935 "parser.y"
           { (yyval.data) = Tptp_mk_TffPlainAtomic_constant((yyvsp[0].data)); }
#line 5319 "parser.tab.c"
    break;

  case 181: /* tff_plain_atomic: functor "(" tff_arguments ")"  */
#line 936 "parser.y"
                                  { (yyval.data) = Tptp_mk_TffPlainAtomic_functorTffArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5325 "parser.tab.c"
    break;

  case 182: /* tff_defined_atomic: tff_defined_plain  */
#line 940 "parser.y"
                    { (yyval.data) = Tptp_mk_TffDefinedAtomic_mk((yyvsp[0].data)); }
#line 5331 "parser.tab.c"
    break;

  case 183: /* tff_defined_plain: defined_constant  */
#line 944 "parser.y"
                   { (yyval.data) = Tptp_mk_TffDefinedPlain_definedConstant((yyvsp[0].data)); }
#line 5337 "parser.tab.c"
    break;

  case 184: /* tff_defined_plain: defined_functor "(" tff_arguments ")"  */
#line 945 "parser.y"
                                          { (yyval.data) = Tptp_mk_TffDefinedPlain_definedFunctorTffArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5343 "parser.tab.c"
    break;

  case 185: /* tff_defined_plain: nxf_atom  */
#line 946 "parser.y"
             { (yyval.data) = Tptp_mk_TffDefinedPlain_nxfAtom((yyvsp[0].data)); }
#line 5349 "parser.tab.c"
    break;

  case 186: /* tff_defined_plain: txf_let  */
#line 947 "parser.y"
            { (yyval.data) = Tptp_mk_TffDefinedPlain_txfLet((yyvsp[0].data)); }
#line 5355 "parser.tab.c"
    break;

  case 187: /* tff_defined_infix: tff_unitary_term defined_infix_pred tff_unitary_term  */
#line 951 "parser.y"
                                                       { (yyval.data) = Tptp_mk_TffDefinedInfix_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5361 "parser.tab.c"
    break;

  case 188: /* tff_system_atomic: system_constant  */
#line 955 "parser.y"
                  { (yyval.data) = Tptp_mk_TffSystemAtomic_systemConstant((yyvsp[0].data)); }
#line 5367 "parser.tab.c"
    break;

  case 189: /* tff_system_atomic: system_functor "(" tff_arguments ")"  */
#line 956 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffSystemAtomic_systemFunctorTffArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5373 "parser.tab.c"
    break;

  case 190: /* txf_let: "$let(" txf_let_types "," txf_let_defns "," tff_term ")"  */
#line 960 "parser.y"
                                                           { (yyval.data) = Tptp_mk_TxfLet_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5379 "parser.tab.c"
    break;

  case 191: /* txf_let_types: tff_atom_typing  */
#line 964 "parser.y"
                  { (yyval.data) = Tptp_mk_TxfLetTypes_tffAtomTyping((yyvsp[0].data)); }
#line 5385 "parser.tab.c"
    break;

  case 192: /* txf_let_types: "[" tff_atom_typing_list "]"  */
#line 965 "parser.y"
                                 { (yyval.data) = Tptp_mk_TxfLetTypes_tffAtomTypingList((yyvsp[-1].data)); }
#line 5391 "parser.tab.c"
    break;

  case 193: /* tff_atom_typing_list: tff_atom_typing  */
#line 969 "parser.y"
                  { (yyval.data) = Tptp_mk_TffAtomTypingList_tffAtomTyping((yyvsp[0].data)); }
#line 5397 "parser.tab.c"
    break;

  case 194: /* tff_atom_typing_list: tff_atom_typing "," tff_atom_typing_list  */
#line 970 "parser.y"
                                             { (yyval.data) = Tptp_mk_TffAtomTypingList_tffAtomTypingTffAtomTypingList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5403 "parser.tab.c"
    break;

  case 195: /* txf_let_defns: txf_let_defn  */
#line 974 "parser.y"
               { (yyval.data) = Tptp_mk_TxfLetDefns_txfLetDefn((yyvsp[0].data)); }
#line 5409 "parser.tab.c"
    break;

  case 196: /* txf_let_defns: "[" txf_let_defn_list "]"  */
#line 975 "parser.y"
                              { (yyval.data) = Tptp_mk_TxfLetDefns_txfLetDefnList((yyvsp[-1].data)); }
#line 5415 "parser.tab.c"
    break;

  case 197: /* txf_let_defn: txf_let_LHS assignment tff_term  */
#line 979 "parser.y"
                                  { (yyval.data) = Tptp_mk_TxfLetDefn_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5421 "parser.tab.c"
    break;

  case 198: /* txf_let_LHS: tff_plain_atomic  */
#line 983 "parser.y"
                   { (yyval.data) = Tptp_mk_TxfLetLHS_tffPlainAtomic((yyvsp[0].data)); }
#line 5427 "parser.tab.c"
    break;

  case 199: /* txf_let_LHS: txf_tuple  */
#line 984 "parser.y"
              { (yyval.data) = Tptp_mk_TxfLetLHS_txfTuple((yyvsp[0].data)); }
#line 5433 "parser.tab.c"
    break;

  case 200: /* txf_let_defn_list: txf_let_defn  */
#line 988 "parser.y"
               { (yyval.data) = Tptp_mk_TxfLetDefnList_txfLetDefn((yyvsp[0].data)); }
#line 5439 "parser.tab.c"
    break;

  case 201: /* txf_let_defn_list: txf_let_defn "," txf_let_defn_list  */
#line 989 "parser.y"
                                       { (yyval.data) = Tptp_mk_TxfLetDefnList_txfLetDefnTxfLetDefnList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5445 "parser.tab.c"
    break;

  case 202: /* nxf_atom: nxf_long_connective "@" "(" tff_arguments ")"  */
#line 993 "parser.y"
                                                { (yyval.data) = Tptp_mk_NxfAtom_mk((yyvsp[-4].data), (yyvsp[-1].data)); }
#line 5451 "parser.tab.c"
    break;

  case 203: /* tff_term: tff_logic_formula  */
#line 997 "parser.y"
                    { (yyval.data) = Tptp_mk_TffTerm_tffLogicFormula((yyvsp[0].data)); }
#line 5457 "parser.tab.c"
    break;

  case 204: /* tff_term: defined_term  */
#line 998 "parser.y"
                 { (yyval.data) = Tptp_mk_TffTerm_definedTerm((yyvsp[0].data)); }
#line 5463 "parser.tab.c"
    break;

  case 205: /* tff_term: txf_tuple  */
#line 999 "parser.y"
              { (yyval.data) = Tptp_mk_TffTerm_txfTuple((yyvsp[0].data)); }
#line 5469 "parser.tab.c"
    break;

  case 206: /* tff_unitary_term: tff_atomic_formula  */
#line 1003 "parser.y"
                     { (yyval.data) = Tptp_mk_TffUnitaryTerm_tffAtomicFormula((yyvsp[0].data)); }
#line 5475 "parser.tab.c"
    break;

  case 207: /* tff_unitary_term: defined_term  */
#line 1004 "parser.y"
                 { (yyval.data) = Tptp_mk_TffUnitaryTerm_definedTerm((yyvsp[0].data)); }
#line 5481 "parser.tab.c"
    break;

  case 208: /* tff_unitary_term: txf_tuple  */
#line 1005 "parser.y"
              { (yyval.data) = Tptp_mk_TffUnitaryTerm_txfTuple((yyvsp[0].data)); }
#line 5487 "parser.tab.c"
    break;

  case 209: /* tff_unitary_term: variable  */
#line 1006 "parser.y"
             { (yyval.data) = Tptp_mk_TffUnitaryTerm_variable((yyvsp[0].data)); }
#line 5493 "parser.tab.c"
    break;

  case 210: /* tff_unitary_term: "(" tff_logic_formula ")"  */
#line 1007 "parser.y"
                              { (yyval.data) = Tptp_mk_TffUnitaryTerm_tffLogicFormula((yyvsp[-1].data)); }
#line 5499 "parser.tab.c"
    break;

  case 211: /* txf_tuple: "[]"  */
#line 1011 "parser.y"
       { (yyval.data) = Tptp_mk_TxfTuple_empty; }
#line 5505 "parser.tab.c"
    break;

  case 212: /* txf_tuple: "[" tff_arguments "]"  */
#line 1012 "parser.y"
                          { (yyval.data) = Tptp_mk_TxfTuple_tffArguments((yyvsp[-1].data)); }
#line 5511 "parser.tab.c"
    break;

  case 213: /* tff_arguments: tff_term comma_tff_term_list  */
#line 1016 "parser.y"
                               { (yyval.data) = Tptp_mk_TffArguments_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 5517 "parser.tab.c"
    break;

  case 214: /* comma_tff_term_list: %empty  */
#line 1020 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 5523 "parser.tab.c"
    break;

  case 215: /* comma_tff_term_list: comma_tff_term_list comma_tff_term  */
#line 1021 "parser.y"
                                       { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 5529 "parser.tab.c"
    break;

  case 216: /* comma_tff_term: "," tff_term  */
#line 1025 "parser.y"
               { (yyval.data) = Tptp_mk_CommaTffTerm_mk((yyvsp[0].data)); }
#line 5535 "parser.tab.c"
    break;

  case 217: /* tff_atom_typing: untyped_atom ":" tff_top_level_type  */
#line 1029 "parser.y"
                                      { (yyval.data) = Tptp_mk_TffAtomTyping_untypedAtomTffTopLevelType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5541 "parser.tab.c"
    break;

  case 218: /* tff_atom_typing: "(" tff_atom_typing ")"  */
#line 1030 "parser.y"
                            { (yyval.data) = Tptp_mk_TffAtomTyping_tffAtomTyping((yyvsp[-1].data)); }
#line 5547 "parser.tab.c"
    break;

  case 219: /* tff_top_level_type: tff_atomic_type  */
#line 1034 "parser.y"
                  { (yyval.data) = Tptp_mk_TffTopLevelType_tffAtomicType((yyvsp[0].data)); }
#line 5553 "parser.tab.c"
    break;

  case 220: /* tff_top_level_type: tff_non_atomic_type  */
#line 1035 "parser.y"
                        { (yyval.data) = Tptp_mk_TffTopLevelType_tffNonAtomicType((yyvsp[0].data)); }
#line 5559 "parser.tab.c"
    break;

  case 221: /* tff_non_atomic_type: tff_mapping_type  */
#line 1039 "parser.y"
                   { (yyval.data) = Tptp_mk_TffNonAtomicType_tffMappingType((yyvsp[0].data)); }
#line 5565 "parser.tab.c"
    break;

  case 222: /* tff_non_atomic_type: tf1_quantified_type  */
#line 1040 "parser.y"
                        { (yyval.data) = Tptp_mk_TffNonAtomicType_tf1QuantifiedType((yyvsp[0].data)); }
#line 5571 "parser.tab.c"
    break;

  case 223: /* tff_non_atomic_type: "(" tff_non_atomic_type ")"  */
#line 1041 "parser.y"
                                { (yyval.data) = Tptp_mk_TffNonAtomicType_tffNonAtomicType((yyvsp[-1].data)); }
#line 5577 "parser.tab.c"
    break;

  case 224: /* tf1_quantified_type: type_quantifier "[" tff_variable_list "]" ":" tff_monotype  */
#line 1045 "parser.y"
                                                             { (yyval.data) = Tptp_mk_Tf1QuantifiedType_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[0].data)); }
#line 5583 "parser.tab.c"
    break;

  case 225: /* tff_monotype: tff_atomic_type  */
#line 1049 "parser.y"
                  { (yyval.data) = Tptp_mk_TffMonotype_tffAtomicType((yyvsp[0].data)); }
#line 5589 "parser.tab.c"
    break;

  case 226: /* tff_monotype: "(" tff_mapping_type ")"  */
#line 1050 "parser.y"
                             { (yyval.data) = Tptp_mk_TffMonotype_tffMappingType((yyvsp[-1].data)); }
#line 5595 "parser.tab.c"
    break;

  case 227: /* tff_monotype: tf1_quantified_type  */
#line 1051 "parser.y"
                        { (yyval.data) = Tptp_mk_TffMonotype_tf1QuantifiedType((yyvsp[0].data)); }
#line 5601 "parser.tab.c"
    break;

  case 228: /* tff_unitary_type: tff_atomic_type  */
#line 1055 "parser.y"
                  { (yyval.data) = Tptp_mk_TffUnitaryType_tffAtomicType((yyvsp[0].data)); }
#line 5607 "parser.tab.c"
    break;

  case 229: /* tff_unitary_type: "(" tff_xprod_type ")"  */
#line 1056 "parser.y"
                           { (yyval.data) = Tptp_mk_TffUnitaryType_tffXprodType((yyvsp[-1].data)); }
#line 5613 "parser.tab.c"
    break;

  case 230: /* tff_atomic_type: type_constant  */
#line 1060 "parser.y"
                { (yyval.data) = Tptp_mk_TffAtomicType_typeConstant((yyvsp[0].data)); }
#line 5619 "parser.tab.c"
    break;

  case 231: /* tff_atomic_type: defined_type  */
#line 1061 "parser.y"
                 { (yyval.data) = Tptp_mk_TffAtomicType_definedType((yyvsp[0].data)); }
#line 5625 "parser.tab.c"
    break;

  case 232: /* tff_atomic_type: variable  */
#line 1062 "parser.y"
             { (yyval.data) = Tptp_mk_TffAtomicType_variable((yyvsp[0].data)); }
#line 5631 "parser.tab.c"
    break;

  case 233: /* tff_atomic_type: type_functor "(" tff_type_arguments ")"  */
#line 1063 "parser.y"
                                            { (yyval.data) = Tptp_mk_TffAtomicType_typeFunctorTffTypeArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5637 "parser.tab.c"
    break;

  case 234: /* tff_atomic_type: "(" tff_atomic_type ")"  */
#line 1064 "parser.y"
                            { (yyval.data) = Tptp_mk_TffAtomicType_tffAtomicType((yyvsp[-1].data)); }
#line 5643 "parser.tab.c"
    break;

  case 235: /* tff_atomic_type: txf_tuple_type  */
#line 1065 "parser.y"
                   { (yyval.data) = Tptp_mk_TffAtomicType_txfTupleType((yyvsp[0].data)); }
#line 5649 "parser.tab.c"
    break;

  case 236: /* tff_type_arguments: tff_atomic_type  */
#line 1069 "parser.y"
                  { (yyval.data) = Tptp_mk_TffTypeArguments_tffAtomicType((yyvsp[0].data)); }
#line 5655 "parser.tab.c"
    break;

  case 237: /* tff_type_arguments: tff_atomic_type "," tff_type_arguments  */
#line 1070 "parser.y"
                                           { (yyval.data) = Tptp_mk_TffTypeArguments_tffAtomicTypeTffTypeArguments((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5661 "parser.tab.c"
    break;

  case 238: /* tff_mapping_type: tff_unitary_type ">" tff_atomic_type  */
#line 1074 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffMappingType_mk((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5667 "parser.tab.c"
    break;

  case 239: /* tff_xprod_type: tff_unitary_type "*" tff_atomic_type  */
#line 1078 "parser.y"
                                        { (yyval.data) = Tptp_mk_TffXprodType_tffUnitaryTypeTffAtomicType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5673 "parser.tab.c"
    break;

  case 240: /* tff_xprod_type: tff_xprod_type "*" tff_atomic_type  */
#line 1079 "parser.y"
                                        { (yyval.data) = Tptp_mk_TffXprodType_tffXprodTypeTffAtomicType((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5679 "parser.tab.c"
    break;

  case 241: /* txf_tuple_type: "[" tff_type_list "]"  */
#line 1083 "parser.y"
                        { (yyval.data) = Tptp_mk_TxfTupleType_mk((yyvsp[-1].data)); }
#line 5685 "parser.tab.c"
    break;

  case 242: /* tff_type_list: tff_top_level_type  */
#line 1087 "parser.y"
                     { (yyval.data) = Tptp_mk_TffTypeList_tffTopLevelType((yyvsp[0].data)); }
#line 5691 "parser.tab.c"
    break;

  case 243: /* tff_type_list: tff_top_level_type "," tff_type_list  */
#line 1088 "parser.y"
                                         { (yyval.data) = Tptp_mk_TffTypeList_tffTopLevelTypeTffTypeList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5697 "parser.tab.c"
    break;

  case 244: /* tff_subtype: untyped_atom subtype_sign atom  */
#line 1092 "parser.y"
                                 { (yyval.data) = Tptp_mk_TffSubtype_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5703 "parser.tab.c"
    break;

  case 245: /* txf_definition: tff_atomic_formula identical tff_term  */
#line 1096 "parser.y"
                                        { (yyval.data) = Tptp_mk_TxfDefinition_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5709 "parser.tab.c"
    break;

  case 246: /* txf_sequent: txf_tuple gentzen_arrow txf_tuple  */
#line 1100 "parser.y"
                                    { (yyval.data) = Tptp_mk_TxfSequent_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5715 "parser.tab.c"
    break;

  case 247: /* nhf_long_connective: "{" ntf_connective_name "}"  */
#line 1104 "parser.y"
                              { (yyval.data) = Tptp_mk_NhfLongConnective_ntfConnectiveName((yyvsp[-1].data)); }
#line 5721 "parser.tab.c"
    break;

  case 248: /* nhf_long_connective: "{" ntf_connective_name "(" nhf_parameter_list ")}"  */
#line 1105 "parser.y"
                                                        { (yyval.data) = Tptp_mk_NhfLongConnective_ntfConnectiveNameNhfParameterList((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5727 "parser.tab.c"
    break;

  case 249: /* nhf_parameter_list: nhf_parameter  */
#line 1109 "parser.y"
                { (yyval.data) = Tptp_mk_NhfParameterList_nhfParameter((yyvsp[0].data)); }
#line 5733 "parser.tab.c"
    break;

  case 250: /* nhf_parameter_list: nhf_parameter "," nhf_parameter_list  */
#line 1110 "parser.y"
                                         { (yyval.data) = Tptp_mk_NhfParameterList_nhfParameterNhfParameterList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5739 "parser.tab.c"
    break;

  case 251: /* nhf_parameter: ntf_index  */
#line 1114 "parser.y"
            { (yyval.data) = Tptp_mk_NhfParameter_ntfIndex((yyvsp[0].data)); }
#line 5745 "parser.tab.c"
    break;

  case 252: /* nhf_parameter: nhf_key_pair  */
#line 1115 "parser.y"
                 { (yyval.data) = Tptp_mk_NhfParameter_nhfKeyPair((yyvsp[0].data)); }
#line 5751 "parser.tab.c"
    break;

  case 253: /* nhf_key_pair: thf_definition  */
#line 1119 "parser.y"
                 { (yyval.data) = Tptp_mk_NhfKeyPair_mk((yyvsp[0].data)); }
#line 5757 "parser.tab.c"
    break;

  case 254: /* nxf_long_connective: "{" ntf_connective_name "}"  */
#line 1123 "parser.y"
                              { (yyval.data) = Tptp_mk_NxfLongConnective_ntfConnectiveName((yyvsp[-1].data)); }
#line 5763 "parser.tab.c"
    break;

  case 255: /* nxf_long_connective: "{" ntf_connective_name "(" nxf_parameter_list ")}"  */
#line 1124 "parser.y"
                                                        { (yyval.data) = Tptp_mk_NxfLongConnective_ntfConnectiveNameNxfParameterList((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 5769 "parser.tab.c"
    break;

  case 256: /* nxf_parameter_list: nxf_parameter  */
#line 1128 "parser.y"
                { (yyval.data) = Tptp_mk_NxfParameterList_nxfParameter((yyvsp[0].data)); }
#line 5775 "parser.tab.c"
    break;

  case 257: /* nxf_parameter_list: nxf_parameter "," nxf_parameter_list  */
#line 1129 "parser.y"
                                         { (yyval.data) = Tptp_mk_NxfParameterList_nxfParameterNxfParameterList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5781 "parser.tab.c"
    break;

  case 258: /* nxf_parameter: ntf_index  */
#line 1133 "parser.y"
            { (yyval.data) = Tptp_mk_NxfParameter_ntfIndex((yyvsp[0].data)); }
#line 5787 "parser.tab.c"
    break;

  case 259: /* nxf_parameter: nxf_key_pair  */
#line 1134 "parser.y"
                 { (yyval.data) = Tptp_mk_NxfParameter_nxfKeyPair((yyvsp[0].data)); }
#line 5793 "parser.tab.c"
    break;

  case 260: /* nxf_key_pair: txf_definition  */
#line 1138 "parser.y"
                 { (yyval.data) = Tptp_mk_NxfKeyPair_mk((yyvsp[0].data)); }
#line 5799 "parser.tab.c"
    break;

  case 261: /* ntf_connective_name: def_or_sys_constant  */
#line 1142 "parser.y"
                      { (yyval.data) = Tptp_mk_NtfConnectiveName_mk((yyvsp[0].data)); }
#line 5805 "parser.tab.c"
    break;

  case 262: /* ntf_index: "#" tff_unitary_term  */
#line 1146 "parser.y"
                        { (yyval.data) = Tptp_mk_NtfIndex_mk((yyvsp[0].data)); }
#line 5811 "parser.tab.c"
    break;

  case 263: /* ntf_short_connective: "[.]"  */
#line 1150 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_bracket); }
#line 5817 "parser.tab.c"
    break;

  case 264: /* ntf_short_connective: "<" "." ">"  */
#line 1151 "parser.y"
                        { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_angle); }
#line 5823 "parser.tab.c"
    break;

  case 265: /* ntf_short_connective: "{.}"  */
#line 1152 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_brace); }
#line 5829 "parser.tab.c"
    break;

  case 266: /* ntf_short_connective: "(.)"  */
#line 1153 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_NtfShortConnective_parens); }
#line 5835 "parser.tab.c"
    break;

  case 267: /* tcf_formula: tcf_logic_formula  */
#line 1157 "parser.y"
                    { (yyval.data) = Tptp_mk_TcfFormula_tcfLogicFormula((yyvsp[0].data)); }
#line 5841 "parser.tab.c"
    break;

  case 268: /* tcf_formula: tff_atom_typing  */
#line 1158 "parser.y"
                    { (yyval.data) = Tptp_mk_TcfFormula_tffAtomTyping((yyvsp[0].data)); }
#line 5847 "parser.tab.c"
    break;

  case 269: /* tcf_logic_formula: tcf_quantified_formula  */
#line 1162 "parser.y"
                         { (yyval.data) = Tptp_mk_TcfLogicFormula_tcfQuantifiedFormula((yyvsp[0].data)); }
#line 5853 "parser.tab.c"
    break;

  case 270: /* tcf_logic_formula: cnf_formula  */
#line 1163 "parser.y"
                { (yyval.data) = Tptp_mk_TcfLogicFormula_cnfFormula((yyvsp[0].data)); }
#line 5859 "parser.tab.c"
    break;

  case 271: /* tcf_quantified_formula: "!" "[" tff_variable_list "]" ":" tcf_logic_formula  */
#line 1167 "parser.y"
                                                      { (yyval.data) = Tptp_mk_TcfQuantifiedFormula_mk((yyvsp[-3].data), (yyvsp[0].data)); }
#line 5865 "parser.tab.c"
    break;

  case 272: /* fof_formula: fof_logic_formula  */
#line 1171 "parser.y"
                    { (yyval.data) = Tptp_mk_FofFormula_fofLogicFormula((yyvsp[0].data)); }
#line 5871 "parser.tab.c"
    break;

  case 273: /* fof_formula: fof_sequent  */
#line 1172 "parser.y"
                { (yyval.data) = Tptp_mk_FofFormula_fofSequent((yyvsp[0].data)); }
#line 5877 "parser.tab.c"
    break;

  case 274: /* fof_logic_formula: fof_binary_formula  */
#line 1176 "parser.y"
                     { (yyval.data) = Tptp_mk_FofLogicFormula_fofBinaryFormula((yyvsp[0].data)); }
#line 5883 "parser.tab.c"
    break;

  case 275: /* fof_logic_formula: fof_unary_formula  */
#line 1177 "parser.y"
                      { (yyval.data) = Tptp_mk_FofLogicFormula_fofUnaryFormula((yyvsp[0].data)); }
#line 5889 "parser.tab.c"
    break;

  case 276: /* fof_logic_formula: fof_unitary_formula  */
#line 1178 "parser.y"
                        { (yyval.data) = Tptp_mk_FofLogicFormula_fofUnitaryFormula((yyvsp[0].data)); }
#line 5895 "parser.tab.c"
    break;

  case 277: /* fof_binary_formula: fof_binary_nonassoc  */
#line 1182 "parser.y"
                      { (yyval.data) = Tptp_mk_FofBinaryFormula_fofBinaryNonassoc((yyvsp[0].data)); }
#line 5901 "parser.tab.c"
    break;

  case 278: /* fof_binary_formula: fof_binary_assoc  */
#line 1183 "parser.y"
                     { (yyval.data) = Tptp_mk_FofBinaryFormula_fofBinaryAssoc((yyvsp[0].data)); }
#line 5907 "parser.tab.c"
    break;

  case 279: /* fof_binary_nonassoc: fof_unit_formula nonassoc_connective fof_unit_formula  */
#line 1187 "parser.y"
                                                        { (yyval.data) = Tptp_mk_FofBinaryNonassoc_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5913 "parser.tab.c"
    break;

  case 280: /* fof_binary_assoc: fof_or_formula  */
#line 1191 "parser.y"
                 { (yyval.data) = Tptp_mk_FofBinaryAssoc_fofOrFormula((yyvsp[0].data)); }
#line 5919 "parser.tab.c"
    break;

  case 281: /* fof_binary_assoc: fof_and_formula  */
#line 1192 "parser.y"
                    { (yyval.data) = Tptp_mk_FofBinaryAssoc_fofAndFormula((yyvsp[0].data)); }
#line 5925 "parser.tab.c"
    break;

  case 282: /* fof_or_formula: fof_unit_formula "|" fof_unit_formula  */
#line 1196 "parser.y"
                                          { (yyval.data) = Tptp_mk_FofOrFormula_fofUnitFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5931 "parser.tab.c"
    break;

  case 283: /* fof_or_formula: fof_or_formula "|" fof_unit_formula  */
#line 1197 "parser.y"
                                          { (yyval.data) = Tptp_mk_FofOrFormula_fofOrFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5937 "parser.tab.c"
    break;

  case 284: /* fof_and_formula: fof_unit_formula "&" fof_unit_formula  */
#line 1201 "parser.y"
                                        { (yyval.data) = Tptp_mk_FofAndFormula_fofUnitFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5943 "parser.tab.c"
    break;

  case 285: /* fof_and_formula: fof_and_formula "&" fof_unit_formula  */
#line 1202 "parser.y"
                                         { (yyval.data) = Tptp_mk_FofAndFormula_fofAndFormulaFofUnitFormula((yyvsp[-2].data), (yyvsp[0].data)); }
#line 5949 "parser.tab.c"
    break;

  case 286: /* fof_unary_formula: unary_connective fof_unit_formula  */
#line 1206 "parser.y"
                                    { (yyval.data) = Tptp_mk_FofUnaryFormula_unaryConnectiveFofUnitFormula((yyvsp[-1].data), (yyvsp[0].data)); }
#line 5955 "parser.tab.c"
    break;

  case 287: /* fof_unary_formula: fof_infix_unary  */
#line 1207 "parser.y"
                    { (yyval.data) = Tptp_mk_FofUnaryFormula_fofInfixUnary((yyvsp[0].data)); }
#line 5961 "parser.tab.c"
    break;

  case 288: /* fof_infix_unary: fof_term infix_inequality fof_term  */
#line 1211 "parser.y"
                                     { (yyval.data) = Tptp_mk_FofInfixUnary_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 5967 "parser.tab.c"
    break;

  case 289: /* fof_unit_formula: fof_unitary_formula  */
#line 1215 "parser.y"
                      { (yyval.data) = Tptp_mk_FofUnitFormula_fofUnitaryFormula((yyvsp[0].data)); }
#line 5973 "parser.tab.c"
    break;

  case 290: /* fof_unit_formula: fof_unary_formula  */
#line 1216 "parser.y"
                      { (yyval.data) = Tptp_mk_FofUnitFormula_fofUnaryFormula((yyvsp[0].data)); }
#line 5979 "parser.tab.c"
    break;

  case 291: /* fof_unitary_formula: fof_quantified_formula  */
#line 1220 "parser.y"
                         { (yyval.data) = Tptp_mk_FofUnitaryFormula_fofQuantifiedFormula((yyvsp[0].data)); }
#line 5985 "parser.tab.c"
    break;

  case 292: /* fof_unitary_formula: fof_atomic_formula  */
#line 1221 "parser.y"
                       { (yyval.data) = Tptp_mk_FofUnitaryFormula_fofAtomicFormula((yyvsp[0].data)); }
#line 5991 "parser.tab.c"
    break;

  case 293: /* fof_unitary_formula: "(" fof_logic_formula ")"  */
#line 1222 "parser.y"
                              { (yyval.data) = Tptp_mk_FofUnitaryFormula_fofLogicFormula((yyvsp[-1].data)); }
#line 5997 "parser.tab.c"
    break;

  case 294: /* fof_quantified_formula: fof_quantifier "[" fof_variable_list "]" ":" fof_unit_formula  */
#line 1226 "parser.y"
                                                                { (yyval.data) = Tptp_mk_FofQuantifiedFormula_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[0].data)); }
#line 6003 "parser.tab.c"
    break;

  case 295: /* fof_variable_list: variable  */
#line 1230 "parser.y"
           { (yyval.data) = Tptp_mk_FofVariableList_variable((yyvsp[0].data)); }
#line 6009 "parser.tab.c"
    break;

  case 296: /* fof_variable_list: variable "," fof_variable_list  */
#line 1231 "parser.y"
                                   { (yyval.data) = Tptp_mk_FofVariableList_variableFofVariableList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6015 "parser.tab.c"
    break;

  case 297: /* fof_atomic_formula: fof_plain_atomic_formula  */
#line 1235 "parser.y"
                           { (yyval.data) = Tptp_mk_FofAtomicFormula_fofPlainAtomicFormula((yyvsp[0].data)); }
#line 6021 "parser.tab.c"
    break;

  case 298: /* fof_atomic_formula: fof_defined_atomic_formula  */
#line 1236 "parser.y"
                               { (yyval.data) = Tptp_mk_FofAtomicFormula_fofDefinedAtomicFormula((yyvsp[0].data)); }
#line 6027 "parser.tab.c"
    break;

  case 299: /* fof_atomic_formula: fof_system_atomic_formula  */
#line 1237 "parser.y"
                              { (yyval.data) = Tptp_mk_FofAtomicFormula_fofSystemAtomicFormula((yyvsp[0].data)); }
#line 6033 "parser.tab.c"
    break;

  case 300: /* fof_plain_atomic_formula: fof_plain_term  */
#line 1241 "parser.y"
                 { (yyval.data) = Tptp_mk_FofPlainAtomicFormula_mk((yyvsp[0].data)); }
#line 6039 "parser.tab.c"
    break;

  case 301: /* fof_defined_atomic_formula: fof_defined_plain_formula  */
#line 1245 "parser.y"
                            { (yyval.data) = Tptp_mk_FofDefinedAtomicFormula_fofDefinedPlainFormula((yyvsp[0].data)); }
#line 6045 "parser.tab.c"
    break;

  case 302: /* fof_defined_atomic_formula: fof_defined_infix_formula  */
#line 1246 "parser.y"
                              { (yyval.data) = Tptp_mk_FofDefinedAtomicFormula_fofDefinedInfixFormula((yyvsp[0].data)); }
#line 6051 "parser.tab.c"
    break;

  case 303: /* fof_defined_plain_formula: fof_defined_plain_term  */
#line 1250 "parser.y"
                         { (yyval.data) = Tptp_mk_FofDefinedPlainFormula_mk((yyvsp[0].data)); }
#line 6057 "parser.tab.c"
    break;

  case 304: /* fof_defined_infix_formula: fof_term defined_infix_pred fof_term  */
#line 1254 "parser.y"
                                       { (yyval.data) = Tptp_mk_FofDefinedInfixFormula_mk((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 6063 "parser.tab.c"
    break;

  case 305: /* fof_system_atomic_formula: fof_system_term  */
#line 1258 "parser.y"
                  { (yyval.data) = Tptp_mk_FofSystemAtomicFormula_mk((yyvsp[0].data)); }
#line 6069 "parser.tab.c"
    break;

  case 306: /* fof_plain_term: constant  */
#line 1262 "parser.y"
           { (yyval.data) = Tptp_mk_FofPlainTerm_constant((yyvsp[0].data)); }
#line 6075 "parser.tab.c"
    break;

  case 307: /* fof_plain_term: functor "(" fof_arguments ")"  */
#line 1263 "parser.y"
                                  { (yyval.data) = Tptp_mk_FofPlainTerm_functorFofArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6081 "parser.tab.c"
    break;

  case 308: /* fof_defined_term: defined_term  */
#line 1267 "parser.y"
               { (yyval.data) = Tptp_mk_FofDefinedTerm_definedTerm((yyvsp[0].data)); }
#line 6087 "parser.tab.c"
    break;

  case 309: /* fof_defined_term: fof_defined_atomic_term  */
#line 1268 "parser.y"
                            { (yyval.data) = Tptp_mk_FofDefinedTerm_fofDefinedAtomicTerm((yyvsp[0].data)); }
#line 6093 "parser.tab.c"
    break;

  case 310: /* fof_defined_atomic_term: fof_defined_plain_term  */
#line 1272 "parser.y"
                         { (yyval.data) = Tptp_mk_FofDefinedAtomicTerm_mk((yyvsp[0].data)); }
#line 6099 "parser.tab.c"
    break;

  case 311: /* fof_defined_plain_term: defined_constant  */
#line 1276 "parser.y"
                   { (yyval.data) = Tptp_mk_FofDefinedPlainTerm_definedConstant((yyvsp[0].data)); }
#line 6105 "parser.tab.c"
    break;

  case 312: /* fof_defined_plain_term: defined_functor "(" fof_arguments ")"  */
#line 1277 "parser.y"
                                          { (yyval.data) = Tptp_mk_FofDefinedPlainTerm_definedFunctorFofArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6111 "parser.tab.c"
    break;

  case 313: /* fof_system_term: system_constant  */
#line 1281 "parser.y"
                  { (yyval.data) = Tptp_mk_FofSystemTerm_systemConstant((yyvsp[0].data)); }
#line 6117 "parser.tab.c"
    break;

  case 314: /* fof_system_term: system_functor "(" fof_arguments ")"  */
#line 1282 "parser.y"
                                         { (yyval.data) = Tptp_mk_FofSystemTerm_systemFunctorFofArguments((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6123 "parser.tab.c"
    break;

  case 315: /* fof_arguments: fof_term  */
#line 1286 "parser.y"
           { (yyval.data) = Tptp_mk_FofArguments_fofTerm((yyvsp[0].data)); }
#line 6129 "parser.tab.c"
    break;

  case 316: /* fof_arguments: fof_term "," fof_arguments  */
#line 1287 "parser.y"
                               { (yyval.data) = Tptp_mk_FofArguments_fofTermFofArguments((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6135 "parser.tab.c"
    break;

  case 317: /* fof_term: fof_function_term  */
#line 1291 "parser.y"
                    { (yyval.data) = Tptp_mk_FofTerm_fofFunctionTerm((yyvsp[0].data)); }
#line 6141 "parser.tab.c"
    break;

  case 318: /* fof_term: variable  */
#line 1292 "parser.y"
             { (yyval.data) = Tptp_mk_FofTerm_variable((yyvsp[0].data)); }
#line 6147 "parser.tab.c"
    break;

  case 319: /* fof_function_term: fof_plain_term  */
#line 1296 "parser.y"
                 { (yyval.data) = Tptp_mk_FofFunctionTerm_fofPlainTerm((yyvsp[0].data)); }
#line 6153 "parser.tab.c"
    break;

  case 320: /* fof_function_term: fof_defined_term  */
#line 1297 "parser.y"
                     { (yyval.data) = Tptp_mk_FofFunctionTerm_fofDefinedTerm((yyvsp[0].data)); }
#line 6159 "parser.tab.c"
    break;

  case 321: /* fof_function_term: fof_system_term  */
#line 1298 "parser.y"
                    { (yyval.data) = Tptp_mk_FofFunctionTerm_fofSystemTerm((yyvsp[0].data)); }
#line 6165 "parser.tab.c"
    break;

  case 322: /* fof_sequent: fof_formula_tuple gentzen_arrow fof_formula_tuple  */
#line 1302 "parser.y"
                                                    { (yyval.data) = Tptp_mk_FofSequent_fofFormulaTupleGentzenArrowFofFormulaTuple((yyvsp[-2].data), (yyvsp[-1].data), (yyvsp[0].data)); }
#line 6171 "parser.tab.c"
    break;

  case 323: /* fof_sequent: "(" fof_sequent ")"  */
#line 1303 "parser.y"
                        { (yyval.data) = Tptp_mk_FofSequent_fofSequent((yyvsp[-1].data)); }
#line 6177 "parser.tab.c"
    break;

  case 324: /* fof_formula_tuple: "[]"  */
#line 1307 "parser.y"
       { (yyval.data) = Tptp_mk_FofFormulaTuple_empty; }
#line 6183 "parser.tab.c"
    break;

  case 325: /* fof_formula_tuple: "[" fof_formula_tuple_list "]"  */
#line 1308 "parser.y"
                                   { (yyval.data) = Tptp_mk_FofFormulaTuple_fofFormulaTupleList((yyvsp[-1].data)); }
#line 6189 "parser.tab.c"
    break;

  case 326: /* fof_formula_tuple_list: fof_logic_formula comma_fof_logic_formula_list  */
#line 1312 "parser.y"
                                                 { (yyval.data) = Tptp_mk_FofFormulaTupleList_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 6195 "parser.tab.c"
    break;

  case 327: /* comma_fof_logic_formula_list: %empty  */
#line 1316 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 6201 "parser.tab.c"
    break;

  case 328: /* comma_fof_logic_formula_list: comma_fof_logic_formula_list comma_fof_logic_formula  */
#line 1317 "parser.y"
                                                         { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6207 "parser.tab.c"
    break;

  case 329: /* comma_fof_logic_formula: "," fof_logic_formula  */
#line 1321 "parser.y"
                        { (yyval.data) = Tptp_mk_CommaFofLogicFormula_mk((yyvsp[0].data)); }
#line 6213 "parser.tab.c"
    break;

  case 330: /* cnf_formula: cnf_disjunction  */
#line 1325 "parser.y"
                  { (yyval.data) = Tptp_mk_CnfFormula_cnfDisjunction((yyvsp[0].data)); }
#line 6219 "parser.tab.c"
    break;

  case 331: /* cnf_formula: "(" cnf_formula ")"  */
#line 1326 "parser.y"
                        { (yyval.data) = Tptp_mk_CnfFormula_cnfFormula((yyvsp[-1].data)); }
#line 6225 "parser.tab.c"
    break;

  case 332: /* cnf_disjunction: cnf_literal  */
#line 1330 "parser.y"
              { (yyval.data) = Tptp_mk_CnfDisjunction_cnfLiteral((yyvsp[0].data)); }
#line 6231 "parser.tab.c"
    break;

  case 333: /* cnf_disjunction: cnf_disjunction "|" cnf_literal  */
#line 1331 "parser.y"
                                      { (yyval.data) = Tptp_mk_CnfDisjunction_cnfDisjunctionCnfLiteral((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6237 "parser.tab.c"
    break;

  case 334: /* cnf_literal: fof_atomic_formula  */
#line 1335 "parser.y"
                     { (yyval.data) = Tptp_mk_CnfLiteral_fofAtomicFormula((yyvsp[0].data)); }
#line 6243 "parser.tab.c"
    break;

  case 335: /* cnf_literal: "~" fof_atomic_formula  */
#line 1336 "parser.y"
                           { (yyval.data) = Tptp_mk_CnfLiteral_fofAtomicFormulaNegated((yyvsp[0].data)); }
#line 6249 "parser.tab.c"
    break;

  case 336: /* cnf_literal: "~" "(" fof_atomic_formula ")"  */
#line 1337 "parser.y"
                                   { (yyval.data) = Tptp_mk_CnfLiteral_fofAtomicFormulaNegated((yyvsp[-1].data)); }
#line 6255 "parser.tab.c"
    break;

  case 337: /* cnf_literal: fof_infix_unary  */
#line 1338 "parser.y"
                    { (yyval.data) = Tptp_mk_CnfLiteral_fofInfixUnary((yyvsp[0].data)); }
#line 6261 "parser.tab.c"
    break;

  case 338: /* thf_quantifier: tff_quantifier  */
#line 1342 "parser.y"
                 { (yyval.data) = Tptp_mk_ThfQuantifier_tffQuantifier((yyvsp[0].data)); }
#line 6267 "parser.tab.c"
    break;

  case 339: /* thf_quantifier: th0_quantifier  */
#line 1343 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfQuantifier_th0Quantifier((yyvsp[0].data)); }
#line 6273 "parser.tab.c"
    break;

  case 340: /* thf_quantifier: type_quantifier  */
#line 1344 "parser.y"
                    { (yyval.data) = Tptp_mk_ThfQuantifier_typeQuantifier((yyvsp[0].data)); }
#line 6279 "parser.tab.c"
    break;

  case 341: /* thf_unary_connective: unary_connective  */
#line 1348 "parser.y"
                   { (yyval.data) = Tptp_mk_ThfUnaryConnective_unaryConnective((yyvsp[0].data)); }
#line 6285 "parser.tab.c"
    break;

  case 342: /* thf_unary_connective: ntf_short_connective  */
#line 1349 "parser.y"
                         { (yyval.data) = Tptp_mk_ThfUnaryConnective_ntfShortConnective((yyvsp[0].data)); }
#line 6291 "parser.tab.c"
    break;

  case 343: /* th0_quantifier: "^"  */
#line 1353 "parser.y"
      { (yyval.data) = TPTP_ENUM(Tptp_mk_Th0Quantifier_caret); }
#line 6297 "parser.tab.c"
    break;

  case 344: /* th0_quantifier: "@+"  */
#line 1354 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th0Quantifier_atPlus); }
#line 6303 "parser.tab.c"
    break;

  case 345: /* th0_quantifier: "@-"  */
#line 1355 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th0Quantifier_atMinus); }
#line 6309 "parser.tab.c"
    break;

  case 346: /* type_quantifier: "!>"  */
#line 1359 "parser.y"
       { (yyval.data) = TPTP_ENUM(Tptp_mk_TypeQuantifier_exclamationArrow); }
#line 6315 "parser.tab.c"
    break;

  case 347: /* type_quantifier: "?*"  */
#line 1360 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_TypeQuantifier_questionStar); }
#line 6321 "parser.tab.c"
    break;

  case 348: /* subtype_sign: "<<"  */
#line 1364 "parser.y"
       { (yyval.data) = Tptp_mk_SubtypeSign_mk; }
#line 6327 "parser.tab.c"
    break;

  case 349: /* tff_unary_connective: unary_connective  */
#line 1368 "parser.y"
                   { (yyval.data) = Tptp_mk_TffUnaryConnective_unaryConnective((yyvsp[0].data)); }
#line 6333 "parser.tab.c"
    break;

  case 350: /* tff_unary_connective: ntf_short_connective  */
#line 1369 "parser.y"
                         { (yyval.data) = Tptp_mk_TffUnaryConnective_ntfShortConnective((yyvsp[0].data)); }
#line 6339 "parser.tab.c"
    break;

  case 351: /* tff_quantifier: fof_quantifier  */
#line 1373 "parser.y"
                 { (yyval.data) = Tptp_mk_TffQuantifier_fofQuantifier((yyvsp[0].data)); }
#line 6345 "parser.tab.c"
    break;

  case 352: /* tff_quantifier: "#"  */
#line 1374 "parser.y"
         { (yyval.data) = Tptp_mk_TffQuantifier_hash; }
#line 6351 "parser.tab.c"
    break;

  case 353: /* fof_quantifier: "!"  */
#line 1378 "parser.y"
      { (yyval.data) = TPTP_ENUM(Tptp_mk_FofQuantifier_exclamation); }
#line 6357 "parser.tab.c"
    break;

  case 354: /* fof_quantifier: "?"  */
#line 1379 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_FofQuantifier_question); }
#line 6363 "parser.tab.c"
    break;

  case 355: /* nonassoc_connective: "<=>"  */
#line 1383 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_iff); }
#line 6369 "parser.tab.c"
    break;

  case 356: /* nonassoc_connective: "=>"  */
#line 1384 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_fi); }
#line 6375 "parser.tab.c"
    break;

  case 357: /* nonassoc_connective: "<="  */
#line 1385 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_if); }
#line 6381 "parser.tab.c"
    break;

  case 358: /* nonassoc_connective: "<~>"  */
#line 1386 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_xor); }
#line 6387 "parser.tab.c"
    break;

  case 359: /* nonassoc_connective: "~" "|"  */
#line 1387 "parser.y"
              { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_nor); }
#line 6393 "parser.tab.c"
    break;

  case 360: /* nonassoc_connective: "~&"  */
#line 1388 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_NonassocConnective_nand); }
#line 6399 "parser.tab.c"
    break;

  case 361: /* assoc_connective: "|"  */
#line 1392 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_AssocConnective_or); }
#line 6405 "parser.tab.c"
    break;

  case 362: /* assoc_connective: "&"  */
#line 1393 "parser.y"
        { (yyval.data) = TPTP_ENUM(Tptp_mk_AssocConnective_and); }
#line 6411 "parser.tab.c"
    break;

  case 363: /* unary_connective: "~"  */
#line 1397 "parser.y"
      { (yyval.data) = Tptp_mk_UnaryConnective_mk; }
#line 6417 "parser.tab.c"
    break;

  case 364: /* gentzen_arrow: "-->"  */
#line 1401 "parser.y"
        { (yyval.data) = Tptp_mk_GentzenArrow_mk; }
#line 6423 "parser.tab.c"
    break;

  case 365: /* assignment: ":="  */
#line 1405 "parser.y"
       { (yyval.data) = Tptp_mk_Assignment_mk; }
#line 6429 "parser.tab.c"
    break;

  case 366: /* identical: "=="  */
#line 1409 "parser.y"
       { (yyval.data) = Tptp_mk_Identical_mk; }
#line 6435 "parser.tab.c"
    break;

  case 367: /* type_constant: type_functor  */
#line 1413 "parser.y"
               { (yyval.data) = Tptp_mk_TypeConstant_mk((yyvsp[0].data)); }
#line 6441 "parser.tab.c"
    break;

  case 368: /* type_functor: atomic_word  */
#line 1417 "parser.y"
              { (yyval.data) = Tptp_mk_TypeFunctor_mk((yyvsp[0].data)); }
#line 6447 "parser.tab.c"
    break;

  case 369: /* defined_type: atomic_defined_word  */
#line 1421 "parser.y"
                      { (yyval.data) = Tptp_mk_DefinedType_mk((yyvsp[0].data)); }
#line 6453 "parser.tab.c"
    break;

  case 370: /* atom: untyped_atom  */
#line 1425 "parser.y"
               { (yyval.data) = Tptp_mk_Atom_untypedAtom((yyvsp[0].data)); }
#line 6459 "parser.tab.c"
    break;

  case 371: /* atom: defined_constant  */
#line 1426 "parser.y"
                     { (yyval.data) = Tptp_mk_Atom_definedConstant((yyvsp[0].data)); }
#line 6465 "parser.tab.c"
    break;

  case 372: /* untyped_atom: constant  */
#line 1430 "parser.y"
           { (yyval.data) = Tptp_mk_UntypedAtom_constant((yyvsp[0].data)); }
#line 6471 "parser.tab.c"
    break;

  case 373: /* untyped_atom: system_constant  */
#line 1431 "parser.y"
                    { (yyval.data) = Tptp_mk_UntypedAtom_systemConstant((yyvsp[0].data)); }
#line 6477 "parser.tab.c"
    break;

  case 374: /* defined_infix_pred: infix_equality  */
#line 1435 "parser.y"
                 { (yyval.data) = Tptp_mk_DefinedInfixPred_mk((yyvsp[0].data)); }
#line 6483 "parser.tab.c"
    break;

  case 375: /* infix_equality: "="  */
#line 1439 "parser.y"
      { (yyval.data) = Tptp_mk_InfixEquality_mk; }
#line 6489 "parser.tab.c"
    break;

  case 376: /* infix_inequality: "!="  */
#line 1443 "parser.y"
       { (yyval.data) = Tptp_mk_InfixInequality_mk; }
#line 6495 "parser.tab.c"
    break;

  case 377: /* constant: functor  */
#line 1447 "parser.y"
          { (yyval.data) = Tptp_mk_Constant_mk((yyvsp[0].data)); }
#line 6501 "parser.tab.c"
    break;

  case 378: /* functor: atomic_word  */
#line 1451 "parser.y"
              { (yyval.data) = Tptp_mk_Functor_mk((yyvsp[0].data)); }
#line 6507 "parser.tab.c"
    break;

  case 379: /* defined_constant: defined_functor  */
#line 1455 "parser.y"
                  { (yyval.data) = Tptp_mk_DefinedConstant_mk((yyvsp[0].data)); }
#line 6513 "parser.tab.c"
    break;

  case 380: /* defined_functor: atomic_defined_word  */
#line 1459 "parser.y"
                      { (yyval.data) = Tptp_mk_DefinedFunctor_mk((yyvsp[0].data)); }
#line 6519 "parser.tab.c"
    break;

  case 381: /* system_constant: system_functor  */
#line 1463 "parser.y"
                 { (yyval.data) = Tptp_mk_SystemConstant_mk((yyvsp[0].data)); }
#line 6525 "parser.tab.c"
    break;

  case 382: /* system_functor: atomic_system_word  */
#line 1467 "parser.y"
                     { (yyval.data) = Tptp_mk_SystemFunctor_mk((yyvsp[0].data)); }
#line 6531 "parser.tab.c"
    break;

  case 383: /* def_or_sys_constant: defined_constant  */
#line 1471 "parser.y"
                   { (yyval.data) = Tptp_mk_DefOrSysConstant_definedConstant((yyvsp[0].data)); }
#line 6537 "parser.tab.c"
    break;

  case 384: /* def_or_sys_constant: system_constant  */
#line 1472 "parser.y"
                    { (yyval.data) = Tptp_mk_DefOrSysConstant_systemConstant((yyvsp[0].data)); }
#line 6543 "parser.tab.c"
    break;

  case 385: /* th1_defined_term: "!!"  */
#line 1476 "parser.y"
       { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleExclamation); }
#line 6549 "parser.tab.c"
    break;

  case 386: /* th1_defined_term: "??"  */
#line 1477 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleQuestion); }
#line 6555 "parser.tab.c"
    break;

  case 387: /* th1_defined_term: "@@+"  */
#line 1478 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleAtPlus); }
#line 6561 "parser.tab.c"
    break;

  case 388: /* th1_defined_term: "@@-"  */
#line 1479 "parser.y"
          { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_doubleAtMinus); }
#line 6567 "parser.tab.c"
    break;

  case 389: /* th1_defined_term: "@="  */
#line 1480 "parser.y"
         { (yyval.data) = TPTP_ENUM(Tptp_mk_Th1DefinedTerm_atEquals); }
#line 6573 "parser.tab.c"
    break;

  case 390: /* distinct_object: DISTINCT_OBJECT  */
#line 1484 "parser.y"
                  { (yyval.data) = Tptp_mk_DistinctObject_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 6579 "parser.tab.c"
    break;

  case 391: /* defined_term: number  */
#line 1488 "parser.y"
         { (yyval.data) = Tptp_mk_DefinedTerm_number((yyvsp[0].data)); }
#line 6585 "parser.tab.c"
    break;

  case 392: /* defined_term: distinct_object  */
#line 1489 "parser.y"
                    { (yyval.data) = Tptp_mk_DefinedTerm_distinctObject((yyvsp[0].data)); }
#line 6591 "parser.tab.c"
    break;

  case 393: /* upper_word: UPPER_WORD  */
#line 1493 "parser.y"
             { (yyval.data) = Tptp_mk_UpperWord_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 6597 "parser.tab.c"
    break;

  case 394: /* variable: upper_word  */
#line 1497 "parser.y"
             { (yyval.data) = Tptp_mk_Variable_mk((yyvsp[0].data)); }
#line 6603 "parser.tab.c"
    break;

  case 395: /* source: "unknown"  */
#line 1502 "parser.y"
            { (yyval.data) = Tptp_mk_Source_unknown; }
#line 6609 "parser.tab.c"
    break;

  case 396: /* source: dag_source  */
#line 1503 "parser.y"
               { (yyval.data) = Tptp_mk_Source_dagSource((yyvsp[0].data)); }
#line 6615 "parser.tab.c"
    break;

  case 397: /* source: internal_source  */
#line 1504 "parser.y"
                    { (yyval.data) = Tptp_mk_Source_internalSource((yyvsp[0].data)); }
#line 6621 "parser.tab.c"
    break;

  case 398: /* source: external_source  */
#line 1505 "parser.y"
                    { (yyval.data) = Tptp_mk_Source_externalSource((yyvsp[0].data)); }
#line 6627 "parser.tab.c"
    break;

  case 399: /* source: "[" sources "]"  */
#line 1506 "parser.y"
                    { (yyval.data) = Tptp_mk_Source_sources((yyvsp[-1].data)); }
#line 6633 "parser.tab.c"
    break;

  case 400: /* sources: source  */
#line 1510 "parser.y"
         { (yyval.data) = Tptp_mk_Sources_source((yyvsp[0].data)); }
#line 6639 "parser.tab.c"
    break;

  case 401: /* sources: source "," sources  */
#line 1511 "parser.y"
                       { (yyval.data) = Tptp_mk_Sources_sourceSources((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6645 "parser.tab.c"
    break;

  case 402: /* dag_source: name  */
#line 1515 "parser.y"
       { (yyval.data) = Tptp_mk_DagSource_name((yyvsp[0].data)); }
#line 6651 "parser.tab.c"
    break;

  case 403: /* dag_source: inference_record  */
#line 1516 "parser.y"
                     { (yyval.data) = Tptp_mk_DagSource_inferenceRecord((yyvsp[0].data)); }
#line 6657 "parser.tab.c"
    break;

  case 404: /* inference_record: "inference(" inference_rule "," useful_info "," parents ")"  */
#line 1520 "parser.y"
                                                              { (yyval.data) = Tptp_mk_InferenceRecord_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6663 "parser.tab.c"
    break;

  case 405: /* inference_rule: atomic_word  */
#line 1524 "parser.y"
              { (yyval.data) = Tptp_mk_InferenceRule_mk((yyvsp[0].data)); }
#line 6669 "parser.tab.c"
    break;

  case 406: /* internal_source: "introduced(" intro_type "," useful_info "," parents ")"  */
#line 1528 "parser.y"
                                                           { (yyval.data) = Tptp_mk_InternalSource_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6675 "parser.tab.c"
    break;

  case 407: /* intro_type: atomic_word  */
#line 1532 "parser.y"
              { (yyval.data) = Tptp_mk_IntroType_mk((yyvsp[0].data)); }
#line 6681 "parser.tab.c"
    break;

  case 408: /* external_source: file_source  */
#line 1536 "parser.y"
              { (yyval.data) = Tptp_mk_ExternalSource_fileSource((yyvsp[0].data)); }
#line 6687 "parser.tab.c"
    break;

  case 409: /* external_source: theory  */
#line 1537 "parser.y"
           { (yyval.data) = Tptp_mk_ExternalSource_theory((yyvsp[0].data)); }
#line 6693 "parser.tab.c"
    break;

  case 410: /* external_source: creator_source  */
#line 1538 "parser.y"
                   { (yyval.data) = Tptp_mk_ExternalSource_creatorSource((yyvsp[0].data)); }
#line 6699 "parser.tab.c"
    break;

  case 411: /* file_source: "file(" file_name file_info ")"  */
#line 1542 "parser.y"
                                  { (yyval.data) = Tptp_mk_FileSource_mk((yyvsp[-2].data), (yyvsp[-1].data)); }
#line 6705 "parser.tab.c"
    break;

  case 412: /* file_info: "," name  */
#line 1546 "parser.y"
           { (yyval.data) = Tptp_mk_FileInfo_name((yyvsp[0].data)); }
#line 6711 "parser.tab.c"
    break;

  case 413: /* file_info: %empty  */
#line 1547 "parser.y"
           { (yyval.data) = Tptp_mk_FileInfo_nothing; }
#line 6717 "parser.tab.c"
    break;

  case 414: /* theory: "theory(" theory_name optional_info ")"  */
#line 1551 "parser.y"
                                          { (yyval.data) = Tptp_mk_Theory_mk((yyvsp[-2].data), (yyvsp[-1].data)); }
#line 6723 "parser.tab.c"
    break;

  case 415: /* theory_name: atomic_word  */
#line 1555 "parser.y"
              { (yyval.data) = Tptp_mk_TheoryName_mk((yyvsp[0].data)); }
#line 6729 "parser.tab.c"
    break;

  case 416: /* creator_source: "creator(" creator_name "," useful_info "," parents ")"  */
#line 1559 "parser.y"
                                                          { (yyval.data) = Tptp_mk_CreatorSource_mk((yyvsp[-5].data), (yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6735 "parser.tab.c"
    break;

  case 417: /* creator_name: atomic_word  */
#line 1563 "parser.y"
              { (yyval.data) = Tptp_mk_CreatorName_mk((yyvsp[0].data)); }
#line 6741 "parser.tab.c"
    break;

  case 418: /* parents: "[]"  */
#line 1567 "parser.y"
       { (yyval.data) = Tptp_mk_Parents_empty; }
#line 6747 "parser.tab.c"
    break;

  case 419: /* parents: "[" parent_list "]"  */
#line 1568 "parser.y"
                        { (yyval.data) = Tptp_mk_Parents_parentList((yyvsp[-1].data)); }
#line 6753 "parser.tab.c"
    break;

  case 420: /* parent_list: parent_info comma_parent_info_list  */
#line 1572 "parser.y"
                                     { (yyval.data) = Tptp_mk_ParentList_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 6759 "parser.tab.c"
    break;

  case 421: /* comma_parent_info_list: %empty  */
#line 1576 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 6765 "parser.tab.c"
    break;

  case 422: /* comma_parent_info_list: comma_parent_info_list comma_parent_info  */
#line 1577 "parser.y"
                                             { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6771 "parser.tab.c"
    break;

  case 423: /* comma_parent_info: "," parent_info  */
#line 1581 "parser.y"
                  { (yyval.data) = Tptp_mk_CommaParentInfo_mk((yyvsp[0].data)); }
#line 6777 "parser.tab.c"
    break;

  case 424: /* parent_info: source parent_details  */
#line 1585 "parser.y"
                        { (yyval.data) = Tptp_mk_ParentInfo_mk((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6783 "parser.tab.c"
    break;

  case 425: /* parent_details: ":" general_term  */
#line 1589 "parser.y"
                   { (yyval.data) = Tptp_mk_ParentDetails_generalTerm((yyvsp[0].data)); }
#line 6789 "parser.tab.c"
    break;

  case 426: /* parent_details: %empty  */
#line 1590 "parser.y"
           { (yyval.data) = Tptp_mk_ParentDetails_nothing; }
#line 6795 "parser.tab.c"
    break;

  case 427: /* optional_info: "," useful_info  */
#line 1594 "parser.y"
                  { (yyval.data) = Tptp_mk_OptionalInfo_usefulInfo((yyvsp[0].data)); }
#line 6801 "parser.tab.c"
    break;

  case 428: /* optional_info: %empty  */
#line 1595 "parser.y"
           { (yyval.data) = Tptp_mk_OptionalInfo_nothing; }
#line 6807 "parser.tab.c"
    break;

  case 429: /* useful_info: general_list  */
#line 1599 "parser.y"
               { (yyval.data) = Tptp_mk_UsefulInfo_mk((yyvsp[0].data)); }
#line 6813 "parser.tab.c"
    break;

  case 430: /* include: "include(" file_name include_optionals ")."  */
#line 1603 "parser.y"
                                              { (yyval.data) = Tptp_mk_Include_mk((yyvsp[-2].data), (yyvsp[-1].data)); }
#line 6819 "parser.tab.c"
    break;

  case 431: /* include_optionals: %empty  */
#line 1607 "parser.y"
         {(yyval.data) = Tptp_mk_IncludeOptionals_nothing; }
#line 6825 "parser.tab.c"
    break;

  case 432: /* include_optionals: "," formula_selection  */
#line 1608 "parser.y"
                          { (yyval.data) = Tptp_mk_IncludeOptionals_formulaSelection((yyvsp[0].data)); }
#line 6831 "parser.tab.c"
    break;

  case 433: /* include_optionals: "," formula_selection "," space_name  */
#line 1609 "parser.y"
                                         { (yyval.data) = Tptp_mk_IncludeOptionals_formulaSelectionSpaceName((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6837 "parser.tab.c"
    break;

  case 434: /* formula_selection: "[" name_list "]"  */
#line 1613 "parser.y"
                    { (yyval.data) = Tptp_mk_FormulaSelection_nameList((yyvsp[-1].data)); }
#line 6843 "parser.tab.c"
    break;

  case 435: /* formula_selection: "*"  */
#line 1614 "parser.y"
         { (yyval.data) = Tptp_mk_FormulaSelection_star; }
#line 6849 "parser.tab.c"
    break;

  case 436: /* name_list: name  */
#line 1618 "parser.y"
       { (yyval.data) = Tptp_mk_NameList_name((yyvsp[0].data)); }
#line 6855 "parser.tab.c"
    break;

  case 437: /* name_list: name "," name_list  */
#line 1619 "parser.y"
                       { (yyval.data) = Tptp_mk_NameList_nameNameList((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6861 "parser.tab.c"
    break;

  case 438: /* space_name: name  */
#line 1623 "parser.y"
       { (yyval.data) = Tptp_mk_SpaceName_mk((yyvsp[0].data)); }
#line 6867 "parser.tab.c"
    break;

  case 439: /* general_term: general_data  */
#line 1627 "parser.y"
               { (yyval.data) = Tptp_mk_GeneralTerm_generalData((yyvsp[0].data)); }
#line 6873 "parser.tab.c"
    break;

  case 440: /* general_term: general_data ":" general_term  */
#line 1628 "parser.y"
                                  { (yyval.data) = Tptp_mk_GeneralTerm_generalDataGeneralTerm((yyvsp[-2].data), (yyvsp[0].data)); }
#line 6879 "parser.tab.c"
    break;

  case 441: /* general_term: general_list  */
#line 1629 "parser.y"
                 { (yyval.data) = Tptp_mk_GeneralTerm_generalList((yyvsp[0].data)); }
#line 6885 "parser.tab.c"
    break;

  case 442: /* general_data: atomic_word  */
#line 1633 "parser.y"
              { (yyval.data) = Tptp_mk_GeneralData_atomicWord((yyvsp[0].data)); }
#line 6891 "parser.tab.c"
    break;

  case 443: /* general_data: general_function  */
#line 1634 "parser.y"
                     { (yyval.data) = Tptp_mk_GeneralData_generalFunction((yyvsp[0].data)); }
#line 6897 "parser.tab.c"
    break;

  case 444: /* general_data: variable  */
#line 1635 "parser.y"
             { (yyval.data) = Tptp_mk_GeneralData_variable((yyvsp[0].data)); }
#line 6903 "parser.tab.c"
    break;

  case 445: /* general_data: number  */
#line 1636 "parser.y"
           { (yyval.data) = Tptp_mk_GeneralData_number((yyvsp[0].data)); }
#line 6909 "parser.tab.c"
    break;

  case 446: /* general_data: distinct_object  */
#line 1637 "parser.y"
                    { (yyval.data) = Tptp_mk_GeneralData_distinctObject((yyvsp[0].data)); }
#line 6915 "parser.tab.c"
    break;

  case 447: /* general_data: formula_data  */
#line 1638 "parser.y"
                 { (yyval.data) = Tptp_mk_GeneralData_formulaData((yyvsp[0].data)); }
#line 6921 "parser.tab.c"
    break;

  case 448: /* general_data: defined_constant  */
#line 1642 "parser.y"
                     { (yyval.data) = Tptp_mk_GeneralData_formulaData(Tptp_mk_FormulaData_fofTerm(
      Tptp_mk_FofTerm_fofFunctionTerm(Tptp_mk_FofFunctionTerm_fofDefinedTerm(
        Tptp_mk_FofDefinedTerm_fofDefinedAtomicTerm(Tptp_mk_FofDefinedAtomicTerm_mk(
          Tptp_mk_FofDefinedPlainTerm_definedConstant((yyvsp[0].data)))))))); }
#line 6930 "parser.tab.c"
    break;

  case 449: /* general_function: atomic_word "(" general_terms ")"  */
#line 1649 "parser.y"
                                    { (yyval.data) = Tptp_mk_GeneralFunction_mk((yyvsp[-3].data), (yyvsp[-1].data)); }
#line 6936 "parser.tab.c"
    break;

  case 450: /* formula_data: "$thf(" thf_formula ")"  */
#line 1653 "parser.y"
                          { (yyval.data) = Tptp_mk_FormulaData_thfFormula((yyvsp[-1].data)); }
#line 6942 "parser.tab.c"
    break;

  case 451: /* formula_data: "$tff(" tff_formula ")"  */
#line 1654 "parser.y"
                            { (yyval.data) = Tptp_mk_FormulaData_tffFormula((yyvsp[-1].data)); }
#line 6948 "parser.tab.c"
    break;

  case 452: /* formula_data: "$fof(" fof_formula ")"  */
#line 1655 "parser.y"
                            { (yyval.data) = Tptp_mk_FormulaData_fofFormula((yyvsp[-1].data)); }
#line 6954 "parser.tab.c"
    break;

  case 453: /* formula_data: "$cnf(" cnf_formula ")"  */
#line 1656 "parser.y"
                            { (yyval.data) = Tptp_mk_FormulaData_cnfFormula((yyvsp[-1].data)); }
#line 6960 "parser.tab.c"
    break;

  case 454: /* formula_data: "$fot(" fof_term ")"  */
#line 1657 "parser.y"
                         { (yyval.data) = Tptp_mk_FormulaData_fofTerm((yyvsp[-1].data)); }
#line 6966 "parser.tab.c"
    break;

  case 455: /* general_list: "[]"  */
#line 1661 "parser.y"
       { (yyval.data) = Tptp_mk_GeneralList_empty; }
#line 6972 "parser.tab.c"
    break;

  case 456: /* general_list: "[" general_terms "]"  */
#line 1662 "parser.y"
                          { (yyval.data) = Tptp_mk_GeneralList_generalTerms((yyvsp[-1].data)); }
#line 6978 "parser.tab.c"
    break;

  case 457: /* general_terms: general_term comma_general_term_list  */
#line 1666 "parser.y"
                                       { (yyval.data) = Tptp_mk_GeneralTerms_mk((yyvsp[-1].data), lean_array_to_list((yyvsp[0].data))); }
#line 6984 "parser.tab.c"
    break;

  case 458: /* comma_general_term_list: %empty  */
#line 1670 "parser.y"
         { (yyval.data) = lean_mk_empty_array(); }
#line 6990 "parser.tab.c"
    break;

  case 459: /* comma_general_term_list: comma_general_term_list comma_general_term  */
#line 1671 "parser.y"
                                               { (yyval.data) = lean_array_push((yyvsp[-1].data), (yyvsp[0].data)); }
#line 6996 "parser.tab.c"
    break;

  case 460: /* comma_general_term: "," general_term  */
#line 1675 "parser.y"
                   { (yyval.data) = Tptp_mk_CommaGeneralTerm_mk((yyvsp[0].data)); }
#line 7002 "parser.tab.c"
    break;

  case 461: /* name: atomic_word  */
#line 1679 "parser.y"
              { (yyval.data) = Tptp_mk_Name_atomicWord((yyvsp[0].data)); }
#line 7008 "parser.tab.c"
    break;

  case 462: /* name: integer  */
#line 1680 "parser.y"
            { (yyval.data) = Tptp_mk_Name_integer((yyvsp[0].data)); }
#line 7014 "parser.tab.c"
    break;

  case 463: /* lower_word: "unknown"  */
#line 1684 "parser.y"
          { (yyval.data) = Tptp_mk_LowerWord_mk(lean_mk_string("unknown")); }
#line 7020 "parser.tab.c"
    break;

  case 464: /* lower_word: LOWER_WORD  */
#line 1685 "parser.y"
               { (yyval.data) = Tptp_mk_LowerWord_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 7026 "parser.tab.c"
    break;

  case 465: /* single_quoted: SINGLE_QUOTED  */
#line 1689 "parser.y"
                { (yyval.data) = Tptp_mk_SingleQuoted_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 7032 "parser.tab.c"
    break;

  case 466: /* back_quoted: BACK_QUOTED  */
#line 1693 "parser.y"
              { (yyval.data) = Tptp_mk_BackQuoted_mk(Tptp_mk_UpperWord_mk(lean_mk_string((yyvsp[0].raw)))); free((yyvsp[0].raw)); }
#line 7038 "parser.tab.c"
    break;

  case 467: /* atomic_word: lower_word  */
#line 1697 "parser.y"
             { (yyval.data) = Tptp_mk_AtomicWord_lowerWord((yyvsp[0].data)); }
#line 7044 "parser.tab.c"
    break;

  case 468: /* atomic_word: single_quoted  */
#line 1698 "parser.y"
                  { (yyval.data) = Tptp_mk_AtomicWord_singleQuoted((yyvsp[0].data)); }
#line 7050 "parser.tab.c"
    break;

  case 469: /* atomic_word: back_quoted  */
#line 1699 "parser.y"
                { (yyval.data) = Tptp_mk_AtomicWord_backQuoted((yyvsp[0].data)); }
#line 7056 "parser.tab.c"
    break;

  case 470: /* dollar_word: DOLLAR_WORD  */
#line 1703 "parser.y"
              { (yyval.data) = Tptp_mk_DollarWord_mk(lean_mk_string((yyvsp[0].raw))) ; free((yyvsp[0].raw)); }
#line 7062 "parser.tab.c"
    break;

  case 471: /* dollar_dollar_word: DOLLAR_DOLLAR_WORD  */
#line 1707 "parser.y"
                     { (yyval.data) = Tptp_mk_DollarDollarWord_mk(lean_mk_string((yyvsp[0].raw))); free((yyvsp[0].raw)); }
#line 7068 "parser.tab.c"
    break;

  case 472: /* atomic_defined_word: dollar_word  */
#line 1711 "parser.y"
              { (yyval.data) = Tptp_mk_AtomicDefinedWord_mk((yyvsp[0].data)); }
#line 7074 "parser.tab.c"
    break;

  case 473: /* atomic_system_word: dollar_dollar_word  */
#line 1715 "parser.y"
                     { (yyval.data) = Tptp_mk_AtomicSystemWord_mk((yyvsp[0].data)); }
#line 7080 "parser.tab.c"
    break;

  case 474: /* integer: INTEGER  */
#line 1719 "parser.y"
          { (yyval.data) = parse_integer((yyvsp[0].raw)); free((yyvsp[0].raw)); }
#line 7086 "parser.tab.c"
    break;

  case 475: /* rational: RATIONAL  */
#line 1723 "parser.y"
           { (yyval.data) = parse_rational((yyvsp[0].raw)); free((yyvsp[0].raw)); }
#line 7092 "parser.tab.c"
    break;

  case 476: /* real: REAL  */
#line 1727 "parser.y"
       { (yyval.data) = parse_real((yyvsp[0].raw)); free((yyvsp[0].raw)); }
#line 7098 "parser.tab.c"
    break;

  case 477: /* number: integer  */
#line 1731 "parser.y"
          { (yyval.data) = Tptp_mk_Number_integer((yyvsp[0].data)); }
#line 7104 "parser.tab.c"
    break;

  case 478: /* number: rational  */
#line 1732 "parser.y"
             { (yyval.data) = Tptp_mk_Number_rational((yyvsp[0].data)); }
#line 7110 "parser.tab.c"
    break;

  case 479: /* number: real  */
#line 1733 "parser.y"
         { (yyval.data) = Tptp_mk_Number_real((yyvsp[0].data)); }
#line 7116 "parser.tab.c"
    break;

  case 480: /* file_name: atomic_word  */
#line 1737 "parser.y"
              { (yyval.data) = Tptp_mk_FileName_mk((yyvsp[0].data)); }
#line 7122 "parser.tab.c"
    break;


#line 7126 "parser.tab.c"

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

#line 1740 "parser.y"


void yyerror(yyscan_t scanner, TptpParseContext *context, const char *message) {
  (void)scanner;
  (void)message;
  context->error = true;
}
