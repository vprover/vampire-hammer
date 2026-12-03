import Tptp
import VampireHammer.Backend.Metadata

/-!
# Vampire proof syntax

The first stage of decoding a Vampire proof into the IR. TFF (TF0/TF1) and THF
(TH0/TH1) items from the TPTP parser become one small named syntax, `Raw`.
Names are not yet resolved and nothing is typed; `IR/Proof/Decode.lean` does
both.

Types and terms share `Raw`, because TH1 passes types as ordinary arguments
(`c_nil @ (t_list @ t_nat)`), and TF1 does too (`c_nil(t_list(t_nat))`). Only
name resolution knows whether a name is a sort or a symbol.

The syntax tree is kept as printed. Parentheses are preserved; an
unparenthesized `&`/`|` chain becomes one `Raw.chain` node, whose association
the decoder chooses.
-/

namespace VampireHammer.IR.Proof

open Tptp.Data
open VampireHammer.Backend (Inference ParentRef)

inductive Conn where
  | and | or | imp | revImp | iff | xor | nor | nand
  deriving Inhabited, BEq, Repr

inductive Quant where
  | all | ex | lam
  /-- The type quantifier `!>` of TF1/TH1 type schemas. -/
  | tyAll
  deriving Inhabited, BEq, Repr

inductive Raw where
  | var (name : String)
  | sym (name : String)
  | app (fn : Raw) (args : List Raw)
  /-- `$tType`, the kind of types. -/
  | tType
  /-- `$o`. -/
  | prop
  | arrow (dom cod : Raw)
  | truth (value : Bool)
  | not (arg : Raw)
  | conn (op : Conn) (lhs rhs : Raw)
  /-- An unparenthesized `&` or `|` chain of at least two members. Its
  association is decided by the decoder, which knows the proof phase. -/
  | chain (op : Conn) (members : List Raw)
  /-- An unapplied THF connective, such as `(&)`; `none` is `(~)`. -/
  | connOp (op : Option Conn)
  | eq (lhs rhs : Raw)
  | neq (lhs rhs : Raw)
  /-- The unapplied THF equality `(=)`. -/
  | eqOp
  | quant (q : Quant) (binders : List (String × Raw)) (body : Raw)
  /-- The THF operators `!!` (`all`) and `??` (`ex`). -/
  | quantOp (q : Quant)
  | ite (condition lhs rhs : Raw)
  deriving Inhabited, Repr

/-- Names of existentially bound variables in outer-to-inner, left-to-right
order. Skolem replay matches them to the witnesses `exists_prenex` exposes. -/
partial def Raw.existentials : Raw → Array String
  | .quant .ex binders body => (binders.map (·.1)).toArray ++ body.existentials
  | .quant _ _ body => body.existentials
  | .not a => a.existentials
  | .conn _ a b => a.existentials ++ b.existentials
  | .chain _ members => members.foldl (· ++ ·.existentials) #[]
  | _ => #[]

/-- Apply `fn` to `args`, flattening nested application spines. -/
def Raw.mkApp (fn : Raw) (args : List Raw) : Raw :=
  if args.isEmpty then fn else
  match fn with
  | .app head first => .app head (first ++ args)
  | _ => .app fn args

private def word : AtomicWord → Except String String
  | .lowerWord (.mk name) => .ok name
  | .singleQuoted (.mk name) => .ok name
  | .backQuoted _ => .error "back-quoted TPTP names are unsupported"

def nameString : Tptp.Data.Name → Except String String
  | .atomicWord w => word w
  | .integer (.mk n) => .ok (toString n)

private def functorName : Functor → Except String String
  | .mk w => word w

private def constantName : Constant → Except String String
  | .mk f => functorName f

private def definedFunctorName : DefinedFunctor → String
  | .mk (.mk (.mk name)) => name

private def definedConstantName : DefinedConstant → String
  | .mk f => definedFunctorName f

private def variableName : Variable → String
  | .mk (.mk name) => name

/-- `$o`, `$tType`, `$true` and `$false`; the parser may keep or drop the `$`. -/
private def defined (name : String) : Except String Raw :=
  match name.dropWhile (· == '$') |>.toString with
  | "o" => .ok .prop
  | "tType" => .ok .tType
  | "true" => .ok (.truth true)
  | "false" => .ok (.truth false)
  | other => .error s!"unsupported defined TPTP constant `${other}`"

private def roleString : FormulaRole → String
  | .lowerWord (.mk role) => role
  | .lowerWordGeneralTerm (.mk role) _ => role

/-! ## TFF -/

namespace TFF

mutual

partial def atomicType : TffAtomicType → Except String Raw
  | .typeConstant (.mk (.mk w)) => .sym <$> word w
  | .definedType (.mk (.mk (.mk name))) => defined name
  | .variable v => pure (.var (variableName v))
  | .typeFunctorTffTypeArguments (.mk w) args => do
    pure (.app (.sym (← word w)) (← typeArguments args))
  | .tffAtomicType t => atomicType t
  | .txfTupleType _ => throw "tuple types are unsupported"

partial def typeArguments : TffTypeArguments → Except String (List Raw)
  | .tffAtomicType t => do pure [← atomicType t]
  | .tffAtomicTypeTffTypeArguments t rest => do pure ((← atomicType t) :: (← typeArguments rest))

partial def unitaryTypes : TffUnitaryType → Except String (List Raw)
  | .tffAtomicType t => do pure [← atomicType t]
  | .tffXprodType p => xprod p

partial def xprod : TffXprodType → Except String (List Raw)
  | .tffUnitaryTypeTffAtomicType first last => do
    pure ((← unitaryTypes first) ++ [← atomicType last])
  | .tffXprodTypeTffAtomicType first last => do
    pure ((← xprod first) ++ [← atomicType last])

partial def mapping : TffMappingType → Except String Raw
  | .mk args result => do
    let args ← unitaryTypes args
    pure (args.foldr Raw.arrow (← atomicType result))

partial def monotype : TffMonotype → Except String Raw
  | .tffAtomicType t => atomicType t
  | .tffMappingType m => mapping m
  | .tf1QuantifiedType q => quantifiedType q

partial def quantifiedType : Tf1QuantifiedType → Except String Raw
  | .mk .exclamationArrow vars body => do
    pure (.quant .tyAll (← typedVariables vars) (← monotype body))
  | .mk .questionStar .. => throw "existential type quantification is unsupported"

partial def nonAtomicType : TffNonAtomicType → Except String Raw
  | .tffMappingType m => mapping m
  | .tf1QuantifiedType q => quantifiedType q
  | .tffNonAtomicType t => nonAtomicType t

partial def topLevelType : TffTopLevelType → Except String Raw
  | .tffAtomicType t => atomicType t
  | .tffNonAtomicType t => nonAtomicType t

partial def typedVariable : TffVariable → Except String (String × Raw)
  | .tffTypedVariable (.mk v t) => do pure (variableName v, ← atomicType t)
  | .variable v => throw s!"untyped TFF variable `{variableName v}`"

partial def typedVariables : TffVariableList → Except String (List (String × Raw))
  | .tffVariable v => do pure [← typedVariable v]
  | .tffVariableTffVariableList v rest => do pure ((← typedVariable v) :: (← typedVariables rest))

end

mutual

partial def arguments : TffArguments → Except String (List Raw)
  | .mk first rest => do
    pure ((← term first) :: (← rest.mapM fun | .mk t => term t))

partial def term : TffTerm → Except String Raw
  | .tffLogicFormula f => logic f
  | .definedTerm _ => throw "numbers and distinct objects are unsupported"
  | .txfTuple _ => throw "tuples are unsupported"

partial def atomic : TffAtomicFormula → Except String Raw
  | .tffPlainAtomic (.constant c) => .sym <$> constantName c
  | .tffPlainAtomic (.functorTffArguments f args) => do
    pure (.app (.sym (← functorName f)) (← arguments args))
  | .tffDefinedAtomic (.mk (.definedConstant c)) => defined (definedConstantName c)
  | .tffDefinedAtomic (.mk (.definedFunctorTffArguments f args)) => do
    match definedFunctorName f |>.dropWhile (· == '$') |>.toString with
    | "ite" =>
      let [c, a, b] ← arguments args | throw "`$ite` takes three arguments"
      pure (.ite c a b)
    | other => throw s!"unsupported defined TFF function `${other}`"
  | .tffDefinedAtomic _ => throw "unsupported defined TFF atom"
  | .tffSystemAtomic _ => throw "system TFF atoms are unsupported"

partial def unitaryTerm : TffUnitaryTerm → Except String Raw
  | .tffAtomicFormula a => atomic a
  | .variable v => pure (.var (variableName v))
  | .tffLogicFormula f => logic f
  | .definedTerm _ => throw "numbers and distinct objects are unsupported"
  | .txfTuple _ => throw "tuples are unsupported"

partial def preunit : TffPreunitFormula → Except String Raw
  | .tffUnitaryFormula f => unitary f
  | .tffPrefixUnary p => prefixUnary p

partial def prefixUnary : TffPrefixUnary → Except String Raw
  | .mk (.unaryConnective _) f => .not <$> preunit f
  | .mk (.ntfShortConnective _) _ => throw "modal TFF connectives are unsupported"

partial def unit : TffUnitFormula → Except String Raw
  | .tffUnitaryFormula f => unitary f
  | .tffUnaryFormula (.tffPrefixUnary p) => prefixUnary p
  | .tffUnaryFormula (.tffInfixUnary (.mk l _ r)) => .neq <$> unitaryTerm l <*> unitaryTerm r
  | .tffDefinedInfix (.mk l _ r) => .eq <$> unitaryTerm l <*> unitaryTerm r

partial def conjuncts : TffAndFormula → Except String (List Raw)
  | .tffUnitFormulaTffUnitFormula l r => do pure [← unit l, ← unit r]
  | .tffAndFormulaTffUnitFormula l r => do pure ((← conjuncts l) ++ [← unit r])

partial def disjuncts : TffOrFormula → Except String (List Raw)
  | .tffUnitFormulaTffUnitFormula l r => do pure [← unit l, ← unit r]
  | .tffOrFormulaTffUnitFormula l r => do pure ((← disjuncts l) ++ [← unit r])

partial def unitary : TffUnitaryFormula → Except String Raw
  | .tffQuantifiedFormula (.mk q vars body) => do
    let q ← match q with
      | .fofQuantifier .exclamation => pure Quant.all
      | .fofQuantifier .question => pure Quant.ex
      | .hash => throw "TFF choice quantification is unsupported"
    pure (.quant q (← typedVariables vars) (← unit body))
  | .tffAtomicFormula a => atomic a
  | .txfUnitaryFormula (.mk v) => pure (.var (variableName v))
  | .tffLogicFormula f => logic f

partial def logic : TffLogicFormula → Except String Raw
  | .tffUnitaryFormula f => unitary f
  | .tffUnaryFormula (.tffPrefixUnary p) => prefixUnary p
  | .tffUnaryFormula (.tffInfixUnary (.mk l _ r)) => .neq <$> unitaryTerm l <*> unitaryTerm r
  | .tffBinaryFormula (.tffBinaryAssoc (.tffAndFormula f)) => .chain .and <$> conjuncts f
  | .tffBinaryFormula (.tffBinaryAssoc (.tffOrFormula f)) => .chain .or <$> disjuncts f
  | .tffBinaryFormula (.tffBinaryNonassoc (.mk l op r)) => do
    let op := match op with
      | .iff => Conn.iff | .fi => .imp | .if => .revImp
      | .xor => .xor | .nor => .nor | .nand => .nand
    pure (.conn op (← unit l) (← unit r))
  | .tffDefinedInfix (.mk l _ r) => .eq <$> unitaryTerm l <*> unitaryTerm r
  | .txfDefinition _ => throw "TFF definitions are unsupported"
  | .txfSequent _ => throw "TFF sequents are unsupported"

end

end TFF

/-! ## THF -/

namespace THF

private def nonassoc : NonassocConnective → Conn
  | .iff => .iff | .fi => .imp | .if => .revImp
  | .xor => .xor | .nor => .nor | .nand => .nand

mutual

partial def topLevelType : ThfTopLevelType → Except String Raw
  | .thfUnitaryType (.mk f) => unitary f
  | .thfMappingType m => mapping m
  | .thfApplyType (.mk a) => application a

/-- The domains of a mapping type: a product `(A * B) > C` is read as the
curried `A > B > C`, as Vampire writes the kinds of type constructors. -/
partial def domains : ThfUnitaryFormula → Except String (List Raw)
  | .thfLogicFormula (.thfBinaryFormula (.thfBinaryType (.thfXprodType p))) => xprod p
  | .thfLogicFormula (.thfUnitaryFormula f) => domains f
  | f => do pure [← unitary f]

partial def xprod : ThfXprodType → Except String (List Raw)
  | .thfUnitaryTypeThfUnitaryType (.mk a) (.mk b) => do pure ((← domains a) ++ (← domains b))
  | .thfXprodTypeThfUnitaryType p (.mk b) => do pure ((← xprod p) ++ (← domains b))

partial def mapping : ThfMappingType → Except String Raw
  | .thfUnitaryTypeThfUnitaryType (.mk d) (.mk r) => do
    pure ((← domains d).foldr Raw.arrow (← unitary r))
  | .thfUnitaryTypeThfMappingType (.mk d) r => do
    pure ((← domains d).foldr Raw.arrow (← mapping r))

partial def variables : ThfVariableList → Except String (List (String × Raw))
  | .thfTypedVariable (.mk v t) => do pure [(variableName v, ← topLevelType t)]
  | .thfTypedVariableThfVariableList (.mk v t) rest => do
    pure ((variableName v, ← topLevelType t) :: (← variables rest))

partial def logic : ThfLogicFormula → Except String Raw
  | .thfUnitaryFormula f => unitary f
  | .thfUnaryFormula f => unary f
  | .thfBinaryFormula (.thfBinaryNonassoc (.mk l op r)) => .conn (nonassoc op) <$> unit l <*> unit r
  | .thfBinaryFormula (.thfBinaryAssoc (.thfApplyFormula a)) => application a
  | .thfBinaryFormula (.thfBinaryAssoc (.thfAndFormula f)) => .chain .and <$> conjuncts f
  | .thfBinaryFormula (.thfBinaryAssoc (.thfOrFormula f)) => .chain .or <$> disjuncts f
  | .thfBinaryFormula (.thfBinaryType (.thfMappingType m)) => mapping m
  | .thfBinaryFormula (.thfBinaryType _) => throw "product and union types are unsupported"
  | .thfDefinedInfix (.mk l _ r) => .eq <$> unitaryTerm l <*> unitaryTerm r
  | .thfDefinition (.mk l _ r) => .eq <$> atomic l <*> logic r
  | .thfSequent _ => throw "THF sequents are unsupported"

partial def atomic : ThfAtomicFormula → Except String Raw
  | .thfPlainAtomic (.constant c) => .sym <$> constantName c
  | .thfPlainAtomic (.thfTuple _) => throw "THF tuples are unsupported"
  | .thfDefinedAtomic (.definedConstant c) => defined (definedConstantName c)
  | .thfDefinedAtomic (.thfConnTerm c) => match c with
    | .nonassocConnective op => pure (.connOp (some (nonassoc op)))
    | .assocConnective .and => pure (.connOp (some .and))
    | .assocConnective .or => pure (.connOp (some .or))
    | .thfUnaryConnective _ => pure (.connOp none)
    | .infixEquality _ => pure .eqOp
    | .infixInequality _ => throw "the unapplied THF disequality `(!=)` is unsupported"
  | .thfDefinedAtomic (.thfDefinedTerm (.th1DefinedTerm t)) => match t with
    | .doubleExclamation => pure (.quantOp .all)
    | .doubleQuestion => pure (.quantOp .ex)
    | .atEquals => pure .eqOp
    | _ => throw "THF choice and description operators are unsupported"
  | .thfDefinedAtomic (.thfDefinedTerm (.definedTerm _)) =>
    throw "numbers and distinct objects are unsupported"
  | .thfDefinedAtomic _ => throw "unsupported defined THF atom"
  | .thfSystemAtomic _ => throw "system THF atoms are unsupported"
  | .thfFofFunction (.functorThfArguments f (.mk (.mk first rest))) => do
    let args ← (first :: rest.map fun | .mk a => a).mapM logic
    pure (.app (.sym (← functorName f)) args)
  | .thfFofFunction (.definedFunctorThfArguments f (.mk (.mk first rest))) => do
    match definedFunctorName f |>.dropWhile (· == '$') |>.toString with
    | "ite" =>
      let [c, a, b] ← (first :: rest.map fun | .mk a => a).mapM logic
        | throw "`$ite` takes three arguments"
      pure (.ite c a b)
    | other => throw s!"unsupported defined THF function `${other}`"
  | .thfFofFunction _ => throw "system THF functions are unsupported"

partial def unitary : ThfUnitaryFormula → Except String Raw
  | .thfQuantifiedFormula (.mk (.mk q vars) body) => do
    let q ← match q with
      | .tffQuantifier (.fofQuantifier .exclamation) => pure Quant.all
      | .tffQuantifier (.fofQuantifier .question) => pure Quant.ex
      | .th0Quantifier .caret => pure Quant.lam
      | .typeQuantifier .exclamationArrow => pure Quant.tyAll
      | _ => throw "unsupported THF quantifier"
    pure (.quant q (← variables vars) (← unit body))
  | .thfAtomicFormula a => atomic a
  | .variable v => pure (.var (variableName v))
  | .thfLogicFormula f => logic f

partial def unitaryTerm : ThfUnitaryTerm → Except String Raw
  | .thfAtomicFormula a => atomic a
  | .variable v => pure (.var (variableName v))
  | .thfLogicFormula f => logic f

partial def unit : ThfUnitFormula → Except String Raw
  | .thfUnitaryFormula f => unitary f
  | .thfUnaryFormula f => unary f
  | .thfDefinedInfix (.mk l _ r) => .eq <$> unitaryTerm l <*> unitaryTerm r

partial def preunit : ThfPreunitFormula → Except String Raw
  | .thfUnitaryFormula f => unitary f
  | .thfPrefixUnary p => prefixUnary p

partial def prefixUnary : ThfPrefixUnary → Except String Raw
  | .mk (.unaryConnective _) f => .not <$> preunit f
  | .mk (.ntfShortConnective _) _ => throw "modal THF connectives are unsupported"

partial def unary : ThfUnaryFormula → Except String Raw
  | .thfPrefixUnary p => prefixUnary p
  | .thfInfixUnary (.mk l _ r) => .neq <$> unitaryTerm l <*> unitaryTerm r

/-- The operands of an application chain `u₀ @ u₁ @ … @ uₙ`. -/
partial def operands : ThfApplyFormula → List ThfUnitFormula
  | .thfUnitFormulaThfUnitFormula f a => [f, a]
  | .thfApplyFormulaThfUnitFormula f a => operands f ++ [a]

/-- An application chain. Vampire prints an equation between applications
without parentheses (`c @ X = d @ Y`), which the grammar reads as
`c @ (X = d) @ Y`: an operand that is a bare infix equation `l = r` (a
parenthesized one is a unitary formula) splits the chain into
`(… @ l) = (r @ …)`, as `=` binds weakest. -/
partial def application (a : ThfApplyFormula) : Except String Raw := do
  let units := operands a
  let split? := units.findIdx? fun
    | .thfDefinedInfix _ => true
    | _ => false
  match split? with
  | some i =>
    let some (ThfUnitFormula.thfDefinedInfix (.mk l _ r)) := units[i]?
      | throw "internal error: equation operand"
    let before ← (units.take i).mapM unit
    let after ← (units.drop (i + 1)).mapM unit
    let left ← unitaryTerm l
    let right ← unitaryTerm r
    let left := match before with
      | [] => left
      | head :: args => Raw.mkApp head (args ++ [left])
    let right := if after.isEmpty then right else Raw.mkApp right after
    pure (.eq left right)
  | none =>
    let raws ← units.mapM unit
    match raws with
    | head :: args => pure (Raw.mkApp head args)
    | [] => throw "empty application"

partial def conjuncts : ThfAndFormula → Except String (List Raw)
  | .thfUnitFormulaThfUnitFormula l r => do pure [← unit l, ← unit r]
  | .thfAndFormulaThfUnitFormula l r => do pure ((← conjuncts l) ++ [← unit r])

partial def disjuncts : ThfOrFormula → Except String (List Raw)
  | .thfUnitFormulaThfUnitFormula l r => do pure [← unit l, ← unit r]
  | .thfOrFormulaThfUnitFormula l r => do pure ((← disjuncts l) ++ [← unit r])

end

end THF

/-! ## CNF

Untyped clauses. Vampire prints its AVATAR SAT trail this way: clauses over the
nullary split atoms, ending in `$false`. -/

namespace CNF

mutual

partial def term : FofTerm → Except String Raw
  | .variable v => pure (.var (variableName v))
  | .fofFunctionTerm (.fofPlainTerm t) => plainTerm t
  | .fofFunctionTerm (.fofDefinedTerm (.fofDefinedAtomicTerm (.mk t))) => definedTerm t
  | .fofFunctionTerm _ => throw "numbers and system terms are unsupported"

partial def plainTerm : FofPlainTerm → Except String Raw
  | .constant c => .sym <$> constantName c
  | .functorFofArguments f args => do pure (.app (.sym (← functorName f)) (← arguments args))

partial def definedTerm : FofDefinedPlainTerm → Except String Raw
  | .definedConstant c => defined (definedConstantName c)
  | .definedFunctorFofArguments f _ =>
    throw s!"unsupported defined CNF function `${definedFunctorName f}`"

partial def arguments : FofArguments → Except String (List Raw)
  | .fofTerm t => do pure [← term t]
  | .fofTermFofArguments t rest => do pure ((← term t) :: (← arguments rest))

end

def atomic : FofAtomicFormula → Except String Raw
  | .fofPlainAtomicFormula (.mk t) => plainTerm t
  | .fofDefinedAtomicFormula (.fofDefinedPlainFormula (.mk t)) => definedTerm t
  | .fofDefinedAtomicFormula (.fofDefinedInfixFormula (.mk l _ r)) => .eq <$> term l <*> term r
  | .fofSystemAtomicFormula _ => throw "system CNF atoms are unsupported"

def literal : CnfLiteral → Except String Raw
  | .fofAtomicFormula a => atomic a
  | .fofAtomicFormulaNegated a => .not <$> atomic a
  | .fofInfixUnary (.mk l _ r) => .neq <$> term l <*> term r

partial def disjuncts : CnfDisjunction → Except String (List Raw)
  | .cnfLiteral l => do pure [← literal l]
  | .cnfDisjunctionCnfLiteral rest l => do pure ((← disjuncts rest) ++ [← literal l])

partial def formula : CnfFormula → Except String Raw
  | .cnfDisjunction d => do
    match ← disjuncts d with
    | [l] => pure l
    | ls => pure (.chain .or ls)
  | .cnfFormula f => formula f

end CNF

/-! ## FOF

Untyped formulas. Vampire prints a step without typed variables this way, for
example the negated goal `~$true`. Quantified FOF formulas have untyped
variables, which cannot be typed against the problem, and are rejected. -/

namespace FOF

private def nonassoc : NonassocConnective → Conn
  | .iff => .iff | .fi => .imp | .if => .revImp
  | .xor => .xor | .nor => .nor | .nand => .nand

mutual

partial def logic : FofLogicFormula → Except String Raw
  | .fofUnitaryFormula f => unitary f
  | .fofUnaryFormula f => unary f
  | .fofBinaryFormula (.fofBinaryNonassoc (.mk l op r)) => .conn (nonassoc op) <$> unit l <*> unit r
  | .fofBinaryFormula (.fofBinaryAssoc (.fofAndFormula f)) => .chain .and <$> conjuncts f
  | .fofBinaryFormula (.fofBinaryAssoc (.fofOrFormula f)) => .chain .or <$> disjuncts f

partial def unitary : FofUnitaryFormula → Except String Raw
  | .fofAtomicFormula a => CNF.atomic a
  | .fofLogicFormula f => logic f
  | .fofQuantifiedFormula _ => throw "quantified FOF formulas have untyped variables"

partial def unary : FofUnaryFormula → Except String Raw
  | .unaryConnectiveFofUnitFormula _ f => .not <$> unit f
  | .fofInfixUnary (.mk l _ r) => .neq <$> CNF.term l <*> CNF.term r

partial def unit : FofUnitFormula → Except String Raw
  | .fofUnitaryFormula f => unitary f
  | .fofUnaryFormula f => unary f

partial def conjuncts : FofAndFormula → Except String (List Raw)
  | .fofUnitFormulaFofUnitFormula l r => do pure [← unit l, ← unit r]
  | .fofAndFormulaFofUnitFormula l r => do pure ((← conjuncts l) ++ [← unit r])

partial def disjuncts : FofOrFormula → Except String (List Raw)
  | .fofUnitFormulaFofUnitFormula l r => do pure [← unit l, ← unit r]
  | .fofOrFormulaFofUnitFormula l r => do pure ((← disjuncts l) ++ [← unit r])

end

end FOF

/-! ## Annotations and items -/

/-- The DAG information in a step's annotation. -/
structure Annotation where
  parents : Array String := #[]
  /-- Name of the input formula, for a step read from the problem file. -/
  source? : Option String := none
  inference? : Option Inference := none
  deriving Inhabited

private def sourceName? : Source → Option String
  | .externalSource (.fileSource (.mk _ (.name entry))) => (nameString entry).toOption
  | _ => none

/-- Interpret a step annotation. Mirrors the lean-auto decoder's reading, so
both paths agree on rule metadata. -/
def annotation : Annotations → Annotation
  | .sourceOptionalInfo (.dagSource (.inferenceRecord (.mk rule info parents))) _ =>
    let inference := Inference.ofTptp rule info parents
    { parents := inference.parents.map (·.name), inference? := some inference }
  | .sourceOptionalInfo (.internalSource (.mk (.mk introType) info marker)) _ =>
    match word introType with
    | .ok "definition" =>
      let inference := Inference.ofDefinition info marker
      if inference.avatarDefinition?.isSome || inference.predicateDefinition?.isSome then
        { inference? := some inference }
      else {}
    | .ok "theory" => { inference? := Inference.ofTheory? info }
    | _ => {}
  | .sourceOptionalInfo source _ => { source? := sourceName? source }
  | .nothing => {}

/-- One relevant item of a Vampire proof. -/
inductive Item where
  /-- `name : type` from a `type` item; `type` may be `$tType`-valued. -/
  | declaration (name : String) (type : Raw)
  | formula (name role : String) (formula : Raw) (annotation : Annotation)
  deriving Inhabited

private def untypedAtomName : UntypedAtom → Except String String
  | .constant c => constantName c
  | .systemConstant _ => throw "system constants cannot be declared"

private partial def tffTyping : TffAtomTyping → Except String (String × Raw)
  | .untypedAtomTffTopLevelType atom type => do pure (← untypedAtomName atom, ← TFF.topLevelType type)
  | .tffAtomTyping t => tffTyping t

private partial def thfTyping : ThfAtomTyping → Except String (String × Raw)
  | .untypedAtomThfTopLevelType atom type => do pure (← untypedAtomName atom, ← THF.topLevelType type)
  | .thfAtomTyping t => thfTyping t

/-- Read one TPTP input. Includes are ignored; untyped dialects are rejected
because the IR always exports typed problems. -/
def item? : TptpInput → Except String (Option Item)
  | .annotatedFormula (.tffAnnotated (.mk name role formula annotations)) => do
    let name ← nameString name
    let context (e : String) := s!"`{name}`: {e}"
    match formula with
    | .tffLogicFormula f =>
      let raw ← (TFF.logic f).mapError context
      pure (some (.formula name (roleString role) raw (annotation annotations)))
    | .tffAtomTyping t =>
      let (symbol, type) ← (tffTyping t).mapError context
      pure (some (.declaration symbol type))
    | .tffSubtype _ => throw (context "subtype declarations are unsupported")
  | .annotatedFormula (.thfAnnotated (.mk name role formula annotations)) => do
    let name ← nameString name
    let context (e : String) := s!"`{name}`: {e}"
    match formula with
    | .thfLogicFormula f =>
      let raw ← (THF.logic f).mapError context
      pure (some (.formula name (roleString role) raw (annotation annotations)))
    | .thfAtomTyping t =>
      let (symbol, type) ← (thfTyping t).mapError context
      pure (some (.declaration symbol type))
    | .thfSubtype _ => throw (context "subtype declarations are unsupported")
  | .annotatedFormula (.cnfAnnotated (.mk name role formula annotations)) => do
    let name ← nameString name
    let raw ← (CNF.formula formula).mapError (s!"`{name}`: " ++ ·)
    pure (some (.formula name (roleString role) raw (annotation annotations)))
  | .annotatedFormula (.fofAnnotated (.mk name role formula annotations)) => do
    let name ← nameString name
    let .fofLogicFormula f := formula | throw s!"`{name}`: FOF sequents are unsupported"
    let raw ← (FOF.logic f).mapError (s!"`{name}`: " ++ ·)
    pure (some (.formula name (roleString role) raw (annotation annotations)))
  | .annotatedFormula _ => throw "TCF and TPI proof items are unsupported for IR problems"
  | .include _ => pure none

def items (file : TptpFile) : Except String (Array Item) := do
  let .mk inputs := file
  let mut result := #[]
  for input in inputs do
    if let some item ← item? input then result := result.push item
  return result

end VampireHammer.IR.Proof
