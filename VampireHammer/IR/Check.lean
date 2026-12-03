import VampireHammer.IR.Basic

/-!
# IR type checking

A structural checker for IR terms. It needs no Lean elaboration, so it is cheap
enough to use as an assertion after reification and after decoding prover
output.
-/

namespace VampireHammer.IR

namespace Signature

/-- Check that a type is well formed with `tyParams` type variables in scope. -/
def checkTy (sig : Signature) (tyParams : Nat) : Ty → Except String Unit
  | .var i =>
    unless i < tyParams do throw s!"type variable {i} is out of scope ({tyParams} in scope)"
  | .prop => pure ()
  | .con c args => do
    let some decl := sig.tycons[c]? | throw s!"unknown type constructor {c}"
    unless decl.arity == args.length do
      throw s!"type constructor {decl.name} expects {decl.arity} arguments, got {args.length}"
    for ⟨arg, _⟩ in args.attach do checkTy sig tyParams arg
  | .arrow d c => do
    checkTy sig tyParams d
    checkTy sig tyParams c

/-- A type for diagnostics, with type constructors by their name hints. -/
partial def showTy (sig : Signature) : Ty → String
  | .var i => s!"?{i}"
  | .prop => "Prop"
  | .con c args =>
    let name := (sig.tycons[c]?.map (·.name)).getD s!"#{c}"
    if args.isEmpty then name else s!"({name} {" ".intercalate (args.map sig.showTy)})"
  | .arrow d c => s!"({sig.showTy d} → {sig.showTy c})"

/-- Infer the type of a term. `bound` lists the types of the bound variables,
innermost first. -/
def inferTm (sig : Signature) (tyParams : Nat) (bound : List Ty) : Tm → Except String Ty
  | .bvar i => match bound[i]? with
    | some ty => pure ty
    | none => throw s!"loose bound variable {i}"
  | .const c tys => do
    let some decl := sig.consts[c]? | throw s!"unknown constant {c}"
    unless decl.tyParams == tys.length do
      throw s!"constant {decl.name} expects {decl.tyParams} type arguments, got {tys.length}"
    for ty in tys do checkTy sig tyParams ty
    pure (decl.type.subst tys.toArray)
  | .builtin b tys => do
    unless b.tyParams == tys.length do
      throw s!"built-in {repr b} expects {b.tyParams} type arguments, got {tys.length}"
    for ty in tys do checkTy sig tyParams ty
    pure (b.type.subst tys.toArray)
  | .app f a => do
    let fTy ← inferTm sig tyParams bound f
    let aTy ← inferTm sig tyParams bound a
    match fTy with
    | .arrow d c =>
      unless d == aTy do
        let rec head : Tm → String
          | .app g _ => head g
          | .const c _ => (sig.consts[c]?.map (·.name)).getD s!"#{c}"
          | .bvar i => s!"bound variable {i}"
          | _ => "a term"
        throw s!"argument type mismatch: expected {sig.showTy d}, got {sig.showTy aTy} (applying {head f})"
      pure c
    | _ => throw s!"application of a non-function of type {sig.showTy fTy}"
  | .lam ty body => do
    checkTy sig tyParams ty
    pure (.arrow ty (← inferTm sig tyParams (ty :: bound) body))

def checkConst (sig : Signature) (decl : ConstDecl) : Except String Unit :=
  sig.checkTy decl.tyParams decl.type

def checkFact (sig : Signature) (fact : Fact) : Except String Unit := do
  let ty ← sig.inferTm fact.tyParams.size [] fact.body
  unless ty == .prop do throw s!"fact {fact.name} has type {repr ty}, expected Prop"

end Signature

/-- Check every declaration and fact of a problem. -/
def Problem.check (p : Problem) : Except String Unit := do
  for decl in p.sig.consts do
    try p.sig.checkConst decl catch e => throw s!"constant {decl.name}: {e}"
  for fact in p.facts do
    try p.sig.checkFact fact catch e => throw s!"fact {fact.name}: {e}"

end VampireHammer.IR
