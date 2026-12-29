import VampireHammer.IR.Basic

/-! Lean sources and the argument prefixes shared by matching and equation discovery. -/

namespace VampireHammer.IR

open Lean Meta

/-- A Lean fact to translate. -/
structure Source where
  name : Name
  role : Role := .axiom
  statement : Expr
  proof? : Option Expr := none
  deriving Inhabited

namespace Instances

/-- For an application `@f a₁ … aₙ` of a constant, the prefix up to its last
instance argument, if no explicit argument other than a raw literal precedes
it: the part the reifier specializes. A raw literal is a fixed parameter like
a type (`2` in `@OfNat.ofNat ℤ 2 inst`). -/
def instancePrefix? (e : Expr) : MetaM (Option Expr) := do
  let fn := e.getAppFn
  unless fn.isConst do return none
  let args := e.getAppArgs
  let info ← getFunInfoNArgs fn args.size
  let some last := (List.range args.size).reverse.find? fun i =>
      info.paramInfo[i]?.any (·.binderInfo.isInstImplicit)
    | return none
  for i in [:last + 1] do
    -- An explicit type (`α` of the class proposition `OrderClosedTopology α`)
    -- belongs to the prefix like an implicit one; an explicit term does not.
    if info.paramInfo[i]?.any (·.binderInfo.isExplicit) && !args[i]!.consumeMData.isLit &&
        !(← try isType args[i]! catch _ => pure false) then
      return none
  return some (mkAppN fn (args.extract 0 (last + 1)))

/-- The leading binders of a statement that monomorphization instantiates:
type parameters and instance binders, in order, up to the first other binder.
`true` for a type parameter. -/
def leadingBinders (statement : Expr) : MetaM (Array Bool) :=
  forallTelescopeReducing statement fun xs _ => do
    let mut kinds := #[]
    for x in xs do
      let type ← inferType x
      if type.isSort && !(← isProp x) && type != mkSort .zero then kinds := kinds.push true
      else if (← isClass? type).isSome then kinds := kinds.push false
      else break
    return kinds

end Instances

end VampireHammer.IR
