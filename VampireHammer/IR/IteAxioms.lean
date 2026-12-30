import VampireHammer.IR.Interpret

/-!
# Conditionals for THF

Vampire's THF has no `$ite`. A problem that only a higher-order dialect can
express and that contains conditionals therefore gets them as an ordinary
polymorphic constant `ite : !>[T: $tType]: ($o > T > T > T)` with its two
defining axioms:

```
! [T: $tType, P: $o, X: T, Y: T] : (P => (ite @ T @ P @ X @ Y) = X)
! [T: $tType, P: $o, X: T, Y: T] : (~ P => (ite @ T @ P @ X @ Y) = Y)
```

The constant means `fun α c a b => @ite α c (Classical.propDecidable c) a b`,
and the axioms are proved by `ite_eq_left`/`ite_eq_right`. Monomorphic problems (TH0) get
one ground pair of axioms per type at which a conditional is used.

Since the constant and the axioms are ordinary IR declarations and facts,
printing, decoding and replay need nothing special: replay sees an opaque
symbol whose meaning comes only from the axioms. A source fact keeps its own
`Decidable` instance; replay bridges the difference at the fact boundary.
-/

namespace VampireHammer.IR

open Lean Meta

namespace Tm

/-- Whether a term uses the built-in conditional. -/
def usesIte : Tm → Bool
  | .builtin .ite _ => true
  | .app f a => f.usesIte || a.usesIte
  | .lam _ b => b.usesIte
  | _ => false

/-- Replace the built-in conditional, also partially applied, by constant `c`. -/
def replaceIte (c : Nat) : Tm → Tm
  | .builtin .ite tys => .const c tys
  | .app f a => .app (f.replaceIte c) (a.replaceIte c)
  | .lam ty b => .lam ty (b.replaceIte c)
  | t => t

/-- The type arguments of the built-in conditionals in a term. -/
def iteTypes : Tm → Array Ty
  | .builtin .ite tys => tys.toArray
  | .app f a => f.iteTypes ++ a.iteTypes
  | .lam _ b => b.iteTypes
  | _ => #[]

end Tm

/-- `fun (α : Sort u) (c : Prop) (a b : α) => @ite α c (Classical.propDecidable c) a b`. -/
def iteInterp : Interp :=
  let u := Level.param `u
  let body := mkApp5 (.const ``ite [u]) (.bvar 3) (.bvar 2)
    (mkApp (.const ``Classical.propDecidable []) (.bvar 2)) (.bvar 1) (.bvar 0)
  { levelParams := [`u]
    value := .lam `α (.sort u) (.lam `c (.sort .zero)
      (.lam `a (.bvar 1) (.lam `b (.bvar 2) body .default) .default) .default) .default }

/-- `∀ P : $o, ∀ X Y : τ, P ⇒ ite(τ, P, X, Y) = X` (or `¬P ⇒ … = Y`). -/
private def iteAxiomBody (c : Nat) (τ : Ty) (positive : Bool) : Tm :=
  let ite := Tm.mkAppN (.const c [τ]) #[.bvar 2, .bvar 1, .bvar 0]
  let condition := if positive then Tm.bvar 2 else .app (.builtin .not []) (.bvar 2)
  let equation := Tm.mkAppN (.builtin .eq [τ]) #[ite, .bvar (if positive then 1 else 0)]
  let all (ty : Ty) (body : Tm) := Tm.app (.builtin .all [ty]) (.lam ty body)
  all .prop (all τ (all τ (Tm.mkAppN (.builtin .imp []) #[condition, equation])))

/-- One axiom as a fact with its proof by `ite_eq_left` (or `ite_eq_right`). -/
private def iteAxiom (sig : Signature) (c : Nat) (tyParams : Array (Name × Expr)) (τ : Ty)
    (positive : Bool) : MetaM Fact := do
  let name := if positive then `ite_true else `ite_false
  let fact : Fact := { name, role := .axiom, tyParams, body := iteAxiomBody c τ positive,
                       statement := default }
  let statement ← sig.interpFact fact
  let proof ← forallTelescope statement fun xs _ => do
    let n := xs.size
    let (P, x, y, h) := (xs[n - 4]!, xs[n - 3]!, xs[n - 2]!, xs[n - 1]!)
    let lemma := if positive then ``ite_eq_left else ``ite_eq_right
    let body ← mkAppOptM lemma #[some P, some (mkApp (mkConst ``Classical.propDecidable) P),
      some h, some (← inferType x), some x, some y]
    mkLambdaFVars xs body
  unless ← isDefEq (← inferType proof) statement do
    throwError "IR: the conditional axiom {name} does not have the expected statement"
  return { fact with statement, proof? := some proof }

/-- Replace built-in conditionals by an axiomatized constant `ite`, for
dialects without `$ite`. Problems without conditionals are unchanged. -/
def Problem.withIteAxioms (p : Problem) : MetaM Problem := do
  unless p.facts.any (·.body.usesIte) do return p
  let c := p.sig.consts.size
  let decl : ConstDecl := { name := "ite", tyParams := 1
                            type := .arrow .prop (.arrow (.var 0) (.arrow (.var 0) (.var 0)))
                            interp := some iteInterp }
  let sig := { p.sig with consts := p.sig.consts.push decl }
  let facts := p.facts.map fun fact => { fact with body := fact.body.replaceIte c }
  -- One schematic pair for polymorphic problems, otherwise one pair per
  -- ground type at which a conditional occurs.
  let instances : Array (Array (Name × Expr) × Ty) ←
    if p.facts.any (·.tyParams.size > 0) then do
      -- ite_eq_left and ite_eq_right apply at the universe of the conditional's result.
      let level := Level.param (← mkFreshId)
      pure #[(#[(`α, mkSort level)], .var 0)]
    else
      let types := p.facts.foldl (fun acc fact => acc ++ fact.body.iteTypes) #[]
      pure <| types.foldl (fun acc τ => if acc.any (·.2 == τ) then acc else acc.push (#[], τ)) #[]
  let mut axioms := #[]
  for (tyParams, τ) in instances do
    axioms := axioms.push (← iteAxiom sig c tyParams τ true)
    axioms := axioms.push (← iteAxiom sig c tyParams τ false)
  return { sig, facts := facts ++ axioms }

end VampireHammer.IR
