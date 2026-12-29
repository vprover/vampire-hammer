import VampireHammer

open Lean Meta Elab Tactic VampireHammer.IR

namespace PolymorphicDefinitionTests

universe u v
opaque P {α : Type u} : α → Prop
def inner {α : Type u} (x : α) : Prop := ¬ P x
def outer {α : Type u} (x : α) : Prop := ¬ inner x
axiom premise {α : Type u} {β : Type v} (y : β) (x : α) : outer x

class Rel (α : Type u) where
  test : α → Prop

def applied {α : Type u} [Rel α] (x : α) : Prop := Rel.test x
axiom classPremise {α : Type u} [Rel α] (x : α) : applied x

-- The unused second universe must disappear from the equations. The
-- instance argument of applied must remain bound in its statement and proof.
run_meta do
  for (name, heads) in [(``premise, #[``outer, ``inner]), (``classPremise, #[``applied])] do
    let statement := (← getConstInfo name).type
    let t ← translate #[{ name, statement }]
    let eqns ← Instances.polymorphicEquations t.problem.facts
    let limited ← Instances.polymorphicEquations t.problem.facts (limit := 1)
    unless limited.size == 1 do throwError "expected one equation for {name}"
    let enriched ← t.enrich eqns
    for head in heads do
      unless enriched.problem.facts.any (fun f =>
          f.name != name && f.tyParams.size == 1 && f.statement.getForallBody.isAppOf ``Iff &&
          f.statement.getForallBody.appFn!.appArg!.getAppFn.isConstOf head) do
        throwError "expected a polymorphic equation for {head}: {enriched.rejected}"
    for eqn in eqns do
      let some proof := eqn.proof? | throwError "missing proof"
      unless !proof.hasFVar && !proof.hasMVar && (← isDefEq (← inferType proof) eqn.statement) do
        throwError "invalid proof for {eqn.statement}"

-- Changing universe names and the premise binder order must not generate
-- another copy of the same equation.
universe w
def image {α : Type u} {β : Type v} (f : α → β) (x : α) : Prop := P (f x)
axiom forward {α : Type u} {β : Type v} (f : α → β) (x : α) : image f x
axiom reverse {β : Type w} {α : Type v} (f : α → β) (x : α) : image f x

private def translateOne (name : Name) : MetaM Fact := do
  let t ← translate #[{ name, statement := (← getConstInfo name).type }]
  let #[fact] := t.problem.facts | throwError "expected a translated premise for {name}"
  return fact

run_meta do
  let facts ← #[``forward, ``reverse].mapM translateOne
  let eqns ← Instances.polymorphicEquations facts
  unless eqns.size == 1 do throwError "expected one shared equation: {eqns.map (·.statement)}"
  let fixed ← Instances.polymorphicEquations facts [`u, `v, `w]
  unless fixed.size == 2 do throwError "lost a fixed universe constraint"

-- A skipped fact must not consume the shared equation limit or change
-- the name of the first accepted equation.
run_meta do
  let ignored ← translateOne ``forward
  let selected ← translateOne ``premise
  let facts := #[{ ignored with role := .negatedConjecture }, { ignored with role := .law },
    { ignored with role := .bridge }, selected]
  let #[eqn] ← Instances.polymorphicEquations facts (limit := 1)
    | throwError "expected exactly one premise equation"
  unless eqn.name == `polymorphic_equation_0 && eqn.statement.getUsedConstants.contains ``outer do
    throwError "unexpected equation {eqn.name}: {eqn.statement}"

axiom simple {α : Type u} (x : α) : outer x

set_option vampire.cache false
set_option vampire.parallel false
set_option vampire.directProof false
set_option vampire.irAlternativeAttempt false
set_option vampire.use_portfolio false

-- Keep the source folded so the equation option is the only way to open it.
set_option vampire.unfoldMode "grind" in
example {A : Type} (x : A) : P x := by
  run_tac do
    for enabled in [false, true] do
      let previous ← Core.getMessageLog
      Core.setMessageLog {}
      let messages ← try
        withOptions (vampire.irEquationClosure.set · enabled) do
          evalTactic (← `(tactic| vampire_export only [simple]))
        (← Core.getMessageLog).toList.mapM (·.data.toString)
      finally
        Core.setMessageLog previous
      unless messages.any (·.contains "polymorphic_equation_") == enabled do
        throwError "unexpected definition export with irEquationClosure={enabled}: {messages}"
  vampire only [simple]

end PolymorphicDefinitionTests
