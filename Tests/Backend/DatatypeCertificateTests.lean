import VampireHammer.Backend.Metadata

open Lean Elab Command VampireHammer.Backend

run_meta do
  let literal : MetadataTerm := .application "term_algebra_literal" #[
    .application "literal" #[.atom "parent", .number "0"]]
  let argument (index : String) : MetadataTerm :=
    .application "term_algebra_argument" #[.number index]
  let generating : Inference := {
    rule := "term_algebras_injectivity_(generating)", parents := #[],
    info := #[literal, argument "1"]
  }
  unless (generating.termAlgebraLiteral?.map (·.argument)) == some 1 do
    throwError "generating injectivity lost its constructor field index"
  for info in [#[literal], #[literal, argument "-1"], #[literal, argument "0", argument "1"],
      #[literal, literal, argument "1"], #[literal, .application "term_algebra_argument" #[]]] do
    if ({ generating with info }).termAlgebraLiteral?.isSome then
      throwError "accepted malformed generating injectivity metadata"
  let simplifying := { generating with
    rule := "term_algebras_positive_injectivity_(simplifying)", info := #[literal] }
  unless (simplifying.termAlgebraLiteral?.map (·.argument)) == some 0 do
    throwError "simplifying injectivity rejected the implicit index of a unary constructor"
