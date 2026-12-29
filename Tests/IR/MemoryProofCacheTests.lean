import VampireHammer

set_option Elab.async false
set_option vampire.cache true
set_option vampire.diskCache false
set_option vampire.parallel false
set_option vampire.timeLimit 1
set_option vampire.attributeLemmas false

set_option linter.unusedVariables false
-- These goals are alpha-equivalent, but the selected local proof differs.
example (P Q : Prop) (h : P) (k : Q) : P := by
  vampire only [h]

example (P Q : Prop) (k : P) (h : Q) : P := by
  fail_if_success vampire only [h]
  exact k
