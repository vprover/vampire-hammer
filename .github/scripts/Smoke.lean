import VampireHammer
set_option vampire.directProof false
set_option vampire.cache false
set_option vampire.diskCache false
set_option vampire.use_portfolio false
set_option trace.vampire.routes true
theorem smoke (P Q : Prop) (h : P) (f : P → Q) : Q := by
  vampire only [h, f]
#print axioms smoke
