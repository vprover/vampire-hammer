import VampireHammer.IR.Saturation

namespace SaturationTokensTests

open VampireHammer.IR.Saturation

private def block (rows : String) : String :=
  "% SZS output start Saturation.\n" ++ rows ++ "% SZS output end Saturation.\n"

private def goal := "cnf(u1,negated_conjecture,\n    sF1 != sF2).\n"
private def naming (body : String) := s!"cnf(u2,axiom,{body}).\n"

-- Names are local to one complete block. Equations can precede the goal
-- and an argument can refer to an earlier name.
private def sample := block <|
  naming "c1_g(t0_Box(t1_0),c2_y) = sF0" ++ naming "c3_f(sF0) = sF1" ++
  naming "c4_unrelated(c2_y) = sF10" ++ goal ++ naming "\n    c5_h(c6_x) = sF2"

#guard (goalTokens sample).size == 5
#guard ["c1_g", "c2_y", "c3_f", "c5_h", "c6_x"].all (goalTokens sample).contains
#guard (goalTokens (block goal ++ sample)).isEmpty
#guard (goalTokens ("% SZS output start Saturation.\n" ++ goal ++ naming "c1_f(c2_x) = sF1")).isEmpty

-- Keep ordinary goal tokens even when aliases cycle. An unrelated axiom,
-- a quantified equation or a non-unit clause cannot supply names.
#guard (goalTokens (block (naming "c1_f(sF1) = sF1" ++
  "cnf(u3,negated_conjecture,~c2_goal(sF1)).\n"))).size == 2

#guard (goalTokens (block (goal ++ naming "c1_f(c2_x) != sF1" ++
  naming "c1_f(c2_x) = sF1 | c3_p" ++ naming "c3_p | c1_f(c2_x) = sF1" ++
  naming "c1_f() = sF1" ++ naming "c1_f(c2_x)) = sF1" ++
  naming "c1_f(c2_x,) = sF1" ++ naming "c1_f(sF2(c2_x)) = sF1" ++
  naming "c1_f(X0) = sF1" ++ naming "c1_f(c2_x) = sF1a" ++
  naming "c1_f(c2_x) = sK1" ++ naming "sF1 = c1_f(c2_x)" ++
  naming "c1_f(c2_x) = sF10"))).isEmpty

#guard (goalTokens (block (goal ++
  naming ("c1_f(c2_" ++ String.ofList (List.replicate 384 'x') ++ ") = sF1")))).isEmpty

#guard (goalTokens (block (goal ++
  String.join ((List.range 32).map fun i => naming s!"c1_f(c2_x) = sF{i+3}") ++
  naming "c3_h(c2_x) = sF1"))).isEmpty

end SaturationTokensTests
