import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Sym.Sym2
import Mathlib.ModelTheory.LanguageMap
import Mathlib.Geometry.Diffeology.Basic
import VampireHammer

set_option linter.unusedTactic false
set_option vampire.cache false

-- A membership predicate is reified through both `Sym2 α` and its quotient
-- spelling. Keep the equivalence in the required negated conjecture even if
-- one of its subformulas must be represented by an interpreted atom.
#guard_msgs (drop info) in
example : type_of% @Sym2.fromRel_top_iff := by
  intros
  vampire_export only [*, Pi.instSymmTopForallForallProp, Sym2.fromRel_prop, Sym2.fromRel_top]
  exact @Sym2.fromRel_top_iff ..

-- A common sort for the two spellings of Sym2 must also preserve applications
-- of List.reverse and membership so that List.mem_reverse applies.
set_option vampire.parallel false in
example {V : Type u} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.reverse.edgeSet = p.edgeSet := by
  vampire only [*, List.mem_reverse, Set.ext, SimpleGraph.Walk.edges_reverse,
    SimpleGraph.Walk.mem_edgeSet]

-- The two relation maps use a language and a sum language. Recover a typed
-- representation of the application without dropping the concluding equality.
#guard_msgs (drop info) in
example : type_of% @FirstOrder.Language.withConstants_relMap_sumInl := by
  intro L M baseStructure α withConstants expansion n R x
  vampire_export only [*, FirstOrder.Language.LHom.map_onRelation]
  exact @FirstOrder.Language.withConstants_relMap_sumInl L M baseStructure α withConstants expansion n R x

-- A specialized `IsPlot` still receives an explicit function argument.
-- Its opaque head alone is insufficient reason to discard the goal.
example : type_of% @Diffeology.isPlot_const := by
  intros
  vampire only [*, DiffeologicalSpace.constant_plots]
