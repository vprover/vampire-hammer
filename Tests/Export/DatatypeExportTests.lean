import VampireHammer

/-! Datatype declarations (`vampire.datatypes`): the recursive inductive types
a problem mentions become Vampire `datatype` units, after the declarations of
their sort and constructors, one per type constructor in TF1 and one per
ground instance in TF0. `Nat` also gets the bridges `0 = Nat.zero` and
`n + 1 = Nat.succ n`. The laws (induction, distinctness, injectivity) are not
rendered. `vampire_export` shows the plain rendering, which the search races
against the one with datatypes. No prover runs here. -/

set_option vampire.executable "/missing-vampire-datatype-export"
set_option vampire.datatypes true

inductive DTree where
  | leaf
  | node (l r : DTree)

def DTree.size : DTree → Nat
  | .leaf => 1
  | .node l r => l.size + r.size

theorem dtree_size_node (l r : DTree) : (DTree.node l r).size = l.size + r.size := rfl

def dapp {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: dapp xs ys

theorem dapp_nil {α : Type} (ys : List α) : dapp [] ys = ys := rfl
theorem dapp_cons {α : Type} (x : α) (xs ys : List α) : dapp (x :: xs) ys = x :: dapp xs ys := rfl

/--
info: tf0:
tff(type_t0_LT_0, type, t0_LT_0: $tType).
tff(type_t1_Nat, type, t1_Nat: $tType).
tff(type_t2_DTree, type, t2_DTree: $tType).
tff(type_t3_HAdd_0, type, t3_HAdd_0: $tType).
tff(type_t4_Add_0, type, t4_Add_0: $tType).
tff(type_c0_lt_0, type, c0_lt_0: ((t0_LT_0 * t1_Nat * t1_Nat) > $o)).
tff(type_c1_instLTNat, type, c1_instLTNat: t0_LT_0).
tff(type_c2_ofNat, type, c2_ofNat: t1_Nat).
tff(type_c3_size, type, c3_size: (t2_DTree > t1_Nat)).
tff(type_c4_t, type, c4_t: t2_DTree).
tff(type_c5_node, type, c5_node: ((t2_DTree * t2_DTree) > t2_DTree)).
tff(type_c6_hAdd_0, type, c6_hAdd_0: ((t3_HAdd_0 * t1_Nat * t1_Nat) > t1_Nat)).
tff(type_c7_instHAdd_0, type, c7_instHAdd_0: (t4_Add_0 > t3_HAdd_0)).
tff(type_c8_instAddNat, type, c8_instAddNat: t4_Add_0).
tff(type_c13_lt, type, c13_lt: ((t1_Nat * t1_Nat) > $o)).
tff(type_c14_le, type, c14_le: ((t1_Nat * t1_Nat) > $o)).
tff(type_c11_succ, type, c11_succ: (t1_Nat > t1_Nat)).
tff(f0__vampire_required_negate, negated_conjecture, (~ c0_lt_0(c1_instLTNat, c2_ofNat, c3_size(c4_t)))).
tff(f1_dtree_size_node, axiom, (! [X0: t2_DTree] : (! [X1: t2_DTree] : (c3_size(c5_node(X0, X1)) = c6_hAdd_0(c7_instHAdd_0(c8_instAddNat), c3_size(X0), c3_size(X1)))))).
tff(f10_instance_unfolding_0, axiom, (! [X0: t1_Nat] : (! [X1: t1_Nat] : (c0_lt_0(c1_instLTNat, X0, X1) <=> c13_lt(X0, X1))))).
tff(f11_lt__in_vampire_required_, axiom, (~ c14_le(c11_succ(c2_ofNat), c3_size(c4_t)))).
---
info: tf0 (datatypes):
tff(type_t0_LT_0, type, t0_LT_0: $tType).
tff(type_t1_Nat, type, t1_Nat: $tType).
tff(type_t2_DTree, type, t2_DTree: $tType).
tff(type_t3_HAdd_0, type, t3_HAdd_0: $tType).
tff(type_t4_Add_0, type, t4_Add_0: $tType).
tff(type_c0_lt_0, type, c0_lt_0: ((t0_LT_0 * t1_Nat * t1_Nat) > $o)).
tff(type_c1_instLTNat, type, c1_instLTNat: t0_LT_0).
tff(type_c2_ofNat, type, c2_ofNat: t1_Nat).
tff(type_c3_size, type, c3_size: (t2_DTree > t1_Nat)).
tff(type_c4_t, type, c4_t: t2_DTree).
tff(type_c5_node, type, c5_node: ((t2_DTree * t2_DTree) > t2_DTree)).
tff(type_c6_hAdd_0, type, c6_hAdd_0: ((t3_HAdd_0 * t1_Nat * t1_Nat) > t1_Nat)).
tff(type_c7_instHAdd_0, type, c7_instHAdd_0: (t4_Add_0 > t3_HAdd_0)).
tff(type_c8_instAddNat, type, c8_instAddNat: t4_Add_0).
tff(type_c10_zero, type, c10_zero: t1_Nat).
tff(type_c12_ofNat, type, c12_ofNat: t1_Nat).
tff(type_c11_succ, type, c11_succ: (t1_Nat > t1_Nat)).
tff(type_c13_lt, type, c13_lt: ((t1_Nat * t1_Nat) > $o)).
tff(type_c14_le, type, c14_le: ((t1_Nat * t1_Nat) > $o)).
tff(type_c9_leaf, type, c9_leaf: t2_DTree).
tff(f0__vampire_required_negate, negated_conjecture, (~ c0_lt_0(c1_instLTNat, c2_ofNat, c3_size(c4_t)))).
tff(f1_dtree_size_node, axiom, (! [X0: t2_DTree] : (! [X1: t2_DTree] : (c3_size(c5_node(X0, X1)) = c6_hAdd_0(c7_instHAdd_0(c8_instAddNat), c3_size(X0), c3_size(X1)))))).
tff(f8_zero_bridge, axiom, (c2_ofNat = c10_zero)).
tff(f9_succ_bridge, axiom, (! [X0: t1_Nat] : (c6_hAdd_0(c7_instHAdd_0(c8_instAddNat), X0, c12_ofNat) = c11_succ(X0)))).
tff(f10_instance_unfolding_0, axiom, (! [X0: t1_Nat] : (! [X1: t1_Nat] : (c0_lt_0(c1_instLTNat, X0, X1) <=> c13_lt(X0, X1))))).
tff(f11_lt__in_vampire_required_, axiom, (~ c14_le(c11_succ(c2_ofNat), c3_size(c4_t)))).
tff(datatype_t1_Nat, datatype, t1_Nat: [c10_zero, c11_succ]).
tff(datatype_t2_DTree, datatype, t2_DTree: [c9_leaf, c5_node]).
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example (t : DTree) : 0 < t.size := by
  vampire_export only [dtree_size_node]
  sorry

/--
info: tf1:
tff(type_t0_List, type, t0_List: $tType > $tType).
tff(type_t1__, type, t1__: $tType).
tff(type_c0_dapp, type, c0_dapp: !>[T0: $tType]: ((t0_List(T0) * t0_List(T0)) > t0_List(T0))).
tff(type_c1_xs, type, c1_xs: t0_List(t1__)).
tff(type_c2_nil, type, c2_nil: !>[T0: $tType]: t0_List(T0)).
tff(type_c3_cons, type, c3_cons: !>[T0: $tType]: ((T0 * t0_List(T0)) > t0_List(T0))).
tff(f0__vampire_required_negate, negated_conjecture, (~ (c0_dapp(t1__, c1_xs, c2_nil(t1__)) = c1_xs))).
tff(f1_dapp_nil, axiom, (! [T0: $tType] : (! [X0: t0_List(T0)] : (c0_dapp(T0, c2_nil(T0), X0) = X0)))).
tff(f2_dapp_cons, axiom, (! [T0: $tType] : (! [X0: T0] : (! [X1: t0_List(T0)] : (! [X2: t0_List(T0)] : (c0_dapp(T0, c3_cons(T0, X0, X1), X2) = c3_cons(T0, X0, c0_dapp(T0, X1, X2)))))))).
---
info: tf1 (datatypes):
tff(type_t0_List, type, t0_List: $tType > $tType).
tff(type_t1__, type, t1__: $tType).
tff(type_c0_dapp, type, c0_dapp: !>[T0: $tType]: ((t0_List(T0) * t0_List(T0)) > t0_List(T0))).
tff(type_c1_xs, type, c1_xs: t0_List(t1__)).
tff(type_c2_nil, type, c2_nil: !>[T0: $tType]: t0_List(T0)).
tff(type_c3_cons, type, c3_cons: !>[T0: $tType]: ((T0 * t0_List(T0)) > t0_List(T0))).
tff(f0__vampire_required_negate, negated_conjecture, (~ (c0_dapp(t1__, c1_xs, c2_nil(t1__)) = c1_xs))).
tff(f1_dapp_nil, axiom, (! [T0: $tType] : (! [X0: t0_List(T0)] : (c0_dapp(T0, c2_nil(T0), X0) = X0)))).
tff(f2_dapp_cons, axiom, (! [T0: $tType] : (! [X0: T0] : (! [X1: t0_List(T0)] : (! [X2: t0_List(T0)] : (c0_dapp(T0, c3_cons(T0, X0, X1), X2) = c3_cons(T0, X0, c0_dapp(T0, X1, X2)))))))).
tff(datatype_t0_List, datatype, t0_List: [c2_nil, c3_cons]).
---
warning: declaration uses `sorry`
-/
#guard_msgs in
example {α : Type} [Nonempty α] (xs : List α) : dapp xs [] = xs := by
  vampire_export only [dapp_nil, dapp_cons]
  sorry
