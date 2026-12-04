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
tff(type_t1_Nat, type, t1_Nat: $tType).
tff(type_t0_DTree, type, t0_DTree: $tType).
tff(type_c7_lt, type, c7_lt: ((t1_Nat * t1_Nat) > $o)).
tff(type_c9_ofNat, type, c9_ofNat: t1_Nat).
tff(type_c0_size, type, c0_size: (t0_DTree > t1_Nat)).
tff(type_c10_t, type, c10_t: t0_DTree).
tff(type_c1_node, type, c1_node: ((t0_DTree * t0_DTree) > t0_DTree)).
tff(type_c2_hAdd, type, c2_hAdd: ((t1_Nat * t1_Nat) > t1_Nat)).
tff(type_c8_lt, type, c8_lt: ((t1_Nat * t1_Nat) > $o)).
tff(type_c11_le, type, c11_le: ((t1_Nat * t1_Nat) > $o)).
tff(type_c5_succ, type, c5_succ: (t1_Nat > t1_Nat)).
tff(f0__vampire_required_negate, negated_conjecture, (~ c7_lt(c9_ofNat, c0_size(c10_t)))).
tff(f1_dtree_size_node, axiom, (! [X0: t0_DTree] : (! [X1: t0_DTree] : (c0_size(c1_node(X0, X1)) = c2_hAdd(c0_size(X0), c0_size(X1)))))).
tff(f10_instance_unfolding_0, axiom, (! [X0: t1_Nat] : (! [X1: t1_Nat] : (c7_lt(X0, X1) <=> c8_lt(X0, X1))))).
tff(f11_lt__in_vampire_required_, axiom, (~ c11_le(c5_succ(c9_ofNat), c0_size(c10_t)))).
---
info: tf0 (datatypes):
tff(type_t1_Nat, type, t1_Nat: $tType).
tff(type_t0_DTree, type, t0_DTree: $tType).
tff(type_c7_lt, type, c7_lt: ((t1_Nat * t1_Nat) > $o)).
tff(type_c9_ofNat, type, c9_ofNat: t1_Nat).
tff(type_c0_size, type, c0_size: (t0_DTree > t1_Nat)).
tff(type_c10_t, type, c10_t: t0_DTree).
tff(type_c1_node, type, c1_node: ((t0_DTree * t0_DTree) > t0_DTree)).
tff(type_c2_hAdd, type, c2_hAdd: ((t1_Nat * t1_Nat) > t1_Nat)).
tff(type_c4_zero, type, c4_zero: t1_Nat).
tff(type_c6_ofNat, type, c6_ofNat: t1_Nat).
tff(type_c5_succ, type, c5_succ: (t1_Nat > t1_Nat)).
tff(type_c8_lt, type, c8_lt: ((t1_Nat * t1_Nat) > $o)).
tff(type_c11_le, type, c11_le: ((t1_Nat * t1_Nat) > $o)).
tff(type_c3_leaf, type, c3_leaf: t0_DTree).
tff(f0__vampire_required_negate, negated_conjecture, (~ c7_lt(c9_ofNat, c0_size(c10_t)))).
tff(f1_dtree_size_node, axiom, (! [X0: t0_DTree] : (! [X1: t0_DTree] : (c0_size(c1_node(X0, X1)) = c2_hAdd(c0_size(X0), c0_size(X1)))))).
tff(f8_zero_bridge, axiom, (c9_ofNat = c4_zero)).
tff(f9_succ_bridge, axiom, (! [X0: t1_Nat] : (c2_hAdd(X0, c6_ofNat) = c5_succ(X0)))).
tff(f10_instance_unfolding_0, axiom, (! [X0: t1_Nat] : (! [X1: t1_Nat] : (c7_lt(X0, X1) <=> c8_lt(X0, X1))))).
tff(f11_lt__in_vampire_required_, axiom, (~ c11_le(c5_succ(c9_ofNat), c0_size(c10_t)))).
tff(datatype_t1_Nat, datatype, t1_Nat: [c4_zero, c5_succ]).
tff(datatype_t0_DTree, datatype, t0_DTree: [c3_leaf, c1_node]).
---
warning: declaration uses `sorry`
-/
#guard_msgs in
set_option vampire.irEquationClosure false in
example (t : DTree) : 0 < t.size := by
  vampire_export only [dtree_size_node]
  sorry

/--
info: tf1:
tff(type_t0_List, type, t0_List: $tType > $tType).
tff(type_t1__, type, t1__: $tType).
tff(type_c0_dapp, type, c0_dapp: !>[T0: $tType]: ((t0_List(T0) * t0_List(T0)) > t0_List(T0))).
tff(type_c3_xs, type, c3_xs: t0_List(t1__)).
tff(type_c1_nil, type, c1_nil: !>[T0: $tType]: t0_List(T0)).
tff(type_c2_cons, type, c2_cons: !>[T0: $tType]: ((T0 * t0_List(T0)) > t0_List(T0))).
tff(f0__vampire_required_negate, negated_conjecture, (~ (c0_dapp(t1__, c3_xs, c1_nil(t1__)) = c3_xs))).
tff(f1_dapp_nil, axiom, (! [T0: $tType] : (! [X0: t0_List(T0)] : (c0_dapp(T0, c1_nil(T0), X0) = X0)))).
tff(f2_dapp_cons, axiom, (! [T0: $tType] : (! [X0: T0] : (! [X1: t0_List(T0)] : (! [X2: t0_List(T0)] : (c0_dapp(T0, c2_cons(T0, X0, X1), X2) = c2_cons(T0, X0, c0_dapp(T0, X1, X2)))))))).
---
info: tf1 (datatypes):
tff(type_t0_List, type, t0_List: $tType > $tType).
tff(type_t1__, type, t1__: $tType).
tff(type_c0_dapp, type, c0_dapp: !>[T0: $tType]: ((t0_List(T0) * t0_List(T0)) > t0_List(T0))).
tff(type_c3_xs, type, c3_xs: t0_List(t1__)).
tff(type_c1_nil, type, c1_nil: !>[T0: $tType]: t0_List(T0)).
tff(type_c2_cons, type, c2_cons: !>[T0: $tType]: ((T0 * t0_List(T0)) > t0_List(T0))).
tff(f0__vampire_required_negate, negated_conjecture, (~ (c0_dapp(t1__, c3_xs, c1_nil(t1__)) = c3_xs))).
tff(f1_dapp_nil, axiom, (! [T0: $tType] : (! [X0: t0_List(T0)] : (c0_dapp(T0, c1_nil(T0), X0) = X0)))).
tff(f2_dapp_cons, axiom, (! [T0: $tType] : (! [X0: T0] : (! [X1: t0_List(T0)] : (! [X2: t0_List(T0)] : (c0_dapp(T0, c2_cons(T0, X0, X1), X2) = c2_cons(T0, X0, c0_dapp(T0, X1, X2)))))))).
tff(datatype_t0_List, datatype, t0_List: [c1_nil, c2_cons]).
---
warning: declaration uses `sorry`
-/
#guard_msgs in
set_option vampire.irInstances false in
set_option vampire.irEquationClosure false in
example {α : Type} [Nonempty α] (xs : List α) : dapp xs [] = xs := by
  vampire_export only [dapp_nil, dapp_cons]
  sorry
