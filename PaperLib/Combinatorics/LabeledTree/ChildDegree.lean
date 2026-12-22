module

public import PaperLib.Combinatorics.LabeledTree.IncreasingTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Rat.BigOperators

/-!
# Child Degrees and Harmonic Expected Out-Degrees in Increasing Trees

This module develops out-degree (`SimpleGraph.childDeg`) combinatorics and exact harmonic degree
identities for increasing trees on linearly ordered vertex types `[LinearOrder V]`, proved under
standard Lean axioms:

1. **Child degrees, rooted-tree children, and total vertex degrees** (`SimpleGraph.childDeg`,
   `SimpleGraph.IsOrderIncreasingTree.isChild_iff_adj_and_lt`,
   `SimpleGraph.IsOrderIncreasingTree.childDeg_eq_ncard_children`,
   `SimpleGraph.childDeg_minVertex_eq_degree`,
   `SimpleGraph.IncreasingTree.degree_eq_childDeg_add_one_of_ne_minVertex`,
   `SimpleGraph.sum_childDeg_eq_card_sub_one`):
   for any vertex `v`, `childDeg T v = Set.ncard {w : V | T.Adj v w ∧ v < w}` counts neighbors
   larger than `v`, agrees with `(hT.children r v).ncard` in an increasing tree, satisfies
   `T.1.degree v = childDeg T.1 v + 1` for `v ≠ minVertex V` (and `= childDeg` at `minVertex V`),
   and sums over `V` to `Fintype.card V - 1`.
2. **Exact harmonic child-degree sums and uniform expectations**
   (`SimpleGraph.sum_childDeg_fin_eq_factorial_mul_harmonic_sub`,
   `SimpleGraph.inv_card_mul_sum_childDeg_fin_eq_harmonic_sub`,
   `SimpleGraph.sum_childDeg_minVertex_eq_factorial_mul_harmonic`,
   `SimpleGraph.inv_card_mul_sum_childDeg_minVertex_eq_harmonic`,
   `SimpleGraph.sum_childDeg_one_Icc_eq_factorial_mul_harmonic`,
   `SimpleGraph.inv_card_mul_sum_childDeg_one_Icc_eq_harmonic`):
   across all increasing trees on `Fin (n + 1)`, vertex `k` has total child-degree sum
   `n! * (harmonic n - harmonic k.1)` and uniform expectation `harmonic n - harmonic k.1`; in
   particular, for any finite nonempty linear order `V`, the root `minVertex V` has child-degree
   sum `(Fintype.card V - 1)! * harmonic (Fintype.card V - 1)` and uniform expectation
   `harmonic (Fintype.card V - 1)`.
3. **Small-order witnesses** (`SimpleGraph.sum_childDeg_zero_fin_three`,
   `SimpleGraph.childDeg_starGraph_fin_three_zero`, `SimpleGraph.childDeg_pathGraph_three_zero`):
   explicit evaluations on `Fin 3` separating `starGraph 0` (`childDeg = 2`) from `pathGraph 3`
   (`childDeg = 1`), with sum `2! * harmonic 2 = 3`.

## Main declarations

- `SimpleGraph.childDeg`, `SimpleGraph.childDeg_def`, `SimpleGraph.childDeg_eq_card_filter`,
  `SimpleGraph.childDeg_of_isMax`, `SimpleGraph.childDeg_comap_orderIso`,
  `SimpleGraph.childDeg_minVertex_eq_ncard_neighborSet`,
  `SimpleGraph.childDeg_minVertex_eq_degree`
- `SimpleGraph.IsOrderIncreasingTree.isChild_iff_adj_and_lt`,
  `SimpleGraph.IsOrderIncreasingTree.children_eq_setOf_adj_and_lt`,
  `SimpleGraph.IsOrderIncreasingTree.childDeg_eq_ncard_children`,
  `SimpleGraph.IncreasingTree.degree_eq_childDeg_add_one_of_ne_minVertex`,
  `SimpleGraph.sum_childDeg_eq_card_sub_one`
- `SimpleGraph.sum_childDeg_fin_eq_factorial_mul_harmonic_sub`,
  `SimpleGraph.inv_card_mul_sum_childDeg_fin_eq_harmonic_sub`,
  `SimpleGraph.sum_childDeg_minVertex_eq_factorial_mul_harmonic`,
  `SimpleGraph.inv_card_mul_sum_childDeg_minVertex_eq_harmonic`,
  `SimpleGraph.sum_childDeg_one_Icc_eq_factorial_mul_harmonic`,
  `SimpleGraph.inv_card_mul_sum_childDeg_one_Icc_eq_harmonic`
- `SimpleGraph.sum_childDeg_zero_fin_three`,
  `SimpleGraph.childDeg_starGraph_fin_three_zero`,
  `SimpleGraph.childDeg_pathGraph_three_zero`

## References

* Laura Eslava, Sergio I. López, Marco L. Ortiz, *A degree-biased cutting process for random
  recursive trees*, arXiv:2408.05168 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace SimpleGraph

/-! ### 1. Child Degrees, Children Sets, and Vertex-Degree Identities -/

section ChildDegreeBasic

/-- The *child degree* of `v` in a simple graph `T` on a linearly ordered vertex type `V`: the
number of neighbors `w` of `v` with `v < w`. -/
noncomputable def childDeg {V : Type*} [LinearOrder V] (T : SimpleGraph V) (v : V) : ℕ :=
  Set.ncard {w : V | T.Adj v w ∧ v < w}

/-- Definitional characterization of `SimpleGraph.childDeg`. -/
theorem childDeg_def {V : Type*} [LinearOrder V] (T : SimpleGraph V) (v : V) :
    childDeg T v = Set.ncard {w : V | T.Adj v w ∧ v < w} := by rfl

/-- In a finite linearly ordered vertex type, `childDeg T v` equals the cardinality of the
filtered finset of larger neighbors. -/
theorem childDeg_eq_card_filter {V : Type*} [Fintype V] [LinearOrder V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v : V) :
    childDeg T v = (Finset.univ.filter fun w ↦ T.Adj v w ∧ v < w).card := by
  rw [childDeg_def, ← Set.ncard_coe_finset, Finset.coe_filter]
  simp

/-- Any maximal element `v` of `V` has `childDeg T v = 0`. -/
@[simp]
theorem childDeg_of_isMax {V : Type*} [LinearOrder V] (T : SimpleGraph V) {v : V}
    (hv : IsMax v) : childDeg T v = 0 := by
  rw [childDeg_def]
  have hemp : {w : V | T.Adj v w ∧ v < w} = ∅ :=
    Set.eq_empty_of_forall_notMem fun w hw ↦ not_lt_of_ge (hv hw.2.le) hw.2
  rw [hemp, Set.ncard_empty]

/-- Pulling back a graph along an order isomorphism preserves `childDeg`. -/
theorem childDeg_comap_orderIso {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (e : V₁ ≃o V₂) (T : SimpleGraph V₂) (v : V₁) :
    childDeg (T.comap e) v = childDeg T (e v) := by
  rw [childDeg_def, childDeg_def]
  have himg : {w : V₂ | T.Adj (e v) w ∧ e v < w} =
      e '' {u : V₁ | (T.comap e).Adj v u ∧ v < u} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, comap_adj]
    constructor
    · rintro ⟨hadj, hlt⟩
      refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
      · simpa using hadj
      · simpa [← e.lt_iff_lt] using hlt
    · rintro ⟨u, ⟨hadj, hlt⟩, rfl⟩
      exact ⟨hadj, e.lt_iff_lt.mpr hlt⟩
  rw [himg, Set.ncard_image_of_injective _ e.injective]

/-- At the global minimum vertex `minVertex V`, `childDeg T (minVertex V)` equals the total
number of neighbors `(T.neighborSet (minVertex V)).ncard`. -/
theorem childDeg_minVertex_eq_ncard_neighborSet {V : Type*} [Fintype V] [LinearOrder V]
    [Nonempty V] (T : SimpleGraph V) :
    childDeg T (minVertex V) = (T.neighborSet (minVertex V)).ncard := by
  rw [childDeg_def]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, mem_neighborSet, and_iff_left_iff_imp]
  exact fun hadj ↦ lt_of_le_of_ne (minVertex_le w) hadj.ne

/-- At the global minimum vertex `minVertex V`, `childDeg T (minVertex V)` equals the graph degree
`T.degree (minVertex V)`. -/
theorem childDeg_minVertex_eq_degree {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    childDeg T (minVertex V) = T.degree (minVertex V) := by
  rw [childDeg_eq_card_filter, ← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset,
    and_iff_left_iff_imp]
  exact fun hadj ↦ lt_of_le_of_ne (minVertex_le w) hadj.ne

/-- In an increasing tree `T` with global minimum `r`, a vertex `w` is an `r`-rooted child of `v`
iff `T.Adj v w` and `v < w`. -/
theorem IsOrderIncreasingTree.isChild_iff_adj_and_lt {V : Type*} [LinearOrder V] {T : SimpleGraph V}
    (h : T.IsOrderIncreasingTree) (hT : T.IsTree) {r : V} (hr : ∀ x : V, r ≤ x) (v w : V) :
    hT.IsChild r v w ↔ T.Adj v w ∧ v < w := by
  constructor
  · exact fun hc ↦ ⟨hc.adj, h.lt_of_isAncestor_ne hT hr hc.isAncestor hc.ne⟩
  · rintro ⟨hadj, hvw⟩
    have hw : w ≠ r := ne_of_gt (lt_of_le_of_lt (hr v) hvw)
    have hp : hT.rootParent r w = v := h.rootParent_eq_of_adj_of_lt hT hr hvw hadj
    refine hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, ?_⟩
    rw [← hp, dist_comm (u := r) (v := w), dist_comm (u := r), hT.dist_rootParent_add_one hw]

/-- In an increasing tree `T` with global minimum `r`, the `r`-rooted children set of `v` equals
`{w : V | T.Adj v w ∧ v < w}`. -/
theorem IsOrderIncreasingTree.children_eq_setOf_adj_and_lt {V : Type*} [LinearOrder V]
    {T : SimpleGraph V} (h : T.IsOrderIncreasingTree) (hT : T.IsTree) {r : V}
    (hr : ∀ x : V, r ≤ x) (v : V) :
    hT.children r v = {w : V | T.Adj v w ∧ v < w} := by
  ext w
  rw [hT.mem_children_iff, h.isChild_iff_adj_and_lt hT hr]
  rfl

/-- In an increasing tree `T` with global minimum `r`, `childDeg T v` equals the cardinality
`(hT.children r v).ncard` of the `r`-rooted children of `v`. -/
theorem IsOrderIncreasingTree.childDeg_eq_ncard_children {V : Type*} [LinearOrder V]
    {T : SimpleGraph V} (h : T.IsOrderIncreasingTree) (hT : T.IsTree) {r : V}
    (hr : ∀ x : V, r ≤ x) (v : V) :
    childDeg T v = (hT.children r v).ncard := by
  rw [childDeg_def, h.children_eq_setOf_adj_and_lt hT hr]

/-- In a finite increasing tree `T : IncreasingTree V`, every non-minimum vertex `v ≠ minVertex V`
has total graph degree `T.1.degree v = childDeg T.1 v + 1` (one parent and `childDeg T.1 v`
children). -/
theorem IncreasingTree.degree_eq_childDeg_add_one_of_ne_minVertex {V : Type*} [Fintype V]
    [LinearOrder V] [Nonempty V] (T : IncreasingTree V) [DecidableRel T.val.Adj] {v : V}
    (hv : v ≠ minVertex V) :
    T.val.degree v = childDeg T.val v + 1 := by
  classical
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_filter_add_card_filter_not (fun w ↦ v < w)]
  have hgt : ((T.val.neighborFinset v).filter fun w ↦ v < w) =
      Finset.univ.filter fun w ↦ T.val.Adj v w ∧ v < w := by
    ext w; simp [mem_neighborFinset]
  have hlt : ((T.val.neighborFinset v).filter fun w ↦ ¬ v < w) =
      {T.property.isTree.rootParent (minVertex V) v} := by
    ext w
    simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hadj, hnlt⟩
      have hwv : w < v := lt_of_le_of_ne (le_of_not_gt hnlt) hadj.ne.symm
      exact (T.property.rootParent_eq_of_adj_of_lt T.property.isTree minVertex_le hwv
          hadj.symm).symm
    · rintro rfl
      exact ⟨T.property.isTree.adj_rootParent_of_ne hv,
        not_lt_of_gt (T.property.rootParent_lt_of_ne T.property.isTree minVertex_le hv)⟩
  rw [hgt, ← childDeg_eq_card_filter, hlt, Finset.card_singleton]

/-- The sum of child degrees over all vertices of an increasing tree on `V` equals
`Fintype.card V - 1`. -/
theorem sum_childDeg_eq_card_sub_one {V : Type*} [Fintype V] [LinearOrder V]
    (T : IncreasingTree V) :
    ∑ v : V, childDeg T.val v = Fintype.card V - 1 := by
  classical
  have hne : Nonempty V := T.property.nonempty
  let r := minVertex V
  have hT : T.val.IsTree := T.property.isTree
  have hchild : ∀ v : V,
      childDeg T.val v = (Finset.univ.filter fun w ↦ w ≠ r ∧ hT.rootParent r w = v).card := by
    intro v
    rw [childDeg_eq_card_filter]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hvw⟩
      have hw : w ≠ r := ne_of_gt (lt_of_le_of_lt (minVertex_le v) hvw)
      exact ⟨hw, T.property.rootParent_eq_of_adj_of_lt hT minVertex_le hvw hadj⟩
    · rintro ⟨hw, rfl⟩
      exact ⟨(hT.adj_rootParent_of_ne hw).symm, T.property.rootParent_lt_of_ne hT minVertex_le hw⟩
  simp_rw [hchild, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ w : V,
      (∑ v : V, if w ≠ r ∧ hT.rootParent r w = v then 1 else 0) = if w ≠ r then 1 else 0 := by
    intro w; by_cases hw : w = r <;> simp [hw]
  simp_rw [hinner, ← Finset.card_filter]
  have hfilt : Finset.univ.filter (· ≠ r) = Finset.univ.erase r := by
    ext w; simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

end ChildDegreeBasic

/-! ### 2. Harmonic Child-Degree Sums and Uniform Expectations -/

section HarmonicExpectation

private lemma childDeg_increasingTreeFinSuccEquiv (n : ℕ)
    (T : IncreasingTree (Fin (n + 1))) (k : Fin (n + 1)) :
    childDeg T.val k =
      (Finset.univ.filter fun i : Fin n ↦ (increasingTreeFinSuccEquiv n T i).val = k.val).card := by
  classical
  rw [childDeg_eq_card_filter]
  have h0 : (0 : Fin (n + 1)) = minVertex (Fin (n + 1)) := (minVertex_fin n).symm
  refine Finset.card_bij (fun w hw ↦ w.pred (by
      rw [Finset.mem_filter] at hw
      exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le k) hw.2.2))) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hw_ne0 : w ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le k) hw.2.2)
    have hpar : T.property.isTree.rootParent (minVertex (Fin (n + 1))) w = k :=
      T.property.rootParent_eq_of_adj_of_lt T.property.isTree minVertex_le hw.2.2 hw.2.1
    rw [increasingTreeFinSuccEquiv_apply_val, Fin.succ_pred w hw_ne0, hpar]
  · intro a _ b _ hab
    exact Fin.pred_inj.mp hab
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hk_lt : k < i.succ := by
      rw [Fin.lt_def, Fin.val_succ, ← hi.2]
      exact (increasingTreeFinSuccEquiv n T i).isLt
    refine ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hk_lt⟩, Fin.pred_succ i⟩
    have hsucc0 : i.succ ≠ minVertex (Fin (n + 1)) := h0 ▸ Fin.succ_ne_zero i
    have hpar : T.property.isTree.rootParent (minVertex (Fin (n + 1))) i.succ = k :=
      Fin.ext (by simpa [increasingTreeFinSuccEquiv_apply_val] using hi.2)
    rw [← hpar]
    exact (T.property.isTree.adj_rootParent_of_ne hsucc0).symm

private lemma sum_pi_indicator_val (n : ℕ) (i : Fin n) (m : ℕ) :
    (∑ f : (∀ j : Fin n, Fin (j.val + 1)), if (f i).val = m then (1 : ℝ) else 0) =
      if m ≤ i.val then (n ! : ℝ) * ((i.val + 1 : ℝ))⁻¹ else 0 := by
  classical
  let eSplit := Equiv.piSplitAt i (fun j : Fin n ↦ Fin (j.val + 1))
  rw [Fintype.sum_equiv eSplit
    (fun f ↦ if (f i).val = m then (1 : ℝ) else 0)
    (fun p ↦ if p.1.val = m then (1 : ℝ) else 0)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin (i.val + 1),
      (∑ g : (∀ j : {j : Fin n // j ≠ i}, Fin (j.val.val + 1)),
        if x.val = m then (1 : ℝ) else 0) =
        (if x.val = m then (1 : ℝ) else 0) *
          ((Fintype.card (∀ j : {j : Fin n // j ≠ i}, Fin (j.val.val + 1)) : ℕ) : ℝ) := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  simp_rw [hinner, ← Finset.sum_mul]
  by_cases hm : m ≤ i.val
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hsum_x : (∑ x : Fin (i.val + 1), if x.val = m then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩]
      · simp
      · intro x _ hx
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hx
      · simp
    rw [hsum_x, one_mul, Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    have hprod_split :
        ((i.val : ℝ) + 1) *
          ((∏ j : {j : Fin n // j ≠ i}, (j.val.val + 1) : ℕ) : ℝ) = (n ! : ℝ) := by
      norm_cast
      have hpi : (∏ j : {j : Fin n // j ≠ i}, (j.val.val + 1)) =
          ∏ j ∈ Finset.univ.erase i, (j.val + 1) := by
        rw [← Finset.prod_subtype (Finset.univ.erase i) (fun _ ↦ by simp) (fun j ↦ j.val + 1)]
      rw [hpi]
      have hmul := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun j : Fin n ↦ j.val + 1) (Finset.mem_univ i)
      rw [hmul, Fin.prod_univ_eq_prod_range (fun k ↦ k + 1) n,
        Finset.prod_range_add_one_eq_factorial]
    have hne : ((i.val : ℝ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.val
    exact (eq_mul_inv_iff_mul_eq₀ hne).mpr ((mul_comm _ _).trans hprod_split)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hsum_zero : (∑ x : Fin (i.val + 1), if x.val = m then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦
        ite_eq_right_iff.mpr fun hxm ↦ (hm (hxm ▸ Nat.lt_succ_iff.mp x.isLt)).elim
    rw [hsum_zero, zero_mul]

/-- Exact child-degree sum for an arbitrary vertex `k : Fin (n + 1)` over all increasing trees on
`Fin (n + 1)`:
`∑ T : IncreasingTree (Fin (n + 1)), (childDeg T.1 k : ℝ) =
(n ! : ℝ) * ((harmonic n : ℝ) - (harmonic k.1 : ℝ))`. -/
theorem sum_childDeg_fin_eq_factorial_mul_harmonic_sub (n : ℕ) (k : Fin (n + 1)) :
    ∑ T : IncreasingTree (Fin (n + 1)), (childDeg T.val k : ℝ) =
      (n ! : ℝ) * ((harmonic n : ℝ) - (harmonic k.val : ℝ)) := by
  have hpi : (∑ T : IncreasingTree (Fin (n + 1)), (childDeg T.val k : ℝ)) =
      ∑ f : (∀ i : Fin n, Fin (i.val + 1)),
        ∑ i : Fin n, if (f i).val = k.val then (1 : ℝ) else 0 := by
    refine Fintype.sum_equiv (increasingTreeFinSuccEquiv n) _ _ fun T ↦ ?_
    rw [childDeg_increasingTreeFinSuccEquiv n T k, Finset.card_filter]
    push_cast
    rfl
  rw [hpi, Finset.sum_comm]
  simp_rw [sum_pi_indicator_val n _ k.val]
  have hfactor : (∑ i : Fin n, if k.val ≤ i.val then (n ! : ℝ) * ((i.val + 1 : ℝ))⁻¹ else 0) =
      (n ! : ℝ) * ∑ i : Fin n, if k.val ≤ i.val then ((i.val + 1 : ℝ))⁻¹ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hfactor]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if k.val ≤ m then (((m : ℝ) + 1))⁻¹ else 0) n]
  have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hsplit : (∑ m ∈ Finset.range k.val, (((m : ℝ) + 1))⁻¹) +
      (∑ m ∈ Finset.range n, if k.val ≤ m then (((m : ℝ) + 1))⁻¹ else 0) =
      ∑ m ∈ Finset.range n, (((m : ℝ) + 1))⁻¹ := by
    have hlt : (∑ m ∈ Finset.range k.val, (((m : ℝ) + 1))⁻¹) =
        ∑ m ∈ Finset.range n, if m < k.val then (((m : ℝ) + 1))⁻¹ else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext m
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hlt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmk : m < k.val
    · have hnle : ¬ k.val ≤ m := not_le_of_gt hmk
      simp [hmk, hnle]
    · have hle : k.val ≤ m := le_of_not_gt hmk
      simp [hmk, hle]
  have harm : ∀ r : ℕ, (harmonic r : ℝ) = ∑ m ∈ Finset.range r, (((m : ℝ) + 1))⁻¹ := by
    intro r; rw [harmonic]; push_cast; rfl
  rw [harm n, harm k.val]
  exact eq_sub_of_add_eq' hsplit

/-- Uniform expected child degree of vertex `k : Fin (n + 1)` in a random increasing tree on
`Fin (n + 1)` equals `(harmonic n : ℝ) - (harmonic k.1 : ℝ)`. -/
theorem inv_card_mul_sum_childDeg_fin_eq_harmonic_sub (n : ℕ) (k : Fin (n + 1)) :
    (Fintype.card (IncreasingTree (Fin (n + 1))) : ℝ)⁻¹ *
      ∑ T : IncreasingTree (Fin (n + 1)), (childDeg T.val k : ℝ) =
        (harmonic n : ℝ) - (harmonic k.val : ℝ) := by
  rw [fintypeCard_increasingTree, Fintype.card_fin, Nat.add_sub_cancel,
    sum_childDeg_fin_eq_factorial_mul_harmonic_sub]
  have hne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact inv_mul_cancel_left₀ hne _

/-- Exact root-degree sum over all increasing trees on `V`:
`∑ T : IncreasingTree V, (childDeg T.1 (minVertex V) : ℝ) =
((Fintype.card V - 1)! : ℝ) * (harmonic (Fintype.card V - 1) : ℝ)`. -/
theorem sum_childDeg_minVertex_eq_factorial_mul_harmonic
    (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] :
    ∑ T : IncreasingTree V, (childDeg T.val (minVertex V) : ℝ) =
      ((Fintype.card V - 1)! : ℝ) * (harmonic (Fintype.card V - 1) : ℝ) := by
  let n := Fintype.card V - 1
  have hcard : Fintype.card V = n + 1 := (Nat.sub_add_cancel (@Fintype.card_pos V _ _)).symm
  let e : Fin (n + 1) ≃o V := orderIsoFinOfCardEq hcard
  have he0 : e 0 = minVertex V := by
    rw [← minVertex_fin n]
    exact minVertex_orderIso e
  have htrans : (∑ T : IncreasingTree V, (childDeg T.val (minVertex V) : ℝ)) =
      ∑ T : IncreasingTree (Fin (n + 1)), (childDeg T.val 0 : ℝ) := by
    refine Fintype.sum_equiv (IncreasingTree.congrOrderIso e).symm _ _ fun T ↦ ?_
    rw [IncreasingTree.congrOrderIso_symm_apply, ← he0, childDeg_comap_orderIso e T.val 0]
  rw [htrans, sum_childDeg_fin_eq_factorial_mul_harmonic_sub n 0]
  simp only [Fin.val_zero, harmonic_zero, Rat.cast_zero, sub_zero]
  rfl

/-- Uniform expected root degree of a random increasing tree on `V`:
`(Fintype.card (IncreasingTree V) : ℝ)⁻¹ * ∑ T, (childDeg T.1 (minVertex V) : ℝ) =
(harmonic (Fintype.card V - 1) : ℝ)`. -/
theorem inv_card_mul_sum_childDeg_minVertex_eq_harmonic
    (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] :
    (Fintype.card (IncreasingTree V) : ℝ)⁻¹ *
      ∑ T : IncreasingTree V, (childDeg T.val (minVertex V) : ℝ) =
        (harmonic (Fintype.card V - 1) : ℝ) := by
  rw [fintypeCard_increasingTree V, sum_childDeg_minVertex_eq_factorial_mul_harmonic V]
  have hne : ((Fintype.card V - 1)! : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact inv_mul_cancel_left₀ hne _

/-- Specialization of the root-degree sum formula to `Set.Icc 1 n` (`1 ≤ n`). -/
theorem sum_childDeg_one_Icc_eq_factorial_mul_harmonic (n : ℕ) (hn : 1 ≤ n) :
    ∑ T : IncreasingTree (Set.Icc 1 n),
      (childDeg T.val ⟨1, Set.left_mem_Icc.mpr hn⟩ : ℝ) =
        ((n - 1)! : ℝ) * (harmonic (n - 1) : ℝ) := by
  have hne : Nonempty (Set.Icc 1 n) := ⟨⟨1, Set.left_mem_Icc.mpr hn⟩⟩
  have hmin : minVertex (Set.Icc 1 n) = ⟨1, Set.left_mem_Icc.mpr hn⟩ :=
    (eq_minVertex_of_forall_le fun x ↦ x.property.1).symm
  have hcard : Fintype.card (Set.Icc 1 n) = n := by
    rw [Fintype.card_Icc, Nat.card_Icc]; omega
  simpa [hmin, hcard] using sum_childDeg_minVertex_eq_factorial_mul_harmonic (Set.Icc 1 n)

/-- Uniform expectation of the root degree over increasing trees on `Set.Icc 1 n` (`1 ≤ n`):
`(Fintype.card (IncreasingTree (Set.Icc 1 n)) : ℝ)⁻¹ *
∑ T, (childDeg T.1 ⟨1, _⟩ : ℝ) = (harmonic (n - 1) : ℝ)`. -/
theorem inv_card_mul_sum_childDeg_one_Icc_eq_harmonic (n : ℕ) (hn : 1 ≤ n) :
    (Fintype.card (IncreasingTree (Set.Icc 1 n)) : ℝ)⁻¹ *
      ∑ T : IncreasingTree (Set.Icc 1 n),
        (childDeg T.val ⟨1, Set.left_mem_Icc.mpr hn⟩ : ℝ) =
          (harmonic (n - 1) : ℝ) := by
  rw [fintypeCard_increasingTree_Icc n hn, sum_childDeg_one_Icc_eq_factorial_mul_harmonic n hn]
  have hne : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact inv_mul_cancel_left₀ hne _

end HarmonicExpectation

/-! ### 3. Small-Order Root-Degree Witnesses -/

section Witnesses

/-- On `Fin 3`, the sum of root child degrees over all increasing trees equals
`2! * harmonic 2 = 3`. -/
theorem sum_childDeg_zero_fin_three :
    ∑ T : IncreasingTree (Fin 3), (childDeg T.val 0 : ℝ) = 3 := by
  have h0 : (0 : Fin 3) = minVertex (Fin 3) := (minVertex_fin 2).symm
  rw [h0, sum_childDeg_minVertex_eq_factorial_mul_harmonic, Fintype.card_fin]
  norm_num [harmonic, Finset.sum_range_succ]

/-- In `starGraph (0 : Fin 3)`, the root `0` has child degree `2`. -/
theorem childDeg_starGraph_fin_three_zero :
    childDeg (starGraph (0 : Fin 3)) 0 = 2 := by
  rw [childDeg_eq_card_filter]
  decide

/-- In `pathGraph 3`, the root `0` has child degree `1`. -/
theorem childDeg_pathGraph_three_zero :
    childDeg (pathGraph 3) 0 = 1 := by
  rw [childDeg_eq_card_filter]
  decide

end Witnesses

end SimpleGraph
