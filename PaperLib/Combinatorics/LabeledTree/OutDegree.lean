/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Combinatorics.LabeledTree.RootedPrufer
public import PaperLib.Combinatorics.LabeledTree.RootedCanonLabel
public import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.RootedLabeling

/-!
# Rooted Tree Out-Degree Enumeration and Subtree Disjointness

This module develops the enumerative theory of vertex out-degrees and out-degree count sequences
on finite rooted trees, together with subtree out-degree preservation and disjointness criteria:

1. **Basic rooted out-degree identities**:
   `SimpleGraph.IsTree.outDegree_eq_zero_of_subsingleton`,
   `SimpleGraph.IsTree.sum_univ_outDegree`,
   `SimpleGraph.IsTree.outDegree_root_pos_of_nontrivial`, and
   `SimpleGraph.IsTree.outDegree_lt_card`.
2. **Multinomial enumeration by vertex out-degree**:
   `SimpleGraph.natCard_isTree_rooted_outDegree_eq` shows that on a finite nonempty vertex type
   `V`, the number of rooted trees `(r, T)` having out-degree function `f : V → ℕ` equals
   `Nat.multinomial Finset.univ f` when `∑ v, f v = Fintype.card V - 1` and `0` otherwise.
3. **Out-degree count sequences (Stanley, *Enumerative Combinatorics*, Vol. 2, Ch. 5)**:
   `SimpleGraph.IsTree.outDegreeCounts`, `SimpleGraph.IsOutDegreeCountSeq`,
   `SimpleGraph.outDegreeCountDenom`, `SimpleGraph.outDegreeCountDenom_dvd_factorial_mul`,
   `SimpleGraph.natCard_isTree_rooted_outDegreeCounts_mul_denom`, and
   `SimpleGraph.natCard_isTree_rooted_outDegreeCounts_eq`, proving that the number of rooted trees
   on `V` (`|V| = k`) with exactly `c j` vertices of out-degree `j` equals
   `(k - 1)! * k! / ((∏ j < k, (j!) ^ (c j)) * (∏ j < k, (c j)!))` when `c` is a valid out-degree
   count sequence and `0` otherwise.
4. **Subtree out-degrees and equal-size subtree disjointness**:
   `SimpleGraph.IsTree.outDegree_subtreeGraph_eq`,
   `SimpleGraph.IsTree.disjoint_subtreeVerts_of_ncard_eq`,
   `SimpleGraph.IsTree.ne_root_of_disjoint_subtreeVerts`, and
   `SimpleGraph.IsTree.ne_root_of_ncard_subtreeVerts_eq`.
5. **Non-vacuity and concrete sharpness witnesses on `Fin 3` and `Fin 4`**.

## Main declarations

- `SimpleGraph.IsTree.outDegree_eq_zero_of_subsingleton`
- `SimpleGraph.IsTree.sum_univ_outDegree`
- `SimpleGraph.IsTree.outDegree_root_pos_of_nontrivial`
- `SimpleGraph.natCard_isTree_rooted_outDegree_eq`
- `SimpleGraph.IsTree.outDegree_lt_card`
- `SimpleGraph.IsTree.outDegreeCounts`, `SimpleGraph.IsTree.outDegreeCounts_def`,
  `SimpleGraph.IsTree.outDegreeCounts_eq_zero_of_le`,
  `SimpleGraph.IsTree.sum_range_outDegreeCounts`,
  `SimpleGraph.IsTree.sum_mul_outDegreeCounts`,
  `SimpleGraph.IsTree.isOutDegreeCountSeq_outDegreeCounts`
- `SimpleGraph.IsOutDegreeCountSeq`, `SimpleGraph.isOutDegreeCountSeq_def`,
  `SimpleGraph.isOutDegreeCountSeq_iff`
- `SimpleGraph.outDegreeCountDenom`, `SimpleGraph.outDegreeCountDenom_def`,
  `SimpleGraph.outDegreeCountDenom_pos`, `SimpleGraph.outDegreeCountDenom_dvd_factorial_mul`
- `SimpleGraph.natCard_isTree_rooted_outDegreeCounts_mul_denom`,
  `SimpleGraph.natCard_isTree_rooted_outDegreeCounts_eq`
- `SimpleGraph.IsTree.outDegree_subtreeGraph_eq`
- `SimpleGraph.IsTree.disjoint_subtreeVerts_of_ncard_eq`,
  `SimpleGraph.IsTree.ne_root_of_disjoint_subtreeVerts`,
  `SimpleGraph.IsTree.ne_root_of_ncard_subtreeVerts_eq`
- `SimpleGraph.outDegree_pathGraph_three_witness`,
  `SimpleGraph.natCard_isTree_rooted_outDegreeCounts_fin_three_witness`,
  `SimpleGraph.natCard_isTree_rooted_outDegree_fin_four_witness`,
  `SimpleGraph.natCard_isTree_rooted_outDegreeCounts_fin_four_witness`,
  `SimpleGraph.outDegree_subtreeGraph_fin_three_witness`

## References

* Miklos Bona, Ovidiu Costin, Boris Pittel, *The likely maximum size of twin subtrees in a large
  random tree*, arXiv:2312.01190 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace SimpleGraph

/-! ### 1. Basic Rooted Out-Degree Identities -/

section BasicOutDegree

/-- On a subsingleton vertex type, every rooted tree has out-degree `0` at every vertex. -/
theorem IsTree.outDegree_eq_zero_of_subsingleton {V : Type*} [Subsingleton V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    hT.outDegree r v = 0 := by
  have hempty : hT.children r v = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦
      (hT.mem_children_iff.mp hc).ne (Subsingleton.elim v c)
  rw [hT.outDegree_eq_ncard_children, hempty, Set.ncard_empty]

/-- In a finite rooted tree `(T, r)`, the out-degrees sum to `Fintype.card V - 1`. -/
theorem IsTree.sum_univ_outDegree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∑ v : V, hT.outDegree r v = Fintype.card V - 1 := by
  rw [hT.sum_univ_outDegree_eq_ncard_edgeSet]
  have h := hT.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at h
  omega

/-- On a finite nontrivial vertex type, the root vertex has strictly positive out-degree. -/
theorem IsTree.outDegree_root_pos_of_nontrivial {V : Type*} [Finite V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    0 < hT.outDegree r r := by
  rw [hT.outDegree_root_eq_ncard_neighborSet]
  exact hT.pos_ncard_neighborSet r

/-- In any finite rooted tree `(T, r)`, every vertex out-degree is strictly less than
`Fintype.card V`. -/
theorem IsTree.outDegree_lt_card {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) :
    hT.outDegree r v < Fintype.card V := by
  let _ : Nonempty V := hT.connected.nonempty
  have hle : hT.outDegree r v ≤ ∑ w : V, hT.outDegree r w :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  have hsum := hT.sum_univ_outDegree r
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

end BasicOutDegree

/-! ### 2. Multinomial Enumeration by Prescribed Vertex Out-Degrees -/

section RootedOutDegreeEnum

private lemma prod_factorial_mul_fiber_outDegree {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) (f : V → ℕ) (hsum : ∑ v : V, f v = Fintype.card V - 1)
    (r : V) :
    (∏ v : V, (f v)!) *
        Nat.card {T : SimpleGraph V // ∃ hT : T.IsTree, ∀ v, hT.outDegree r v = f v} =
      f r * (Fintype.card V - 2)! := by
  classical
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hr0 : f r = 0
  · have _ : IsEmpty {T : SimpleGraph V // ∃ hT : T.IsTree, ∀ v, hT.outDegree r v = f v} :=
      ⟨fun ⟨_, hT, hf⟩ ↦ by
        have hpos := hT.outDegree_root_pos_of_nontrivial r
        have hfr := hf r
        omega⟩
    rw [Nat.card_of_isEmpty, mul_zero, hr0, zero_mul]
  · have hr_pos : 0 < f r := Nat.pos_of_ne_zero hr0
    let g : V → ℕ := Function.update f r (f r - 1)
    have heqv : {T : SimpleGraph V // ∃ hT : T.IsTree, ∀ v, hT.outDegree r v = f v} ≃
        {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = g v + 1} := by
      refine Equiv.subtypeEquivRight fun T ↦ ?_
      constructor
      · rintro ⟨hT, hf⟩
        refine ⟨hT, fun v ↦ ?_⟩
        by_cases hvr : v = r
        · subst hvr
          rw [← hT.outDegree_root_eq_ncard_neighborSet, hf v]
          dsimp only [g]
          rw [Function.update_self]
          exact (Nat.sub_add_cancel hr_pos).symm
        · rw [← hT.outDegree_add_one_eq_ncard_neighborSet hvr, hf v]
          dsimp only [g]
          rw [Function.update_of_ne hvr]
      · rintro ⟨hT, hdeg⟩
        refine ⟨hT, fun v ↦ ?_⟩
        by_cases hvr : v = r
        · subst hvr
          rw [hT.outDegree_root_eq_ncard_neighborSet, hdeg v]
          dsimp only [g]
          rw [Function.update_self]
          exact Nat.sub_add_cancel hr_pos
        · have h1 := hT.outDegree_add_one_eq_ncard_neighborSet hvr
          have h2 := hdeg v
          dsimp only [g] at h2
          rw [Function.update_of_ne hvr] at h2
          omega
    have hg_sum : ∑ v : V, g v = Fintype.card V - 2 := by
      have hfg : g r + ∑ v ∈ Finset.univ.erase r, g v = ∑ v : V, g v :=
        Finset.add_sum_erase Finset.univ g (Finset.mem_univ r)
      have hff : f r + ∑ v ∈ Finset.univ.erase r, f v = ∑ v : V, f v :=
        Finset.add_sum_erase Finset.univ f (Finset.mem_univ r)
      have herase : ∑ v ∈ Finset.univ.erase r, g v = ∑ v ∈ Finset.univ.erase r, f v :=
        Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
      have hgr : g r = f r - 1 := Function.update_self r _ _
      omega
    have hfac : ∏ v : V, (f v)! = f r * ∏ v : V, (g v)! := by
      have hp1 : (f r)! * ∏ v ∈ Finset.univ.erase r, (f v)! = ∏ v : V, (f v)! :=
        Finset.mul_prod_erase Finset.univ (fun v ↦ (f v)!) (Finset.mem_univ r)
      have hp2 : (g r)! * ∏ v ∈ Finset.univ.erase r, (g v)! = ∏ v : V, (g v)! :=
        Finset.mul_prod_erase Finset.univ (fun v ↦ (g v)!) (Finset.mem_univ r)
      have herase : ∏ v ∈ Finset.univ.erase r, (g v)! = ∏ v ∈ Finset.univ.erase r, (f v)! :=
        Finset.prod_congr rfl fun v hv ↦
          congrArg Nat.factorial (Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _)
      have hfr_fac : (f r)! = f r * (g r)! := by
        have hgr : g r = f r - 1 := Function.update_self r _ _
        rw [hgr]
        exact (Nat.mul_factorial_pred hr0).symm
      rw [← hp1, ← hp2, herase, hfr_fac, mul_assoc]
    rw [Nat.card_congr heqv, natCard_isTree_ncard_neighborSet_eq_succ hV g,
      ite_eq_left_iff.mpr (fun h ↦ absurd hg_sum h), hfac, mul_assoc,
      Nat.multinomial_spec Finset.univ g, hg_sum]

/-- **Multinomial enumeration of rooted trees by out-degree function**: on a finite nonempty
vertex type `V`, the number of rooted trees `(r, T)` with out-degree function `f : V → ℕ` equals
`Nat.multinomial Finset.univ f` when `∑ v : V, f v = Fintype.card V - 1`, and `0` otherwise. -/
theorem natCard_isTree_rooted_outDegree_eq {V : Type*} [Fintype V] [Nonempty V] (f : V → ℕ) :
    Nat.card {p : V × SimpleGraph V // ∃ hT : p.2.IsTree, ∀ v, hT.outDegree p.1 v = f v} =
      if ∑ v : V, f v = Fintype.card V - 1 then Nat.multinomial Finset.univ f else 0 := by
  classical
  by_cases hsum : ∑ v : V, f v = Fintype.card V - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
    by_cases hV1 : Fintype.card V = 1
    · have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1.le
      have hf0 : ∀ v : V, f v = 0 := fun v ↦
        Finset.sum_eq_zero_iff.mp (by rw [hsum, hV1]; rfl) v (Finset.mem_univ v)
      let instUnique : Unique
          {p : V × SimpleGraph V // ∃ hT : p.2.IsTree, ∀ v, hT.outDegree p.1 v = f v} :=
        { default := ⟨(Classical.arbitrary V, ⊥), IsTree.of_subsingleton, fun v ↦ by
            rw [IsTree.outDegree_eq_zero_of_subsingleton, hf0 v]⟩
          uniq := fun ⟨⟨r, T⟩, _, _⟩ ↦ Subtype.ext <| Prod.ext (Subsingleton.elim _ _) <| by
            ext x y
            simp [Subsingleton.elim x y] }
      rw [Nat.card_unique]
      simp [Nat.multinomial, hf0]
    · have hpos : 0 < Fintype.card V := Fintype.card_pos
      have hV2 : 2 ≤ Fintype.card V := by omega
      let Fiber (r : V) := {T : SimpleGraph V // ∃ hT : T.IsTree, ∀ v, hT.outDegree r v = f v}
      have hsplit : (Σ r : V, Fiber r) ≃
          {p : V × SimpleGraph V // ∃ hT : p.2.IsTree, ∀ v, hT.outDegree p.1 v = f v} :=
        { toFun := fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩
          invFun := fun p ↦ ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      have hprod_pos : 0 < ∏ v : V, (f v)! :=
        Finset.prod_pos fun v _ ↦ Nat.factorial_pos (f v)
      refine Nat.eq_of_mul_eq_mul_left hprod_pos ?_
      rw [← Nat.card_congr hsplit, Nat.card_sigma, Finset.mul_sum]
      have hterm : ∀ r : V, (∏ v : V, (f v)!) * Nat.card (Fiber r) =
          f r * (Fintype.card V - 2)! :=
        fun r ↦ prod_factorial_mul_fiber_outDegree hV2 f hsum r
      simp_rw [hterm, ← Finset.sum_mul, hsum, Nat.multinomial_spec Finset.univ f, hsum]
      have hstep : Fintype.card V - 1 = (Fintype.card V - 2) + 1 := by omega
      rw [hstep, Nat.factorial_succ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
    have _ : IsEmpty
        {p : V × SimpleGraph V // ∃ hT : p.2.IsTree, ∀ v, hT.outDegree p.1 v = f v} :=
      ⟨fun ⟨⟨r, _⟩, hT, hf⟩ ↦ hsum <| by
        have hcongr : ∑ v : V, f v = ∑ v : V, hT.outDegree r v :=
          Finset.sum_congr rfl fun v _ ↦ (hf v).symm
        exact hcongr.trans (hT.sum_univ_outDegree r)⟩
    exact Nat.card_of_isEmpty

end RootedOutDegreeEnum

/-! ### 3. Out-Degree Count Sequences and Enumeration -/

section OutDegreeCountSeq

/-- Number of vertices in the finite rooted tree `(T, r)` having out-degree equal to `j`. -/
noncomputable def IsTree.outDegreeCounts {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun v : V ↦ hT.outDegree r v = j).card

/-- Definitional unfolding of `SimpleGraph.IsTree.outDegreeCounts`. -/
theorem IsTree.outDegreeCounts_def {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (j : ℕ) :
    hT.outDegreeCounts r j = (Finset.univ.filter fun v : V ↦ hT.outDegree r v = j).card := by
  rw [IsTree.outDegreeCounts]

/-- In a finite rooted tree `(T, r)`, no vertex has out-degree `j ≥ Fintype.card V`. -/
theorem IsTree.outDegreeCounts_eq_zero_of_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {j : ℕ} (hj : Fintype.card V ≤ j) :
    hT.outDegreeCounts r j = 0 := by
  rw [hT.outDegreeCounts_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  exact Nat.ne_of_lt (lt_of_lt_of_le (hT.outDegree_lt_card r v) hj)

/-- Summing `hT.outDegreeCounts r j` over `j < Fintype.card V` recovers `Fintype.card V`. -/
theorem IsTree.sum_range_outDegreeCounts {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ∑ j ∈ Finset.range (Fintype.card V), hT.outDegreeCounts r j = Fintype.card V := by
  simp_rw [hT.outDegreeCounts_def]
  rw [← Finset.card_univ (α := V)]
  exact (Finset.card_eq_sum_card_fiberwise (f := hT.outDegree r)
    (fun v _ ↦ Finset.mem_range.mpr (hT.outDegree_lt_card r v))).symm

/-- Summing `j * hT.outDegreeCounts r j` over `j < Fintype.card V` recovers `Fintype.card V - 1`. -/
theorem IsTree.sum_mul_outDegreeCounts {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ∑ j ∈ Finset.range (Fintype.card V), j * hT.outDegreeCounts r j = Fintype.card V - 1 := by
  let _ : Nonempty V := hT.connected.nonempty
  simp_rw [hT.outDegreeCounts_def]
  have hfib :
      ∑ j ∈ Finset.range (Fintype.card V),
          j * (Finset.univ.filter fun v : V ↦ hT.outDegree r v = j).card =
        ∑ v : V, hT.outDegree r v := by
    have hsum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
      (t := Finset.range (Fintype.card V)) (g := hT.outDegree r)
      (fun v _ ↦ Finset.mem_range.mpr (hT.outDegree_lt_card r v)) (f := hT.outDegree r)
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2), Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [hfib, hT.sum_univ_outDegree r]

/-- Predicate characterizing valid out-degree count sequences `c : ℕ → ℕ` for `k`-vertex rooted
trees: `∑ j < k, c j = k`, `∑ j < k, j * c j = k - 1`, and `c j = 0` for all `k ≤ j`. -/
def IsOutDegreeCountSeq (k : ℕ) (c : ℕ → ℕ) : Prop :=
  (∑ j ∈ Finset.range k, c j = k) ∧
    (∑ j ∈ Finset.range k, j * c j = k - 1) ∧
    ∀ j, k ≤ j → c j = 0

/-- Definitional unfolding of `SimpleGraph.IsOutDegreeCountSeq`. -/
theorem isOutDegreeCountSeq_def (k : ℕ) (c : ℕ → ℕ) :
    IsOutDegreeCountSeq k c =
      ((∑ j ∈ Finset.range k, c j = k) ∧
        (∑ j ∈ Finset.range k, j * c j = k - 1) ∧
        ∀ j, k ≤ j → c j = 0) := by
  rw [IsOutDegreeCountSeq]

/-- Characterization of `SimpleGraph.IsOutDegreeCountSeq`. -/
@[simp, grind =]
theorem isOutDegreeCountSeq_iff (k : ℕ) (c : ℕ → ℕ) :
    IsOutDegreeCountSeq k c ↔
      (∑ j ∈ Finset.range k, c j = k) ∧
        (∑ j ∈ Finset.range k, j * c j = k - 1) ∧
        ∀ j, k ≤ j → c j = 0 := by
  rw [isOutDegreeCountSeq_def]

/-- Classical decidability of `SimpleGraph.IsOutDegreeCountSeq`. -/
noncomputable instance instDecidableIsOutDegreeCountSeq (k : ℕ) (c : ℕ → ℕ) :
    Decidable (IsOutDegreeCountSeq k c) :=
  Classical.propDecidable _

/-- The out-degree count sequence `hT.outDegreeCounts r` of any finite rooted tree satisfies
`IsOutDegreeCountSeq (Fintype.card V)`. -/
theorem IsTree.isOutDegreeCountSeq_outDegreeCounts {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    IsOutDegreeCountSeq (Fintype.card V) (hT.outDegreeCounts r) :=
  (isOutDegreeCountSeq_iff _ _).mpr
    ⟨hT.sum_range_outDegreeCounts r, hT.sum_mul_outDegreeCounts r,
      fun _ hj ↦ hT.outDegreeCounts_eq_zero_of_le r hj⟩

/-- Denominator `(∏ j < k, (j!) ^ (c j)) * (∏ j < k, (c j)!)` in the enumeration formula for
rooted trees with out-degree count sequence `c`. -/
def outDegreeCountDenom (k : ℕ) (c : ℕ → ℕ) : ℕ :=
  (∏ j ∈ Finset.range k, (j !) ^ c j) * (∏ j ∈ Finset.range k, (c j)!)

/-- Definitional unfolding of `SimpleGraph.outDegreeCountDenom`. -/
theorem outDegreeCountDenom_def (k : ℕ) (c : ℕ → ℕ) :
    outDegreeCountDenom k c =
      (∏ j ∈ Finset.range k, (j !) ^ c j) * (∏ j ∈ Finset.range k, (c j)!) := by
  rw [outDegreeCountDenom]

/-- The denominator `outDegreeCountDenom k c` is always strictly positive. -/
theorem outDegreeCountDenom_pos (k : ℕ) (c : ℕ → ℕ) :
    0 < outDegreeCountDenom k c := by
  rw [outDegreeCountDenom_def]
  exact mul_pos
    (Finset.prod_pos fun j _ ↦ pow_pos (Nat.factorial_pos j) _)
    (Finset.prod_pos fun j _ ↦ Nat.factorial_pos (c j))

private def FiberPartitionFuns {V : Type*} (A : Finset V) (s : Finset ℕ)
    (c : ℕ → ℕ) : Type _ :=
  {f : ↥A → ℕ //
    (∀ v : ↥A, f v ∈ s) ∧ ∀ j ∈ s, (Finset.univ.filter fun v : ↥A ↦ f v = j).card = c j}

private instance instFiniteFiberPartitionFuns {V : Type*} (A : Finset V)
    (s : Finset ℕ) (c : ℕ → ℕ) : Finite (FiberPartitionFuns A s c) :=
  Finite.of_injective (fun f : FiberPartitionFuns A s c ↦ fun v : ↥A ↦
      (⟨f.val v, f.property.1 v⟩ : ↥s))
    fun _ _ heq ↦ Subtype.ext <| funext fun v ↦ congrArg Subtype.val (congrFun heq v)

private lemma natCard_fiberPartitionFuns {V : Type*} (s : Finset ℕ) :
    ∀ (A : Finset V) (c : ℕ → ℕ), ∑ j ∈ s, c j = A.card →
      Nat.card (FiberPartitionFuns A s c) = Nat.multinomial s c := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro A c hsum
    rw [Finset.sum_empty] at hsum
    have hA : A = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hA
    let instUnique : Unique (FiberPartitionFuns (∅ : Finset V) ∅ c) :=
      { default := ⟨fun v ↦ False.elim (Finset.notMem_empty v.val v.property),
          fun v ↦ False.elim (Finset.notMem_empty v.val v.property),
          fun j hj ↦ False.elim (Finset.notMem_empty j hj)⟩
        uniq := fun _ ↦ Subtype.ext <| funext fun v ↦
          False.elim (Finset.notMem_empty v.val v.property) }
    rw [Nat.card_unique, Nat.multinomial_empty]
  | @insert a s ha ih =>
    intro A c hsum
    rw [Finset.sum_insert ha] at hsum
    let Part (B : A.powersetCard (c a)) := FiberPartitionFuns (A \ B.val) s c
    let splitSet (f : ↥A → ℕ) : Finset V :=
      (Finset.univ.filter fun v : ↥A ↦ f v = a).map ⟨Subtype.val, Subtype.val_injective⟩
    let mergeFun (B : Finset V) (g : ↥(A \ B) → ℕ) : ↥A → ℕ :=
      fun v ↦ if hv : v.val ∈ B then a else g ⟨v.val, Finset.mem_sdiff.mpr ⟨v.property, hv⟩⟩
    let toF (f : FiberPartitionFuns A (insert a s) c) :
        Σ B : A.powersetCard (c a), Part B :=
      let B : Finset V := splitSet f.val
      have hBA : B ⊆ A := fun _ hx ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
        exact v.property
      have hBcard : B.card = c a := by
        rw [Finset.card_map]
        exact f.property.2 a (Finset.mem_insert_self a s)
      have hBmem : B ∈ A.powersetCard (c a) := Finset.mem_powersetCard.mpr ⟨hBA, hBcard⟩
      let g : ↥(A \ B) → ℕ := fun v ↦ f.val ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩
      have hg_mem : ∀ v : ↥(A \ B), g v ∈ s := by
        intro v
        have hmem := f.property.1 ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩
        rcases Finset.mem_insert.mp hmem with hfa | hfs
        · exfalso
          have hvB : v.val ∈ B := Finset.mem_map.mpr
            ⟨⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ
                _, hfa⟩,
              rfl⟩
          exact (Finset.mem_sdiff.mp v.property).2 hvB
        · exact hfs
      have hg_cnt : ∀ j ∈ s, (Finset.univ.filter fun v : ↥(A \ B) ↦ g v = j).card = c j := by
        intro j hj
        have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
        have hcard_eq : (Finset.univ.filter fun v : ↥(A \ B) ↦ g v = j).card =
            (Finset.univ.filter fun v : ↥A ↦ f.val v = j).card := by
          refine Finset.card_bij (fun v _ ↦ ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩) ?_ ?_ ?_
          · intro v hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
          · intro _ _ _ _ heq
            exact Subtype.ext (congrArg (Subtype.val : ↥A → V) heq)
          · intro v hv
            have hfvj : f.val v = j := (Finset.mem_filter.mp hv).2
            have hv_notB : v.val ∉ B := by
              intro hvB
              obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp hvB
              have hueq : u = v := Subtype.ext huv
              rw [hueq] at hu
              exact hja (hfvj.symm.trans (Finset.mem_filter.mp hu).2)
            exact ⟨⟨v.val, Finset.mem_sdiff.mpr ⟨v.property, hv_notB⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfvj⟩, Subtype.ext rfl⟩
        rw [hcard_eq]
        exact f.property.2 j (Finset.mem_insert_of_mem hj)
      ⟨⟨B, hBmem⟩, ⟨g, hg_mem, hg_cnt⟩⟩
    let invF (p : Σ B : A.powersetCard (c a), Part B) :
        FiberPartitionFuns A (insert a s) c :=
      let B := p.1.val
      let g := p.2
      let f : ↥A → ℕ := mergeFun B g.val
      have hBA : B ⊆ A := (Finset.mem_powersetCard.mp p.1.property).1
      have hBcard : B.card = c a := (Finset.mem_powersetCard.mp p.1.property).2
      have hf_mem : ∀ v : ↥A, f v ∈ insert a s := by
        intro v
        dsimp only [f, mergeFun]
        split_ifs with hv
        · exact Finset.mem_insert_self a s
        · exact Finset.mem_insert_of_mem (g.property.1 _)
      have hf_cnt : ∀ j ∈ insert a s,
          (Finset.univ.filter fun v : ↥A ↦ f v = j).card = c j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with hja | hjs
        · rw [hja]
          have hcard_eq : (Finset.univ.filter fun v : ↥A ↦ f v = a).card = B.card := by
            refine Finset.card_bij (fun v _ ↦ v.val) ?_ ?_ ?_
            · intro v hv
              have hfv : f v = a := (Finset.mem_filter.mp hv).2
              dsimp only [f, mergeFun] at hfv
              split_ifs at hfv with hvB
              · exact hvB
              · exact False.elim (ha (hfv ▸ g.property.1 _))
            · intro _ _ _ _ heq
              exact Subtype.ext heq
            · intro x hx
              refine ⟨⟨x, hBA hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              dsimp only [f, mergeFun]
              exact dite_eq_left_of_eq_true (eq_true hx)
          exact hcard_eq.trans hBcard
        · have hja : j ≠ a := fun h ↦ ha (h ▸ hjs)
          have hcard_eq : (Finset.univ.filter fun v : ↥A ↦ f v = j).card =
              (Finset.univ.filter fun v : ↥(A \ B) ↦ g.val v = j).card := by
            refine Finset.card_bij
              (fun v hv ↦ ⟨v.val, Finset.mem_sdiff.mpr ⟨v.property, fun hvB ↦ by
                have hfv := (Finset.mem_filter.mp hv).2
                dsimp only [f, mergeFun] at hfv
                rw [dite_eq_left_of_eq_true (eq_true hvB)] at hfv
                exact hja hfv.symm⟩⟩) ?_ ?_ ?_
            · intro v hv
              have hfv := (Finset.mem_filter.mp hv).2
              have hvB : v.val ∉ B := fun hvB ↦ by
                dsimp only [f, mergeFun] at hfv
                rw [dite_eq_left_of_eq_true (eq_true hvB)] at hfv
                exact hja hfv.symm
              dsimp only [f, mergeFun] at hfv
              rw [dite_eq_right_of_eq_false (eq_false hvB)] at hfv
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
            · intro _ _ _ _ heq
              exact Subtype.ext (congrArg (Subtype.val : ↥(A \ B) → V) heq)
            · intro v hv
              have hgv := (Finset.mem_filter.mp hv).2
              refine ⟨⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
              dsimp only [f, mergeFun]
              rw [dite_eq_right_of_eq_false (eq_false (Finset.mem_sdiff.mp v.property).2)]
              exact hgv
          exact hcard_eq.trans (g.property.2 j hjs)
      ⟨f, hf_mem, hf_cnt⟩
    have hsplit : FiberPartitionFuns A (insert a s) c ≃ Σ B : A.powersetCard (c a), Part B :=
      { toFun := toF
        invFun := invF
        left_inv := fun f ↦ Subtype.ext <| funext fun v ↦ by
          dsimp only [toF, invF, mergeFun, splitSet]
          split_ifs with hvB
          · obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp hvB
            have hueq : u = v := Subtype.ext huv
            rw [← hueq]
            exact (Finset.mem_filter.mp hu).2.symm
          · rfl
        right_inv := by
          rintro ⟨⟨B, hB⟩, ⟨g, hg_mem, hg_cnt⟩⟩
          have hBeq : splitSet (mergeFun B g) = B := by
            ext x
            simp only [splitSet, mergeFun, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨v, hfv, rfl⟩
              split_ifs at hfv with hvB
              · exact hvB
              · exact False.elim (ha (hfv ▸ hg_mem _))
            · intro hx
              have hxA : x ∈ A := (Finset.mem_powersetCard.mp hB).1 hx
              exact ⟨⟨x, hxA⟩, by simp [hx], rfl⟩
          have haux : ∀ (B' : A.powersetCard (c a)) (hB' : B' = ⟨B, hB⟩) (g' : Part B'),
              (∀ v : ↥(A \ B'.val), g'.val v = g ⟨v.val, Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp v.property).1, fun h ↦
                  (Finset.mem_sdiff.mp v.property).2 (by simpa [hB'] using h)⟩⟩) →
              (⟨B', g'⟩ : Σ B' : A.powersetCard (c a), Part B') =
                ⟨⟨B, hB⟩, ⟨g, hg_mem, hg_cnt⟩⟩ := by
            rintro B' rfl g' hg'
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun v ↦ hg' v)))
          refine haux _ (Subtype.ext hBeq) _ fun v ↦ ?_
          have hvB : v.val ∉ B := fun hmem ↦
            (Finset.mem_sdiff.mp v.property).2 ((Finset.ext_iff.mp hBeq v.val).mpr hmem)
          dsimp only [toF, invF, mergeFun]
          split_ifs with hvB'
          · exact absurd hvB' hvB
          · rfl }
    rw [Nat.card_congr hsplit, Nat.card_sigma]
    have hterm : ∀ B : A.powersetCard (c a),
        Nat.card (Part B) = Nat.multinomial s c := by
      intro B
      obtain ⟨hBA, hBcard⟩ := Finset.mem_powersetCard.mp B.property
      have hsub_card : ∑ j ∈ s, c j = (A \ B.val).card := by
        rw [Finset.card_sdiff_of_subset hBA, hBcard, ← hsum, Nat.add_sub_cancel_left]
      exact ih (A \ B.val) c hsub_card
    rw [Finset.sum_congr rfl fun B _ ↦ hterm B, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, Finset.card_powersetCard, smul_eq_mul, ← hsum,
      Nat.multinomial_insert ha c]

private lemma prod_factorial_mul_natCard_degFuns {V : Type*} [Fintype V] (c : ℕ → ℕ)
    (hsum : ∑ j ∈ Finset.range (Fintype.card V), c j = Fintype.card V) :
    (∏ j ∈ Finset.range (Fintype.card V), (c j)!) *
        Nat.card {f : V → ℕ // (∀ v : V, f v < Fintype.card V) ∧
          ∀ j ∈ Finset.range (Fintype.card V),
            (Finset.univ.filter fun v : V ↦ f v = j).card = c j} =
      (Fintype.card V)! := by
  classical
  let k := Fintype.card V
  have heqv : {f : V → ℕ // (∀ v : V, f v < k) ∧
      ∀ j ∈ Finset.range k, (Finset.univ.filter fun v : V ↦ f v = j).card = c j} ≃
      FiberPartitionFuns (Finset.univ : Finset V) (Finset.range k) c :=
    { toFun := fun f ↦
        ⟨fun v ↦ f.val v.val, fun v ↦ Finset.mem_range.mpr (f.property.1 v.val), fun j hj ↦ by
          have hcard : (Finset.univ.filter fun v : ↥(Finset.univ : Finset V) ↦ f.val v.val =
              j).card =
              (Finset.univ.filter fun v : V ↦ f.val v = j).card :=
            Finset.card_bij (fun v _ ↦ v.val)
              (fun _ hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
              (fun _ _ _ _ heq ↦ Subtype.ext heq)
              (fun v hv ↦ ⟨⟨v, Finset.mem_univ v⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
          exact hcard.trans (f.property.2 j hj)⟩
      invFun := fun g ↦
        ⟨fun v ↦ g.val ⟨v, Finset.mem_univ v⟩,
          fun v ↦ Finset.mem_range.mp (g.property.1 ⟨v, Finset.mem_univ v⟩), fun j hj ↦ by
            have hcard : (Finset.univ.filter fun v : V ↦ g.val ⟨v, Finset.mem_univ v⟩ = j).card =
                (Finset.univ.filter fun v : ↥(Finset.univ : Finset V) ↦ g.val v = j).card :=
              Finset.card_bij (fun v _ ↦ ⟨v, Finset.mem_univ v⟩)
                (fun _ hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
                (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
                (fun v hv ↦ ⟨v.val,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
            exact hcard.trans (g.property.2 j hj)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpart := natCard_fiberPartitionFuns (Finset.range k) (Finset.univ : Finset V) c
    (by simpa [k] using hsum)
  rw [Nat.card_congr heqv, hpart, Nat.multinomial_spec, hsum]

/-- **Weighted enumeration of rooted trees by out-degree count sequence**: for any finite
nonempty vertex type `V` and sequence `c : ℕ → ℕ`, multiplying
`outDegreeCountDenom (Fintype.card V) c` by the number of rooted trees `(r, T)` whose vertex
out-degree counts match `c` equals `(Fintype.card V - 1)! * (Fintype.card V)!` when
`IsOutDegreeCountSeq (Fintype.card V) c`, and `0` otherwise. -/
theorem natCard_isTree_rooted_outDegreeCounts_mul_denom {V : Type*} [Fintype V] [Nonempty V]
    (c : ℕ → ℕ) :
    outDegreeCountDenom (Fintype.card V) c *
        Nat.card {p : V × SimpleGraph V //
          ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = c j} =
      if IsOutDegreeCountSeq (Fintype.card V) c then
        (Fintype.card V - 1)! * (Fintype.card V)!
      else 0 := by
  classical
  let k := Fintype.card V
  by_cases hc : IsOutDegreeCountSeq k c
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    rcases (isOutDegreeCountSeq_iff k c).mp hc with ⟨hc_sum, hc_mul, hc_zero⟩
    let DegFuns := {f : V → ℕ // (∀ v : V, f v < k) ∧
      ∀ j ∈ Finset.range k, (Finset.univ.filter fun v : V ↦ f v = j).card = c j}
    let Target := {p : V × SimpleGraph V //
      ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = c j}
    let Fiber (f : DegFuns) :=
      {p : V × SimpleGraph V // ∃ hT : p.2.IsTree, ∀ v, hT.outDegree p.1 v = f.val v}
    have hsplit : Target ≃ Σ f : DegFuns, Fiber f :=
      { toFun := fun ⟨⟨r, T⟩, h⟩ ↦
          ⟨⟨h.choose.outDegree r, fun v ↦ h.choose.outDegree_lt_card r v,
            fun j _ ↦ (h.choose.outDegreeCounts_def r j).symm.trans (h.choose_spec j)⟩,
            ⟨(r, T), h.choose, fun _ ↦ rfl⟩⟩
        invFun := fun ⟨⟨f, _, hf_cnt⟩, ⟨⟨r, T⟩, h⟩⟩ ↦
          ⟨(r, T), h.choose, fun j ↦ by
            by_cases hj : j < k
            · rw [h.choose.outDegreeCounts_def]
              have hcongr : (Finset.univ.filter fun v : V ↦ h.choose.outDegree r v = j) =
                  Finset.univ.filter fun v : V ↦ f v = j := by
                ext v
                simp [h.choose_spec v]
              rw [hcongr]
              exact hf_cnt j (Finset.mem_range.mpr hj)
            · rw [h.choose.outDegreeCounts_eq_zero_of_le r (not_lt.mp hj),
                hc_zero j (not_lt.mp hj)]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨f, _, _⟩, ⟨⟨r, T⟩, h⟩⟩ ↦ by
          have heq : h.choose.outDegree r = f := funext h.choose_spec
          refine Sigma.ext (Subtype.ext heq) ?_
          dsimp only
          refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
          intro ⟨r', T'⟩
          simp [heq] }
    have _ : Finite DegFuns := Finite.of_injective
      (fun f : DegFuns ↦ fun v : V ↦ (⟨f.val v, f.property.1 v⟩ : Fin k))
      fun _ _ h ↦ Subtype.ext <| funext fun v ↦ congrArg Fin.val (congrFun h v)
    let _ : Fintype DegFuns := Fintype.ofFinite DegFuns
    have hcard_target : Nat.card Target = ∑ f : DegFuns, Nat.card (Fiber f) := by
      rw [Nat.card_congr hsplit, Nat.card_sigma]
    have hterm : ∀ f : DegFuns,
        (∏ j ∈ Finset.range k, (j !) ^ c j) * Nat.card (Fiber f) = (k - 1)! := by
      intro f
      have hf_sum : ∑ v : V, f.val v = k - 1 := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
          (t := Finset.range k) (g := f.val) (fun v _ ↦ Finset.mem_range.mpr (f.property.1 v))
          (f := f.val)
        rw [← hfib]
        have hcongr : ∑ j ∈ Finset.range k, ∑ v ∈ Finset.univ.filter (fun v : V ↦ f.val v = j),
            f.val v = ∑ j ∈ Finset.range k, j * c j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2), Finset.sum_const,
            smul_eq_mul, mul_comm, f.property.2 j hj]
        exact hcongr.trans hc_mul
      have hf_prod : ∏ j ∈ Finset.range k, (j !) ^ c j = ∏ v : V, (f.val v)! := by
        have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset V))
          (t := Finset.range k) (g := f.val) (fun v _ ↦ Finset.mem_range.mpr (f.property.1 v))
          (f := fun v ↦ (f.val v)!)
        rw [← hfib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Finset.prod_congr rfl (fun v hv ↦ congrArg Nat.factorial (Finset.mem_filter.mp hv).2),
          Finset.prod_const, f.property.2 j hj]
      rw [hf_prod, natCard_isTree_rooted_outDegree_eq f.val,
        ite_eq_left_iff.mpr (fun h ↦ absurd hf_sum h),
        Nat.multinomial_spec Finset.univ f.val, hf_sum]
    rw [outDegreeCountDenom_def, mul_right_comm, hcard_target, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun f _ ↦ hterm f, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card (α := DegFuns)]
    rw [mul_comm (Nat.card DegFuns * (k - 1)!), ← mul_assoc,
      prod_factorial_mul_natCard_degFuns c hc_sum, mul_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    have _ : IsEmpty {p : V × SimpleGraph V //
        ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = c j} :=
      ⟨fun ⟨⟨r, T⟩, hT, hcnt⟩ ↦ hc <| by
        have hseq := hT.isOutDegreeCountSeq_outDegreeCounts r
        have heq : hT.outDegreeCounts r = c := funext hcnt
        exact heq ▸ hseq⟩
    rw [Nat.card_of_isEmpty, mul_zero]

/-- **Divisibility of the out-degree denominator**: for any `k ≥ 1` and valid out-degree count
sequence `c : ℕ → ℕ` on `k` vertices, `outDegreeCountDenom k c ∣ (k - 1)! * k !`. -/
theorem outDegreeCountDenom_dvd_factorial_mul {k : ℕ} (hk : 1 ≤ k) {c : ℕ → ℕ}
    (hc : IsOutDegreeCountSeq k c) :
    outDegreeCountDenom k c ∣ (k - 1)! * k ! := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hmul := natCard_isTree_rooted_outDegreeCounts_mul_denom (V := Fin k) c
  rw [Fintype.card_fin, ite_eq_left_iff.mpr (fun h ↦ absurd hc h)] at hmul
  exact ⟨_, hmul.symm⟩

/-- **Exact enumeration of rooted trees by out-degree count sequence**: for any finite nonempty
vertex type `V` and `c : ℕ → ℕ`, the number of rooted trees `(r, T)` with out-degree counts `c`
equals `((Fintype.card V - 1)! * (Fintype.card V)!) / outDegreeCountDenom (Fintype.card V) c`
when `IsOutDegreeCountSeq (Fintype.card V) c`, and `0` otherwise. -/
theorem natCard_isTree_rooted_outDegreeCounts_eq {V : Type*} [Fintype V] [Nonempty V]
    (c : ℕ → ℕ) :
    Nat.card {p : V × SimpleGraph V //
        ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = c j} =
      if IsOutDegreeCountSeq (Fintype.card V) c then
        ((Fintype.card V - 1)! * (Fintype.card V)!) / outDegreeCountDenom (Fintype.card V) c
      else 0 := by
  have hmul := natCard_isTree_rooted_outDegreeCounts_mul_denom (V := V) c
  have hpos := outDegreeCountDenom_pos (Fintype.card V) c
  by_cases hc : IsOutDegreeCountSeq (Fintype.card V) c
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)] at hmul ⊢
    exact Nat.eq_div_of_mul_eq_right hpos.ne' hmul
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)] at hmul ⊢
    exact (Nat.mul_eq_zero.mp hmul).resolve_left hpos.ne'

end OutDegreeCountSeq

/-! ### 4. Subtree Out-Degrees and Equal-Size Subtree Disjointness -/

section SubtreeOutDegree

/-- Inside the induced subtree `subtreeGraph T hT r u` rooted at `u`, the out-degree of every
vertex `w` equals its out-degree in the ambient rooted tree `(T, r)`. -/
theorem IsTree.outDegree_subtreeGraph_eq {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) (w : subtreeVerts T hT r u) :
    (hT.isTree_subtreeGraph r u).outDegree ⟨u, self_mem_subtreeVerts hT r u⟩ w =
      hT.outDegree r w.val := by
  let u₀ : subtreeVerts T hT r u := ⟨u, self_mem_subtreeVerts hT r u⟩
  let hS := hT.isTree_subtreeGraph r u
  rw [hS.outDegree_eq_ncard_children, hT.outDegree_eq_ncard_children]
  have himg : Subtype.val '' hS.children u₀ w = hT.children r w.val := by
    ext c
    simp only [Set.mem_image, IsTree.mem_children_iff, Subtype.exists]
    constructor
    · rintro ⟨x, hx, hchild, rfl⟩
      exact (hT.isChild_subtreeGraph_iff r u w ⟨x, hx⟩).mp hchild
    · intro hchild
      have hc_mem : c ∈ subtreeVerts T hT r u := hT.mem_subtreeVerts_of_isChild w.property hchild
      exact ⟨c, hc_mem, (hT.isChild_subtreeGraph_iff r u w ⟨c, hc_mem⟩).mpr hchild, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective]

/-- Distinct vertices `u ≠ v` in a finite rooted tree `(T, r)` whose subtrees have equal
cardinality have disjoint vertex sets `subtreeVerts T hT r u` and `subtreeVerts T hT r v`. -/
theorem IsTree.disjoint_subtreeVerts_of_ncard_eq {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {u v : V} (huv : u ≠ v)
    (hcard : (subtreeVerts T hT r u).ncard = (subtreeVerts T hT r v).ncard) :
    Disjoint (subtreeVerts T hT r u) (subtreeVerts T hT r v) := by
  rw [Set.disjoint_left]
  intro w hwu hwv
  have hanc_u : hT.IsAncestor r u w := (hT.mem_sector_iff).mp hwu
  have hanc_v : hT.IsAncestor r v w := (hT.mem_sector_iff).mp hwv
  have happ := hT.uniquePath_append_of_mem_support ((hT.isAncestor_def r v w).mp hanc_v)
  have hu_mem : u ∈ (hT.uniquePath r v).support ∨ u ∈ (hT.uniquePath v w).support := by
    have hmem := (hT.isAncestor_def r u w).mp hanc_u
    rw [← happ, Walk.support_append] at hmem
    rcases List.mem_append.mp hmem with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  rcases hu_mem with hu_rv | hu_vw
  · have hanc_uv : hT.IsAncestor r u v := (hT.isAncestor_def r u v).mpr hu_rv
    have hss : subtreeVerts T hT r v ⊂ subtreeVerts T hT r u :=
      ⟨fun _ hz ↦ hT.isAncestor_trans hanc_uv hz,
        fun hsub ↦ huv (hT.isAncestor_antisymm hanc_uv (hsub (self_mem_subtreeVerts hT r u)))⟩
    have hlt := Set.ncard_lt_ncard hss (Set.toFinite _)
    omega
  · have hdist_vw : T.dist v u + T.dist u w = T.dist v w :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hu_vw
    have hdist_ru : T.dist r u + T.dist u w = T.dist r w :=
      hT.isAncestor_iff_dist_add_dist_eq.mp hanc_u
    have hdist_rv : T.dist r v + T.dist v w = T.dist r w :=
      hT.isAncestor_iff_dist_add_dist_eq.mp hanc_v
    have htri : T.dist r u ≤ T.dist r v + T.dist v u := hT.connected.dist_triangle
    have hanc_vu : hT.IsAncestor r v u :=
      hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    have hss : subtreeVerts T hT r u ⊂ subtreeVerts T hT r v :=
      ⟨fun _ hz ↦ hT.isAncestor_trans hanc_vu hz,
        fun hsub ↦ huv (hT.isAncestor_antisymm (hsub (self_mem_subtreeVerts hT r v)) hanc_vu)⟩
    have hlt := Set.ncard_lt_ncard hss (Set.toFinite _)
    omega

/-- If `subtreeVerts T hT r u` is disjoint from `subtreeVerts T hT r v`, then `u ≠ r`. -/
theorem IsTree.ne_root_of_disjoint_subtreeVerts {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u v : V} (hdisj : Disjoint (subtreeVerts T hT r u) (subtreeVerts T hT r v)) :
    u ≠ r := by
  rintro rfl
  exact Set.disjoint_left.mp hdisj (by simp [subtreeVerts_root]) (self_mem_subtreeVerts hT u v)

/-- If `u ≠ v` and `(subtreeVerts T hT r u).ncard = (subtreeVerts T hT r v).ncard` in a finite
rooted tree `(T, r)`, then `u ≠ r`. -/
theorem IsTree.ne_root_of_ncard_subtreeVerts_eq {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r u v : V} (huv : u ≠ v)
    (hcard : (subtreeVerts T hT r u).ncard = (subtreeVerts T hT r v).ncard) :
    u ≠ r :=
  hT.ne_root_of_disjoint_subtreeVerts (hT.disjoint_subtreeVerts_of_ncard_eq r huv hcard)

end SubtreeOutDegree

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

private lemma ncard_neighborSet_pathGraph_three (v : Fin 3) :
    ((pathGraph 3).neighborSet v).ncard = if v = 1 then 2 else 1 := by
  have himg : (pathGraph 3).neighborSet v = ((pathGraph 3).neighborFinset v : Set (Fin 3)) :=
    ((pathGraph 3).coe_neighborFinset v).symm
  rw [himg, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
  fin_cases v <;> decide

/-- Concrete witness on `Fin 3`: in `pathGraph 3` rooted at its midpoint `1`, the root has
out-degree `2` while endpoints `0` and `2` have out-degree `0`, and `outDegreeCounts` is
`(2, 0, 1)`. -/
theorem outDegree_pathGraph_three_witness :
    let hT := isTree_pathGraph_add_one 2
    hT.outDegree 1 1 = 2 ∧
      hT.outDegree 1 0 = 0 ∧
      hT.outDegree 1 2 = 0 ∧
      hT.outDegreeCounts 1 0 = 2 ∧
      hT.outDegreeCounts 1 1 = 0 ∧
      hT.outDegreeCounts 1 2 = 1 := by
  intro hT
  have h1 : hT.outDegree 1 1 = 2 := by
    rw [hT.outDegree_root_eq_ncard_neighborSet, ncard_neighborSet_pathGraph_three 1]
    simp
  have h0 : hT.outDegree 1 0 = 0 := by
    have hadd := hT.outDegree_add_one_eq_ncard_neighborSet (o := (1 : Fin 3)) (v := 0) (by decide)
    rw [ncard_neighborSet_pathGraph_three 0] at hadd
    simp only [Fin.reduceEq, ↓reduceIte] at hadd
    omega
  have h2 : hT.outDegree 1 2 = 0 := by
    have hadd := hT.outDegree_add_one_eq_ncard_neighborSet (o := (1 : Fin 3)) (v := 2) (by decide)
    rw [ncard_neighborSet_pathGraph_three 2] at hadd
    simp only [Fin.reduceEq, ↓reduceIte] at hadd
    omega
  refine ⟨h1, h0, h2, ?_, ?_, ?_⟩ <;>
    · rw [hT.outDegreeCounts_def, Finset.card_filter]
      rw [Fin.sum_univ_three, h0, h1, h2]
      decide

/-- Concrete out-degree count enumeration on `Fin 3`: there are `3` rooted trees with
out-degree counts `(2, 0, 1)` (stars/midpoints), `6` with `(1, 2, 0)` (paths rooted at an
endpoint), and `0` for the invalid count sequence `(1, 1, 1)` (summing to `3 + 6 = 9 = 3 ^ 2`). -/
theorem natCard_isTree_rooted_outDegreeCounts_fin_three_witness :
    let cStar : ℕ → ℕ := fun j ↦ if j = 0 then 2 else if j = 2 then 1 else 0
    let cPath : ℕ → ℕ := fun j ↦ if j = 0 then 1 else if j = 1 then 2 else 0
    let cBad : ℕ → ℕ := fun j ↦ if j = 0 then 1 else if j = 1 then 1 else if j = 2 then 1 else 0
    Nat.card {p : Fin 3 × SimpleGraph (Fin 3) //
        ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = cStar j} = 3 ∧
      Nat.card {p : Fin 3 × SimpleGraph (Fin 3) //
          ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = cPath j} = 6 ∧
      Nat.card {p : Fin 3 × SimpleGraph (Fin 3) //
          ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = cBad j} = 0 ∧
      3 + 6 = Nat.card {p : Fin 3 × SimpleGraph (Fin 3) // p.2.IsTree} := by
  intro cStar cPath cBad
  have hStar : IsOutDegreeCountSeq (Fintype.card (Fin 3)) cStar := by
    rw [isOutDegreeCountSeq_iff, Fintype.card_fin]
    refine ⟨by simp [Finset.sum_range_succ, cStar],
      by simp [Finset.sum_range_succ, cStar],
      fun j hj ↦ by simp [cStar, show j ≠ 0 by omega, show j ≠ 2 by omega]⟩
  have hPath : IsOutDegreeCountSeq (Fintype.card (Fin 3)) cPath := by
    rw [isOutDegreeCountSeq_iff, Fintype.card_fin]
    refine ⟨by simp [Finset.sum_range_succ, cPath],
      by simp [Finset.sum_range_succ, cPath],
      fun j hj ↦ by simp [cPath, show j ≠ 0 by omega, show j ≠ 1 by omega]⟩
  have hBad : ¬ IsOutDegreeCountSeq (Fintype.card (Fin 3)) cBad := by
    rw [isOutDegreeCountSeq_iff, Fintype.card_fin]
    rintro ⟨_, hmul, _⟩
    simp [Finset.sum_range_succ, cBad] at hmul
  refine ⟨?_, ?_, ?_, card_rootedTree_fin_three.symm⟩
  · rw [natCard_isTree_rooted_outDegreeCounts_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hStar h), Fintype.card_fin, outDegreeCountDenom_def]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, cStar]
    decide
  · rw [natCard_isTree_rooted_outDegreeCounts_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hPath h), Fintype.card_fin, outDegreeCountDenom_def]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, cPath]
    decide
  · rw [natCard_isTree_rooted_outDegreeCounts_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hBad)]

/-- Concrete out-degree vector enumeration on `Fin 4`: there are `3! / (0! 0! 1! 2!) = 3` rooted
trees with out-degrees `![0, 0, 1, 2]`, and `0` with invalid out-degree sum `![0, 0, 0, 0]`. -/
theorem natCard_isTree_rooted_outDegree_fin_four_witness :
    Nat.card {p : Fin 4 × SimpleGraph (Fin 4) //
        ∃ hT : p.2.IsTree, ∀ v, hT.outDegree p.1 v = ![0, 0, 1, 2] v} = 3 ∧
      Nat.card {p : Fin 4 × SimpleGraph (Fin 4) //
          ∃ hT : p.2.IsTree, ∀ v, hT.outDegree p.1 v = ![0, 0, 0, 0] v} = 0 := by
  constructor
  · rw [natCard_isTree_rooted_outDegree_eq]
    have hsum : ∑ v : Fin 4, (![0, 0, 1, 2] v) = Fintype.card (Fin 4) - 1 := by
      rw [Fin.sum_univ_four, Fintype.card_fin]
      decide
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum h), Nat.multinomial, Fin.sum_univ_four,
      Fin.prod_univ_four]
    decide
  · rw [natCard_isTree_rooted_outDegree_eq]
    have hne : ∑ v : Fin 4, (![0, 0, 0, 0] v) ≠ Fintype.card (Fin 4) - 1 := by
      rw [Fin.sum_univ_four, Fintype.card_fin]
      decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- Concrete out-degree count enumeration on `Fin 4`: the three valid count sequences
`(1, 3, 0, 0)`, `(3, 0, 0, 1)`, and `(2, 1, 1, 0)` enumerate `24`, `4`, and `36` rooted trees
respectively, summing to `24 + 4 + 36 = 64 = 4 ^ 3`. -/
theorem natCard_isTree_rooted_outDegreeCounts_fin_four_witness :
    let cPath : ℕ → ℕ := fun j ↦ if j = 0 then 1 else if j = 1 then 3 else 0
    let cStar : ℕ → ℕ := fun j ↦ if j = 0 then 3 else if j = 3 then 1 else 0
    let cBranch : ℕ → ℕ := fun j ↦ if j = 0 then 2 else if j = 1 then 1 else if j = 2 then 1 else 0
    Nat.card {p : Fin 4 × SimpleGraph (Fin 4) //
        ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = cPath j} = 24 ∧
      Nat.card {p : Fin 4 × SimpleGraph (Fin 4) //
          ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = cStar j} = 4 ∧
      Nat.card {p : Fin 4 × SimpleGraph (Fin 4) //
          ∃ hT : p.2.IsTree, ∀ j, hT.outDegreeCounts p.1 j = cBranch j} = 36 := by
  intro cPath cStar cBranch
  have hP : IsOutDegreeCountSeq (Fintype.card (Fin 4)) cPath := by
    rw [isOutDegreeCountSeq_iff, Fintype.card_fin]
    refine ⟨by simp [Finset.sum_range_succ, cPath],
      by simp [Finset.sum_range_succ, cPath],
      fun j hj ↦ by simp [cPath, show j ≠ 0 by omega, show j ≠ 1 by omega]⟩
  have hS : IsOutDegreeCountSeq (Fintype.card (Fin 4)) cStar := by
    rw [isOutDegreeCountSeq_iff, Fintype.card_fin]
    refine ⟨by simp [Finset.sum_range_succ, cStar],
      by simp [Finset.sum_range_succ, cStar],
      fun j hj ↦ by simp [cStar, show j ≠ 0 by omega, show j ≠ 3 by omega]⟩
  have hB : IsOutDegreeCountSeq (Fintype.card (Fin 4)) cBranch := by
    rw [isOutDegreeCountSeq_iff, Fintype.card_fin]
    refine ⟨by simp [Finset.sum_range_succ, cBranch],
      by simp [Finset.sum_range_succ, cBranch],
      fun j hj ↦ by simp [cBranch, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [natCard_isTree_rooted_outDegreeCounts_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hP h),
      Fintype.card_fin, outDegreeCountDenom_def]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, cPath]
    decide
  · rw [natCard_isTree_rooted_outDegreeCounts_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hS h),
      Fintype.card_fin, outDegreeCountDenom_def]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, cStar]
    decide
  · rw [natCard_isTree_rooted_outDegreeCounts_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hB h),
      Fintype.card_fin, outDegreeCountDenom_def]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, cBranch]
    decide

/-- Concrete subtree out-degree and disjointness witness on `Fin 3`: in `pathGraph 3` rooted
at `1`, the subtrees at `0` and `2` are equal-cardinality singletons (`ncard = 1`), disjoint,
and preserve out-degree `0` in their induced subtree graphs. -/
theorem outDegree_subtreeGraph_fin_three_witness :
    let hT := isTree_pathGraph_add_one 2
    let u₀ : subtreeVerts (pathGraph 3) hT 1 0 := ⟨0, self_mem_subtreeVerts hT 1 0⟩
    (hT.isTree_subtreeGraph 1 0).outDegree u₀ u₀ = 0 ∧
      Disjoint (subtreeVerts (pathGraph 3) hT 1 0) (subtreeVerts (pathGraph 3) hT 1 2) ∧
      (0 : Fin 3) ≠ 1 := by
  intro hT u₀
  have hsub0 : subtreeVerts (pathGraph 3) hT 1 0 = {0} := by
    ext w
    rw [mem_subtreeVerts_iff, Set.mem_singleton_iff]
    fin_cases w
    · exact ⟨fun _ ↦ rfl, fun _ ↦ (hT.isAncestor_def 1 0 0).mp (hT.isAncestor_refl 1 0)⟩
    · dsimp only
      change 0 ∈ (hT.uniquePath 1 1).support ↔ (1 : Fin 3) = 0
      rw [hT.uniquePath_self]
      decide
    · dsimp only
      change 0 ∈ (hT.uniquePath 1 2).support ↔ (2 : Fin 3) = 0
      have hp : (Walk.cons (G := pathGraph 3) (by decide : (pathGraph 3).Adj 1 2) .nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp)
      rw [← hT.uniquePath_eq_of_isPath hp]
      decide
  have hsub2 : subtreeVerts (pathGraph 3) hT 1 2 = {2} := by
    ext w
    rw [mem_subtreeVerts_iff, Set.mem_singleton_iff]
    fin_cases w
    · dsimp only
      change 2 ∈ (hT.uniquePath 1 0).support ↔ (0 : Fin 3) = 2
      have hp : (Walk.cons (G := pathGraph 3) (by decide : (pathGraph 3).Adj 1 0) .nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp)
      rw [← hT.uniquePath_eq_of_isPath hp]
      decide
    · dsimp only
      change 2 ∈ (hT.uniquePath 1 1).support ↔ (1 : Fin 3) = 2
      rw [hT.uniquePath_self]
      decide
    · exact ⟨fun _ ↦ rfl, fun _ ↦ (hT.isAncestor_def 1 2 2).mp (hT.isAncestor_refl 1 2)⟩
  have hcard : (subtreeVerts (pathGraph 3) hT 1 0).ncard =
      (subtreeVerts (pathGraph 3) hT 1 2).ncard := by
    rw [hsub0, hsub2, Set.ncard_singleton, Set.ncard_singleton]
  have hout : (hT.isTree_subtreeGraph 1 0).outDegree u₀ u₀ = 0 := by
    rw [hT.outDegree_subtreeGraph_eq 1 0 u₀]
    exact outDegree_pathGraph_three_witness.2.1
  exact ⟨hout, hT.disjoint_subtreeVerts_of_ncard_eq 1 (by decide) hcard,
    hT.ne_root_of_ncard_subtreeVerts_eq (by decide) hcard⟩

end Witnesses

end SimpleGraph
