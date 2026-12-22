module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance

import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability

/-!
# Induced-Edge Decompositions, Subset-Averaging Identities, and Ramsey–Turán Edge Bounds

This module develops finite-graph induced-edge decompositions, induced Turán/Mantel and
independent-set edge bounds, and `Finset.powersetCard` subset-averaging inequalities on canonical
`Mathlib` `SimpleGraph` carriers and `BipartiteEditDistance` primitives (`SimpleGraph.cutEdgeCount`,
`SimpleGraph.degreeIn`):

1. **Induced-edge and cut-edge decompositions**: exact formulas for induced edge counts on `∅`,
   `{v}`, independent sets, disjoint unions (`A ∪ B`), set differences (`U \ X`), vertex erasures
   (`U.erase x`), subset monotonicity, and vanishing cuts inside independent sets.
2. **Induced Turán, Mantel, and triangle-free independent-set bounds**: induced `K_{r+1}`-free
   Turán bounds (`(1 - 1 / r) * |S|² / 2`), induced `K₃`-free (`|S|² / 4`) and `K₄`-free
   (`|S|² / 3`) bounds, inner-degree bounds `degreeIn S x ≤ (G.induce (S : Set V)).indepNum`, and
   bipartite-like edge bounds `e(G) ≤ (n - |B|) * |B|` (global and induced) and
   `cut(A, U) ≤ |A| * α(G[U])` for triangle-free graphs.
3. **`powersetCard` subset-averaging identities and corollaries**: exact double-counting sums for
   `(G.induce (X : Set V)).edgeFinset.card` and `G.cutEdgeCount A W` over `powersetCard`, their
   split-union `A ∪ W` sum, quadratic density propagation (`c * k² ≤ e(X) → c * |U|² ≤ e(U)`),
   pair-cleared and real `powersetCard` averaging bounds, `k = 1` specializations, and global
   `Finset.univ` corollaries.
4. **Non-vacuity, sharpness, and non-tautology witnesses** on `Fin 4`, `cycleGraph 4`,
   `cycleGraph 5`, and `⊥ : SimpleGraph (Fin 2)` (including sharpness of `1 ≤ k` at `k = 0`).

## Main declarations

- **Decompositions**: `SimpleGraph.card_edgeFinset_induce_empty`,
  `SimpleGraph.card_edgeFinset_induce_singleton`,
  `SimpleGraph.card_edgeFinset_induce_eq_zero_of_isIndepSet`,
  `SimpleGraph.card_edgeFinset_induce_union`,
  `SimpleGraph.card_edgeFinset_induce_union_of_isIndepSet`,
  `SimpleGraph.card_edgeFinset_induce_sdiff`, `SimpleGraph.card_edgeFinset_induce_erase`,
  `SimpleGraph.card_edgeFinset_induce_mono`, `SimpleGraph.cutEdgeCount_eq_zero_of_isIndepSet`.
- **Induced Turán & independent-set bounds**:
  `SimpleGraph.CliqueFree.card_edgeFinset_induce_le_real`,
  `SimpleGraph.CliqueFree.card_edgeFinset_induce_le_div_four`,
  `SimpleGraph.CliqueFree.card_edgeFinset_induce_le_sq_div_four_real`,
  `SimpleGraph.CliqueFree.card_edgeFinset_induce_le_div_three`,
  `SimpleGraph.CliqueFree.card_edgeFinset_induce_le_sq_div_three_real`,
  `SimpleGraph.CliqueFree.degreeIn_le_indepNum_induce`,
  `SimpleGraph.CliqueFree.card_edgeFinset_le_sub_mul_of_isIndepSet`,
  `SimpleGraph.CliqueFree.card_edgeFinset_induce_le_sub_mul_of_isIndepSet`,
  `SimpleGraph.CliqueFree.cutEdgeCount_le_mul_indepNum_induce`.
- **Subset-averaging identities & bounds**:
  `SimpleGraph.sum_powersetCard_card_edgeFinset_induce`,
  `SimpleGraph.sum_powersetCard_cutEdgeCount`,
  `SimpleGraph.sum_powersetCard_card_edgeFinset_induce_union`,
  `SimpleGraph.sum_powersetCard_one_card_edgeFinset_induce_union`,
  `SimpleGraph.real_mul_sq_le_card_edgeFinset_induce_of_forall_powersetCard`,
  `SimpleGraph.mul_le_mul_card_edgeFinset_induce_of_forall_powersetCard`,
  `SimpleGraph.mul_le_mul_card_edgeFinset_induce_of_forall_powersetCard_real`,
  `SimpleGraph.le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard`,
  `SimpleGraph.mul_le_mul_card_edgeFinset_induce_add_mul_cut_of_forall_powersetCard`,
  `SimpleGraph.le_card_edgeFinset_induce_add_div_cut_of_forall_powersetCard_one`,
  `SimpleGraph.real_mul_sq_le_card_edgeFinset_of_forall_card_eq`,
  `SimpleGraph.mul_le_mul_card_edgeFinset_of_forall_card_eq`.
- **Witnesses**: `SimpleGraph.card_edgeFinset_induce_union_witness`,
  `SimpleGraph.card_edgeFinset_induce_union_of_isIndepSet_witness`,
  `SimpleGraph.card_edgeFinset_le_sub_mul_tight_cycleGraph_four`,
  `SimpleGraph.real_mul_sq_le_card_edgeFinset_induce_witness_pos`,
  `SimpleGraph.real_mul_sq_le_card_edgeFinset_induce_sharpness_zero`,
  `SimpleGraph.sum_powersetCard_card_edgeFinset_induce_witness`,
  `SimpleGraph.le_card_edgeFinset_induce_add_div_mul_cut_witness`.

## References

* Christian Reiher, *K_4-free graphs have sparse halves*, arXiv:2108.07297 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Induced-Edge and Cut-Edge Decompositions -/

section InducedDecompositions

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The subgraph induced by the empty finset has `0` edges. -/
@[simp]
theorem card_edgeFinset_induce_empty :
    (G.induce ((∅ : Finset V) : Set V)).edgeFinset.card = 0 := by
  have hle := (G.induce ((∅ : Finset V) : Set V)).card_edgeFinset_le_card_choose_two
  simp only [Finset.coe_empty, Fintype.card_of_isEmpty,
    Nat.choose_eq_zero_of_lt (by decide : 0 < 2)] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- The subgraph induced by any singleton finset `{v}` has `0` edges. -/
@[simp]
theorem card_edgeFinset_induce_singleton (v : V) :
    (G.induce (({v} : Finset V) : Set V)).edgeFinset.card = 0 := by
  have hle := (G.induce (({v} : Finset V) : Set V)).card_edgeFinset_le_card_choose_two
  simp only [Finset.coe_singleton, Set.card_singleton,
    Nat.choose_eq_zero_of_lt (by decide : 1 < 2)] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- The subgraph induced by an independent vertex finset has `0` edges. -/
theorem card_edgeFinset_induce_eq_zero_of_isIndepSet {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) :
    (G.induce (S : Set V)).edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeFinset, mem_edgeSet, induce_adj] at he
  exact hS u.property v.property he.ne he

/-- For disjoint finite vertex sets `A` and `B`, the edges of `G.induce (A ∪ B)` decompose into
the edges inside `A`, the cut edges between `A` and `B`, and the edges inside `B`. -/
theorem card_edgeFinset_induce_union [DecidableEq V] {A B : Finset V} (h : Disjoint A B) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card + G.cutEdgeCount A B +
        (G.induce (B : Set V)).edgeFinset.card := by
  have hsum := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce (A ∪ B)
  rw [Finset.sum_union h] at hsum
  have hA : ∑ v ∈ A, G.degreeIn (A ∪ B) v =
      2 * (G.induce (A : Set V)).edgeFinset.card + G.cutEdgeCount A B := by
    simp_rw [G.degreeIn_union h]
    rw [Finset.sum_add_distrib, G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A,
      ← G.cutEdgeCount_eq_sum_degreeIn_left A B]
  have hB : ∑ v ∈ B, G.degreeIn (A ∪ B) v =
      G.cutEdgeCount A B + 2 * (G.induce (B : Set V)).edgeFinset.card := by
    simp_rw [G.degreeIn_union h]
    rw [Finset.sum_add_distrib, G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce B,
      ← G.cutEdgeCount_eq_sum_degreeIn_right A B]
  omega

/-- If `A` and `B` are disjoint independent sets, then the edges induced on `A ∪ B` are precisely
the cut edges between `A` and `B`. -/
theorem card_edgeFinset_induce_union_of_isIndepSet [DecidableEq V] {A B : Finset V}
    (h : Disjoint A B) (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card = G.cutEdgeCount A B := by
  rw [G.card_edgeFinset_induce_union h, G.card_edgeFinset_induce_eq_zero_of_isIndepSet hA,
    G.card_edgeFinset_induce_eq_zero_of_isIndepSet hB, zero_add, add_zero]

/-- For `X ⊆ U`, the edges induced on `U` split into the edges inside `U \ X`, the cut edges
between `X` and `U \ X`, and the edges inside `X`. -/
theorem card_edgeFinset_induce_sdiff [DecidableEq V] {X U : Finset V} (hXU : X ⊆ U) :
    (G.induce (U : Set V)).edgeFinset.card =
      (G.induce ((U \ X : Finset V) : Set V)).edgeFinset.card + G.cutEdgeCount X (U \ X) +
        (G.induce (X : Set V)).edgeFinset.card := by
  have hunion : (U \ X) ∪ X = U := Finset.sdiff_union_of_subset hXU
  have h := G.card_edgeFinset_induce_union (A := U \ X) (B := X) disjoint_sdiff_self_left
  rwa [hunion, G.cutEdgeCount_comm (U \ X) X] at h

/-- Deleting a vertex `x ∈ U` from `U` removes `G.degreeIn U x` edges from `G.induce U`. -/
theorem card_edgeFinset_induce_erase [DecidableEq V] {U : Finset V} {x : V} (hx : x ∈ U) :
    (G.induce (U : Set V)).edgeFinset.card =
      (G.induce ((U.erase x : Finset V) : Set V)).edgeFinset.card + G.degreeIn U x := by
  have h := G.card_edgeFinset_induce_sdiff (Finset.singleton_subset_iff.mpr hx)
  rw [Finset.sdiff_singleton_eq_erase, G.cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_singleton,
    G.degreeIn_erase_self, G.card_edgeFinset_induce_singleton, add_zero] at h
  exact h

/-- Induced edge counts are monotone under inclusion of finite vertex subsets. -/
theorem card_edgeFinset_induce_mono {S T : Finset V} (hST : S ⊆ T) :
    (G.induce (S : Set V)).edgeFinset.card ≤ (G.induce (T : Set V)).edgeFinset.card := by
  classical
  have h := G.card_edgeFinset_induce_sdiff hST
  omega

/-- If `A ∪ B` is an independent set of `G`, then there are `0` cut edges between `A` and `B`. -/
theorem cutEdgeCount_eq_zero_of_isIndepSet [DecidableEq V] {A B : Finset V}
    (h : G.IsIndepSet ((A ∪ B : Finset V) : Set V)) : G.cutEdgeCount A B = 0 := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_left]
  refine Finset.sum_eq_zero fun v hvA ↦ ?_
  rw [G.degreeIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_neighborFinsetIn] at hw
  exact h (Finset.mem_coe.mpr (Finset.mem_union_left B hvA))
    (Finset.mem_coe.mpr (Finset.mem_union_right A hw.1)) hw.2.ne hw.2

end InducedDecompositions

/-! ### 2. Induced Turán, Mantel, and Triangle-Free Independent-Set Bounds -/

section InducedExtremalBounds

variable {V : Type*} {G : SimpleGraph V}

/-- **Induced Turán bound (real form).** If `G` is `K_{r+1}`-free with `r > 0`, then any finite
subset `S` induces at most `(1 - 1 / r) * (|S|² / 2)` edges. -/
theorem CliqueFree.card_edgeFinset_induce_le_real [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r)
    (hG : G.CliqueFree (r + 1)) (S : Finset V) :
    ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
      (1 - 1 / (r : ℝ)) * ((S.card : ℝ) ^ 2 / 2) := by
  have hcf : (G.induce (S : Set V)).CliqueFree (r + 1) :=
    (G.cliqueFree_induce_iff (S : Set V) (r + 1)).mpr hG.cliqueFreeOn
  have htur : (G.induce (S : Set V)).edgeFinset.card ≤ turanNumber (Fintype.card (S : Set V)) r :=
    hcf.card_edgeFinset_le
  have hcard : Fintype.card (S : Set V) = S.card := by simp
  rw [hcard] at htur
  have hcast : ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
      ((turanGraph S.card r).edgeFinset.card : ℝ) :=
    Nat.cast_le.mpr htur
  exact hcast.trans (card_edgeFinset_turanGraph_le_real S.card r hr)

/-- **Induced Mantel bound (natural-number form).** Any finite subset `S` of a triangle-free graph
induces at most `⌊|S|² / 4⌋` edges. -/
theorem CliqueFree.card_edgeFinset_induce_le_div_four [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ S.card ^ 2 / 4 := by
  have hcf : (G.induce (S : Set V)).CliqueFree 3 :=
    (G.cliqueFree_induce_iff (S : Set V) 3).mpr hG.cliqueFreeOn
  have hle := mantel_card_edgeFinset_le (G.induce (S : Set V)) hcf
  have hcard : Fintype.card (S : Set V) = S.card := by simp
  rwa [hcard] at hle

/-- **Induced Mantel bound (real form).** Any finite subset `S` of a triangle-free graph induces
at most `|S|² / 4` edges. -/
theorem CliqueFree.card_edgeFinset_induce_le_sq_div_four_real [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (S : Finset V) :
    ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ (S.card : ℝ) ^ 2 / 4 := by
  have h := hG.card_edgeFinset_induce_le_real (r := 2) (by norm_num) S
  have hring : (1 - 1 / ((2 : ℕ) : ℝ)) * ((S.card : ℝ) ^ 2 / 2) = (S.card : ℝ) ^ 2 / 4 := by
    norm_num; ring
  exact h.trans_eq hring

/-- **Induced `K₄`-free Turán bound (natural-number form).** Any finite subset `S` of a `K₄`-free
graph induces at most `⌊|S|² / 3⌋` edges. -/
theorem CliqueFree.card_edgeFinset_induce_le_div_three [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ S.card ^ 2 / 3 := by
  have hcf : (G.induce (S : Set V)).CliqueFree 4 :=
    (G.cliqueFree_induce_iff (S : Set V) 4).mpr hG.cliqueFreeOn
  have htur : (G.induce (S : Set V)).edgeFinset.card ≤ turanNumber (Fintype.card (S : Set V)) 3 :=
    hcf.card_edgeFinset_le
  have hcard : Fintype.card (S : Set V) = S.card := by simp
  rwa [hcard, turanNumber_three] at htur

/-- **Induced `K₄`-free Turán bound (real form).** Any finite subset `S` of a `K₄`-free graph
induces at most `|S|² / 3` edges. -/
theorem CliqueFree.card_edgeFinset_induce_le_sq_div_three_real [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (S : Finset V) :
    ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ (S.card : ℝ) ^ 2 / 3 := by
  have h := hG.card_edgeFinset_induce_le_real (r := 3) (by norm_num) S
  have hring : (1 - 1 / ((3 : ℕ) : ℝ)) * ((S.card : ℝ) ^ 2 / 2) = (S.card : ℝ) ^ 2 / 3 := by
    norm_num
  exact h.trans_eq hring

/-- In a triangle-free graph `G`, the number of neighbors of any vertex `x` inside a finite vertex
subset `S` is at most the independence number `α(G[S])`. -/
theorem CliqueFree.degreeIn_le_indepNum_induce [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (S : Finset V) (x : V) :
    G.degreeIn S x ≤ (G.induce (S : Set V)).indepNum := by
  classical
  let N : Finset (S : Set V) := (G.neighborFinsetIn S x).subtype (· ∈ S)
  have hN_card : N.card = G.degreeIn S x := by
    rw [G.degreeIn_def]
    refine Finset.card_bij (fun u _ ↦ u.val)
      (fun u hu ↦ (Finset.mem_subtype.mp hu))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (G.mem_neighborFinsetIn.mp hw).1⟩, Finset.mem_subtype.mpr hw, rfl⟩)
  have hN_indep : (G.induce (S : Set V)).IsIndepSet (N : Set (S : Set V)) := by
    intro u hu v hv huv hadj
    have hu_adj : G.Adj x u.val :=
      (G.mem_neighborFinsetIn.mp (Finset.mem_subtype.mp (Finset.mem_coe.mp hu))).2
    have hv_adj : G.Adj x v.val :=
      (G.mem_neighborFinsetIn.mp (Finset.mem_subtype.mp (Finset.mem_coe.mp hv))).2
    exact G.isIndepSet_neighborSet_of_triangleFree hG x hu_adj hv_adj (Subtype.coe_ne_coe.mpr huv)
      hadj
  rw [← hN_card]
  exact hN_indep.card_le_indepNum

/-- In a triangle-free finite graph `G`, if `B` is an independent set with `G.indepNum ≤ B.card`,
then `G` has at most `(|V| - |B|) * |B|` edges. -/
theorem CliqueFree.card_edgeFinset_le_sub_mul_of_isIndepSet [Fintype V] [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) {B : Finset V} (hB : G.IsIndepSet (B : Set V))
    (hmax : G.indepNum ≤ B.card) :
    G.edgeFinset.card ≤ (Fintype.card V - B.card) * B.card := by
  classical
  let A : Finset V := Bᶜ
  have hbip : IsBipartition A B := (isBipartition_compl B).symm
  have htot := G.cutEdgeCount_add_induce_eq_card_edgeFinset hbip
  have hB0 : (G.induce (B : Set V)).edgeFinset.card = 0 :=
    G.card_edgeFinset_induce_eq_zero_of_isIndepSet hB
  have hsum_deg : ∑ v ∈ A, G.degree v =
      2 * (G.induce (A : Set V)).edgeFinset.card + G.cutEdgeCount A B := by
    have hpt : ∀ v ∈ A, G.degree v = G.degreeIn A v + G.degreeIn B v :=
      fun v _ ↦ (hbip.degreeIn_add_degreeIn v).symm
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
      G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A,
      ← G.cutEdgeCount_eq_sum_degreeIn_left A B]
  have hdeg_le : ∀ v ∈ A, G.degree v ≤ B.card := fun v _ ↦ by
    have hnb : (G.neighborFinset v : Set V) = G.neighborSet v := G.coe_neighborFinset v
    have hind : G.IsIndepSet (G.neighborFinset v : Set V) := by
      rw [hnb]
      exact G.isIndepSet_neighborSet_of_triangleFree hG v
    rw [← G.card_neighborFinset_eq_degree]
    exact hind.card_le_indepNum.trans hmax
  have hA_card : A.card = Fintype.card V - B.card := Finset.card_compl B
  have hsum_le : ∑ v ∈ A, G.degree v ≤ (Fintype.card V - B.card) * B.card := by
    calc ∑ v ∈ A, G.degree v
        ≤ ∑ _v ∈ A, B.card := Finset.sum_le_sum hdeg_le
      _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = (Fintype.card V - B.card) * B.card := by rw [hA_card]
  omega

/-- Induced version of `CliqueFree.card_edgeFinset_le_sub_mul_of_isIndepSet`: in a triangle-free
graph `G`, if `B ⊆ U` is an independent set with `(G.induce (U : Set V)).indepNum ≤ B.card`, then
`(G.induce (U : Set V)).edgeFinset.card ≤ (U.card - B.card) * B.card`. -/
theorem CliqueFree.card_edgeFinset_induce_le_sub_mul_of_isIndepSet [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) {U B : Finset V} (hBU : B ⊆ U) (hB : G.IsIndepSet (B : Set V))
    (hmax : (G.induce (U : Set V)).indepNum ≤ B.card) :
    (G.induce (U : Set V)).edgeFinset.card ≤ (U.card - B.card) * B.card := by
  classical
  let H := G.induce (U : Set V)
  let B' : Finset (U : Set V) := B.subtype (· ∈ U)
  have hcf : H.CliqueFree 3 := (G.cliqueFree_induce_iff (U : Set V) 3).mpr hG.cliqueFreeOn
  have hB' : H.IsIndepSet (B' : Set (U : Set V)) := by
    intro u hu v hv huv hadj
    exact hB (Finset.mem_subtype.mp (Finset.mem_coe.mp hu))
      (Finset.mem_subtype.mp (Finset.mem_coe.mp hv)) (Subtype.coe_ne_coe.mpr huv) hadj
  have hcardB' : B'.card = B.card := by
    refine Finset.card_bij (fun u _ ↦ u.val)
      (fun u hu ↦ Finset.mem_subtype.mp hu)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, hBU hb⟩, Finset.mem_subtype.mpr hb, rfl⟩)
  have hle := hcf.card_edgeFinset_le_sub_mul_of_isIndepSet hB' (hcardB'.symm ▸ hmax)
  have hcardU : Fintype.card (U : Set V) = U.card := by simp
  rwa [hcardU, hcardB'] at hle

/-- In a triangle-free graph `G`, the cut between `A` and `U` has at most `|A| * α(G[U])`
edges (even without assuming `Disjoint A U`). -/
theorem CliqueFree.cutEdgeCount_le_mul_indepNum_induce [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (A U : Finset V) :
    G.cutEdgeCount A U ≤ A.card * (G.induce (U : Set V)).indepNum := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_left A U]
  calc ∑ v ∈ A, G.degreeIn U v
      ≤ ∑ _v ∈ A, (G.induce (U : Set V)).indepNum :=
        Finset.sum_le_sum fun v _ ↦ hG.degreeIn_le_indepNum_induce U v
    _ = A.card * (G.induce (U : Set V)).indepNum := by
        rw [Finset.sum_const, smul_eq_mul]

end InducedExtremalBounds

/-! ### 3. `powersetCard` Subset-Averaging Identities and Corollaries -/

section SubsetAveraging

variable {V : Type*}

private lemma choose_mul_sub_one_eq {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    n.choose k * (k * (k - 1)) = n * (n - 1) * (n - 2).choose (k - 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  have h1 := Nat.add_one_mul_choose_eq (m + j + 1) (j + 1)
  have h2 := Nat.add_one_mul_choose_eq (m + j) j
  have hadd1 : m + (j + 2) = m + j + 2 := by omega
  have hsub1 : m + (j + 2) - 1 = m + j + 1 := by omega
  have hsub2 : m + (j + 2) - 2 = m + j := by omega
  have hsub3 : j + 2 - 1 = j + 1 := by omega
  have hsub4 : j + 2 - 2 = j := by omega
  rw [hsub1, hsub2, hsub3, hsub4, hadd1]
  nlinarith

private lemma mul_choose_sub_one_eq {n k : ℕ} (hk : 1 ≤ k) :
    n * (n - 1).choose (k - 1) = n.choose k * k := by
  rcases n with _ | n
  · cases k with
    | zero => omega
    | succ k => simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa using Nat.add_one_mul_choose_eq n j

/-- **Subset-averaging edge identity.** For any `k ≥ 2` and finite vertex set `U`, summing
`(G.induce (X : Set V)).edgeFinset.card` over all `X ∈ U.powersetCard k` yields
`(|U| - 2).choose (k - 2) * (G.induce (U : Set V)).edgeFinset.card`. -/
theorem sum_powersetCard_card_edgeFinset_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    ∑ X ∈ U.powersetCard k, (G.induce (X : Set V)).edgeFinset.card =
      (U.card - 2).choose (k - 2) * (G.induce (U : Set V)).edgeFinset.card := by
  classical
  let H := G.induce (U : Set V)
  let edgeVerts : Sym2 (U : Set V) → Finset V :=
    fun e ↦ e.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  have hX_eq : ∀ X ∈ U.powersetCard k,
      (G.induce (X : Set V)).edgeFinset.card =
        ∑ e ∈ H.edgeFinset, if edgeVerts e ⊆ X then 1 else 0 := fun X hX ↦ by
    have hXU : X ⊆ U := (Finset.mem_powersetCard.mp hX).1
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    refine Finset.card_bij (fun e _ ↦ Sym2.map (Set.inclusion hXU) e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, induce_adj] at he
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simpa [H, mem_edgeFinset, mem_edgeSet] using he
      · intro z hz
        rw [Finset.mem_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        simp only [Sym2.map_mk, Sym2.mem_toFinset, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact u.property
        · exact v.property
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective (Set.inclusion_injective hXU) heq
    · intro e he
      obtain ⟨heH, heX⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ u v =>
      have huX : u.val ∈ X :=
        heX (Finset.mem_map.mpr ⟨u, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v), rfl⟩)
      have hvX : v.val ∈ X :=
        heX (Finset.mem_map.mpr ⟨v, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v), rfl⟩)
      refine ⟨s(⟨u.val, huX⟩, ⟨v.val, hvX⟩), ?_, rfl⟩
      simpa [H, mem_edgeFinset, mem_edgeSet] using heH
  rw [Finset.sum_congr rfl hX_eq, Finset.sum_comm]
  have he_eq : ∀ e ∈ H.edgeFinset,
      (∑ X ∈ U.powersetCard k, if edgeVerts e ⊆ X then 1 else 0) =
        (U.card - 2).choose (k - 2) := fun e he ↦ by
    have hnot : ¬ e.IsDiag := H.not_isDiag_of_mem_edgeFinset he
    have hcard : (edgeVerts e).card = 2 := by
      rw [Finset.card_map, Sym2.card_toFinset_of_not_isDiag e hnot]
    have hsub : edgeVerts e ⊆ U := fun z hz ↦ by
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
      exact w.property
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones,
      Finset.card_filter_powersetCard_subset (edgeVerts e) U k hsub (by rw [hcard]; exact hk),
      hcard]
  rw [Finset.sum_congr rfl he_eq, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Subset-averaging cut identity.** For any `k ≥ 1` and finite vertex sets `A` and `B`,
summing `G.cutEdgeCount A W` over all `W ∈ B.powersetCard k` yields
`(|B| - 1).choose (k - 1) * G.cutEdgeCount A B`. -/
theorem sum_powersetCard_cutEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    ∑ W ∈ B.powersetCard k, G.cutEdgeCount A W =
      (B.card - 1).choose (k - 1) * G.cutEdgeCount A B := by
  classical
  have hW : ∀ W ∈ B.powersetCard k,
      G.cutEdgeCount A W = ∑ v ∈ B, if v ∈ W then G.degreeIn A v else 0 := fun W hW ↦ by
    have hWB : W ⊆ B := (Finset.mem_powersetCard.mp hW).1
    rw [G.cutEdgeCount_eq_sum_degreeIn_right A W, ← Finset.sum_filter]
    congr 1
    ext v
    exact ⟨fun hv ↦ Finset.mem_filter.mpr ⟨hWB hv, hv⟩, fun hv ↦ (Finset.mem_filter.mp hv).2⟩
  rw [Finset.sum_congr rfl hW, Finset.sum_comm]
  have hv_eq : ∀ v ∈ B,
      (∑ W ∈ B.powersetCard k, if v ∈ W then G.degreeIn A v else 0) =
        (B.card - 1).choose (k - 1) * G.degreeIn A v := fun v hv ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hfilt : (B.powersetCard k).filter (v ∈ ·) = (B.powersetCard k).filter ({v} ⊆ ·) := by
      ext W
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
    rw [hfilt, Finset.card_filter_powersetCard_subset {v} B k
      (Finset.singleton_subset_iff.mpr hv) (by simpa using hk), Finset.card_singleton]
  rw [Finset.sum_congr rfl hv_eq, ← Finset.mul_sum, ← G.cutEdgeCount_eq_sum_degreeIn_right A B]

/-- **Split-union `powersetCard` edge-averaging identity.** For disjoint `A` and `B` and `k ≥ 2`,
summing `(G.induce (A ∪ W : Set V)).edgeFinset.card` over `W ∈ B.powersetCard k` decomposes into
`B.card.choose k * e(A) + (B.card - 1).choose (k - 1) * cut(A, B) +`
`(B.card - 2).choose (k - 2) * e(B)`. -/
theorem sum_powersetCard_card_edgeFinset_induce_union [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    {k : ℕ} (hk : 2 ≤ k) :
    ∑ W ∈ B.powersetCard k, (G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card =
      B.card.choose k * (G.induce (A : Set V)).edgeFinset.card +
        (B.card - 1).choose (k - 1) * G.cutEdgeCount A B +
        (B.card - 2).choose (k - 2) * (G.induce (B : Set V)).edgeFinset.card := by
  have hterm : ∀ W ∈ B.powersetCard k,
      (G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card =
        (G.induce (A : Set V)).edgeFinset.card + G.cutEdgeCount A W +
          (G.induce (W : Set V)).edgeFinset.card := fun W hW ↦
    G.card_edgeFinset_induce_union (hAB.mono_right (Finset.mem_powersetCard.mp hW).1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
    G.sum_powersetCard_cutEdgeCount A B (by omega),
    G.sum_powersetCard_card_edgeFinset_induce B hk]

/-- **Split-union `1`-element `powersetCard` identity.** For disjoint `A` and `B`, summing
`(G.induce (A ∪ W : Set V)).edgeFinset.card` over `W ∈ B.powersetCard 1` equals
`B.card * e(A) + G.cutEdgeCount A B`. -/
theorem sum_powersetCard_one_card_edgeFinset_induce_union [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    ∑ W ∈ B.powersetCard 1, (G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card =
      B.card * (G.induce (A : Set V)).edgeFinset.card + G.cutEdgeCount A B := by
  have hterm : ∀ W ∈ B.powersetCard 1,
      (G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card =
        (G.induce (A : Set V)).edgeFinset.card + G.cutEdgeCount A W := fun W hW ↦ by
    obtain ⟨hWB, hW1⟩ := Finset.mem_powersetCard.mp hW
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hW1
    rw [G.card_edgeFinset_induce_union (hAB.mono_right hWB),
      G.card_edgeFinset_induce_singleton, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_powersetCard, Nat.choose_one_right, smul_eq_mul,
    G.sum_powersetCard_cutEdgeCount A B le_rfl, Nat.sub_self, Nat.choose_zero_right, one_mul]

/-- **Averaging edge lower bound (natural-number cleared-denominator form).** If `2 ≤ k ≤ |U|` and
every `X ∈ U.powersetCard k` induces at least `q` edges, then
`|U| * (|U| - 1) * q ≤ k * (k - 1) * (G.induce (U : Set V)).edgeFinset.card`. -/
theorem mul_le_mul_card_edgeFinset_induce_of_forall_powersetCard
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k q : ℕ}
    (hk : 2 ≤ k) (hkU : k ≤ U.card)
    (hq : ∀ X ∈ U.powersetCard k, q ≤ (G.induce (X : Set V)).edgeFinset.card) :
    U.card * (U.card - 1) * q ≤ k * (k - 1) * (G.induce (U : Set V)).edgeFinset.card := by
  have hsum : U.card.choose k * q ≤
      (U.card - 2).choose (k - 2) * (G.induce (U : Set V)).edgeFinset.card := by
    calc U.card.choose k * q
        = ∑ _X ∈ U.powersetCard k, q := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ ∑ X ∈ U.powersetCard k, (G.induce (X : Set V)).edgeFinset.card :=
          Finset.sum_le_sum hq
      _ = (U.card - 2).choose (k - 2) * (G.induce (U : Set V)).edgeFinset.card :=
          G.sum_powersetCard_card_edgeFinset_induce U hk
  have hmul : (U.card - 2).choose (k - 2) * (U.card * (U.card - 1) * q) ≤
      (U.card - 2).choose (k - 2) * (k * (k - 1) * (G.induce (U : Set V)).edgeFinset.card) := by
    have hid := choose_mul_sub_one_eq hk hkU
    calc (U.card - 2).choose (k - 2) * (U.card * (U.card - 1) * q)
        = (U.card * (U.card - 1) * (U.card - 2).choose (k - 2)) * q := by ring
      _ = (U.card.choose k * (k * (k - 1))) * q := by rw [← hid]
      _ = k * (k - 1) * (U.card.choose k * q) := by ring
      _ ≤ k * (k - 1) * ((U.card - 2).choose (k - 2) *
            (G.induce (U : Set V)).edgeFinset.card) := Nat.mul_le_mul_left _ hsum
      _ = (U.card - 2).choose (k - 2) * (k * (k - 1) * (G.induce (U : Set V)).edgeFinset.card) := by
          ring
  have hpos : 0 < (U.card - 2).choose (k - 2) := Nat.choose_pos (by omega)
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- **Averaging edge lower bound (real pair-cleared form).** If `2 ≤ k ≤ |U|` and every
`X ∈ U.powersetCard k` induces at least `q : ℝ` edges, then
`|U| * (|U| - 1) * q ≤ k * (k - 1) * (G.induce (U : Set V)).edgeFinset.card`. -/
theorem mul_le_mul_card_edgeFinset_induce_of_forall_powersetCard_real
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ}
    (hk : 2 ≤ k) (hkU : k ≤ U.card) {q : ℝ}
    (hq : ∀ X ∈ U.powersetCard k, q ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    (U.card : ℝ) * ((U.card : ℝ) - 1) * q ≤
      (k : ℝ) * ((k : ℝ) - 1) * ((G.induce (U : Set V)).edgeFinset.card : ℝ) := by
  have hsum : (U.card.choose k : ℝ) * q ≤
      ((U.card - 2).choose (k - 2) : ℝ) * ((G.induce (U : Set V)).edgeFinset.card : ℝ) := by
    have h1 : (U.card.choose k : ℝ) * q = ∑ _X ∈ U.powersetCard k, q := by
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    have h2 : ∑ X ∈ U.powersetCard k, ((G.induce (X : Set V)).edgeFinset.card : ℝ) =
        ((U.card - 2).choose (k - 2) : ℝ) * ((G.induce (U : Set V)).edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_powersetCard_card_edgeFinset_induce U hk
    rw [h1, ← h2]
    exact Finset.sum_le_sum hq
  have hid : (U.card.choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) =
      (U.card : ℝ) * ((U.card : ℝ) - 1) * ((U.card - 2).choose (k - 2) : ℝ) := by
    have hnat : ((U.card.choose k * (k * (k - 1)) : ℕ) : ℝ) =
        ((U.card * (U.card - 1) * (U.card - 2).choose (k - 2) : ℕ) : ℝ) :=
      congrArg Nat.cast (choose_mul_sub_one_eq hk hkU)
    have h1k : 1 ≤ k := by omega
    have h1U : 1 ≤ U.card := by omega
    push_cast [h1k, h1U] at hnat
    exact hnat
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have hmul : ((U.card - 2).choose (k - 2) : ℝ) * ((U.card : ℝ) * ((U.card : ℝ) - 1) * q) ≤
      ((U.card - 2).choose (k - 2) : ℝ) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((G.induce (U : Set V)).edgeFinset.card : ℝ)) := by
    calc ((U.card - 2).choose (k - 2) : ℝ) * ((U.card : ℝ) * ((U.card : ℝ) - 1) * q)
        = (U.card : ℝ) * ((U.card : ℝ) - 1) * ((U.card - 2).choose (k - 2) : ℝ) * q := by ring
      _ = (U.card.choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) * q := by rw [← hid]
      _ = (k : ℝ) * ((k : ℝ) - 1) * ((U.card.choose k : ℝ) * q) := by ring
      _ ≤ (k : ℝ) * ((k : ℝ) - 1) *
            (((U.card - 2).choose (k - 2) : ℝ) *
              ((G.induce (U : Set V)).edgeFinset.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum hk_nonneg
      _ = ((U.card - 2).choose (k - 2) : ℝ) *
            ((k : ℝ) * ((k : ℝ) - 1) * ((G.induce (U : Set V)).edgeFinset.card : ℝ)) := by
          ring
  have hpos : (0 : ℝ) < ((U.card - 2).choose (k - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact le_of_mul_le_mul_left hmul hpos

/-- **Quadratic subset-averaging edge bound.** If `1 ≤ k ≤ |U|`, `0 ≤ c`, and every `k`-element
subset `X ⊆ U` induces at least `c * k²` edges, then `U` induces at least `c * |U|²` edges. -/
theorem real_mul_sq_le_card_edgeFinset_induce_of_forall_powersetCard
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ}
    (hk : 1 ≤ k) (hkU : k ≤ U.card) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ X ∈ U.powersetCard k, c * (k : ℝ) ^ 2 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    c * (U.card : ℝ) ^ 2 ≤ ((G.induce (U : Set V)).edgeFinset.card : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨X, hX⟩ := Finset.powersetCard_nonempty.mpr hkU
    obtain ⟨hXU, hX1⟩ := Finset.mem_powersetCard.mp hX
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hX1
    have hX0 := h {x} hX
    rw [G.card_edgeFinset_induce_singleton, Nat.cast_zero, Nat.cast_one, one_pow, mul_one] at hX0
    have hc0 : c = 0 := le_antisymm hX0 hc
    rw [hc0, zero_mul]
    exact Nat.cast_nonneg _
  · have hk_ge2 : 2 ≤ k := hk2
    have hpair := G.mul_le_mul_card_edgeFinset_induce_of_forall_powersetCard_real U hk_ge2 hkU h
    have hn_ge_k : (k : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr hkU
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      linarith
    have hkk1_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := mul_pos hk_pos hk1_pos
    have hdiff :
        (U.card : ℝ) * ((U.card : ℝ) - 1) * (c * (k : ℝ) ^ 2) -
          (k : ℝ) * ((k : ℝ) - 1) * (c * (U.card : ℝ) ^ 2) =
        c * (U.card : ℝ) * (k : ℝ) * ((U.card : ℝ) - (k : ℝ)) := by ring
    have hquad_nonneg : 0 ≤ c * (U.card : ℝ) * (k : ℝ) * ((U.card : ℝ) - (k : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) hk_pos.le) (sub_nonneg.mpr hn_ge_k)
    have hmul : (k : ℝ) * ((k : ℝ) - 1) * (c * (U.card : ℝ) ^ 2) ≤
        (k : ℝ) * ((k : ℝ) - 1) * ((G.induce (U : Set V)).edgeFinset.card : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hmul hkk1_pos

/-- **Split-union `powersetCard` edge-averaging inequality (natural-number cleared-denominator
form).** If `A` and `B` are disjoint, `2 ≤ k ≤ |B|`, and every `W ∈ B.powersetCard k` satisfies
`q ≤ (G.induce (A ∪ W : Set V)).edgeFinset.card`, then
`|B| * (|B| - 1) * q ≤ |B| * (|B| - 1) * e(A) + k * (|B| - 1) * cut(A, B) + k * (k - 1) * e(B)`. -/
theorem mul_le_mul_card_edgeFinset_induce_add_mul_cut_of_forall_powersetCard [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    {k q : ℕ} (hk : 2 ≤ k) (hkB : k ≤ B.card)
    (hq : ∀ W ∈ B.powersetCard k, q ≤ (G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card) :
    B.card * (B.card - 1) * q ≤
      B.card * (B.card - 1) * (G.induce (A : Set V)).edgeFinset.card +
        k * (B.card - 1) * G.cutEdgeCount A B +
        k * (k - 1) * (G.induce (B : Set V)).edgeFinset.card := by
  have hsum : B.card.choose k * q ≤
      B.card.choose k * (G.induce (A : Set V)).edgeFinset.card +
        (B.card - 1).choose (k - 1) * G.cutEdgeCount A B +
        (B.card - 2).choose (k - 2) * (G.induce (B : Set V)).edgeFinset.card := by
    calc B.card.choose k * q
        = ∑ _W ∈ B.powersetCard k, q := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ ∑ W ∈ B.powersetCard k, (G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card :=
          Finset.sum_le_sum hq
      _ = _ := G.sum_powersetCard_card_edgeFinset_induce_union hAB hk
  have hmul : B.card.choose k * (B.card * (B.card - 1) * q) ≤
      B.card.choose k *
        (B.card * (B.card - 1) * (G.induce (A : Set V)).edgeFinset.card +
          k * (B.card - 1) * G.cutEdgeCount A B +
          k * (k - 1) * (G.induce (B : Set V)).edgeFinset.card) := by
    have h1 := mul_choose_sub_one_eq (by omega : 1 ≤ k) (n := B.card)
    have h2 := choose_mul_sub_one_eq hk hkB
    have hscaled := Nat.mul_le_mul_left (B.card * (B.card - 1)) hsum
    have hlhs : B.card * (B.card - 1) * (B.card.choose k * q) =
        B.card.choose k * (B.card * (B.card - 1) * q) := by ring
    have hrhs : B.card * (B.card - 1) *
        (B.card.choose k * (G.induce (A : Set V)).edgeFinset.card +
          (B.card - 1).choose (k - 1) * G.cutEdgeCount A B +
          (B.card - 2).choose (k - 2) * (G.induce (B : Set V)).edgeFinset.card) =
        B.card.choose k *
          (B.card * (B.card - 1) * (G.induce (A : Set V)).edgeFinset.card +
            k * (B.card - 1) * G.cutEdgeCount A B +
            k * (k - 1) * (G.induce (B : Set V)).edgeFinset.card) := by
      calc B.card * (B.card - 1) *
            (B.card.choose k * (G.induce (A : Set V)).edgeFinset.card +
              (B.card - 1).choose (k - 1) * G.cutEdgeCount A B +
              (B.card - 2).choose (k - 2) * (G.induce (B : Set V)).edgeFinset.card)
          = B.card.choose k * (B.card * (B.card - 1) * (G.induce (A : Set V)).edgeFinset.card) +
              (B.card - 1) * (B.card * (B.card - 1).choose (k - 1)) * G.cutEdgeCount A B +
              (B.card * (B.card - 1) * (B.card - 2).choose (k - 2)) *
                (G.induce (B : Set V)).edgeFinset.card := by ring
        _ = B.card.choose k * (B.card * (B.card - 1) * (G.induce (A : Set V)).edgeFinset.card) +
              (B.card - 1) * (B.card.choose k * k) * G.cutEdgeCount A B +
              (B.card.choose k * (k * (k - 1))) * (G.induce (B : Set V)).edgeFinset.card := by
            rw [h1, ← h2]
        _ = _ := by ring
    rwa [hlhs, hrhs] at hscaled
  exact Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos hkB)

/-- **Split-union `powersetCard` edge-averaging inequality (real form).** If `A` and `B` are
disjoint, `2 ≤ k ≤ |B|`, and every `W ∈ B.powersetCard k` satisfies
`q ≤ (G.induce (A ∪ W : Set V)).edgeFinset.card`, then
`q ≤ e(A) + ((k * (k - 1)) / (|B| * (|B| - 1))) * e(B) + (k / |B|) * cut(A, B)`. -/
theorem le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    {k : ℕ} (hk : 2 ≤ k) (hkB : k ≤ B.card) {q : ℝ}
    (hq : ∀ W ∈ B.powersetCard k,
      q ≤ ((G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card : ℝ)) :
    q ≤ ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
      ((k : ℝ) * ((k : ℝ) - 1) / ((B.card : ℝ) * ((B.card : ℝ) - 1))) *
        ((G.induce (B : Set V)).edgeFinset.card : ℝ) +
      ((k : ℝ) / (B.card : ℝ)) * (G.cutEdgeCount A B : ℝ) := by
  have hsum : (B.card.choose k : ℝ) * q ≤
      (B.card.choose k : ℝ) * ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
        ((B.card - 1).choose (k - 1) : ℝ) * (G.cutEdgeCount A B : ℝ) +
        ((B.card - 2).choose (k - 2) : ℝ) * ((G.induce (B : Set V)).edgeFinset.card : ℝ) := by
    have h1 : (B.card.choose k : ℝ) * q = ∑ _W ∈ B.powersetCard k, q := by
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    have h2 : ∑ W ∈ B.powersetCard k,
          ((G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card : ℝ) =
        (B.card.choose k : ℝ) * ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
          ((B.card - 1).choose (k - 1) : ℝ) * (G.cutEdgeCount A B : ℝ) +
          ((B.card - 2).choose (k - 2) : ℝ) * ((G.induce (B : Set V)).edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_powersetCard_card_edgeFinset_induce_union hAB hk
    rw [h1, ← h2]
    exact Finset.sum_le_sum hq
  have h1k : 1 ≤ k := by omega
  have h1B : 1 ≤ B.card := by omega
  have hid1 : (B.card : ℝ) * ((B.card - 1).choose (k - 1) : ℝ) =
      (B.card.choose k : ℝ) * (k : ℝ) := by
    exact_mod_cast mul_choose_sub_one_eq (n := B.card) h1k
  have hid2 : (B.card.choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) =
      (B.card : ℝ) * ((B.card : ℝ) - 1) * ((B.card - 2).choose (k - 2) : ℝ) := by
    have hnat : ((B.card.choose k * (k * (k - 1)) : ℕ) : ℝ) =
        ((B.card * (B.card - 1) * (B.card - 2).choose (k - 2) : ℕ) : ℝ) :=
      congrArg Nat.cast (choose_mul_sub_one_eq hk hkB)
    push_cast [h1k, h1B] at hnat
    exact hnat
  have hc_pos : (0 : ℝ) < (B.card.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkB)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB1_pos : (0 : ℝ) < (B.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ B.card)
    linarith
  have hBB1_pos : (0 : ℝ) < (B.card : ℝ) * ((B.card : ℝ) - 1) := mul_pos hB_pos hB1_pos
  have hdiv1 : ((B.card - 1).choose (k - 1) : ℝ) / (B.card.choose k : ℝ) =
      (k : ℝ) / (B.card : ℝ) := by
    rw [div_eq_div_iff hc_pos.ne' hB_pos.ne']
    linarith [hid1]
  have hdiv2 : ((B.card - 2).choose (k - 2) : ℝ) / (B.card.choose k : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) / ((B.card : ℝ) * ((B.card : ℝ) - 1)) := by
    rw [div_eq_div_iff hc_pos.ne' hBB1_pos.ne']
    linarith [hid2]
  have hdiv := div_le_div_of_nonneg_right hsum hc_pos.le
  rw [mul_div_cancel_left₀ _ hc_pos.ne', add_div, add_div,
    mul_div_cancel_left₀ _ hc_pos.ne', div_eq_mul_inv, div_eq_mul_inv] at hdiv
  have hcut_eq : ((B.card - 1).choose (k - 1) : ℝ) * (G.cutEdgeCount A B : ℝ) *
      (B.card.choose k : ℝ)⁻¹ = (k : ℝ) / (B.card : ℝ) * (G.cutEdgeCount A B : ℝ) := by
    rw [mul_right_comm, ← div_eq_mul_inv, hdiv1]
  have hB_eq : ((B.card - 2).choose (k - 2) : ℝ) * ((G.induce (B : Set V)).edgeFinset.card : ℝ) *
      (B.card.choose k : ℝ)⁻¹ =
      (k : ℝ) * ((k : ℝ) - 1) / ((B.card : ℝ) * ((B.card : ℝ) - 1)) *
        ((G.induce (B : Set V)).edgeFinset.card : ℝ) := by
    rw [mul_right_comm, ← div_eq_mul_inv, hdiv2]
  rw [hcut_eq, hB_eq] at hdiv
  linarith

/-- **Split-union `1`-element `powersetCard` edge-averaging inequality (real form).** If `A` and
`B` are disjoint, `1 ≤ |B|`, and every `W ∈ B.powersetCard 1` satisfies
`q ≤ (G.induce (A ∪ W : Set V)).edgeFinset.card`, then `q ≤ e(A) + cut(A, B) / |B|`. -/
theorem le_card_edgeFinset_induce_add_div_cut_of_forall_powersetCard_one [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B)
    (hB : 1 ≤ B.card) {q : ℝ}
    (hq : ∀ W ∈ B.powersetCard 1,
      q ≤ ((G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card : ℝ)) :
    q ≤ ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
      (G.cutEdgeCount A B : ℝ) / (B.card : ℝ) := by
  have hsum : (B.card : ℝ) * q ≤
      (B.card : ℝ) * ((G.induce (A : Set V)).edgeFinset.card : ℝ) + (G.cutEdgeCount A B : ℝ) := by
    have h1 : (B.card : ℝ) * q = ∑ _W ∈ B.powersetCard 1, q := by
      rw [Finset.sum_const, Finset.card_powersetCard, Nat.choose_one_right, nsmul_eq_mul]
    have h2 : ∑ W ∈ B.powersetCard 1,
          ((G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card : ℝ) =
        (B.card : ℝ) * ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
          (G.cutEdgeCount A B : ℝ) := by
      exact_mod_cast G.sum_powersetCard_one_card_edgeFinset_induce_union hAB
    rw [h1, ← h2]
    exact Finset.sum_le_sum hq
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
  calc q ≤ ((B.card : ℝ) * ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
            (G.cutEdgeCount A B : ℝ)) / (B.card : ℝ) := by
        rw [le_div_iff₀ hB_pos]; linarith
    _ = ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
          (G.cutEdgeCount A B : ℝ) / (B.card : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ _ hB_pos.ne']

/-- **Global `Finset.univ` quadratic subset-averaging edge bound.** If `1 ≤ k ≤ |V|`, `0 ≤ c`,
and every `k`-vertex subset `X` induces at least `c * k²` edges, then `G` has at least `c * |V|²`
edges. -/
theorem real_mul_sq_le_card_edgeFinset_of_forall_card_eq [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ X : Finset V, X.card = k →
      c * (k : ℝ) ^ 2 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    c * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
  have hU := G.real_mul_sq_le_card_edgeFinset_induce_of_forall_powersetCard Finset.univ hk
    (by simpa using hkV) hc (fun X hX ↦ h X (Finset.mem_powersetCard.mp hX).2)
  simpa [G.card_edgeFinset_induce_univ] using hU

/-- **Global `Finset.univ` pair-cleared subset-averaging edge bound.** If `2 ≤ k ≤ |V|` and every
`k`-vertex subset `X` induces at least `q` edges, then
`|V| * (|V| - 1) * q ≤ k * (k - 1) * G.edgeFinset.card`. -/
theorem mul_le_mul_card_edgeFinset_of_forall_card_eq [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k q : ℕ} (hk : 2 ≤ k) (hkV : k ≤ Fintype.card V)
    (hq : ∀ X : Finset V, X.card = k → q ≤ (G.induce (X : Set V)).edgeFinset.card) :
    Fintype.card V * (Fintype.card V - 1) * q ≤ k * (k - 1) * G.edgeFinset.card := by
  have hU := G.mul_le_mul_card_edgeFinset_induce_of_forall_powersetCard Finset.univ hk
    (by simpa using hkV) (fun X hX ↦ hq X (Finset.mem_powersetCard.mp hX).2)
  simpa [G.card_edgeFinset_induce_univ] using hU

end SubsetAveraging

/-! ### 4. Non-Vacuity, Sharpness, and Non-Tautology Witnesses -/

section Witnesses

/-- Concrete witness of `card_edgeFinset_induce_union` and `card_edgeFinset_induce_univ` on
`K₄` (`⊤ : SimpleGraph (Fin 4)`). -/
theorem card_edgeFinset_induce_union_witness :
    ((⊤ : SimpleGraph (Fin 4)).induce (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset.card =
        1 ∧
      (⊤ : SimpleGraph (Fin 4)).cutEdgeCount {0, 1} {2, 3} = 4 ∧
      ((⊤ : SimpleGraph (Fin 4)).induce (({2, 3} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset.card =
        1 ∧
      (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
  have hU := (⊤ : SimpleGraph (Fin 4)).card_edgeFinset_induce_union
    (show Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} by decide)
  have huniv_eq : ({0, 1} ∪ {2, 3} : Finset (Fin 4)) = Finset.univ := by decide
  rw [huniv_eq, (⊤ : SimpleGraph (Fin 4)).card_edgeFinset_induce_univ] at hU
  have h1 : ((⊤ : SimpleGraph (Fin 4)).induce
      (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset.card = 1 := by decide
  have h2 : (⊤ : SimpleGraph (Fin 4)).cutEdgeCount {0, 1} {2, 3} = 4 := by decide
  have h3 : ((⊤ : SimpleGraph (Fin 4)).induce
      (({2, 3} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset.card = 1 := by decide
  refine ⟨h1, h2, h3, ?_⟩
  omega

private lemma isIndepSet_pair_cycleGraph_four {a b : Fin 4} (h : ¬ (cycleGraph 4).Adj a b) :
    (cycleGraph 4).IsIndepSet (({a, b} : Finset (Fin 4)) : Set (Fin 4)) := by
  intro u hu v hv huv hadj
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact huv rfl
  · exact h hadj
  · exact h hadj.symm
  · exact huv rfl

/-- Tightness witness for `CliqueFree.card_edgeFinset_le_sub_mul_of_isIndepSet` on `C₄ ≃ K_{2, 2}`
(`cycleGraph 4`), attaining exact equality `4 = (4 - 2) * 2`. -/
theorem card_edgeFinset_le_sub_mul_tight_cycleGraph_four :
    (cycleGraph 4).CliqueFree 3 ∧
      (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (cycleGraph 4).indepNum ≤ ({0, 2} : Finset (Fin 4)).card ∧
      (cycleGraph 4).edgeFinset.card =
        (Fintype.card (Fin 4) - ({0, 2} : Finset (Fin 4)).card) *
          ({0, 2} : Finset (Fin 4)).card ∧
      (cycleGraph 4).edgeFinset.card = 4 := by
  have hcf : (cycleGraph 4).CliqueFree 3 := by
    intro s hs
    have hmem : s ∈ (cycleGraph 4).cliqueFinset 3 := (cycleGraph 4).mem_cliqueFinset_iff.mpr hs
    have hemp : ((cycleGraph 4).cliqueFinset 3).card = 0 := by decide
    rw [Finset.card_eq_zero.mp hemp] at hmem
    exact Finset.notMem_empty s hmem
  have hB : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) :=
    isIndepSet_pair_cycleGraph_four (by decide)
  have hmax : (cycleGraph 4).indepNum ≤ ({0, 2} : Finset (Fin 4)).card := by
    obtain ⟨s, hs⟩ := (cycleGraph 4).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    have hle : s.card ≤ 2 := by
      by_contra hlt
      push Not at hlt
      have hbad : ∀ t : Finset (Fin 4),
          3 ≤ t.card → ¬ (cycleGraph 4).IsIndepSet (t : Set (Fin 4)) := by
        intro t htcard htind
        have hmem : t ∈ Finset.univ.filter
            (fun u : Finset (Fin 4) ↦ 3 ≤ u.card ∧ (cycleGraph 4).IsIndepSet (u : Set (Fin 4))) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, htcard, htind⟩
        have hemp : (Finset.univ.filter (fun u : Finset (Fin 4) ↦
            3 ≤ u.card ∧ (cycleGraph 4).IsIndepSet (u : Set (Fin 4)))).card = 0 := by decide
        rw [Finset.card_eq_zero.mp hemp] at hmem
        exact Finset.notMem_empty t hmem
      exact hbad s hlt hs.isIndepSet
    exact hle.trans (by decide)
  have hle := hcf.card_edgeFinset_le_sub_mul_of_isIndepSet hB hmax
  have hge : 4 ≤ (cycleGraph 4).edgeFinset.card := by decide
  have hcardB : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
  have heq4 : (Fintype.card (Fin 4) - ({0, 2} : Finset (Fin 4)).card) *
      ({0, 2} : Finset (Fin 4)).card = 4 := by
    rw [Fintype.card_fin, hcardB]
  have he4 : (cycleGraph 4).edgeFinset.card = 4 := le_antisymm (hle.trans_eq heq4) hge
  exact ⟨hcf, hB, hmax, he4.trans heq4.symm, he4⟩

/-- Concrete witness of `card_edgeFinset_induce_union_of_isIndepSet` and
`cutEdgeCount_eq_zero_of_isIndepSet` on the bipartite `4`-cycle `cycleGraph 4`. -/
theorem card_edgeFinset_induce_union_of_isIndepSet_witness :
    (cycleGraph 4).edgeFinset.card = (cycleGraph 4).cutEdgeCount {0, 2} {1, 3} ∧
      (cycleGraph 4).cutEdgeCount {0} {2} = 0 := by
  have hA : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) :=
    isIndepSet_pair_cycleGraph_four (by decide)
  have hB : (cycleGraph 4).IsIndepSet (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
    isIndepSet_pair_cycleGraph_four (by decide)
  have hU := (cycleGraph 4).card_edgeFinset_induce_union_of_isIndepSet
    (show Disjoint ({0, 2} : Finset (Fin 4)) {1, 3} by decide) hA hB
  have huniv_eq : ({0, 2} ∪ {1, 3} : Finset (Fin 4)) = Finset.univ := by decide
  rw [huniv_eq, (cycleGraph 4).card_edgeFinset_induce_univ] at hU
  have hA02 : (cycleGraph 4).IsIndepSet (({0} ∪ {2} : Finset (Fin 4)) : Set (Fin 4)) := by
    simpa using hA
  exact ⟨hU, (cycleGraph 4).cutEdgeCount_eq_zero_of_isIndepSet hA02⟩

/-- Positive active witness for `real_mul_sq_le_card_edgeFinset_induce_of_forall_powersetCard` on
`K₄` (`⊤ : SimpleGraph (Fin 4)`) with `k = 2`, `c = 1 / 4`. -/
theorem real_mul_sq_le_card_edgeFinset_induce_witness_pos :
    (1 / 4 : ℝ) * ((Finset.univ : Finset (Fin 4)).card : ℝ) ^ 2 ≤
      (((⊤ : SimpleGraph (Fin 4)).induce
        ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).edgeFinset.card : ℝ) := by
  refine (⊤ : SimpleGraph (Fin 4)).real_mul_sq_le_card_edgeFinset_induce_of_forall_powersetCard
    Finset.univ (k := 2) (by norm_num) (by decide) (by norm_num) ?_
  intro X hX
  have h1 : ∀ Y ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      1 ≤ ((⊤ : SimpleGraph (Fin 4)).induce (Y : Set (Fin 4))).edgeFinset.card := by decide
  have hX1 : (1 : ℝ) ≤ (((⊤ : SimpleGraph (Fin 4)).induce (X : Set (Fin 4))).edgeFinset.card : ℝ) :=
    Nat.one_le_cast.mpr (h1 X hX)
  linarith

/-- Sharpness witness for the `1 ≤ k` guard in
`real_mul_sq_le_card_edgeFinset_induce_of_forall_powersetCard`: at `k = 0` on
`⊥ : SimpleGraph (Fin 2)` with `c = 1`, the hypothesis `(1 : ℝ) * 0² ≤ e(X)` holds for all
`X ∈ univ.powersetCard 0`, yet `(1 : ℝ) * 2² ≤ e(univ)` fails. -/
theorem real_mul_sq_le_card_edgeFinset_induce_sharpness_zero :
    (∀ X ∈ (Finset.univ : Finset (Fin 2)).powersetCard 0,
      (1 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 ≤
        (((⊥ : SimpleGraph (Fin 2)).induce (X : Set (Fin 2))).edgeFinset.card : ℝ)) ∧
    ¬ ((1 : ℝ) * ((Finset.univ : Finset (Fin 2)).card : ℝ) ^ 2 ≤
        (((⊥ : SimpleGraph (Fin 2)).induce
          ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))).edgeFinset.card : ℝ)) := by
  constructor
  · intro X _
    norm_num
  · have he0 : ((⊥ : SimpleGraph (Fin 2)).induce
        ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))).edgeFinset.card = 0 := by decide
    have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
    rw [he0, hcard]
    norm_num

/-- Non-vacuous demonstration of `sum_powersetCard_card_edgeFinset_induce` on `cycleGraph 5` at
`k = 3`, summing to `(5 - 2).choose (3 - 2) * 5 = 15`. -/
theorem sum_powersetCard_card_edgeFinset_induce_witness :
    ∑ X ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
      ((cycleGraph 5).induce (X : Set (Fin 5))).edgeFinset.card = 15 := by
  rw [(cycleGraph 5).sum_powersetCard_card_edgeFinset_induce Finset.univ (by norm_num),
    (cycleGraph 5).card_edgeFinset_induce_univ]
  have he5 : (cycleGraph 5).edgeFinset.card = 5 := by decide
  rw [he5, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Non-vacuous demonstration of `le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard`
on `cycleGraph 5` with `A = {0}`, `B = {1, 2, 3, 4}`, `k = 2`, `q = 1`. -/
theorem le_card_edgeFinset_induce_add_div_mul_cut_witness :
    (1 : ℝ) ≤
      (((cycleGraph 5).induce (({0} : Finset (Fin 5)) : Set (Fin 5))).edgeFinset.card : ℝ) +
        ((2 : ℝ) * ((2 : ℝ) - 1) /
          ((({1, 2, 3, 4} : Finset (Fin 5)).card : ℝ) *
            ((({1, 2, 3, 4} : Finset (Fin 5)).card : ℝ) - 1))) *
          (((cycleGraph 5).induce
            (({1, 2, 3, 4} : Finset (Fin 5)) : Set (Fin 5))).edgeFinset.card : ℝ) +
        ((2 : ℝ) / (({1, 2, 3, 4} : Finset (Fin 5)).card : ℝ)) *
          ((cycleGraph 5).cutEdgeCount {0} {1, 2, 3, 4} : ℝ) := by
  refine (cycleGraph 5).le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard
    (show Disjoint ({0} : Finset (Fin 5)) {1, 2, 3, 4} by decide) (by norm_num) (by decide) ?_
  intro W hW
  have h1 : ∀ U ∈ ({1, 2, 3, 4} : Finset (Fin 5)).powersetCard 2,
      1 ≤ ((cycleGraph 5).induce (({0} ∪ U : Finset (Fin 5)) : Set (Fin 5))).edgeFinset.card := by
    decide
  exact_mod_cast h1 W hW

end Witnesses

end SimpleGraph
