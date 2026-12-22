/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.AltGreedyExtremal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wang's Extremal Tree Theorem for Crossing Kernels

Reusable theory (under standard Lean axioms) completing Hua Wang's (2014) extremal tree sandwich
for crossing kernels `SimpleGraph.IsCrossingKernel` and strict crossing kernels
`SimpleGraph.IsStrictCrossingKernel` on finite simple trees sharing an internal degree sequence or
full degree sequence:

1. **Extremal sandwich (`WangExtremal`)**: `SimpleGraph.wang_extremal_edgeDegreeSum`,
   `SimpleGraph.wang_extremal_edgeDegreeSum_canonical`,
   `SimpleGraph.wang_extremal_edgeDegreeSum_of_sameDegreeSeq`,
   `SimpleGraph.IsStrictCrossingKernel.wang_extremal_edgeDegreeSum`,
   `SimpleGraph.IsTree.exists_wang_extremal_trees`, and negated-kernel reversals
   `SimpleGraph.wang_extremal_edgeDegreeSum_of_neg` /
   `SimpleGraph.IsStrictCrossingKernel.wang_extremal_edgeDegreeSum_of_neg`.
2. **Concrete `[Nontrivial]` witnesses**: explicit evaluations on `switchWitnessTree` (`Fin 6`,
   internal degrees `[3, 2, 2]`) and `wangWitnessTreeEight` (`Fin 8`, internal degrees
   `[4, 3, 2]`), realizing strict sandwich separation `32 < 35 < 36` under `secondZagrebIndex`.

## Main declarations

- `SimpleGraph.IsAltGreedyTree.sameDegreeSeq_isGreedyTree`
- `SimpleGraph.wang_extremal_edgeDegreeSum`, `SimpleGraph.wang_extremal_edgeDegreeSum_canonical`,
  `SimpleGraph.wang_extremal_edgeDegreeSum_of_sameDegreeSeq`
- `SimpleGraph.IsStrictCrossingKernel.wang_extremal_edgeDegreeSum`
- `SimpleGraph.IsTree.exists_wang_extremal_trees`
- `SimpleGraph.wang_extremal_edgeDegreeSum_of_neg`,
  `SimpleGraph.IsStrictCrossingKernel.wang_extremal_edgeDegreeSum_of_neg`
- `SimpleGraph.wangWitnessTreeEight`, `SimpleGraph.wang_witness_strict_sandwich`

## References

* Ivan Damnjanović, Marko Milošević, Dragan Stevanović, *A note on extremal Sombor indices of
  trees with a given degree sequence*, arXiv:2211.11920 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Wang's Extremal Tree Sandwich (`WangExtremal`) -/

section WangExtremal

/-- Any alternating greedy tree and any greedy tree for the same valid internal degree list `d`
have the same vertex degree sequence. -/
theorem IsAltGreedyTree.sameDegreeSeq_isGreedyTree {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {A : SimpleGraph W₁} {G : SimpleGraph W₂} [DecidableRel A.Adj] [DecidableRel G.Adj]
    {d : List ℕ} (hd : ∀ x ∈ d, 2 ≤ x) (hA : IsAltGreedyTree d A) (hG : IsGreedyTree d G) :
    A.SameDegreeSeq G := by
  have hA_card : 2 ≤ Fintype.card W₁ := by rw [hA.card_eq]; exact two_le_greedyTreeOrder d
  have hG_card : 2 ≤ Fintype.card W₂ := by rw [hG.card_eq]; exact two_le_greedyTreeOrder d
  have hG_has : G.HasInternalDegSeq d := by
    rw [hasInternalDegSeq_def, ← internalDegreeMultiset_def]
    exact hG.internalDegreeMultiset_eq hd
  exact hA.isTree.sameDegreeSeq_of_hasInternalDegSeq (hG.isTree hd) hA_card hG_card
    hA.hasInternalDegSeq hG_has

/-- **Wang's extremal tree theorem (general realization form)**: for any valid internal degree
sequence `d`, any crossing kernel `f`, any alternating greedy tree `A` for `d`, any greedy tree
`G` for `d`, and any finite tree `T` on at least two vertices with `T.HasInternalDegSeq d`,
`A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm`. -/
theorem wang_extremal_edgeDegreeSum {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph V} {A : SimpleGraph W₁} {G : SimpleGraph W₂}
    [DecidableRel T.Adj] [DecidableRel A.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hdT : T.HasInternalDegSeq d) (hA : IsAltGreedyTree d A) (hG : IsGreedyTree d G)
    {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm ∧
      T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm :=
  ⟨isAltGreedyTree_edgeDegreeSum_le hT hcard hd hdT hA hf,
    edgeDegreeSum_le_isGreedyTree hT hcard hd hdT hG hf⟩

/-- **Wang's extremal tree theorem (canonical realization form)**: for any valid internal degree
sequence `d`, any crossing kernel `f`, and any finite tree `T` on at least two vertices with
`T.HasInternalDegSeq d`,
`(altGreedyTree d).edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm ≤
  (internalGreedyTree d).edgeDegreeSum f hf.symm`. -/
theorem wang_extremal_edgeDegreeSum_canonical {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ}
    (hd : IsInternalDegSeq d) (hdT : T.HasInternalDegSeq d)
    [DecidableRel (altGreedyTree d).Adj] {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    (altGreedyTree d).edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm ∧
      T.edgeDegreeSum f hf.symm ≤ (internalGreedyTree d).edgeDegreeSum f hf.symm :=
  ⟨altGreedyTree_edgeDegreeSum_le hT hcard hd hdT hf,
    edgeDegreeSum_le_internalGreedyTree hT hcard hd hdT hf⟩

/-- **Wang's extremal tree theorem (same-degree-sequence form)**: for any valid internal degree
sequence `d`, any crossing kernel `f`, any alternating greedy tree `A` and greedy tree `G` for `d`,
and any finite tree `T` with `T.SameDegreeSeq G`,
`A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm`. -/
theorem wang_extremal_edgeDegreeSum_of_sameDegreeSeq {V W₁ W₂ : Type*}
    [Fintype V] [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph V} {A : SimpleGraph W₁} {G : SimpleGraph W₂}
    [DecidableRel T.Adj] [DecidableRel A.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hA : IsAltGreedyTree d A) (hG : IsGreedyTree d G)
    (hsame : T.SameDegreeSeq G) {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) :
    A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm ∧
      T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm := by
  have hcardV : 2 ≤ Fintype.card V := by
    rw [hsame.card_eq, hG.card_eq]; exact two_le_greedyTreeOrder d
  have hG_has : G.HasInternalDegSeq d := by
    rw [hasInternalDegSeq_def, ← internalDegreeMultiset_def]
    exact hG.internalDegreeMultiset_eq hd.2
  have hdT : T.HasInternalDegSeq d := (hsame.hasInternalDegSeq_iff d).mpr hG_has
  exact wang_extremal_edgeDegreeSum hT hcardV hd hdT hA hG hf

/-- **Wang's extremal tree theorem (strict crossing kernel version)**, matching Wang (2014). -/
theorem IsStrictCrossingKernel.wang_extremal_edgeDegreeSum {V W₁ W₂ : Type*}
    [Fintype V] [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph V} {A : SimpleGraph W₁} {G : SimpleGraph W₂}
    [DecidableRel T.Adj] [DecidableRel A.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hdT : T.HasInternalDegSeq d) (hA : IsAltGreedyTree d A) (hG : IsGreedyTree d G)
    {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f) :
    A.edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm ∧
      T.edgeDegreeSum f hf.symm ≤ G.edgeDegreeSum f hf.symm :=
  SimpleGraph.wang_extremal_edgeDegreeSum hT hcard hd hdT hA hG hf.isCrossingKernel

/-- **Existence of degree-sequence-preserving extremal trees**: every finite tree `T` on at least
two vertices admits a sorted internal degree sequence `d` whose canonical alternating greedy tree
`altGreedyTree d` and greedy tree `internalGreedyTree d` have the same degree sequence as `T` and
bracket `T'.edgeDegreeSum f hf.symm` across all trees `T'` with `T'.SameDegreeSeq T`. -/
theorem IsTree.exists_wang_extremal_trees {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ d : List ℕ, IsInternalDegSeq d ∧ T.HasInternalDegSeq d ∧
      ∀ [DecidableRel (altGreedyTree d).Adj],
        (altGreedyTree d).IsTree ∧ (internalGreedyTree d).IsTree ∧
          (altGreedyTree d).SameDegreeSeq T ∧ (internalGreedyTree d).SameDegreeSeq T ∧
          ∀ {W : Type*} [Fintype W] {T' : SimpleGraph W} [DecidableRel T'.Adj],
            T'.IsTree → T'.SameDegreeSeq T →
            ∀ {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f),
              (altGreedyTree d).edgeDegreeSum f hf.symm ≤ T'.edgeDegreeSum f hf.symm ∧
                T'.edgeDegreeSum f hf.symm ≤ (internalGreedyTree d).edgeDegreeSum f hf.symm := by
  have hd_ex : ∃ d : List ℕ, IsInternalDegSeq d ∧ T.HasInternalDegSeq d := by
    classical
    rcases Nat.eq_or_lt_of_le hcard with h2 | h3
    · refine ⟨[], isInternalDegSeq_nil, ?_⟩
      rw [hasInternalDegSeq_def, show Multiset.ofList ([] : List ℕ) = 0 from rfl,
        Multiset.map_eq_zero, Multiset.filter_eq_nil]
      intro v _ h2le
      have h1 := hT.one_le_degree hcard v
      have hsum : ∑ u : V, T.degree u = 2 := by
        have he := hT.card_edgeFinset
        rw [T.sum_degrees_eq_twice_card_edges]; omega
      have hsum_ge : T.degree v + 1 ≤ ∑ u : V, T.degree u := by
        obtain ⟨w, hw⟩ :=
          let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          exists_ne v
        have hv_mem : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
        have hw_mem : w ∈ (Finset.univ : Finset V).erase v :=
          Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
        have hle := Finset.single_le_sum (fun u _ ↦ Nat.zero_le (T.degree u)) hw_mem
        have h1w := hT.one_le_degree hcard w
        rw [← Finset.add_sum_erase Finset.univ (fun u ↦ T.degree u) hv_mem]
        omega
      omega
    · obtain ⟨d, _, hd, hdT⟩ := hT.exists_isInternalDegSeq h3
      exact ⟨d, hd, hdT⟩
  obtain ⟨d, hd, hdT⟩ := hd_ex
  refine ⟨d, hd, hdT, fun {instA} ↦ ?_⟩
  let _ : DecidableRel (altGreedyTree d).Adj := instA
  have hA := isAltGreedyTree_altGreedyTree hd.2
  have hG := isGreedyTree_internalGreedyTree d
  have hA_card : 2 ≤ Fintype.card (Fin (greedyTreeOrder d)) := by
    rw [Fintype.card_fin]; exact two_le_greedyTreeOrder d
  have hG_has : (internalGreedyTree d).HasInternalDegSeq d := by
    rw [hasInternalDegSeq_def, ← internalDegreeMultiset_def]
    exact internalDegreeMultiset_internalGreedyTree hd.2
  refine ⟨hA.isTree, isTree_internalGreedyTree hd.2,
    hA.isTree.sameDegreeSeq_of_hasInternalDegSeq hT hA_card hcard hA.hasInternalDegSeq hdT,
    (isTree_internalGreedyTree hd.2).sameDegreeSeq_of_hasInternalDegSeq hT hA_card hcard hG_has hdT,
    fun {W} _ {T'} _ hT' hsame' {f} hf ↦ ?_⟩
  have hcard' : 2 ≤ Fintype.card W := by rw [hsame'.card_eq]; exact hcard
  have hdT' : T'.HasInternalDegSeq d := (hsame'.hasInternalDegSeq_iff d).mpr hdT
  exact wang_extremal_edgeDegreeSum_canonical hT' hcard' hd hdT' hf

private lemma edgeDegreeSum_neg_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y = f y x) :
    G.edgeDegreeSum (fun x y ↦ -f x y) (fun x y ↦ congrArg Neg.neg (hf x y)) =
      -G.edgeDegreeSum f hf := by
  simp only [edgeDegreeSum_def, edgeWeightSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ a b => rfl

/-- **Negated-kernel reversal of Wang's theorem**: when `-f` is a crossing kernel, greedy trees
minimize `edgeDegreeSum f` and alternating greedy trees maximize `edgeDegreeSum f`. -/
theorem wang_extremal_edgeDegreeSum_of_neg {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph V} {A : SimpleGraph W₁} {G : SimpleGraph W₂}
    [DecidableRel T.Adj] [DecidableRel A.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hdT : T.HasInternalDegSeq d) (hA : IsAltGreedyTree d A) (hG : IsGreedyTree d G)
    {f : ℕ → ℕ → ℝ} (hneg : IsCrossingKernel (fun x y ↦ -f x y)) :
    G.edgeDegreeSum f (fun x y ↦ neg_injective (hneg.symm x y)) ≤
        T.edgeDegreeSum f (fun x y ↦ neg_injective (hneg.symm x y)) ∧
      T.edgeDegreeSum f (fun x y ↦ neg_injective (hneg.symm x y)) ≤
        A.edgeDegreeSum f (fun x y ↦ neg_injective (hneg.symm x y)) := by
  have hs : ∀ x y, f x y = f y x := fun x y ↦ neg_injective (hneg.symm x y)
  have h := wang_extremal_edgeDegreeSum hT hcard hd hdT hA hG hneg
  rw [edgeDegreeSum_neg_eq A f hs, edgeDegreeSum_neg_eq T f hs, edgeDegreeSum_neg_eq G f hs] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **Negated strict-crossing reversal of Wang's theorem**: when `-f` is a strict crossing kernel,
greedy trees minimize `edgeDegreeSum f` and alternating greedy trees maximize `edgeDegreeSum f`. -/
theorem IsStrictCrossingKernel.wang_extremal_edgeDegreeSum_of_neg {V W₁ W₂ : Type*}
    [Fintype V] [Fintype W₁] [Fintype W₂]
    {T : SimpleGraph V} {A : SimpleGraph W₁} {G : SimpleGraph W₂}
    [DecidableRel T.Adj] [DecidableRel A.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (hd : IsInternalDegSeq d)
    (hdT : T.HasInternalDegSeq d) (hA : IsAltGreedyTree d A) (hG : IsGreedyTree d G)
    {f : ℕ → ℕ → ℝ} (hneg : IsStrictCrossingKernel (fun x y ↦ -f x y)) :
    G.edgeDegreeSum f (fun x y ↦ neg_injective (hneg.symm x y)) ≤
        T.edgeDegreeSum f (fun x y ↦ neg_injective (hneg.symm x y)) ∧
      T.edgeDegreeSum f (fun x y ↦ neg_injective (hneg.symm x y)) ≤
        A.edgeDegreeSum f (fun x y ↦ neg_injective (hneg.symm x y)) :=
  SimpleGraph.wang_extremal_edgeDegreeSum_of_neg hT hcard hd hdT hA hG hneg.isCrossingKernel

end WangExtremal

/-! ### 2. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete 8-vertex tree on `Fin 8` with internal degree sequence `[4, 3, 2]`: vertex `0` has
degree `4` (`0 ~ 1, 3, 4, 5`), vertex `1` has degree `3` (`1 ~ 0, 2, 6`), vertex `2` has degree `2`
(`2 ~ 1, 7`), and vertices `3..7` are leaves. -/
def wangWitnessTreeEight : SimpleGraph (Fin 8) where
  Adj a b := (a = 0 ∧ (b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5)) ∨
    (b = 0 ∧ (a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5)) ∨
    (a = 1 ∧ (b = 2 ∨ b = 6)) ∨ (b = 1 ∧ (a = 2 ∨ a = 6)) ∨
    (a = 2 ∧ b = 7) ∨ (b = 2 ∧ a = 7)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> decide⟩

/-- Decidability of adjacency in `wangWitnessTreeEight`. -/
instance instDecidableRelWangWitnessTreeEightAdj : DecidableRel wangWitnessTreeEight.Adj :=
  fun _ _ ↦ by dsimp [wangWitnessTreeEight]; infer_instance

/-- `wangWitnessTreeEight` is a tree on `Fin 8`. -/
theorem isTree_wangWitnessTreeEight : wangWitnessTreeEight.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, by decide⟩
  have h0 : ∀ v : Fin 8, wangWitnessTreeEight.Reachable 0 v := fun v ↦ by
    fin_cases v <;> try exact Adj.reachable (by decide)
    · exact Reachable.rfl
    · exact (Adj.reachable (v := (1 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (1 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (1 : Fin 8)) (by decide)).trans
        ((Adj.reachable (v := (2 : Fin 8)) (by decide)).trans (Adj.reachable (by decide)))
  exact (h0 a).symm.trans (h0 b)

private def altWitnessEight : SimpleGraph (Fin 8) where
  Adj a b := (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
    (a = 1 ∧ (b = 3 ∨ b = 4 ∨ b = 5)) ∨ (b = 1 ∧ (a = 3 ∨ a = 4 ∨ a = 5)) ∨
    (a = 2 ∧ (b = 6 ∨ b = 7)) ∨ (b = 2 ∧ (a = 6 ∨ a = 7))
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> decide⟩

private instance instDecidableRelAltWitnessEightAdj : DecidableRel altWitnessEight.Adj :=
  fun _ _ ↦ by dsimp [altWitnessEight]; infer_instance

private theorem isTree_altWitnessEight : altWitnessEight.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, by decide⟩
  have h0 : ∀ v : Fin 8, altWitnessEight.Reachable 0 v := fun v ↦ by
    fin_cases v <;> try exact Adj.reachable (by decide)
    · exact Reachable.rfl
    · exact (Adj.reachable (v := (1 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (1 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (1 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (2 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (2 : Fin 8)) (by decide)).trans (Adj.reachable (by decide))
  exact (h0 a).symm.trans (h0 b)

private theorem isAltGreedyTree_altWitnessEight : IsAltGreedyTree [4, 3, 2] altWitnessEight := by
  refine IsAltGreedyTree.of_star (List.cons_ne_nil 4 [3, 2]) (by decide) (by decide) ⟨?_⟩
  let f : Fin 8 → AltGreedyStarVert 2 [4, 3] := fun
    | 0 => none | 1 => some (.inl 0) | 2 => some (.inl 1)
    | 3 => some (.inr ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩)
    | 4 => some (.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩)
    | 5 => some (.inr ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩)
    | 6 => some (.inr ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩)
    | 7 => some (.inr ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩)
  let g : AltGreedyStarVert 2 [4, 3] → Fin 8 := fun
    | none => 0 | some (.inl ⟨0, _⟩) => 1 | some (.inl ⟨1, _⟩) => 2
    | some (.inr ⟨⟨0, _⟩, ⟨0, _⟩⟩) => 3 | some (.inr ⟨⟨0, _⟩, ⟨1, _⟩⟩) => 4
    | some (.inr ⟨⟨0, _⟩, ⟨2, _⟩⟩) => 5 | some (.inr ⟨⟨1, _⟩, ⟨0, _⟩⟩) => 6
    | some (.inr ⟨⟨1, _⟩, ⟨1, _⟩⟩) => 7
  have hfg : Function.LeftInverse g f := fun x ↦ by fin_cases x <;> rfl
  have hgf : Function.RightInverse g f := fun
    | none => rfl | some (.inl ⟨0, _⟩) => rfl | some (.inl ⟨1, _⟩) => rfl
    | some (.inr ⟨⟨0, _⟩, ⟨0, _⟩⟩) => rfl | some (.inr ⟨⟨0, _⟩, ⟨1, _⟩⟩) => rfl
    | some (.inr ⟨⟨0, _⟩, ⟨2, _⟩⟩) => rfl | some (.inr ⟨⟨1, _⟩, ⟨0, _⟩⟩) => rfl
    | some (.inr ⟨⟨1, _⟩, ⟨1, _⟩⟩) => rfl
  have hmap : ∀ a b : Fin 8, altWitnessEight.Adj a b →
      (altGreedyStar ([4, 3, 2].getLast (List.cons_ne_nil 4 [3, 2])) [4, 3, 2].dropLast).Adj
        (f a) (f b) := by
    intro a b hab
    change (altGreedyStar 2 [4, 3]).Adj (f a) (f b)
    rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      dsimp only [f] <;>
      first | exact True.intro | rfl
  exact isTree_altWitnessEight.isoOfMapAdj (isTree_altGreedyStar _ _) ⟨f, g, hfg, hgf⟩ hmap

/-- Concrete strict Wang sandwich on `Fin 8` for `d = [4, 3, 2]` and `secondZagrebIndex`:
`32 < 35 < 36`, realized by `altGreedyTree [4, 3, 2]`, `wangWitnessTreeEight`, and
`internalGreedyTree [4, 3, 2]`. -/
theorem wang_witness_strict_sandwich :
    wangWitnessTreeEight.HasInternalDegSeq [4, 3, 2] ∧
      let _ := Classical.decRel (altGreedyTree [4, 3, 2]).Adj
      (altGreedyTree [4, 3, 2]).secondZagrebIndex = 32 ∧
        wangWitnessTreeEight.secondZagrebIndex = 35 ∧
        (internalGreedyTree [4, 3, 2]).secondZagrebIndex = 36 := by
  classical
  have hd_seq : IsInternalDegSeq [4, 3, 2] := by simp
  have hdW : wangWitnessTreeEight.degree 0 = 4 ∧ wangWitnessTreeEight.degree 1 = 3 ∧
      wangWitnessTreeEight.degree 2 = 2 ∧ wangWitnessTreeEight.degree 3 = 1 ∧
      wangWitnessTreeEight.degree 4 = 1 ∧ wangWitnessTreeEight.degree 5 = 1 ∧
      wangWitnessTreeEight.degree 6 = 1 ∧ wangWitnessTreeEight.degree 7 = 1 := by decide
  have hhasW : wangWitnessTreeEight.HasInternalDegSeq [4, 3, 2] := by
    have hfilt : (Finset.univ.filter fun v : Fin 8 ↦ 2 ≤ wangWitnessTreeEight.degree v) =
        {0, 1, 2} := by decide
    rw [hasInternalDegSeq_def, show Finset.univ.val.filter (fun v : Fin 8 ↦
        2 ≤ wangWitnessTreeEight.degree v) = ({0, 1, 2} : Finset (Fin 8)).val from
        congrArg Finset.val hfilt]
    change Multiset.map _ (0 ::ₘ 1 ::ₘ {2}) = _
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton, hdW.1, hdW.2.1, hdW.2.2.1]
    rfl
  have hm2W : wangWitnessTreeEight.secondZagrebIndex = 35 := by
    have hE : wangWitnessTreeEight.edgeFinset =
        {s(0, 1), s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(1, 6), s(2, 7)} := by decide
    rw [secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hE]
    norm_num [Sym2.lift_mk]
    simp only [hdW]; norm_num
  have hG_deg : (internalGreedyTree [4, 3, 2]).degree ⟨0, by decide⟩ = 4 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨1, by decide⟩ = 3 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨2, by decide⟩ = 2 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨3, by decide⟩ = 1 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨4, by decide⟩ = 1 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨5, by decide⟩ = 1 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨6, by decide⟩ = 1 ∧
      (internalGreedyTree [4, 3, 2]).degree ⟨7, by decide⟩ = 1 := by decide
  have hm2G : (internalGreedyTree [4, 3, 2]).secondZagrebIndex = 36 := by
    have hE : (internalGreedyTree [4, 3, 2]).edgeFinset =
        {s(⟨0, by decide⟩, ⟨1, by decide⟩), s(⟨0, by decide⟩, ⟨2, by decide⟩),
         s(⟨0, by decide⟩, ⟨3, by decide⟩), s(⟨0, by decide⟩, ⟨4, by decide⟩),
         s(⟨1, by decide⟩, ⟨5, by decide⟩), s(⟨1, by decide⟩, ⟨6, by decide⟩),
         s(⟨2, by decide⟩, ⟨7, by decide⟩)} := by decide
    rw [secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hE]
    norm_num [Sym2.lift_mk]
    simp only [hG_deg]; norm_num
  have hA_deg : altWitnessEight.degree 0 = 2 ∧ altWitnessEight.degree 1 = 4 ∧
      altWitnessEight.degree 2 = 3 ∧ altWitnessEight.degree 3 = 1 ∧
      altWitnessEight.degree 4 = 1 ∧ altWitnessEight.degree 5 = 1 ∧
      altWitnessEight.degree 6 = 1 ∧ altWitnessEight.degree 7 = 1 := by decide
  have hm2A_w : altWitnessEight.secondZagrebIndex = 32 := by
    have hE : altWitnessEight.edgeFinset =
        {s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(1, 5), s(2, 6), s(2, 7)} := by decide
    rw [secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hE]
    norm_num [Sym2.lift_mk]
    simp only [hA_deg]; norm_num
  have hm2A : (altGreedyTree [4, 3, 2]).secondZagrebIndex = 32 := by
    rw [secondZagrebIndex_def,
      (isAltGreedyTree_altGreedyTree hd_seq.2).edgeDegreeSum_eq isAltGreedyTree_altWitnessEight
        (fun x y : ℕ ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _),
      ← secondZagrebIndex_def, hm2A_w]
  exact ⟨hhasW, hm2A, hm2W, hm2G⟩

end Witnesses

end SimpleGraph
