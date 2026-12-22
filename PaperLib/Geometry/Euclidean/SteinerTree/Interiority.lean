/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import PaperLib.Geometry.Euclidean.SteinerTree.Basic

import Mathlib.Analysis.Convex.Combination
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Euclidean Steiner Trees: Positive Barycentric Weights and Intrinsic Interiority

This module proves strict barycentric positivity and intrinsic convex-hull interiority for full
candidate-optimal Euclidean Steiner trees on finite terminal configurations `P : Finset E` in real
inner product spaces `E`, proved under standard Lean axioms:

* every Steiner point of a full candidate-optimal Steiner tree is a strictly positive convex
  combination of all terminals
  (`PaperLib.EuclideanGeometry.SteinerTree.exists_pos_weights_of_isFull`);
* every linear functional nonconstant on `P` takes values at each Steiner point strictly between its
  minimum and maximum on `P`
  (`PaperLib.EuclideanGeometry.SteinerTree.inf_lt_apply_lt_sup_of_isFull`);
* every Steiner point lies in `intrinsicInterior ℝ (convexHull ℝ (P : Set E))`
  (`PaperLib.EuclideanGeometry.SteinerTree.mem_intrinsicInterior_convexHull_of_isFull`).

## Main definitions

All definitions are imported from `PaperLib.Geometry.Euclidean.SteinerTree.Basic`
(`PaperLib.EuclideanGeometry.SteinerTree`, `PaperLib.EuclideanGeometry.SteinerTree.IsFull`,
`PaperLib.EuclideanGeometry.SteinerTree.IsCandidateOptimal`).

## Main results

* `PaperLib.EuclideanGeometry.SteinerTree.exists_pos_weights_of_isFull`,
  `PaperLib.EuclideanGeometry.SteinerTree.inf_lt_apply_lt_sup_of_isFull`,
  `PaperLib.EuclideanGeometry.SteinerTree.mem_intrinsicInterior_convexHull_of_isFull`.

## References

* [E. N. Gilbert and H. O. Pollak, *Steiner minimal trees*][GilbertPollak1968] (1968),
  SIAM Journal on Applied Mathematics 16(1), 1–29, doi:10.1137/0116001.
* [F. K. Hwang, D. S. Richards, and P. Winter, *The Steiner Tree Problem*][HwangRichardsWinter1992]
  (1992), Annals of Discrete Mathematics 53, North-Holland, ISBN 978-0-444-89098-6.
* Henry Fleischmann, Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, Jakub Petr, *On
  Steiner Trees of the Regular Simplex*, arXiv:2312.01252 (2023) (source licensed under CC BY
  4.0).

## Tags

Euclidean Steiner tree, intrinsic interior, convex hull, barycentric weights
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace PaperLib

namespace EuclideanGeometry

section FullInteriority

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace SteinerTree

private noncomputable def branchTerminals {P : Finset E} (T : SteinerTree P)
    (v u : ↥T.vertices) : Finset E := by
  classical exact P.filter fun p ↦
    ∃ hp : p ∈ T.vertices, (⟨p, hp⟩ : ↥T.vertices) ∈ T.graph.bridgeReachSet v u

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
@[simp]
private lemma mem_branchTerminals {P : Finset E} (T : SteinerTree P)
    (v u : ↥T.vertices) (p : E) :
    p ∈ branchTerminals T v u ↔
      p ∈ P ∧ ∃ hp : p ∈ T.vertices, (⟨p, hp⟩ : ↥T.vertices) ∈ T.graph.bridgeReachSet v u := by
  classical simp [branchTerminals]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma branchTerminals_subset {P : Finset E} (T : SteinerTree P) (v u : ↥T.vertices) :
    branchTerminals T v u ⊆ P := by
  intro p hp
  exact (mem_branchTerminals T v u p |>.mp hp).1

/-- Inductive branch elimination on a full candidate-optimal Steiner tree: for every directed edge
`u ~ v`, `(v : E)` is a convex combination of `(u : E)` (weight `β ∈ [0, 1)`) and the nonempty set
of terminals in `T.graph.bridgeReachSet v u` (all with strictly positive weights). -/
private lemma branch_pos_weights_of_isFull {P : Finset E} {T : SteinerTree P}
    (hfull : T.IsFull) (hcand : T.IsCandidateOptimal) :
    ∀ n : ℕ, ∀ u v : ↥T.vertices, T.graph.Adj u v →
      (T.graph.bridgeReachSet v u).ncard ≤ n →
      (branchTerminals T v u).Nonempty ∧
        ∃ (β : ℝ) (γ : E → ℝ),
          0 ≤ β ∧ β < 1 ∧
          (∀ p ∈ branchTerminals T v u, 0 < γ p) ∧
          (∀ p ∉ branchTerminals T v u, γ p = 0) ∧
          β + ∑ p ∈ branchTerminals T v u, γ p = 1 ∧
          (v : E) = β • (u : E) + ∑ p ∈ branchTerminals T v u, γ p • p := by
  classical
  have hterm_deg : ∀ z : ↥T.vertices, (z : E) ∈ P → T.vertexDegree z = 1 :=
    (T.isFull_iff_forall_terminal_vertexDegree_eq_one hfull.1 hcand.2).mp hfull
  intro n
  induction n with
  | zero =>
    intro u v _ h0
    have hmem : v ∈ T.graph.bridgeReachSet v u := T.graph.self_mem_bridgeReachSet v u
    have hpos : 0 < (T.graph.bridgeReachSet v u).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hmem⟩
    omega
  | succ n ih =>
    intro u v huv hcard
    let B : Set ↥T.vertices := T.graph.bridgeReachSet v u
    let PB : Finset E := branchTerminals T v u
    change PB.Nonempty ∧
      ∃ (β : ℝ) (γ : E → ℝ),
        0 ≤ β ∧ β < 1 ∧
        (∀ p ∈ PB, 0 < γ p) ∧
        (∀ p ∉ PB, γ p = 0) ∧
        β + ∑ p ∈ PB, γ p = 1 ∧
        (v : E) = β • (u : E) + ∑ p ∈ PB, γ p • p
    by_cases hvP : (v : E) ∈ P
    · have hdeg1 : (T.graph.neighborFinset v).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
        exact hterm_deg v hvP
      have hN_eq : T.graph.neighborSet v = {u} := by
        ext z
        rw [SimpleGraph.mem_neighborSet, ← T.graph.mem_neighborFinset v z, Set.mem_singleton_iff]
        exact ⟨fun hz ↦ Finset.card_le_one_iff.mp hdeg1.le hz
            ((T.graph.mem_neighborFinset _ _).mpr huv.symm),
          fun hz ↦ hz ▸ (T.graph.mem_neighborFinset _ _).mpr huv.symm⟩
      have hB_eq : B = {v} := by
        have hdecomp := T.isTree.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff huv.symm
        simpa [B, hN_eq] using hdecomp
      have hPB_eq : PB = {(v : E)} := by
        ext p
        simp only [PB, mem_branchTerminals, Finset.mem_singleton]
        change (p ∈ P ∧ ∃ hp : p ∈ T.vertices, (⟨p, hp⟩ : ↥T.vertices) ∈ B) ↔ p = (v : E)
        rw [hB_eq]
        simp only [Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hveq⟩ ↦ congrArg Subtype.val hveq,
          fun h ↦ h ▸ ⟨hvP, v.property, rfl⟩⟩
      refine ⟨hPB_eq ▸ Finset.singleton_nonempty (v : E), 0,
        fun p ↦ if p = (v : E) then 1 else 0, le_rfl, zero_lt_one, ?_, ?_, ?_, ?_⟩
      · intro p hp
        have hpv : p = (v : E) := Finset.mem_singleton.mp (hPB_eq ▸ hp)
        simp [hpv]
      · intro p hp
        have hne : p ≠ (v : E) := fun h ↦ hp (hPB_eq ▸ Finset.mem_singleton.mpr h)
        simp [hne]
      · rw [hPB_eq]; simp
      · rw [hPB_eq]; simp
    · have hdeg3 : (T.graph.neighborFinset v).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
        exact hcand.2 v hvP
      have hu_mem : u ∈ T.graph.neighborFinset v := (T.graph.mem_neighborFinset _ _).mpr huv.symm
      have herase_card : ((T.graph.neighborFinset v).erase u).card = 2 := by
        have := Finset.card_erase_add_one hu_mem
        omega
      obtain ⟨c₁, c₂, hc₁₂, herase_eq⟩ := Finset.card_eq_two.mp herase_card
      have hc₁_er : c₁ ∈ (T.graph.neighborFinset v).erase u :=
        herase_eq ▸ Finset.mem_insert_self c₁ {c₂}
      have hc₂_er : c₂ ∈ (T.graph.neighborFinset v).erase u :=
        herase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
      have hc₁u : c₁ ≠ u := (Finset.mem_erase.mp hc₁_er).1
      have hc₂u : c₂ ≠ u := (Finset.mem_erase.mp hc₂_er).1
      have hvc₁ : T.graph.Adj v c₁ :=
        (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hc₁_er).2
      have hvc₂ : T.graph.Adj v c₂ :=
        (T.graph.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hc₂_er).2
      have hN_sdiff : T.graph.neighborSet v \ {u} = {c₁, c₂} := by
        ext z
        rw [Set.mem_sdiff, SimpleGraph.mem_neighborSet, ← T.graph.mem_neighborFinset v z,
          Set.mem_singleton_iff, and_comm, ← Finset.mem_erase, herase_eq]
        simp
      let B₁ : Set ↥T.vertices := T.graph.bridgeReachSet c₁ v
      let B₂ : Set ↥T.vertices := T.graph.bridgeReachSet c₂ v
      have hB_decomp : B = insert v (B₁ ∪ B₂) := by
        have h := T.isTree.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff huv.symm
        rw [hN_sdiff, Set.biUnion_insert, Set.biUnion_singleton] at h
        exact h
      have hdisj₁₂ : Disjoint B₁ B₂ :=
        T.isTree.pairwise_disjoint_bridgeReachSet_neighborSet v
          (i := ⟨c₁, hvc₁⟩) (j := ⟨c₂, hvc₂⟩) (fun h ↦ hc₁₂ (congrArg Subtype.val h))
      have hv_not₁ : v ∉ B₁ :=
        Set.disjoint_left.mp (T.isTree.isBridge_of_adj hvc₁).disjoint_bridgeReachSet
          (T.graph.self_mem_bridgeReachSet v c₁)
      have hv_not₂ : v ∉ B₂ :=
        Set.disjoint_left.mp (T.isTree.isBridge_of_adj hvc₂).disjoint_bridgeReachSet
          (T.graph.self_mem_bridgeReachSet v c₂)
      have hB_card : B.ncard = 1 + B₁.ncard + B₂.ncard := by
        rw [hB_decomp, Set.ncard_insert_of_notMem (fun h ↦ Or.elim h hv_not₁ hv_not₂)
            (Set.toFinite _),
          Set.ncard_union_eq hdisj₁₂ (Set.toFinite _) (Set.toFinite _)]
        omega
      dsimp only [B, B₁, B₂] at hB_card
      have hB₁_le : B₁.ncard ≤ n := by dsimp only [B₁]; omega
      have hB₂_le : B₂.ncard ≤ n := by dsimp only [B₂]; omega
      obtain ⟨hPB₁_ne, β₁, γ₁, hβ₁_nn, hβ₁_lt, hγ₁_pos, hγ₁_zero, hsum₁, heq₁⟩ :=
        ih v c₁ hvc₁ hB₁_le
      obtain ⟨_, β₂, γ₂, hβ₂_nn, hβ₂_lt, hγ₂_pos, hγ₂_zero, hsum₂, heq₂⟩ :=
        ih v c₂ hvc₂ hB₂_le
      let PB₁ : Finset E := branchTerminals T c₁ v
      let PB₂ : Finset E := branchTerminals T c₂ v
      have hPB_union : PB = PB₁ ∪ PB₂ := by
        ext p
        simp only [PB, PB₁, PB₂, Finset.mem_union, mem_branchTerminals]
        change (p ∈ P ∧ ∃ hp : p ∈ T.vertices, (⟨p, hp⟩ : ↥T.vertices) ∈ B) ↔
          (p ∈ P ∧ ∃ hp : p ∈ T.vertices, (⟨p, hp⟩ : ↥T.vertices) ∈ B₁) ∨
          (p ∈ P ∧ ∃ hp : p ∈ T.vertices, (⟨p, hp⟩ : ↥T.vertices) ∈ B₂)
        rw [hB_decomp]
        simp only [Set.mem_insert_iff, Set.mem_union]
        constructor
        · rintro ⟨hpP, hpV, heq | h1 | h2⟩
          · exact (hvP (congrArg Subtype.val heq ▸ hpP)).elim
          · exact Or.inl ⟨hpP, hpV, h1⟩
          · exact Or.inr ⟨hpP, hpV, h2⟩
        · rintro (⟨hpP, hpV, h1⟩ | ⟨hpP, hpV, h2⟩)
          · exact ⟨hpP, hpV, Or.inr (Or.inl h1)⟩
          · exact ⟨hpP, hpV, Or.inr (Or.inr h2)⟩
      have hPB_disj : Disjoint PB₁ PB₂ := by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        obtain ⟨_, _, hm1⟩ := (mem_branchTerminals T c₁ v p).mp hp1
        obtain ⟨_, _, hm2⟩ := (mem_branchTerminals T c₂ v p).mp hp2
        exact Set.disjoint_left.mp hdisj₁₂ hm1 hm2
      obtain ⟨α, hα_pos, hα_zero, hα_sum, hα_eq⟩ :=
        T.exists_pos_neighbor_combo_of_isCandidateOptimal hcand hvP
      have hN_eq : T.graph.neighborFinset v = {u, c₁, c₂} := by
        ext z
        rcases eq_or_ne z u with rfl | hzu
        · simp [hu_mem]
        · have : z ∈ T.graph.neighborFinset v ↔ z ∈ (T.graph.neighborFinset v).erase u := by
            simp [hzu]
          rw [this, herase_eq]
          simp [hzu]
      have hα_sum3 : α u + α c₁ + α c₂ = 1 := by
        have hsub : ∑ w ∈ T.graph.neighborFinset v, α w = 1 := by
          rw [← hα_sum]
          exact Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦
            hα_zero w (fun h ↦ hw ((T.graph.mem_neighborFinset _ _).mpr h))
        rw [hN_eq, Finset.sum_insert (by simp [hc₁u.symm, hc₂u.symm]),
          Finset.sum_pair hc₁₂] at hsub
        linarith
      have hα_eq3 : (v : E) = α u • (u : E) + α c₁ • (c₁ : E) + α c₂ • (c₂ : E) := by
        have hsub : ∑ w ∈ T.graph.neighborFinset v, α w • (w : E) = (v : E) := by
          rw [← hα_eq]
          refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
          rw [hα_zero w (fun h ↦ hw ((T.graph.mem_neighborFinset _ _).mpr h)), zero_smul]
        rw [hN_eq, Finset.sum_insert (by simp [hc₁u.symm, hc₂u.symm]),
          Finset.sum_pair hc₁₂, ← add_assoc] at hsub
        exact hsub.symm
      have hαu_pos : 0 < α u := hα_pos u huv.symm
      have hα1_pos : 0 < α c₁ := hα_pos c₁ hvc₁
      have hα2_pos : 0 < α c₂ := hα_pos c₂ hvc₂
      let D : ℝ := 1 - α c₁ * β₁ - α c₂ * β₂
      have hD_gt : α u < D := by nlinarith
      have hD_pos : 0 < D := hαu_pos.trans hD_gt
      let β : ℝ := α u / D
      let γ : E → ℝ := fun p ↦ (α c₁ * γ₁ p + α c₂ * γ₂ p) / D
      have hsum_γ : ∑ p ∈ PB, γ p = (α c₁ * (1 - β₁) + α c₂ * (1 - β₂)) / D := by
        rw [hPB_union, Finset.sum_union hPB_disj]
        have hs1 : ∑ p ∈ PB₁, γ p = α c₁ * (1 - β₁) / D := by
          have : ∑ p ∈ PB₁, γ p = (α c₁ * ∑ p ∈ PB₁, γ₁ p) / D := by
            dsimp only [γ]
            rw [← Finset.sum_div, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hnot2 : p ∉ PB₂ := Finset.disjoint_left.mp hPB_disj hp
            simp [hγ₂_zero p hnot2]
          rw [this]
          congr 2
          linarith
        have hs2 : ∑ p ∈ PB₂, γ p = α c₂ * (1 - β₂) / D := by
          have : ∑ p ∈ PB₂, γ p = (α c₂ * ∑ p ∈ PB₂, γ₂ p) / D := by
            dsimp only [γ]
            rw [← Finset.sum_div, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hnot1 : p ∉ PB₁ := Finset.disjoint_right.mp hPB_disj hp
            simp [hγ₁_zero p hnot1]
          rw [this]
          congr 2
          linarith
        rw [hs1, hs2, add_div]
      refine ⟨hPB_union ▸ hPB₁_ne.mono Finset.subset_union_left, β, γ,
        div_nonneg hαu_pos.le hD_pos.le, (div_lt_one hD_pos).mpr hD_gt, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [hPB_union, Finset.mem_union] at hp
        rcases hp with hp1 | hp2
        · have hnot2 : p ∉ PB₂ := Finset.disjoint_left.mp hPB_disj hp1
          simp only [γ, hγ₂_zero p hnot2, mul_zero, add_zero]
          exact div_pos (mul_pos hα1_pos (hγ₁_pos p hp1)) hD_pos
        · have hnot1 : p ∉ PB₁ := Finset.disjoint_right.mp hPB_disj hp2
          simp only [γ, hγ₁_zero p hnot1, mul_zero, zero_add]
          exact div_pos (mul_pos hα2_pos (hγ₂_pos p hp2)) hD_pos
      · intro p hp
        rw [hPB_union, Finset.mem_union, not_or] at hp
        simp [γ, hγ₁_zero p hp.1, hγ₂_zero p hp.2]
      · rw [hsum_γ]
        dsimp [β, D]
        rw [← add_div, div_eq_one_iff_eq hD_pos.ne']
        linarith
      · have hvec_sum : ∑ p ∈ PB, γ p • p =
            (α c₁ / D) • ∑ p ∈ PB₁, γ₁ p • p + (α c₂ / D) • ∑ p ∈ PB₂, γ₂ p • p := by
          rw [hPB_union, Finset.sum_union hPB_disj, Finset.smul_sum, Finset.smul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hnot2 : p ∉ PB₂ := Finset.disjoint_left.mp hPB_disj hp
            simp only [γ, hγ₂_zero p hnot2, mul_zero, add_zero, smul_smul]
            ring_nf
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hnot1 : p ∉ PB₁ := Finset.disjoint_right.mp hPB_disj hp
            simp only [γ, hγ₁_zero p hnot1, mul_zero, zero_add, smul_smul]
            ring_nf
        have hlin : D • (v : E) = α u • (u : E) +
            α c₁ • ∑ p ∈ PB₁, γ₁ p • p + α c₂ • ∑ p ∈ PB₂, γ₂ p • p := by
          have hv_sub := hα_eq3
          rw [heq₁, heq₂, smul_add, smul_add, smul_smul, smul_smul] at hv_sub
          calc D • (v : E)
              = (1 : ℝ) • (v : E) - (α c₁ * β₁) • (v : E) - (α c₂ * β₂) • (v : E) := by
                  simp only [D]; module
            _ = α u • (u : E) + α c₁ • ∑ p ∈ PB₁, γ₁ p • p + α c₂ • ∑ p ∈ PB₂, γ₂ p • p := by
                  rw [one_smul]; nth_rw 1 [hv_sub]; module
        apply smul_right_injective E hD_pos.ne'
        dsimp only
        rw [hlin, smul_add, hvec_sum, smul_add, smul_smul, smul_smul, smul_smul]
        dsimp [β]
        rw [mul_div_cancel₀ _ hD_pos.ne', mul_div_cancel₀ _ hD_pos.ne',
          mul_div_cancel₀ _ hD_pos.ne', add_assoc]

/-- **Strict Barycentric Positivity for Full Candidate-Optimal Steiner Trees**: every Steiner point
`s` of a full candidate-optimal Steiner tree `T` on `P` is a convex combination of `P` with
strictly positive weight on every terminal `p ∈ P`. -/
theorem exists_pos_weights_of_isFull {P : Finset E} {T : SteinerTree P}
    (hfull : T.IsFull) (hcand : T.IsCandidateOptimal)
    {s : ↥T.vertices} (hsP : (s : E) ∉ P) :
    ∃ w : E → ℝ,
      (∀ p ∈ P, 0 < w p) ∧
      ∑ p ∈ P, w p = 1 ∧
      ∑ p ∈ P, w p • p = (s : E) := by
  classical
  have hdeg3 : (T.graph.neighborFinset s).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
    exact hcand.2 s hsP
  obtain ⟨c₁, c₂, c₃, hc₁₂, hc₁₃, hc₂₃, hN_eq⟩ := Finset.card_eq_three.mp hdeg3
  have hsc₁ : T.graph.Adj s c₁ := (T.graph.mem_neighborFinset _ _).mp (hN_eq ▸ by simp)
  have hsc₂ : T.graph.Adj s c₂ := (T.graph.mem_neighborFinset _ _).mp (hN_eq ▸ by simp)
  have hsc₃ : T.graph.Adj s c₃ := (T.graph.mem_neighborFinset _ _).mp (hN_eq ▸ by simp)
  let B₁ : Set ↥T.vertices := T.graph.bridgeReachSet c₁ s
  let B₂ : Set ↥T.vertices := T.graph.bridgeReachSet c₂ s
  let B₃ : Set ↥T.vertices := T.graph.bridgeReachSet c₃ s
  have hdisj₁₂ : Disjoint B₁ B₂ :=
    T.isTree.pairwise_disjoint_bridgeReachSet_neighborSet s
      (i := ⟨c₁, hsc₁⟩) (j := ⟨c₂, hsc₂⟩) (fun h ↦ hc₁₂ (congrArg Subtype.val h))
  have hdisj₁₃ : Disjoint B₁ B₃ :=
    T.isTree.pairwise_disjoint_bridgeReachSet_neighborSet s
      (i := ⟨c₁, hsc₁⟩) (j := ⟨c₃, hsc₃⟩) (fun h ↦ hc₁₃ (congrArg Subtype.val h))
  have hdisj₂₃ : Disjoint B₂ B₃ :=
    T.isTree.pairwise_disjoint_bridgeReachSet_neighborSet s
      (i := ⟨c₂, hsc₂⟩) (j := ⟨c₃, hsc₃⟩) (fun h ↦ hc₂₃ (congrArg Subtype.val h))
  have hcompl : B₁ ∪ B₂ ∪ B₃ = {s}ᶜ := by
    have hbi := T.isTree.biUnion_bridgeReachSet_neighborSet s
    have hN_set : T.graph.neighborSet s = {c₁, c₂, c₃} := by
      rw [← T.graph.coe_neighborFinset s, hN_eq]; simp
    rw [hN_set, Set.biUnion_insert, Set.biUnion_insert, Set.biUnion_singleton, ← Set.union_assoc]
      at hbi
    exact hbi
  obtain ⟨_, β₁, γ₁, hβ₁_nn, hβ₁_lt, hγ₁_pos, hγ₁_zero, hsum₁, heq₁⟩ :=
    branch_pos_weights_of_isFull hfull hcand B₁.ncard s c₁ hsc₁ le_rfl
  obtain ⟨_, β₂, γ₂, hβ₂_nn, hβ₂_lt, hγ₂_pos, hγ₂_zero, hsum₂, heq₂⟩ :=
    branch_pos_weights_of_isFull hfull hcand B₂.ncard s c₂ hsc₂ le_rfl
  obtain ⟨_, β₃, γ₃, hβ₃_nn, hβ₃_lt, hγ₃_pos, hγ₃_zero, hsum₃, heq₃⟩ :=
    branch_pos_weights_of_isFull hfull hcand B₃.ncard s c₃ hsc₃ le_rfl
  let PB₁ : Finset E := branchTerminals T c₁ s
  let PB₂ : Finset E := branchTerminals T c₂ s
  let PB₃ : Finset E := branchTerminals T c₃ s
  have hP_part : P = PB₁ ∪ PB₂ ∪ PB₃ := by
    ext p
    simp only [PB₁, PB₂, PB₃, Finset.mem_union, mem_branchTerminals]
    constructor
    · intro hpP
      have hpV : p ∈ T.vertices := T.subset_vertices hpP
      have hne_s : (⟨p, hpV⟩ : ↥T.vertices) ≠ s := fun h ↦ hsP (congrArg Subtype.val h ▸ hpP)
      have hmem_c : (⟨p, hpV⟩ : ↥T.vertices) ∈ ({s}ᶜ : Set ↥T.vertices) := hne_s
      rw [← hcompl] at hmem_c
      rcases hmem_c with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨hpP, hpV, h1⟩)
      · exact Or.inl (Or.inr ⟨hpP, hpV, h2⟩)
      · exact Or.inr ⟨hpP, hpV, h3⟩
    · rintro ((⟨hpP, _⟩ | ⟨hpP, _⟩) | ⟨hpP, _⟩) <;> exact hpP
  have hPB₁₂ : Disjoint PB₁ PB₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦
    Set.disjoint_left.mp hdisj₁₂
      ((mem_branchTerminals T c₁ s p).mp h1).2.2 ((mem_branchTerminals T c₂ s p).mp h2).2.2
  have hPB₁₃ : Disjoint PB₁ PB₃ := Finset.disjoint_left.mpr fun p h1 h3 ↦
    Set.disjoint_left.mp hdisj₁₃
      ((mem_branchTerminals T c₁ s p).mp h1).2.2 ((mem_branchTerminals T c₃ s p).mp h3).2.2
  have hPB₂₃ : Disjoint PB₂ PB₃ := Finset.disjoint_left.mpr fun p h2 h3 ↦
    Set.disjoint_left.mp hdisj₂₃
      ((mem_branchTerminals T c₂ s p).mp h2).2.2 ((mem_branchTerminals T c₃ s p).mp h3).2.2
  obtain ⟨α, hα_pos, hα_zero, hα_sum, hα_eq⟩ :=
    T.exists_pos_neighbor_combo_of_isCandidateOptimal hcand hsP
  have hα_sum3 : α c₁ + α c₂ + α c₃ = 1 := by
    have hsub : ∑ z ∈ T.graph.neighborFinset s, α z = 1 := by
      rw [← hα_sum]
      exact Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦
        hα_zero z (fun h ↦ hz ((T.graph.mem_neighborFinset _ _).mpr h))
    rw [hN_eq, Finset.sum_insert (by simp [hc₁₂, hc₁₃]), Finset.sum_pair hc₂₃] at hsub
    linarith
  have hα_eq3 : (s : E) = α c₁ • (c₁ : E) + α c₂ • (c₂ : E) + α c₃ • (c₃ : E) := by
    have hsub : ∑ z ∈ T.graph.neighborFinset s, α z • (z : E) = (s : E) := by
      rw [← hα_eq]
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
      rw [hα_zero z (fun h ↦ hz ((T.graph.mem_neighborFinset _ _).mpr h)), zero_smul]
    rw [hN_eq, Finset.sum_insert (by simp [hc₁₂, hc₁₃]), Finset.sum_pair hc₂₃, ← add_assoc] at hsub
    exact hsub.symm
  have hα1 : 0 < α c₁ := hα_pos c₁ hsc₁
  have hα2 : 0 < α c₂ := hα_pos c₂ hsc₂
  have hα3 : 0 < α c₃ := hα_pos c₃ hsc₃
  let D : ℝ := 1 - α c₁ * β₁ - α c₂ * β₂ - α c₃ * β₃
  have hD_pos : 0 < D := by nlinarith
  let w : E → ℝ := fun p ↦ (α c₁ * γ₁ p + α c₂ * γ₂ p + α c₃ * γ₃ p) / D
  refine ⟨w, ?_, ?_, ?_⟩
  · intro p hp
    rw [hP_part, Finset.mem_union, Finset.mem_union] at hp
    rcases hp with (hp1 | hp2) | hp3
    · have hn2 : p ∉ PB₂ := Finset.disjoint_left.mp hPB₁₂ hp1
      have hn3 : p ∉ PB₃ := Finset.disjoint_left.mp hPB₁₃ hp1
      simp only [w, hγ₂_zero p hn2, hγ₃_zero p hn3, mul_zero, add_zero]
      exact div_pos (mul_pos hα1 (hγ₁_pos p hp1)) hD_pos
    · have hn1 : p ∉ PB₁ := Finset.disjoint_right.mp hPB₁₂ hp2
      have hn3 : p ∉ PB₃ := Finset.disjoint_left.mp hPB₂₃ hp2
      simp only [w, hγ₁_zero p hn1, hγ₃_zero p hn3, mul_zero, zero_add, add_zero]
      exact div_pos (mul_pos hα2 (hγ₂_pos p hp2)) hD_pos
    · have hn1 : p ∉ PB₁ := Finset.disjoint_right.mp hPB₁₃ hp3
      have hn2 : p ∉ PB₂ := Finset.disjoint_right.mp hPB₂₃ hp3
      simp only [w, hγ₁_zero p hn1, hγ₂_zero p hn2, mul_zero, zero_add]
      exact div_pos (mul_pos hα3 (hγ₃_pos p hp3)) hD_pos
  · have hsum_P : ∑ p ∈ P, w p =
        (α c₁ * ∑ p ∈ PB₁, γ₁ p + α c₂ * ∑ p ∈ PB₂, γ₂ p + α c₃ * ∑ p ∈ PB₃, γ₃ p) / D := by
      have h1 : ∑ p ∈ P, γ₁ p = ∑ p ∈ PB₁, γ₁ p :=
        (Finset.sum_subset (branchTerminals_subset T c₁ s) fun p _ hp ↦ hγ₁_zero p hp).symm
      have h2 : ∑ p ∈ P, γ₂ p = ∑ p ∈ PB₂, γ₂ p :=
        (Finset.sum_subset (branchTerminals_subset T c₂ s) fun p _ hp ↦ hγ₂_zero p hp).symm
      have h3 : ∑ p ∈ P, γ₃ p = ∑ p ∈ PB₃, γ₃ p :=
        (Finset.sum_subset (branchTerminals_subset T c₃ s) fun p _ hp ↦ hγ₃_zero p hp).symm
      simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]
    rw [hsum_P, div_eq_one_iff_eq hD_pos.ne']
    have hs1 : ∑ p ∈ PB₁, γ₁ p = 1 - β₁ := by dsimp only [PB₁]; linarith
    have hs2 : ∑ p ∈ PB₂, γ₂ p = 1 - β₂ := by dsimp only [PB₂]; linarith
    have hs3 : ∑ p ∈ PB₃, γ₃ p = 1 - β₃ := by dsimp only [PB₃]; linarith
    rw [hs1, hs2, hs3]
    dsimp only [D]
    linarith
  · have h1 : ∑ p ∈ P, γ₁ p • p = ∑ p ∈ PB₁, γ₁ p • p :=
      (Finset.sum_subset (branchTerminals_subset T c₁ s)
        fun p _ hp ↦ by rw [hγ₁_zero p hp, zero_smul]).symm
    have h2 : ∑ p ∈ P, γ₂ p • p = ∑ p ∈ PB₂, γ₂ p • p :=
      (Finset.sum_subset (branchTerminals_subset T c₂ s)
        fun p _ hp ↦ by rw [hγ₂_zero p hp, zero_smul]).symm
    have h3 : ∑ p ∈ P, γ₃ p • p = ∑ p ∈ PB₃, γ₃ p • p :=
      (Finset.sum_subset (branchTerminals_subset T c₃ s)
        fun p _ hp ↦ by rw [hγ₃_zero p hp, zero_smul]).symm
    have hD_eq : D • (s : E) =
        α c₁ • ∑ p ∈ PB₁, γ₁ p • p + α c₂ • ∑ p ∈ PB₂, γ₂ p • p +
          α c₃ • ∑ p ∈ PB₃, γ₃ p • p := by
      have hs_sub := hα_eq3
      rw [heq₁, heq₂, heq₃] at hs_sub
      calc D • (s : E)
          = (1 : ℝ) • (s : E) - (α c₁ * β₁) • (s : E) -
              (α c₂ * β₂) • (s : E) - (α c₃ * β₃) • (s : E) := by simp only [D]; module
        _ = α c₁ • ∑ p ∈ PB₁, γ₁ p • p + α c₂ • ∑ p ∈ PB₂, γ₂ p • p +
              α c₃ • ∑ p ∈ PB₃, γ₃ p • p := by
            rw [one_smul]; nth_rw 1 [hs_sub]; dsimp only [PB₁, PB₂, PB₃]; module
    apply smul_right_injective E hD_pos.ne'
    dsimp only
    rw [hD_eq, Finset.smul_sum]
    have hexp_w : ∑ x ∈ P, D • (w x • x) =
        α c₁ • ∑ p ∈ P, γ₁ p • p + α c₂ • ∑ p ∈ P, γ₂ p • p + α c₃ • ∑ p ∈ P, γ₃ p • p := by
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [w, smul_smul, mul_div_cancel₀ _ hD_pos.ne']
      module
    rw [hexp_w, h1, h2, h3]

/-- **Strict Linear-Functional Bounds for Full Steiner Trees**: for any full candidate-optimal
Steiner tree `T` on `P`, any Steiner point `s` of `T`, and any linear functional `φ : E →ₗ[ℝ] ℝ`
that takes at least two distinct values on `P`, `φ (s : E)` lies strictly between the minimum and
maximum of `φ` on `P`. -/
theorem inf_lt_apply_lt_sup_of_isFull {P : Finset E} {T : SteinerTree P}
    (hfull : T.IsFull) (hcand : T.IsCandidateOptimal)
    {s : ↥T.vertices} (hsP : (s : E) ∉ P)
    (φ : E →ₗ[ℝ] ℝ) {p₀ q₀ : E} (hp₀ : p₀ ∈ P) (hq₀ : q₀ ∈ P) (hpq : φ p₀ < φ q₀) :
    P.inf' ⟨p₀, hp₀⟩ φ < φ (s : E) ∧ φ (s : E) < P.sup' ⟨p₀, hp₀⟩ φ := by
  obtain ⟨w, hw_pos, hw_sum, hw_eq⟩ := T.exists_pos_weights_of_isFull hfull hcand hsP
  have hφs : φ (s : E) = ∑ p ∈ P, w p * φ p := by
    rw [← hw_eq, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ map_smul φ (w p) p
  let m : ℝ := P.inf' ⟨p₀, hp₀⟩ φ
  let M : ℝ := P.sup' ⟨p₀, hp₀⟩ φ
  have hm_sum : m = ∑ p ∈ P, w p * m := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have hM_sum : M = ∑ p ∈ P, w p * M := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  change m < φ (s : E) ∧ φ (s : E) < M
  constructor
  · rw [hm_sum, hφs]
    refine Finset.sum_lt_sum (fun p hp ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le φ hp) (hw_pos p hp).le) ⟨q₀, hq₀, ?_⟩
    exact mul_lt_mul_of_pos_left ((Finset.inf'_le φ hp₀).trans_lt hpq) (hw_pos q₀ hq₀)
  · rw [hφs, hM_sum]
    refine Finset.sum_lt_sum (fun p hp ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' φ hp) (hw_pos p hp).le) ⟨p₀, hp₀, ?_⟩
    exact mul_lt_mul_of_pos_left (hpq.trans_le (Finset.le_sup' φ hq₀)) (hw_pos p₀ hp₀)

/-- **Strict Intrinsic Interiority for Full Steiner Trees**: every Steiner point `s` of a full
candidate-optimal Steiner tree `T` on `P` lies in
`intrinsicInterior ℝ (convexHull ℝ (P : Set E))`. -/
theorem mem_intrinsicInterior_convexHull_of_isFull {P : Finset E} {T : SteinerTree P}
    (hfull : T.IsFull) (hcand : T.IsCandidateOptimal)
    {s : ↥T.vertices} (hsP : (s : E) ∉ P) :
    (s : E) ∈ intrinsicInterior ℝ (convexHull ℝ (P : Set E)) := by
  have hP : P.Nonempty := Finset.card_pos.mp (by have := hfull.1; omega)
  obtain ⟨w, hw_pos, hw_sum, hw_eq⟩ := T.exists_pos_weights_of_isFull hfull hcand hsP
  let C : Set E := convexHull ℝ (P : Set E)
  have hC_conv : Convex ℝ C := convex_convexHull ℝ (P : Set E)
  have hC_int_ne : (intrinsicInterior ℝ C).Nonempty := by
    obtain ⟨p₀, hp₀⟩ := (Finset.coe_nonempty.mpr hP).convexHull (𝕜 := ℝ)
    change p₀ ∈ C at hp₀
    have : Nonempty ↑C := ⟨⟨p₀, hp₀⟩⟩
    have : Nonempty (affineSpan ℝ C) := ⟨⟨p₀, subset_affineSpan ℝ C hp₀⟩⟩
    have : FiniteDimensional ℝ (affineSpan ℝ C).direction := by
      dsimp only [C]
      rw [affineSpan_convexHull]
      exact finite_direction_affineSpan_of_finite ℝ P.finite_toSet
    let p' : affineSpan ℝ C := ⟨p₀, subset_affineSpan ℝ C hp₀⟩
    let φ := (AffineIsometryEquiv.constVSub ℝ p').symm
    have hhomeo : ∀ (ψ : (affineSpan ℝ C).direction ≃ₜ affineSpan ℝ C)
        (S : Set (affineSpan ℝ C)),
        (interior S).Nonempty ↔ (interior (ψ ⁻¹' S)).Nonempty := fun ψ S ↦ by
      rw [← ψ.image_symm, ← ψ.symm.image_interior, Set.image_nonempty]
    rw [intrinsicInterior, Set.image_nonempty, hhomeo φ.toHomeomorph,
      Convex.interior_nonempty_iff_affineSpan_eq_top, AffineIsometryEquiv.coe_toHomeomorph,
      ← AffineIsometryEquiv.coe_toAffineEquiv, ← AffineSubspace.comap_span,
      affineSpan_coe_preimage_eq_top, AffineSubspace.comap_top]
    exact hC_conv.affine_preimage ((affineSpan ℝ C).subtype.comp φ.toAffineEquiv.toAffineMap)
  obtain ⟨y, hy_int⟩ := hC_int_ne
  have hy_C : y ∈ C := intrinsicInterior_subset hy_int
  obtain ⟨u, hu_nn, hu_sum, hu_eq⟩ := Finset.mem_convexHull'.mp hy_C
  let mw : ℝ := P.inf' hP w
  have hmw_pos : 0 < mw := (Finset.lt_inf'_iff hP).mpr hw_pos
  let ε : ℝ := min (1 / 2) (mw / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hmw_pos)
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt1
  let v : E → ℝ := fun p ↦ (w p - ε * u p) / (1 - ε)
  have hv_nn : ∀ p ∈ P, 0 ≤ v p := by
    intro p hp
    have hup_le1 : u p ≤ 1 := by
      rw [← hu_sum]
      exact Finset.single_le_sum (fun q hq ↦ hu_nn q hq) hp
    have hεu_le : ε * u p ≤ mw / 2 := by
      calc ε * u p ≤ (mw / 2) * 1 :=
          mul_le_mul (min_le_right _ _) hup_le1 (hu_nn p hp) (half_pos hmw_pos).le
        _ = mw / 2 := mul_one _
    have hmw_le : mw ≤ w p := Finset.inf'_le w hp
    exact div_nonneg (by linarith) h1ε_pos.le
  have hv_sum : ∑ p ∈ P, v p = 1 := by
    simp only [v, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hu_sum,
      mul_one]
    exact div_self h1ε_pos.ne'
  let z : E := ∑ p ∈ P, v p • p
  have hz_C : z ∈ C := Finset.mem_convexHull'.mpr ⟨v, hv_nn, hv_sum, rfl⟩
  have hz_cl : z ∈ intrinsicClosure ℝ C := subset_intrinsicClosure hz_C
  have hs_seg : (s : E) ∈ openSegment ℝ y z := by
    refine ⟨ε, 1 - ε, hε_pos, h1ε_pos, add_sub_cancel ε 1, ?_⟩
    rw [← hu_eq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← hw_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [v, smul_smul, mul_div_cancel₀ _ h1ε_pos.ne']
    module
  exact hC_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hy_int hz_cl hs_seg

end SteinerTree

private theorem nonvacuity_steiner_interiority_fin2 :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : SteinerTree P),
      2 ≤ P.card ∧ T.IsOptimal := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hne : p₀ ≠ p₁ := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [p₀, p₁] at this
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁}
  have hcard : P.card = 2 := Finset.card_pair hne
  obtain ⟨T, hT⟩ := exists_isOptimal_steinerTree (Finset.insert_nonempty p₀ {p₁})
  exact ⟨P, T, by omega, hT⟩

end FullInteriority

end EuclideanGeometry

end PaperLib
