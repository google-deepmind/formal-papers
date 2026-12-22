/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SpectralGraph.ProductMatrix
import PaperLib.Combinatorics.SpectralGraph.SignlessInterlacing
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul

/-!
# Signless Laplacian Spectral Radius of Disjoint Unions

This module develops spectral-radius evaluations for the signless Laplacian
`SimpleGraph.signlessLapMatrix` (`Q(G) = D(G) + A(G)`) of disjoint graph sums `G ⊕g H`, using
the block-diagonal decomposition `SimpleGraph.signlessLapMatrix_sum` and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Disjoint unions (`SimpleGraph`)**:
  `SimpleGraph.signlessLapSpectralRadius_sum`,
  `SimpleGraph.signlessLapSpectralRadius_sum_top_bot`.
- **Concrete `[Nontrivial]` and sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.signlessLapSpectralRadius_top_sum_bot_witness`,
  `SimpleGraph.exists_lt_signlessLapSpectralRadius_eq_of_not_connected`.

## References

* Peng-Li Zhang, Lihua Feng, Weijun Liu, Xiao-Dong Zhang, *The Q-index and connectivity of
  graphs*, arXiv:2109.07656 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Spectral Radius of Disjoint Unions -/

section SumSignlessLaplacian

private lemma signlessLapSpectralRadius_le_sum_left {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.signlessLapSpectralRadius ≤ (G ⊕g H).signlessLapSpectralRadius := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.signlessLapSpectralRadius_isEmpty]
    exact (G ⊕g H).signlessLapSpectralRadius_nonneg
  · obtain ⟨v, -, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    let c : V ⊕ W → ℝ := Sum.elim v 0
    have hc_ne : c ≠ 0 := by
      intro h0
      have hvl : v = 0 := funext fun i ↦ congrFun h0 (.inl i)
      simp [hvl] at hv1
    have hc1 : c ⬝ᵥ c = 1 := by
      rw [show c = Sum.elim v (0 : W → ℝ) from rfl, sumElim_dotProduct_sumElim, dotProduct_zero,
        add_zero, hv1]
    have hQc : c ⬝ᵥ ((G ⊕g H).signlessLapMatrix ℝ *ᵥ c) = G.signlessLapSpectralRadius := by
      rw [signlessLapMatrix_sum, Matrix.fromBlocks_mulVec]
      have hcomp_l : c ∘ Sum.inl = v := rfl
      have hcomp_r : c ∘ Sum.inr = 0 := rfl
      simp only [hcomp_l, hcomp_r, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero]
      rw [show c = Sum.elim v (0 : W → ℝ) from rfl, sumElim_dotProduct_sumElim,
        zero_dotProduct, add_zero, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    exact (G ⊕g H).le_signlessLapSpectralRadius_of_dotProduct_mulVec hc_ne
      (by rw [hc1, mul_one, hQc])

private lemma signlessLapSpectralRadius_le_sum_right {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    H.signlessLapSpectralRadius ≤ (G ⊕g H).signlessLapSpectralRadius := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  rcases isEmpty_or_nonempty W with hW | hW
  · rw [H.signlessLapSpectralRadius_isEmpty]
    exact (G ⊕g H).signlessLapSpectralRadius_nonneg
  · obtain ⟨w, -, hw1, heig⟩ := H.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    let c : V ⊕ W → ℝ := Sum.elim 0 w
    have hc_ne : c ≠ 0 := by
      intro h0
      have hwl : w = 0 := funext fun j ↦ congrFun h0 (.inr j)
      simp [hwl] at hw1
    have hc1 : c ⬝ᵥ c = 1 := by
      rw [show c = Sum.elim (0 : V → ℝ) w from rfl, sumElim_dotProduct_sumElim, dotProduct_zero,
        zero_add, hw1]
    have hQc : c ⬝ᵥ ((G ⊕g H).signlessLapMatrix ℝ *ᵥ c) = H.signlessLapSpectralRadius := by
      rw [signlessLapMatrix_sum, Matrix.fromBlocks_mulVec]
      have hcomp_l : c ∘ Sum.inl = 0 := rfl
      have hcomp_r : c ∘ Sum.inr = w := rfl
      simp only [hcomp_l, hcomp_r, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero, zero_add]
      rw [show c = Sum.elim (0 : V → ℝ) w from rfl, sumElim_dotProduct_sumElim,
        zero_dotProduct, zero_add, heig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
    exact (G ⊕g H).le_signlessLapSpectralRadius_of_dotProduct_mulVec hc_ne
      (by rw [hc1, mul_one, hQc])

private lemma signlessLapSpectralRadius_sum_aux {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊕g H).signlessLapSpectralRadius =
      max G.signlessLapSpectralRadius H.signlessLapSpectralRadius := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq W := Classical.decEq W
  have hge1 : G.signlessLapSpectralRadius ≤ (G ⊕g H).signlessLapSpectralRadius :=
    signlessLapSpectralRadius_le_sum_left G H
  have hge2 : H.signlessLapSpectralRadius ≤ (G ⊕g H).signlessLapSpectralRadius :=
    signlessLapSpectralRadius_le_sum_right G H
  refine le_antisymm ?_ (max_le hge1 hge2)
  rcases isEmpty_or_nonempty (V ⊕ W) with hVW | hVW
  · rw [signlessLapSpectralRadius_isEmpty]
    exact le_max_of_le_left G.signlessLapSpectralRadius_nonneg
  · obtain ⟨x, -, hx1, heig⟩ :=
      (G ⊕g H).exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    let x₁ : V → ℝ := x ∘ Sum.inl
    let x₂ : W → ℝ := x ∘ Sum.inr
    have hx_elim : x = Sum.elim x₁ x₂ := by
      ext (i | j) <;> rfl
    have hx_dot : x₁ ⬝ᵥ x₁ + x₂ ⬝ᵥ x₂ = 1 := by
      rw [← sumElim_dotProduct_sumElim, ← hx_elim, hx1]
    have hquad : (G ⊕g H).signlessLapSpectralRadius =
        x₁ ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x₁) + x₂ ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x₂) := by
      have hq : (G ⊕g H).signlessLapSpectralRadius =
          x ⬝ᵥ ((G ⊕g H).signlessLapMatrix ℝ *ᵥ x) := by
        rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
      rw [hq, signlessLapMatrix_sum, Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add]
      conv_lhs => rw [hx_elim]
      rw [sumElim_dotProduct_sumElim]
      rfl
    have h1 := G.signlessLapSpectralRadius_dotProduct_mulVec_le x₁
    have h2 := H.signlessLapSpectralRadius_dotProduct_mulVec_le x₂
    have hdot1 : 0 ≤ x₁ ⬝ᵥ x₁ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hdot2 : 0 ≤ x₂ ⬝ᵥ x₂ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hm1 : G.signlessLapSpectralRadius * (x₁ ⬝ᵥ x₁) ≤
        max G.signlessLapSpectralRadius H.signlessLapSpectralRadius * (x₁ ⬝ᵥ x₁) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hdot1
    have hm2 : H.signlessLapSpectralRadius * (x₂ ⬝ᵥ x₂) ≤
        max G.signlessLapSpectralRadius H.signlessLapSpectralRadius * (x₂ ⬝ᵥ x₂) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hdot2
    calc (G ⊕g H).signlessLapSpectralRadius
        = x₁ ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x₁) + x₂ ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x₂) := hquad
      _ ≤ max G.signlessLapSpectralRadius H.signlessLapSpectralRadius * (x₁ ⬝ᵥ x₁) +
            max G.signlessLapSpectralRadius H.signlessLapSpectralRadius * (x₂ ⬝ᵥ x₂) := by
          linarith
      _ = max G.signlessLapSpectralRadius H.signlessLapSpectralRadius *
            (x₁ ⬝ᵥ x₁ + x₂ ⬝ᵥ x₂) := by ring
      _ = max G.signlessLapSpectralRadius H.signlessLapSpectralRadius := by rw [hx_dot, mul_one]

/-- The signless Laplacian spectral radius of a disjoint sum `G ⊕g H` equals
`max G.signlessLapSpectralRadius H.signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊕g H).Adj] :
    (G ⊕g H).signlessLapSpectralRadius =
      max G.signlessLapSpectralRadius H.signlessLapSpectralRadius := by
  rw [signlessLapSpectralRadius_congr _ (TauCeti.instDecidableRelSumAdj G H)]
  exact signlessLapSpectralRadius_sum_aux G H

/-- On any nonempty finite `V` and finite `W`, the disjoint union `(⊤ : SimpleGraph V) ⊕g
(⊥ : SimpleGraph W)` of a complete graph and an edgeless graph has signless Laplacian spectral
radius `2 * (Fintype.card V - 1)`. -/
theorem signlessLapSpectralRadius_sum_top_bot {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    [DecidableRel ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).Adj] :
    ((⊤ : SimpleGraph V) ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius =
      2 * ((Fintype.card V : ℝ) - 1) := by
  classical
  rw [signlessLapSpectralRadius_sum, signlessLapSpectralRadius_top,
    signlessLapSpectralRadius_bot]
  have hcard : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  exact max_eq_left (by linarith)

end SumSignlessLaplacian

/-! ### 2. Concrete `[Nontrivial]` and Disconnected Sharpness Witnesses -/

section Witnesses

/-- Concrete disjoint-union `[Nontrivial]` witness on `Fin 3 ⊕ Fin 2`:
`((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))).signlessLapSpectralRadius = 4`. -/
theorem signlessLapSpectralRadius_top_sum_bot_witness :
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))).signlessLapSpectralRadius = 4 := by
  rw [signlessLapSpectralRadius_sum_top_bot, Fintype.card_fin]
  norm_num

/-- Connectedness is essential for strict subgraph monotonicity of `signlessLapSpectralRadius`:
on `Fin 2 ⊕ Fin 2`, `K₂ ⊕g ⊥₂ < K₂ ⊕g K₂` while both have signless Laplacian spectral radius `2`.
-/
theorem exists_lt_signlessLapSpectralRadius_eq_of_not_connected :
    ∃ (H G : SimpleGraph (Fin 2 ⊕ Fin 2)) (dH : DecidableRel H.Adj) (dG : DecidableRel G.Adj),
      H < G ∧ @signlessLapSpectralRadius _ _ H dH = @signlessLapSpectralRadius _ _ G dG := by
  refine ⟨(⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2)),
    (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)), inferInstance, inferInstance, ?_, ?_⟩
  · refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · rintro (a | a) (b | b) hab
      · exact hab
      · simp at hab
      · simp at hab
      · simp at hab
    · have hadj : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).Adj
          (.inr 0) (.inr 1) := by
        simp
      rw [← heq] at hadj
      simp at hadj
  · have hH : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))).signlessLapSpectralRadius =
        2 := by
      rw [signlessLapSpectralRadius_sum_top_bot, Fintype.card_fin]
      norm_num
    have hG : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).signlessLapSpectralRadius =
        2 := by
      rw [signlessLapSpectralRadius_sum, signlessLapSpectralRadius_top, Fintype.card_fin]
      norm_num
    exact hH.trans hG.symm

end Witnesses

end SimpleGraph
