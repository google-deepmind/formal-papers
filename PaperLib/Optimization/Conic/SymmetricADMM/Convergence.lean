/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.SymmetricADMM.Basic

/-!
# Symmetric Two-Step Conic ADMM: Lyapunov Contraction, Global Convergence, and Witnesses

This module establishes the Lyapunov contraction identity, asymptotic regularity, global
convergence for all dual step lengths `γ ∈ (0, 2)`, and concrete `EuclideanSpace ℝ (Fin 2)`
non-vacuity and sharpness witnesses for symmetric two-step conic ADMM (`ProperCone.symAdmmIter`):

1. **Exact Lyapunov contraction and global convergence for `γ ∈ (0, 2)`**:
   scaled Lyapunov energy `ProperCone.symAdmmLyapunov`, exact one-step energy identity
   `ProperCone.symAdmmLyapunov_step_eq`, antitonicity `ProperCone.antitone_symAdmmLyapunov_iter`,
   residual summability, asymptotic regularity in complete `X` and finite-dimensional `Y`,
   uniform boundedness `ProperCone.bounded_symAdmmIter`, cluster-point convergence
   `ProperCone.tendsto_symAdmmIter_of_subseq`, finite-dimensional global convergence
   `ProperCone.tendsto_symAdmmIter`, and Slater strong-duality corollary
   `ProperCone.tendsto_symAdmmIter_of_slater`.
2. **Non-vacuity and step-length sharpness witnesses**:
   `ProperCone.exists_symAdmm_extended_gamma_witness_fin2` (`γ = 7 / 4 ∈ ((1 + √5) / 2, 2)`
   with `yHat¹ ≠ y¹`), `ProperCone.exists_symAdmm_divergent_gamma_two_fin2` (perpetual 2-cycle
   oscillation at `γ = 2`), `ProperCone.exists_not_isConicAdmmKKT_fin2`, and
   `ProperCone.exists_not_isSPD_comp_adjoint_fin2`.

## Main declarations

* `ProperCone.symAdmmLyapunov`, `ProperCone.symAdmmLyapunov_step_eq`,
  `ProperCone.symAdmmLyapunov_step_le`, `ProperCone.antitone_symAdmmLyapunov_iter`,
  `ProperCone.sum_symAdmmIter_residuals_le`, `ProperCone.summable_symAdmmIter_dual_residual_sq`,
  `ProperCone.summable_symAdmmIter_proj_S_diff_sq`,
  `ProperCone.tendsto_symAdmmIter_dual_residual_zero`,
  `ProperCone.tendsto_symAdmmIter_X_diff_zero`,
  `ProperCone.tendsto_symAdmmIter_yHat_sub_y_zero`,
  `ProperCone.tendsto_symAdmmIter_S_diff_zero`, `ProperCone.tendsto_symAdmmIter_y_diff_zero`,
  `ProperCone.tendsto_symAdmmIter_shadowX_sub_X_zero`,
  `ProperCone.tendsto_symAdmmIter_proj_X_sub_X_zero`, `ProperCone.bounded_symAdmmIter`,
  `ProperCone.isConicAdmmKKT_of_subseq`, `ProperCone.tendsto_symAdmmIter_of_subseq`,
  `ProperCone.tendsto_symAdmmIter`, `ProperCone.tendsto_symAdmmIter_of_slater`.
* `ProperCone.exists_symAdmm_extended_gamma_witness_fin2`,
  `ProperCone.exists_symAdmm_divergent_gamma_two_fin2`,
  `ProperCone.exists_not_isConicAdmmKKT_fin2`,
  `ProperCone.exists_not_isSPD_comp_adjoint_fin2`.

## References

* Heng Yang, Ling Liang, Luca Carlone, Kim-Chuan Toh, *An inexact projected gradient method with
  rounding and lifting by nonlinear programming for solving rank-one semidefinite relaxation of
  polynomial optimization*, arXiv:2105.14033 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace ProperCone

/-! ### Exact Lyapunov contraction and global convergence for `γ ∈ (0, 2)` -/

section LyapunovAndRegularity

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Scaled symmetric ADMM Lyapunov energy:
`Φ(x, S) = (γ * σ)⁻¹ ‖x - xStar‖² + σ ‖rangeAdjointProj A (S - SStar)‖²`. -/
@[expose]
def symAdmmLyapunov (A : X →L[ℝ] Y) (σ γ : ℝ) (xStar SStar x S : X) : ℝ :=
  (γ * σ)⁻¹ * ‖x - xStar‖ ^ 2 + σ * ‖rangeAdjointProj A (S - SStar)‖ ^ 2

/-- Definitional formula for `ProperCone.symAdmmLyapunov`. -/
theorem symAdmmLyapunov_def (A : X →L[ℝ] Y) (σ γ : ℝ) (xStar SStar x S : X) :
    symAdmmLyapunov A σ γ xStar SStar x S =
      (γ * σ)⁻¹ * ‖x - xStar‖ ^ 2 + σ * ‖rangeAdjointProj A (S - SStar)‖ ^ 2 := rfl

/-- Evaluation formula for `ProperCone.symAdmmLyapunov`. -/
theorem symAdmmLyapunov_apply (A : X →L[ℝ] Y) (σ γ : ℝ) (xStar SStar x S : X) :
    symAdmmLyapunov A σ γ xStar SStar x S =
      (γ * σ)⁻¹ * ‖x - xStar‖ ^ 2 + σ * ‖rangeAdjointProj A (S - SStar)‖ ^ 2 := rfl

/-- Nonnegativity of `ProperCone.symAdmmLyapunov` for `0 ≤ σ` and `0 ≤ γ`. -/
theorem symAdmmLyapunov_nonneg (A : X →L[ℝ] Y) {σ γ : ℝ} (hσ : 0 ≤ σ) (hγ : 0 ≤ γ)
    (xStar SStar x S : X) : 0 ≤ symAdmmLyapunov A σ γ xStar SStar x S := by
  rw [symAdmmLyapunov_def]; have h1 : 0 ≤ (γ * σ)⁻¹ := inv_nonneg.mpr (mul_nonneg hγ hσ)
  positivity

/-- **Exact one-step Lyapunov energy identity** for symmetric conic ADMM. -/
theorem symAdmmLyapunov_step_eq {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    {xStar : X} {yStar : Y} {SStar : X} (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar)
    (s : X × Y × X) :
    let s' := K.symAdmmStep A b c σ γ s
    let yHat := symAdmmStepY A b c σ s.1 s.2.2
    let xHat := K.symAdmmShadowX A c σ s.1 yHat
    let r := s'.2.2 + A.adjoint s'.2.1 - c
    symAdmmLyapunov A σ γ xStar SStar s'.1 s'.2.2 + (2 - γ) * σ * ‖r‖ ^ 2 +
        σ * ‖rangeAdjointProj A (s'.2.2 - s.2.2)‖ ^ 2 +
        2 * (inner ℝ xHat SStar + inner ℝ xStar s'.2.2) =
      symAdmmLyapunov A σ γ xStar SStar s.1 s.2.2 := by
  rcases s with ⟨x, y, S⟩
  rw [isConicAdmmKKT_iff] at hkkt
  rcases hkkt with ⟨_, hAx, _, hAdStar, hcompStar⟩
  set yHat := symAdmmStepY A b c σ x S; set SNext := K.symAdmmStepS A c σ x yHat
  set yNext := symAdmmStepY A b c σ x SNext; set xNext := symAdmmStepX A c σ γ x yNext SNext
  set xHat := K.symAdmmShadowX A c σ x yHat; set P := rangeAdjointProj A
  set r := SNext + A.adjoint yNext - c; set xTilde := x + σ • r
  have hP_diff : A.adjoint (yNext - yHat) = -P (SNext - S) := by
    have hyd : yNext - yHat = Optimization.spdInv (A.comp A.adjoint) (-A (SNext - S)) := by
      dsimp [yNext, yHat]; rw [symAdmmStepY_def, symAdmmStepY_def, ← map_sub]; congr 1
      simp only [map_sub, map_add]; abel
    rw [hyd, map_neg, map_neg, rangeAdjointProj_apply]
  have hxTilde_sub_xHat : xTilde - xHat = -(σ • P (SNext - S)) := by
    have hxH := K.symAdmmShadowX_eq A c hσ.ne' x yHat; change xHat = _ at hxH
    dsimp [xTilde, r]; rw [hxH]
    have hsub : (x + σ • (SNext + A.adjoint yNext - c)) -
        (x + σ • (A.adjoint yHat + K.symAdmmStepS A c σ x yHat - c)) =
        σ • A.adjoint (yNext - yHat) := by
      change x + σ • (SNext + A.adjoint yNext - c) - (x + σ • (A.adjoint yHat + SNext - c)) = _
      rw [add_sub_add_left_eq_sub, ← smul_sub σ, map_sub]; congr 1; abel
    rw [hsub, hP_diff, smul_neg]
  have hAxTilde : A (xTilde - xStar) = 0 := by
    rw [map_sub, hAx]; dsimp [xTilde, r]
    rw [add_comm SNext (A.adjoint yNext), apply_add_smul_symAdmmStepY hsurj b c hσ.ne' x SNext,
      sub_self]
  have hinner_Tilde : inner ℝ (xTilde - xStar) r =
      inner ℝ (xHat - xStar) (SNext - SStar) - σ * inner ℝ (P (SNext - S)) (SNext - SStar) := by
    have hr_split : r = A.adjoint (yNext - yStar) + (SNext - SStar) := by
      dsimp [r]; rw [map_sub, ← hAdStar]; abel
    have hsplit_x : xTilde - xStar = (xHat - xStar) - σ • P (SNext - S) := by
      calc xTilde - xStar = (xTilde - xHat) + (xHat - xStar) := by abel
        _ = (xHat - xStar) - σ • P (SNext - S) := by rw [hxTilde_sub_xHat]; abel
    rw [hr_split, inner_add_right, A.adjoint_inner_right, hAxTilde, inner_zero_left, zero_add,
      hsplit_x, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  have hinner_Hat : inner ℝ (xHat - xStar) (SNext - SStar) =
      -(inner ℝ xHat SStar + inner ℝ xStar SNext) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      K.inner_symAdmmShadowX_symAdmmStepS A c σ x yHat, hcompStar]; ring
  have hP_sym : inner ℝ (P (SNext - S)) (SNext - SStar) =
      inner ℝ (P (SNext - S)) (P (SNext - SStar)) := by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_rangeAdjointProj hsurj)
    calc inner ℝ (P (SNext - S)) (SNext - SStar)
        = inner ℝ (P (P (SNext - S))) (SNext - SStar) := by rw [rangeAdjointProj_idem hsurj]
      _ = inner ℝ (P (SNext - S)) (P (SNext - SStar)) := hsym _ _
  have hP_id : 2 * inner ℝ (P (SNext - S)) (P (SNext - SStar)) =
      ‖P (SNext - SStar)‖ ^ 2 - ‖P (S - SStar)‖ ^ 2 + ‖P (SNext - S)‖ ^ 2 := by
    have hsub : P (S - SStar) = P (SNext - SStar) - P (SNext - S) := by
      rw [← map_sub]; congr 1; abel
    rw [hsub, norm_sub_sq_real, real_inner_comm (P (SNext - SStar)) (P (SNext - S))]; ring
  have hdx : (γ * σ)⁻¹ * ‖xNext - xStar‖ ^ 2 - (γ * σ)⁻¹ * ‖x - xStar‖ ^ 2 =
      2 * inner ℝ (xTilde - xStar) r - (2 - γ) * σ * ‖r‖ ^ 2 := by
    have hx_eq : xNext - xStar = (x - xStar) + (γ * σ) • r := by
      dsimp only [xNext]; rw [symAdmmStepX_apply]; dsimp only [r]; abel
    have hx_tilde : x - xStar = (xTilde - xStar) - σ • r := by dsimp [xTilde]; abel
    have h_xr : inner ℝ (x - xStar) r = inner ℝ (xTilde - xStar) r - σ * ‖r‖ ^ 2 := by
      rw [hx_tilde, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
    have hx_norm : ‖xNext - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 + 2 * (γ * σ) * inner ℝ (xTilde - xStar) r +
          (γ ^ 2 - 2 * γ) * σ ^ 2 * ‖r‖ ^ 2 := by
      rw [hx_eq, norm_add_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (mul_pos hγ hσ).le, h_xr]; ring
    rw [hx_norm]; field_simp [(mul_pos hγ hσ).ne', hσ.ne', hγ.ne']; ring
  dsimp only
  rw [symAdmmStep_apply]; dsimp only
  rw [symAdmmLyapunov_def, symAdmmLyapunov_def]
  change (γ * σ)⁻¹ * ‖xNext - xStar‖ ^ 2 + σ * ‖P (SNext - SStar)‖ ^ 2 +
      (2 - γ) * σ * ‖r‖ ^ 2 + σ * ‖P (SNext - S)‖ ^ 2 +
      2 * (inner ℝ xHat SStar + inner ℝ xStar SNext) =
    (γ * σ)⁻¹ * ‖x - xStar‖ ^ 2 + σ * ‖P (S - SStar)‖ ^ 2
  have h3 : 2 * (-(inner ℝ xHat SStar + inner ℝ xStar SNext) -
      σ * inner ℝ (P (SNext - S)) (P (SNext - SStar))) =
      -2 * (inner ℝ xHat SStar + inner ℝ xStar SNext) -
        σ * (2 * inner ℝ (P (SNext - S)) (P (SNext - SStar))) := by ring
  have h4 : σ * (‖P (SNext - SStar)‖ ^ 2 - ‖P (S - SStar)‖ ^ 2 + ‖P (SNext - S)‖ ^ 2) =
      σ * ‖P (SNext - SStar)‖ ^ 2 - σ * ‖P (S - SStar)‖ ^ 2 + σ * ‖P (SNext - S)‖ ^ 2 := by ring
  rw [hinner_Tilde, hinner_Hat, hP_sym, h3, hP_id, h4] at hdx; linarith

/-- One-step Lyapunov descent inequality for symmetric conic ADMM. -/
theorem symAdmmLyapunov_step_le {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    {xStar : X} {yStar : Y} {SStar : X} (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar)
    (s : X × Y × X) :
    let s' := K.symAdmmStep A b c σ γ s
    let r := s'.2.2 + A.adjoint s'.2.1 - c
    symAdmmLyapunov A σ γ xStar SStar s'.1 s'.2.2 + (2 - γ) * σ * ‖r‖ ^ 2 +
        σ * ‖rangeAdjointProj A (s'.2.2 - s.2.2)‖ ^ 2 ≤
      symAdmmLyapunov A σ γ xStar SStar s.1 s.2.2 := by
  have heq := K.symAdmmLyapunov_step_eq hsurj b c hσ hγ hkkt s
  rw [isConicAdmmKKT_iff] at hkkt
  have h1 : 0 ≤ inner ℝ (K.symAdmmShadowX A c σ s.1 (symAdmmStepY A b c σ s.1 s.2.2)) SStar :=
    hkkt.2.2.1 (K.symAdmmShadowX_mem A c σ s.1 _)
  have h2 : 0 ≤ inner ℝ xStar (K.symAdmmStep A b c σ γ s).2.2 := by
    rw [symAdmmStep_apply]; exact (K.symAdmmStepS_mem_innerDual A c hσ.le s.1 _) hkkt.1
  dsimp only at heq ⊢; linarith

/-- Antitonicity of the Lyapunov energy along `symAdmmIter` for `0 < σ` and `γ ∈ (0, 2)`. -/
theorem antitone_symAdmmLyapunov_iter {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    Antitone fun k : ℕ ↦
      symAdmmLyapunov A σ γ xStar SStar
        (K.symAdmmIter A b c σ γ s₀ k).1 (K.symAdmmIter A b c σ γ s₀ k).2.2 := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := K.symAdmmLyapunov_step_le hsurj b c hσ hγ₀ hkkt (K.symAdmmIter A b c σ γ s₀ k)
  rw [← symAdmmIter_succ] at hstep
  have h2γ : 0 ≤ 2 - γ := sub_nonneg.mpr hγ₂.le
  have hr : 0 ≤ (2 - γ) * σ * ‖(K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 +
      A.adjoint (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1 - c‖ ^ 2 := by positivity
  have hS : 0 ≤ σ * ‖rangeAdjointProj A ((K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 -
      (K.symAdmmIter A b c σ γ s₀ k).2.2)‖ ^ 2 := by positivity
  linarith

/-- Finite partial sum bound for squared dual residuals and projected `S`-differences. -/
theorem sum_symAdmmIter_residuals_le {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    {xStar : X} {yStar : Y} {SStar : X} (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar)
    (s₀ : X × Y × X) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        ((2 - γ) * σ * ‖(K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 +
            A.adjoint (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1 - c‖ ^ 2 +
          σ * ‖rangeAdjointProj A ((K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 -
            (K.symAdmmIter A b c σ γ s₀ k).2.2)‖ ^ 2) ≤
      symAdmmLyapunov A σ γ xStar SStar s₀.1 s₀.2.2 := by
  let V : ℕ → ℝ := fun k ↦
    symAdmmLyapunov A σ γ xStar SStar
      (K.symAdmmIter A b c σ γ s₀ k).1 (K.symAdmmIter A b c σ γ s₀ k).2.2
  have hterm : ∀ k : ℕ, (2 - γ) * σ * ‖(K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 +
          A.adjoint (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1 - c‖ ^ 2 +
        σ * ‖rangeAdjointProj A ((K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 -
          (K.symAdmmIter A b c σ γ s₀ k).2.2)‖ ^ 2 ≤ V k - V (k + 1) := fun k ↦ by
    have hstep := K.symAdmmLyapunov_step_le hsurj b c hσ hγ₀ hkkt (K.symAdmmIter A b c σ γ s₀ k)
    dsimp only at hstep; dsimp only [V]; rw [symAdmmIter_succ]; linarith
  have hsum : ∑ k ∈ Finset.range N, ((2 - γ) * σ * ‖(K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 +
          A.adjoint (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1 - c‖ ^ 2 +
        σ * ‖rangeAdjointProj A ((K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 -
          (K.symAdmmIter A b c σ γ s₀ k).2.2)‖ ^ 2) ≤ V 0 - V N :=
    (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (Finset.sum_range_sub' V N)
  have hVN : 0 ≤ V N := symAdmmLyapunov_nonneg A hσ.le hγ₀.le _ _ _ _
  have hV0 : V 0 = symAdmmLyapunov A σ γ xStar SStar s₀.1 s₀.2.2 := by
    dsimp only [V]; rw [symAdmmIter_zero]
  exact hsum.trans (by linarith)

/-- Summability of squared dual residuals `‖S^{k+1} + A* y^{k+1} - c‖²` for `γ ∈ (0, 2)`. -/
theorem summable_symAdmmIter_dual_residual_sq {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    Summable fun k : ℕ ↦ ‖(K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 +
      A.adjoint (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1 - c‖ ^ 2 := by
  have hc : 0 < (2 - γ) * σ := mul_pos (sub_pos.mpr hγ₂) hσ
  have hsum : Summable fun k : ℕ ↦ (2 - γ) * σ * ‖(K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 +
      A.adjoint (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1 - c‖ ^ 2 := by
    refine summable_of_sum_range_le (c := symAdmmLyapunov A σ γ xStar SStar s₀.1 s₀.2.2)
        (fun _ ↦ by positivity) fun N ↦ (Finset.sum_le_sum fun k _ ↦ ?_).trans
      (K.sum_symAdmmIter_residuals_le hsurj b c hσ hγ₀ hkkt s₀ N)
    have hnn : 0 ≤ σ * ‖rangeAdjointProj A ((K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 -
        (K.symAdmmIter A b c σ γ s₀ k).2.2)‖ ^ 2 := by positivity
    linarith
  refine (hsum.mul_left ((2 - γ) * σ)⁻¹).congr fun k ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Summability of `‖rangeAdjointProj A (S^{k+1} - S^k)‖²` for `γ ∈ (0, 2)`. -/
theorem summable_symAdmmIter_proj_S_diff_sq {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    Summable fun k : ℕ ↦ ‖rangeAdjointProj A ((K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 -
      (K.symAdmmIter A b c σ γ s₀ k).2.2)‖ ^ 2 := by
  have h2γ : 0 ≤ 2 - γ := sub_nonneg.mpr hγ₂.le
  have hsum : Summable fun k : ℕ ↦ σ * ‖rangeAdjointProj A
      ((K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 - (K.symAdmmIter A b c σ γ s₀ k).2.2)‖ ^ 2 := by
    refine summable_of_sum_range_le (c := symAdmmLyapunov A σ γ xStar SStar s₀.1 s₀.2.2)
        (fun _ ↦ by positivity) fun N ↦ (Finset.sum_le_sum fun k _ ↦ ?_).trans
      (K.sum_symAdmmIter_residuals_le hsurj b c hσ hγ₀ hkkt s₀ N)
    have hnn : 0 ≤ (2 - γ) * σ * ‖(K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 +
        A.adjoint (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1 - c‖ ^ 2 := by positivity
    linarith
  refine (hsum.mul_left σ⁻¹).congr fun k ↦ ?_; rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]

private lemma tendsto_zero_of_summable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} (hu : Summable fun k ↦ ‖u k‖ ^ 2) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hu.tendsto_atTop_zero

/-- Asymptotic dual feasibility `S^{k+1} + A* y^{k+1} - c → 0` for `γ ∈ (0, 2)`. -/
theorem tendsto_symAdmmIter_dual_residual_zero {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    Tendsto (fun k : ℕ ↦ (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 +
      A.adjoint (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1 - c) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq
    (K.summable_symAdmmIter_dual_residual_sq hsurj b c hσ hγ₀ hγ₂ hkkt s₀)

/-- Asymptotic regularity of the multiplier steps `X^{k+1} - X^k → 0` for `γ ∈ (0, 2)`. -/
theorem tendsto_symAdmmIter_X_diff_zero {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    Tendsto (fun k : ℕ ↦ (K.symAdmmIter A b c σ γ s₀ (k + 1)).1 -
      (K.symAdmmIter A b c σ γ s₀ k).1) atTop (𝓝 0) := by
  have hsmul := (K.tendsto_symAdmmIter_dual_residual_zero hsurj b c hσ hγ₀ hγ₂ hkkt s₀).const_smul
    (γ * σ)
  rw [smul_zero] at hsmul
  exact hsmul.congr fun k ↦ by rw [symAdmmIter_succ, symAdmmStep_apply, symAdmmStepX_apply,
    add_sub_cancel_left]

/-- Asymptotic convergence `yHat^{k+1} - y^{k+1} → 0` for `γ ∈ (0, 2)`. -/
theorem tendsto_symAdmmIter_yHat_sub_y_zero {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    Tendsto (fun k : ℕ ↦ K.symAdmmYHatIter A b c σ γ s₀ k -
      (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1) atTop (𝓝 0) := by
  have hP_zero := tendsto_zero_of_summable_norm_sq
    (K.summable_symAdmmIter_proj_S_diff_sq hsurj b c hσ hγ₀ hγ₂ hkkt s₀)
  obtain ⟨κ, hκ, hcoerc⟩ := exists_pos_mul_norm_le_norm_adjoint_of_surjective hsurj
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hP_bd : Tendsto (fun k : ℕ ↦ κ⁻¹ * ‖rangeAdjointProj A
      ((K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 -
        (K.symAdmmIter A b c σ γ s₀ k).2.2)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hP_zero).const_mul κ⁻¹
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hP_bd
  have hAdj : A.adjoint (K.symAdmmYHatIter A b c σ γ s₀ k -
      (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1) = rangeAdjointProj A
      ((K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 - (K.symAdmmIter A b c σ γ s₀ k).2.2) := by
    rw [symAdmmYHatIter_apply, symAdmmIter_succ, symAdmmStep_apply]; dsimp only
    simp_rw [symAdmmStepY_def]; rw [← map_sub]
    set Xk := (K.symAdmmIter A b c σ γ s₀ k).1; set Sk := (K.symAdmmIter A b c σ γ s₀ k).2.2
    set S1 := K.symAdmmStepS A c σ Xk (Optimization.spdInv (A.comp A.adjoint)
      (σ⁻¹ • b - A (σ⁻¹ • Xk + Sk - c)))
    have hdiff : (σ⁻¹ • b - A (σ⁻¹ • Xk + Sk - c)) - (σ⁻¹ • b - A (σ⁻¹ • Xk + S1 - c)) =
        A (S1 - Sk) := by simp only [map_sub, map_add]; abel
    rw [hdiff, rangeAdjointProj_apply]
  exact (le_inv_mul_iff₀ hκ).mpr (by rw [← hAdj]; exact hcoerc _)

/-- Asymptotic regularity `S^{k+2} - S^{k+1} → 0` for `γ ∈ (0, 2)`. -/
theorem tendsto_symAdmmIter_S_diff_zero {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    Tendsto (fun k : ℕ ↦ (K.symAdmmIter A b c σ γ s₀ (k + 2)).2.2 -
      (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2) atTop (𝓝 0) := by
  have hkkt' := isConicAdmmKKT_iff.mp hkkt
  let S : ℕ → X := fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).2.2
  let y : ℕ → Y := fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).2.1
  let r : ℕ → X := fun k ↦ S k + A.adjoint (y k) - c
  let P : X →L[ℝ] X := rangeAdjointProj A
  have hr := K.tendsto_symAdmmIter_dual_residual_zero hsurj b c hσ hγ₀ hγ₂ hkkt s₀
  have hP_diff : Tendsto (fun k ↦ P (S (k + 2) - S (k + 1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_zero_of_summable_norm_sq
      (K.summable_symAdmmIter_proj_S_diff_sq hsurj b c hσ hγ₀ hγ₂ hkkt s₀))
  have hI_P : ∀ m : ℕ, (S m - SStar) - P (S m - SStar) = r m - P (r m) := fun m ↦ by
    have hsplit : S m - SStar = r m - A.adjoint (y m - yStar) := by
      dsimp [r]; rw [map_sub, ← hkkt'.2.2.2.1]; abel
    rw [hsplit, map_sub P, rangeAdjointProj_adjoint hsurj]; abel
  have hr_comp : Tendsto (fun k ↦ (r (k + 2) - P (r (k + 2))) - (r (k + 1) - P (r (k + 1))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ r (k + 1) - P (r (k + 1))) atTop (𝓝 0) := by
      simpa only [sub_zero, map_zero, Function.comp_def] using
        hr.sub (P.continuous.continuousAt.tendsto.comp hr)
    simpa only [sub_zero] using ((tendsto_add_atTop_iff_nat 1).mpr h1).sub h1
  have hdecomp : (fun k : ℕ ↦ S (k + 2) - S (k + 1)) = fun k ↦ P (S (k + 2) - S (k + 1)) +
      ((r (k + 2) - P (r (k + 2))) - (r (k + 1) - P (r (k + 1)))) := by
    ext k
    have hsub : P (S (k + 2) - S (k + 1)) = P (S (k + 2) - SStar) - P (S (k + 1) - SStar) := by
      rw [← map_sub]; congr 1; abel
    rw [← hI_P (k + 2), ← hI_P (k + 1), hsub]; abel
  rw [hdecomp]; simpa only [add_zero] using hP_diff.add hr_comp

/-- Asymptotic regularity `y^{k+2} - y^{k+1} → 0` for `γ ∈ (0, 2)`. -/
theorem tendsto_symAdmmIter_y_diff_zero {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    Tendsto (fun k : ℕ ↦ (K.symAdmmIter A b c σ γ s₀ (k + 2)).2.1 -
      (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1) atTop (𝓝 0) := by
  let S : ℕ → X := fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).2.2
  let y : ℕ → Y := fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).2.1
  let r : ℕ → X := fun k ↦ S k + A.adjoint (y k) - c
  have hr1 := K.tendsto_symAdmmIter_dual_residual_zero hsurj b c hσ hγ₀ hγ₂ hkkt s₀
  have hS_diff := K.tendsto_symAdmmIter_S_diff_zero hsurj b c hσ hγ₀ hγ₂ hkkt s₀
  have hAdj_zero : Tendsto (fun k ↦ A.adjoint (y (k + 2) - y (k + 1))) atTop (𝓝 0) := by
    have hfun : (fun k ↦ A.adjoint (y (k + 2) - y (k + 1))) =
        fun k ↦ (r (k + 2) - r (k + 1)) - (S (k + 2) - S (k + 1)) := by
      ext k; rw [map_sub]; dsimp [r]; abel
    rw [hfun]
    simpa only [sub_zero] using (((tendsto_add_atTop_iff_nat 1).mpr hr1).sub hr1).sub hS_diff
  obtain ⟨κ, hκ, hcoerc⟩ := exists_pos_mul_norm_le_norm_adjoint_of_surjective hsurj
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hAdj_zero).const_mul κ⁻¹)
  exact (le_inv_mul_iff₀ hκ).mpr (hcoerc (y (k + 2) - y (k + 1)))

/-- Asymptotic convergence of the Moreau primal shadow `xHat^{k+1} - X^k → 0` for `γ ∈ (0, 2)`. -/
theorem tendsto_symAdmmIter_shadowX_sub_X_zero {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    Tendsto (fun k : ℕ ↦ K.symAdmmShadowXIter A b c σ γ s₀ k -
      (K.symAdmmIter A b c σ γ s₀ k).1) atTop (𝓝 0) := by
  have hr := K.tendsto_symAdmmIter_dual_residual_zero hsurj b c hσ hγ₀ hγ₂ hkkt s₀
  have hy := K.tendsto_symAdmmIter_yHat_sub_y_zero hsurj b c hσ hγ₀ hγ₂ hkkt s₀
  have hAdj : Tendsto (fun k ↦ A.adjoint (K.symAdmmYHatIter A b c σ γ s₀ k -
      (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using A.adjoint.continuous.continuousAt.tendsto.comp hy
  have hsum : Tendsto (fun k ↦ σ • ((K.symAdmmIter A b c σ γ s₀ (k + 1)).2.2 +
      A.adjoint (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1 - c + A.adjoint
        (K.symAdmmYHatIter A b c σ γ s₀ k - (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1)))
      atTop (𝓝 0) := by simpa only [add_zero, smul_zero] using (hr.add hAdj).const_smul σ
  refine hsum.congr fun k ↦ ?_
  rw [symAdmmShadowXIter_apply, K.symAdmmShadowX_eq A c hσ.ne', symAdmmIter_succ, symAdmmStep_apply]
  dsimp only; rw [map_sub, symAdmmYHatIter_apply, add_sub_cancel_left]; congr 1; abel

/-- Asymptotic cone feasibility `K.proj (X^k) - X^k → 0` for `γ ∈ (0, 2)`. -/
theorem tendsto_symAdmmIter_proj_X_sub_X_zero {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    Tendsto (fun k : ℕ ↦ K.proj (K.symAdmmIter A b c σ γ s₀ k).1 -
      (K.symAdmmIter A b c σ γ s₀ k).1) atTop (𝓝 0) := by
  have hsh := K.tendsto_symAdmmIter_shadowX_sub_X_zero hsurj b c hσ hγ₀ hγ₂ hkkt s₀
  rw [tendsto_zero_iff_norm_tendsto_zero] at hsh ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsh
  have hinf := K.norm_sub_proj_eq_iInf (K.symAdmmIter A b c σ γ s₀ k).1
  have hbdd : BddBelow (Set.range fun w : ↥(K : Set X) ↦
      ‖(K.symAdmmIter A b c σ γ s₀ k).1 - w.val‖) := ⟨0, fun _ ⟨_, hw⟩ ↦ hw ▸ norm_nonneg _⟩
  have hle := hinf ▸ ciInf_le hbdd
    ⟨K.symAdmmShadowXIter A b c σ γ s₀ k, K.symAdmmShadowX_mem A c σ _ _⟩
  rwa [norm_sub_rev, norm_sub_rev (K.symAdmmIter A b c σ γ s₀ k).1] at hle

/-- Uniform boundedness of `symAdmmIter` in `X × Y × X` for `γ ∈ (0, 2)`. -/
theorem bounded_symAdmmIter {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X) :
    ∃ R : ℝ, ∀ k : ℕ, K.symAdmmIter A b c σ γ s₀ k ∈ Metric.closedBall (0 : X × Y × X) R := by
  have hkkt' := isConicAdmmKKT_iff.mp hkkt
  let Xk : ℕ → X := fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).1
  let yk : ℕ → Y := fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).2.1
  let Sk : ℕ → X := fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).2.2
  let rk : ℕ → X := fun k ↦ Sk k + A.adjoint (yk k) - c
  let Φ₀ : ℝ := symAdmmLyapunov A σ γ xStar SStar s₀.1 s₀.2.2
  have hΦ₀ : 0 ≤ Φ₀ := symAdmmLyapunov_nonneg A hσ.le hγ₀.le _ _ _ _
  have hV_le : ∀ k : ℕ, symAdmmLyapunov A σ γ xStar SStar (Xk k) (Sk k) ≤ Φ₀ := fun k ↦ by
    have ha := K.antitone_symAdmmLyapunov_iter hsurj b c hσ hγ₀ hγ₂ hkkt s₀ (Nat.zero_le k)
    dsimp only at ha; rw [symAdmmIter_zero] at ha; exact ha
  let Rx : ℝ := ‖xStar‖ + Real.sqrt (γ * σ * Φ₀)
  have hx_bd : ∀ k : ℕ, ‖Xk k‖ ≤ Rx := fun k ↦ by
    have h1 : (γ * σ)⁻¹ * ‖Xk k - xStar‖ ^ 2 ≤ Φ₀ := by
      have hV := hV_le k; rw [symAdmmLyapunov_def] at hV
      have hnn : 0 ≤ σ * ‖rangeAdjointProj A (Sk k - SStar)‖ ^ 2 := by positivity
      linarith
    have h3 := Real.le_sqrt_of_sq_le ((inv_mul_le_iff₀ (mul_pos hγ₀ hσ)).mp h1)
    calc ‖Xk k‖ = ‖(Xk k - xStar) + xStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖Xk k - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ ≤ Rx := by dsimp [Rx]; linarith
  have hr_bd : ∀ k : ℕ, ‖rk (k + 1)‖ ≤ Real.sqrt (Φ₀ / ((2 - γ) * σ)) := fun k ↦ by
    have hsum := K.sum_symAdmmIter_residuals_le hsurj b c hσ hγ₀ hkkt s₀ (k + 1)
    have h2γ : 0 ≤ 2 - γ := sub_nonneg.mpr hγ₂.le
    have hterm : (2 - γ) * σ * ‖rk (k + 1)‖ ^ 2 ≤ ∑ j ∈ Finset.range (k + 1),
        ((2 - γ) * σ * ‖rk (j + 1)‖ ^ 2 + σ * ‖rangeAdjointProj A (Sk (j + 1) - Sk j)‖ ^ 2) := by
      refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      exact le_add_of_nonneg_right (mul_nonneg hσ.le (sq_nonneg _))
    exact Real.le_sqrt_of_sq_le
      ((le_div_iff₀' (mul_pos (sub_pos.mpr hγ₂) hσ)).mpr (hterm.trans hsum))
  let RS_succ : ℝ := ‖SStar‖ + Real.sqrt (σ⁻¹ * Φ₀ + Φ₀ / ((2 - γ) * σ))
  let RS : ℝ := max ‖s₀.2.2‖ RS_succ
  have hS_succ_bd : ∀ k : ℕ, ‖Sk (k + 1) - SStar‖ ≤
      Real.sqrt (σ⁻¹ * Φ₀ + Φ₀ / ((2 - γ) * σ)) := fun k ↦ by
    let P := rangeAdjointProj A
    have hP_bd : ‖P (Sk (k + 1) - SStar)‖ ^ 2 ≤ σ⁻¹ * Φ₀ := by
      have hV := hV_le (k + 1); rw [symAdmmLyapunov_def] at hV
      have hnn : 0 ≤ (γ * σ)⁻¹ * ‖Xk (k + 1) - xStar‖ ^ 2 := by positivity
      exact (le_inv_mul_iff₀ hσ).mpr (by dsimp only [P]; linarith)
    have hI_P : (Sk (k + 1) - SStar) - P (Sk (k + 1) - SStar) = rk (k + 1) - P (rk (k + 1)) := by
      have hsplit : Sk (k + 1) - SStar = rk (k + 1) - A.adjoint (yk (k + 1) - yStar) := by
        dsimp [rk]; rw [map_sub, ← hkkt'.2.2.2.1]; abel
      rw [hsplit, map_sub P, show P (A.adjoint (yk (k + 1) - yStar)) =
        A.adjoint (yk (k + 1) - yStar) from rangeAdjointProj_adjoint hsurj _]; abel
    have hI_bd : ‖(Sk (k + 1) - SStar) - P (Sk (k + 1) - SStar)‖ ^ 2 ≤ Φ₀ / ((2 - γ) * σ) := by
      rw [hI_P]
      have hsq : ‖rk (k + 1)‖ ^ 2 ≤ Φ₀ / ((2 - γ) * σ) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hr_bd k) 2
        rwa [Real.sq_sqrt (div_nonneg hΦ₀ (mul_pos (sub_pos.mpr hγ₂) hσ).le)] at h1
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_rangeAdjointProj_le hsurj _) 2).trans hsq
    have hpyth := norm_sq_eq_norm_rangeAdjointProj_sq_add hsurj (Sk (k + 1) - SStar)
    exact Real.le_sqrt_of_sq_le (by dsimp only [P] at hP_bd hI_bd; linarith [hpyth, hP_bd, hI_bd])
  have hS_bd : ∀ k : ℕ, ‖Sk k‖ ≤ RS := fun k ↦ by
    cases k with
    | zero => dsimp only [Sk]; rw [symAdmmIter_zero]; exact le_max_left _ _
    | succ k =>
      calc ‖Sk (k + 1)‖ = ‖(Sk (k + 1) - SStar) + SStar‖ := by rw [sub_add_cancel]
        _ ≤ ‖Sk (k + 1) - SStar‖ + ‖SStar‖ := norm_add_le _ _
        _ ≤ RS_succ := by dsimp only [RS_succ]; linarith [hS_succ_bd k]
        _ ≤ RS := le_max_right _ _
  obtain ⟨κ, hκ, hcoerc⟩ := exists_pos_mul_norm_le_norm_adjoint_of_surjective hsurj
  let Ry_succ : ℝ := ‖yStar‖ + κ⁻¹ * (Real.sqrt (Φ₀ / ((2 - γ) * σ)) +
      Real.sqrt (σ⁻¹ * Φ₀ + Φ₀ / ((2 - γ) * σ)))
  let Ry : ℝ := max ‖s₀.2.1‖ Ry_succ
  have hy_bd : ∀ k : ℕ, ‖yk k‖ ≤ Ry := fun k ↦ by
    cases k with
    | zero => dsimp only [yk]; rw [symAdmmIter_zero]; exact le_max_left _ _
    | succ k =>
      have hAdj : A.adjoint (yk (k + 1) - yStar) = rk (k + 1) - (Sk (k + 1) - SStar) := by
        dsimp only [rk]; rw [map_sub, ← hkkt'.2.2.2.1]; abel
      have hnorm : ‖A.adjoint (yk (k + 1) - yStar)‖ ≤
          Real.sqrt (Φ₀ / ((2 - γ) * σ)) + Real.sqrt (σ⁻¹ * Φ₀ + Φ₀ / ((2 - γ) * σ)) := by
        rw [hAdj]; exact (norm_sub_le _ _).trans (add_le_add (hr_bd k) (hS_succ_bd k))
      have hy_diff := (le_inv_mul_iff₀ hκ).mpr ((hcoerc _).trans hnorm)
      calc ‖yk (k + 1)‖ = ‖(yk (k + 1) - yStar) + yStar‖ := by rw [sub_add_cancel]
        _ ≤ ‖yk (k + 1) - yStar‖ + ‖yStar‖ := norm_add_le _ _
        _ ≤ Ry_succ := by dsimp only [Ry_succ]; linarith
        _ ≤ Ry := le_max_right _ _
  refine ⟨max Rx (max Ry RS), fun k ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  exact max_le (by change ‖Xk k‖ ≤ _; exact (hx_bd k).trans (le_max_left _ _))
    (max_le (by
        change ‖yk k‖ ≤ _
        exact (hy_bd k).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (by
        change ‖Sk k‖ ≤ _
        exact (hS_bd k).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-- Every convergent subsequence of `symAdmmIter` converges to a conic KKT triple. -/
theorem isConicAdmmKKT_of_subseq {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xLim : X} {yLim : Y} {SLim : X}
    (htend : Tendsto (fun j ↦ K.symAdmmIter A b c σ γ s₀ (φ j)) atTop (𝓝 (xLim, yLim, SLim))) :
    K.IsConicAdmmKKT A b c xLim yLim SLim := by
  let ψ : ℕ → ℕ := fun j ↦ φ (j + 1) - 1
  have hψ_succ : ∀ j : ℕ, ψ j + 1 = φ (j + 1) := fun j ↦
    Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 j) (hφ.id_le (j + 1)))
  have hψ_top : Tendsto ψ atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by
    have hle : j + 1 ≤ φ (j + 1) := hφ.id_le (j + 1); dsimp [ψ]; omega⟩
  have hsub : Tendsto (fun j ↦ K.symAdmmIter A b c σ γ s₀ (ψ j + 1)) atTop
      (𝓝 (xLim, yLim, SLim)) := by simp_rw [hψ_succ]; exact htend.comp (tendsto_add_atTop_nat 1)
  have hx_sub : Tendsto (fun j ↦ (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).1) atTop (𝓝 xLim) :=
    continuous_fst.continuousAt.tendsto.comp hsub
  have hy_sub : Tendsto (fun j ↦ (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.1) atTop (𝓝 yLim) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hsub
  have hS_sub : Tendsto (fun j ↦ (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.2) atTop (𝓝 SLim) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hsub
  have hx_prev : Tendsto (fun j ↦ (K.symAdmmIter A b c σ γ s₀ (ψ j)).1) atTop (𝓝 xLim) := by
    have hX_diff : Tendsto (fun j ↦ (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).1 -
        (K.symAdmmIter A b c σ γ s₀ (ψ j)).1) atTop (𝓝 0) :=
      (K.tendsto_symAdmmIter_X_diff_zero hsurj b c hσ hγ₀ hγ₂ hkkt s₀).comp hψ_top
    have hfun : (fun j ↦ (K.symAdmmIter A b c σ γ s₀ (ψ j)).1) = fun j ↦
        (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).1 - ((K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).1 -
          (K.symAdmmIter A b c σ γ s₀ (ψ j)).1) := by ext j; abel
    rw [hfun]; simpa only [sub_zero] using hx_sub.sub hX_diff
  have hxHat_lim : Tendsto (fun j ↦ K.symAdmmShadowXIter A b c σ γ s₀ (ψ j)) atTop (𝓝 xLim) := by
    have hxHat_diff : Tendsto (fun j ↦ K.symAdmmShadowXIter A b c σ γ s₀ (ψ j) -
        (K.symAdmmIter A b c σ γ s₀ (ψ j)).1) atTop (𝓝 0) :=
      (K.tendsto_symAdmmIter_shadowX_sub_X_zero hsurj b c hσ hγ₀ hγ₂ hkkt s₀).comp hψ_top
    have hfun : (fun j ↦ K.symAdmmShadowXIter A b c σ γ s₀ (ψ j)) = fun j ↦
        (K.symAdmmIter A b c σ γ s₀ (ψ j)).1 + (K.symAdmmShadowXIter A b c σ γ s₀ (ψ j) -
          (K.symAdmmIter A b c σ γ s₀ (ψ j)).1) := by ext j; abel
    rw [hfun]; simpa only [add_zero] using hx_prev.add hxHat_diff
  have hxLim_mem : xLim ∈ K := K.isClosed.mem_of_tendsto hxHat_lim
    (Eventually.of_forall fun j ↦ K.symAdmmShadowX_mem A c σ _ _)
  have hSLim_mem : SLim ∈ ProperCone.innerDual (K : Set X) :=
    (ProperCone.innerDual (K : Set X)).isClosed.mem_of_tendsto hS_sub
      (Eventually.of_forall fun j ↦ by
        rw [symAdmmIter_succ, symAdmmStep_apply]
        exact K.symAdmmStepS_mem_innerDual A c hσ.le _ _)
  have hr_lim : Tendsto (fun j ↦ (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.2 +
      A.adjoint (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.1 - c) atTop (𝓝 0) :=
    (K.tendsto_symAdmmIter_dual_residual_zero hsurj b c hσ hγ₀ hγ₂ hkkt s₀).comp hψ_top
  have hAd_lim : A.adjoint yLim + SLim = c := by
    have hr_lim2 : Tendsto (fun j ↦ (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.2 +
        A.adjoint (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.1 - c)
        atTop (𝓝 (SLim + A.adjoint yLim - c)) :=
      (hS_sub.add (A.adjoint.continuous.continuousAt.tendsto.comp hy_sub)).sub_const c
    rw [add_comm (A.adjoint yLim) SLim]; exact sub_eq_zero.mp (tendsto_nhds_unique hr_lim2 hr_lim)
  have hAx : A xLim = b := by
    have hAx_eq : ∀ j : ℕ, A ((K.symAdmmIter A b c σ γ s₀ (ψ j)).1 +
        σ • ((K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.2 +
          A.adjoint (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.1 - c)) = b := fun j ↦ by
      have hA := apply_add_smul_symAdmmStepY hsurj b c hσ.ne'
        (K.symAdmmIter A b c σ γ s₀ (ψ j)).1 (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.2
      rw [symAdmmIter_succ, symAdmmStep_apply] at hA ⊢
      dsimp only at hA ⊢; rwa [add_comm (A.adjoint _) _] at hA
    have harg : Tendsto (fun j ↦ (K.symAdmmIter A b c σ γ s₀ (ψ j)).1 +
        σ • ((K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.2 +
          A.adjoint (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.1 - c)) atTop (𝓝 xLim) := by
      simpa only [smul_zero, add_zero] using hx_prev.add (hr_lim.const_smul σ)
    exact tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp harg)
      (tendsto_const_nhds.congr fun j ↦ (hAx_eq j).symm)
  have hcomp : inner ℝ xLim SLim = 0 := by
    have hcomp_eq : ∀ j : ℕ, inner ℝ (K.symAdmmShadowXIter A b c σ γ s₀ (ψ j))
        (K.symAdmmIter A b c σ γ s₀ (ψ j + 1)).2.2 = 0 := fun j ↦ by
      rw [symAdmmShadowXIter_apply, symAdmmYHatIter_apply, symAdmmIter_succ, symAdmmStep_apply]
      exact K.inner_symAdmmShadowX_symAdmmStepS A c σ _ _
    exact tendsto_nhds_unique (hxHat_lim.inner hS_sub)
      (tendsto_const_nhds.congr fun j ↦ (hcomp_eq j).symm)
  rw [isConicAdmmKKT_iff]; exact ⟨hxLim_mem, hAx, hSLim_mem, hAd_lim, hcomp⟩

/-- **Cluster-point to full-sequence convergence**: if a subsequence of `symAdmmIter` converges
to `(xLim, yLim, SLim)`, then the full sequence converges to `(xLim, yLim, SLim)`. -/
theorem tendsto_symAdmmIter_of_subseq {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) {xStar : X} {yStar : Y} {SStar : X}
    (hkkt : K.IsConicAdmmKKT A b c xStar yStar SStar) (s₀ : X × Y × X)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xLim : X} {yLim : Y} {SLim : X}
    (htend : Tendsto (fun j ↦ K.symAdmmIter A b c σ γ s₀ (φ j)) atTop (𝓝 (xLim, yLim, SLim))) :
    K.IsConicAdmmKKT A b c xLim yLim SLim ∧
      Tendsto (K.symAdmmIter A b c σ γ s₀) atTop (𝓝 (xLim, yLim, SLim)) := by
  have hkktLim := K.isConicAdmmKKT_of_subseq hsurj b c hσ hγ₀ hγ₂ hkkt s₀ hφ htend
  have hkktLim' := isConicAdmmKKT_iff.mp hkktLim
  refine ⟨hkktLim, ?_⟩
  let Xk : ℕ → X := fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).1
  let yk : ℕ → Y := fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).2.1
  let Sk : ℕ → X := fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).2.2
  let P : X →L[ℝ] X := rangeAdjointProj A
  let V : ℕ → ℝ := fun k ↦ symAdmmLyapunov A σ γ xLim SLim (Xk k) (Sk k)
  have hanti := K.antitone_symAdmmLyapunov_iter hsurj b c hσ hγ₀ hγ₂ hkktLim s₀
  have hV_conv : Tendsto V atTop (𝓝 (⨅ k, V k)) := tendsto_atTop_ciInf hanti
    ⟨0, fun _ ⟨_, hk⟩ ↦ hk ▸ symAdmmLyapunov_nonneg A hσ.le hγ₀.le _ _ _ _⟩
  have hV_sub : Tendsto (fun j ↦ V (φ j)) atTop (𝓝 0) := by
    have hx_sub : Tendsto (fun j ↦ Xk (φ j)) atTop (𝓝 xLim) :=
      continuous_fst.continuousAt.tendsto.comp htend
    have hS_sub : Tendsto (fun j ↦ Sk (φ j)) atTop (𝓝 SLim) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp htend
    have hx_norm : Tendsto (fun j ↦ (γ * σ)⁻¹ * ‖Xk (φ j) - xLim‖ ^ 2) atTop (𝓝 0) := by
      have hn : Tendsto (fun j ↦ ‖Xk (φ j) - xLim‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (by simpa only [sub_self] using hx_sub.sub_const xLim)
      simpa only [zero_pow two_ne_zero, mul_zero] using (hn.pow 2).const_mul (γ * σ)⁻¹
    have hS_norm : Tendsto (fun j ↦ σ * ‖P (Sk (φ j) - SLim)‖ ^ 2) atTop (𝓝 0) := by
      have hS_sub0 : Tendsto (fun j ↦ Sk (φ j) - SLim) atTop (𝓝 0) := by
        simpa only [sub_self] using hS_sub.sub_const SLim
      have hP : Tendsto (fun j ↦ P (Sk (φ j) - SLim)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using
          P.continuous.continuousAt.tendsto.comp hS_sub0
      simpa only [zero_pow two_ne_zero, mul_zero] using
        ((tendsto_zero_iff_norm_tendsto_zero.mp hP).pow 2).const_mul σ
    simpa only [V, symAdmmLyapunov_def, add_zero] using hx_norm.add hS_norm
  have hV_zero : Tendsto V atTop (𝓝 0) := by
    rwa [tendsto_nhds_unique (hV_conv.comp hφ.tendsto_atTop) hV_sub] at hV_conv
  have hx_tend : Tendsto Xk atTop (𝓝 xLim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖Xk k - xLim‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hV_zero.const_mul (γ * σ))
      have hle : (γ * σ)⁻¹ * ‖Xk k - xLim‖ ^ 2 ≤ V k := by
        dsimp only [V, P]; rw [symAdmmLyapunov_def]
        have hnn : 0 ≤ σ * ‖rangeAdjointProj A (Sk k - SLim)‖ ^ 2 := by positivity
        linarith
      exact (inv_mul_le_iff₀ (mul_pos hγ₀ hσ)).mp hle
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hP_tend : Tendsto (fun k ↦ P (Sk k - SLim)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖P (Sk k - SLim)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hV_zero.const_mul σ⁻¹)
      have hle : σ * ‖P (Sk k - SLim)‖ ^ 2 ≤ V k := by
        dsimp only [V, P]; rw [symAdmmLyapunov_def]
        have hnn : 0 ≤ (γ * σ)⁻¹ * ‖Xk k - xLim‖ ^ 2 := by positivity
        linarith
      exact (le_inv_mul_iff₀ hσ).mpr hle
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hr_tend : Tendsto (fun k ↦ Sk (k + 1) + A.adjoint (yk (k + 1)) - c) atTop (𝓝 0) :=
    K.tendsto_symAdmmIter_dual_residual_zero hsurj b c hσ hγ₀ hγ₂ hkktLim s₀
  have hS_succ_tend : Tendsto (fun k ↦ Sk (k + 1)) atTop (𝓝 SLim) := by
    have hP_succ := (tendsto_add_atTop_iff_nat 1).mpr hP_tend
    have hr_proj : Tendsto (fun k ↦ (Sk (k + 1) + A.adjoint (yk (k + 1)) - c) -
        P (Sk (k + 1) + A.adjoint (yk (k + 1)) - c)) atTop (𝓝 0) := by
      simpa only [sub_zero, map_zero, Function.comp_def] using
        hr_tend.sub (P.continuous.continuousAt.tendsto.comp hr_tend)
    have hdiff_zero : Tendsto (fun k ↦ Sk (k + 1) - SLim) atTop (𝓝 0) := by
      have hfun : (fun k : ℕ ↦ Sk (k + 1) - SLim) = fun k ↦ P (Sk (k + 1) - SLim) +
          ((Sk (k + 1) + A.adjoint (yk (k + 1)) - c) -
            P (Sk (k + 1) + A.adjoint (yk (k + 1)) - c)) := by
        ext k
        have hsplit : Sk (k + 1) - SLim =
            (Sk (k + 1) + A.adjoint (yk (k + 1)) - c) - A.adjoint (yk (k + 1) - yLim) := by
          rw [map_sub, ← hkktLim'.2.2.2.1]; abel
        have hP_split : P (Sk (k + 1) - SLim) = P (Sk (k + 1) + A.adjoint (yk (k + 1)) - c) -
            A.adjoint (yk (k + 1) - yLim) := by
          rw [hsplit, map_sub P, rangeAdjointProj_adjoint hsurj]
        rw [hP_split, hsplit]; abel
      rw [hfun]; simpa only [add_zero] using hP_succ.add hr_proj
    simpa only [sub_add_cancel, zero_add] using hdiff_zero.add_const SLim
  have hS_tend : Tendsto Sk atTop (𝓝 SLim) := (tendsto_add_atTop_iff_nat 1).mp hS_succ_tend
  have hy_succ_tend : Tendsto (fun k ↦ yk (k + 1)) atTop (𝓝 yLim) := by
    obtain ⟨κ, hκ, hcoerc⟩ := exists_pos_mul_norm_le_norm_adjoint_of_surjective hsurj
    have hAdj_zero : Tendsto (fun k ↦ A.adjoint (yk (k + 1) - yLim)) atTop (𝓝 0) := by
      have hfun : (fun k ↦ A.adjoint (yk (k + 1) - yLim)) =
          fun k ↦ (Sk (k + 1) + A.adjoint (yk (k + 1)) - c) - (Sk (k + 1) - SLim) := by
        ext k; rw [map_sub, ← hkktLim'.2.2.2.1]; abel
      have hS_sub : Tendsto (fun k ↦ Sk (k + 1) - SLim) atTop (𝓝 0) := by
        simpa only [sub_self] using hS_succ_tend.sub_const SLim
      rw [hfun]; simpa only [sub_zero] using hr_tend.sub hS_sub
    have hAdj_bd : Tendsto (fun k : ℕ ↦ κ⁻¹ * ‖A.adjoint (yk (k + 1) - yLim)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hAdj_zero).const_mul κ⁻¹
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hAdj_bd
    exact (le_inv_mul_iff₀ hκ).mpr (hcoerc (yk (k + 1) - yLim))
  have hy_tend : Tendsto yk atTop (𝓝 yLim) := (tendsto_add_atTop_iff_nat 1).mp hy_succ_tend
  rw [nhds_prod_eq, nhds_prod_eq]
  exact hx_tend.prodMk (hy_tend.prodMk hS_tend)

end LyapunovAndRegularity

section FiniteDimGlobalConvergence

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- **Global finite-dimensional convergence of symmetric conic ADMM (`γ ∈ (0, 2)`)**. -/
theorem tendsto_symAdmmIter {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) (hkkt_ex : ∃ x₀ y₀ S₀, K.IsConicAdmmKKT A b c x₀ y₀ S₀) (s₀ : X × Y × X) :
    ∃ (xStar : X) (yStar : Y) (SStar : X),
      K.IsConicAdmmKKT A b c xStar yStar SStar ∧
        K.IsPrimalOptimal A b c xStar ∧ K.IsDualOptimal A b c yStar ∧
        K.primalOptVal A b c = K.dualOptVal A b c ∧
        Tendsto (K.symAdmmIter A b c σ γ s₀) atTop (𝓝 (xStar, yStar, SStar)) ∧
        Tendsto (K.symAdmmYHatIter A b c σ γ s₀) atTop (𝓝 yStar) ∧
        Tendsto (fun k ↦ K.proj (K.symAdmmIter A b c σ γ s₀ k).1) atTop (𝓝 xStar) := by
  obtain ⟨x₀, y₀, S₀, hkkt₀⟩ := hkkt_ex
  obtain ⟨R, hbd⟩ := K.bounded_symAdmmIter hsurj b c hσ hγ₀ hγ₂ hkkt₀ s₀
  obtain ⟨⟨xStar, yStar, SStar⟩, _, φ, hφ, hsub⟩ :=
    (isCompact_closedBall (0 : X × Y × X) R).tendsto_subseq hbd
  obtain ⟨hkktStar, hconv⟩ :=
    K.tendsto_symAdmmIter_of_subseq hsurj b c hσ hγ₀ hγ₂ hkkt₀ s₀ hφ hsub
  have hy_conv : Tendsto (fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).2.1) atTop (𝓝 yStar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hconv
  have hyHat_conv : Tendsto (K.symAdmmYHatIter A b c σ γ s₀) atTop (𝓝 yStar) := by
    have hdiff := K.tendsto_symAdmmIter_yHat_sub_y_zero hsurj b c hσ hγ₀ hγ₂ hkkt₀ s₀
    have hfun : K.symAdmmYHatIter A b c σ γ s₀ = fun k ↦ (K.symAdmmYHatIter A b c σ γ s₀ k -
        (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1) +
        (K.symAdmmIter A b c σ γ s₀ (k + 1)).2.1 := by ext k; abel
    rw [hfun]; simpa only [zero_add] using hdiff.add ((tendsto_add_atTop_iff_nat 1).mpr hy_conv)
  have hx_conv : Tendsto (fun k ↦ (K.symAdmmIter A b c σ γ s₀ k).1) atTop (𝓝 xStar) :=
    continuous_fst.continuousAt.tendsto.comp hconv
  have hproj_conv : Tendsto (fun k ↦ K.proj (K.symAdmmIter A b c σ γ s₀ k).1) atTop (𝓝 xStar) := by
    simpa only [Function.comp_def, K.proj_of_mem (isConicAdmmKKT_iff.mp hkktStar).1] using
      K.continuous_proj.continuousAt.tendsto.comp hx_conv
  exact ⟨xStar, yStar, SStar, hkktStar, hkktStar.primalOptimal, hkktStar.dualOptimal,
    hkktStar.strong_duality, hconv, hyHat_conv, hproj_conv⟩

/-- **Slater-guaranteed global convergence** of symmetric conic ADMM for `γ ∈ (0, 2)`. -/
theorem tendsto_symAdmmIter_of_slater {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ₀ : 0 < γ)
    (hγ₂ : γ < 2) (hP : K.HasPrimalSlater A b) (hD : K.HasDualSlater A c) (s₀ : X × Y × X) :
    ∃ (xStar : X) (yStar : Y) (SStar : X),
      K.IsConicAdmmKKT A b c xStar yStar SStar ∧
        K.IsPrimalOptimal A b c xStar ∧ K.IsDualOptimal A b c yStar ∧
        K.primalOptVal A b c = K.dualOptVal A b c ∧
        Tendsto (K.symAdmmIter A b c σ γ s₀) atTop (𝓝 (xStar, yStar, SStar)) ∧
        Tendsto (K.symAdmmYHatIter A b c σ γ s₀) atTop (𝓝 yStar) ∧
        Tendsto (fun k ↦ K.proj (K.symAdmmIter A b c σ γ s₀ k).1) atTop (𝓝 xStar) := by
  obtain ⟨_, _, _, x₀, y₀, hx₀, hy₀, hcompl⟩ :=
    exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  exact K.tendsto_symAdmmIter hsurj b c hσ hγ₀ hγ₂ ⟨x₀, y₀, c - A.adjoint y₀,
    isConicAdmmKKT_iff.mpr ⟨hx₀.1.1, hx₀.1.2, mem_dualFeasible_iff.mp hy₀.1, add_sub_cancel _ _,
      hcompl⟩⟩ s₀

end FiniteDimGlobalConvergence

/-! ### Non-vacuity and step-length sharpness witnesses -/

section Witnesses

private lemma witnessSumCLM_spdInv (z : ℝ) :
    Optimization.spdInv (witnessSumCLM.comp witnessSumCLM.adjoint) z = (1 / 2 : ℝ) * z := by
  have hsurj : Function.Surjective witnessSumCLM := fun y ↦ ⟨!₂[y, 0], by simp⟩
  have hSPD := isSPD_comp_adjoint_iff_surjective.mpr hsurj
  have hcomp : ∀ y : ℝ, (witnessSumCLM.comp witnessSumCLM.adjoint) y = 2 * y := fun y ↦ by
    simp only [ContinuousLinearMap.comp_apply, adjoint_witnessSumCLM, witnessSumCLM_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one]; ring
  calc Optimization.spdInv (witnessSumCLM.comp witnessSumCLM.adjoint) z
      = Optimization.spdInv (witnessSumCLM.comp witnessSumCLM.adjoint)
          ((witnessSumCLM.comp witnessSumCLM.adjoint) ((1 / 2 : ℝ) * z)) := by rw [hcomp]; ring_nf
    _ = (1 / 2 : ℝ) * z := Optimization.spdInv_apply hSPD _

/-- **Non-vacuous extended step-length witness (`γ = 7 / 4 ∈ ((1 + √5) / 2, 2)`)**:
`yHat¹ = 5 / 2 ≠ 9 / 4 = y¹` and the trajectory converges to `(!₂[1, 0], 1, !₂[0, 2])`. -/
theorem exists_symAdmm_extended_gamma_witness_fin2 :
    let K := nonnegOrthant (Fin 2); let A := witnessSumCLM; let b : ℝ := 1
    let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]; let γ : ℝ := 7 / 4
    (1 + Real.sqrt 5) / 2 < γ ∧ γ < 2 ∧ Function.Surjective A ∧
      K.HasPrimalSlater A b ∧ K.HasDualSlater A c ∧
      K.symAdmmYHatIter A b c 1 γ (0, 0, 0) 0 = 5 / 2 ∧
      (K.symAdmmIter A b c 1 γ (0, 0, 0) 1).2.1 = 9 / 4 ∧
      K.symAdmmYHatIter A b c 1 γ (0, 0, 0) 0 ≠ (K.symAdmmIter A b c 1 γ (0, 0, 0) 1).2.1 ∧
      K.IsConicAdmmKKT A b c !₂[1, 0] 1 !₂[0, 2] ∧
      Tendsto (K.symAdmmIter A b c 1 γ (0, 0, 0)) atTop (𝓝 (!₂[1, 0], 1, !₂[0, 2])) ∧
      Tendsto (K.symAdmmYHatIter A b c 1 γ (0, 0, 0)) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ K.proj (K.symAdmmIter A b c 1 γ (0, 0, 0) k).1) atTop (𝓝 !₂[1, 0]) := by
  let K := nonnegOrthant (Fin 2); let A := witnessSumCLM
  let b : ℝ := 1; let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]; let γ : ℝ := 7 / 4
  have hsqrt : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hγ_gt : (1 + Real.sqrt 5) / 2 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < 2 := by dsimp [γ]; norm_num
  have hsurj : Function.Surjective A := fun y ↦ ⟨!₂[y, 0], by simp [A]⟩
  have hP : K.HasPrimalSlater A b :=
    ⟨!₂[1 / 2, 1 / 2], by rw [mem_interior_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num,
      by simp [A, b]; norm_num⟩
  have hD : K.HasDualSlater A c := ⟨0, by
    rw [(isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, mem_interior_nonnegOrthant_iff,
      Fin.forall_fin_two]; simp [c]⟩
  have hyHat0 : K.symAdmmYHatIter A b c 1 γ (0, 0, 0) 0 = 5 / 2 := by
    rw [symAdmmYHatIter_apply, symAdmmIter_zero, symAdmmStepY_def, witnessSumCLM_spdInv]
    simp only [A, b, c, inv_one, one_smul, zero_add, zero_sub, map_neg, sub_neg_eq_add,
      witnessSumCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hS1 : K.symAdmmStepS A c 1 0 (5 / 2) = !₂[0, 1 / 2] := by
    rw [symAdmmStepS_def, inv_one, one_smul, zero_add, one_smul]; dsimp [K, A, c]
    ext i; fin_cases i <;>
    · simp [nonnegOrthant_proj_apply, adjoint_witnessSumCLM]; norm_num
  have hy1 : (K.symAdmmIter A b c 1 γ (0, 0, 0) 1).2.1 = 9 / 4 := by
    rw [symAdmmIter_succ, symAdmmIter_zero, symAdmmStep_apply]; dsimp only
    have hyHat_raw : symAdmmStepY A b c 1 0 0 = 5 / 2 := by
      simpa only [symAdmmYHatIter_apply, symAdmmIter_zero] using hyHat0
    rw [hyHat_raw, hS1, symAdmmStepY_def, witnessSumCLM_spdInv]
    simp only [A, b, c, inv_one, one_smul, zero_add, witnessSumCLM_apply, WithLp.ofLp_sub,
      Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hne : K.symAdmmYHatIter A b c 1 γ (0, 0, 0) 0 ≠
      (K.symAdmmIter A b c 1 γ (0, 0, 0) 1).2.1 := by rw [hyHat0, hy1]; norm_num
  have hkkt_ex : K.IsConicAdmmKKT A b c !₂[1, 0] 1 !₂[0, 2] := isConicAdmmKKT_iff.mpr
    ⟨mem_nonnegOrthant_iff.mpr (Fin.forall_fin_two.mpr (by norm_num)), by simp [A, b],
      by rw [(isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, mem_nonnegOrthant_iff,
        Fin.forall_fin_two]; norm_num,
      by ext i; fin_cases i <;> simp [A, c]; norm_num,
      by simp [PiLp.inner_apply, Fin.sum_univ_two]⟩
  obtain ⟨xStar, yStar, SStar, hkktStar, _, _, _, hconv, hyHat_conv, hproj_conv⟩ :=
    K.tendsto_symAdmmIter_of_slater hsurj b c one_pos (by norm_num) hγ_lt hP hD (0, 0, 0)
  have huniq : xStar = !₂[1, 0] ∧ yStar = 1 ∧ SStar = !₂[0, 2] := by
    rw [isConicAdmmKKT_iff] at hkktStar
    rcases hkktStar with ⟨hxK, hxA, hSK, hAd, hcomp⟩
    rw [(isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, mem_nonnegOrthant_iff,
      Fin.forall_fin_two] at hSK
    rw [mem_nonnegOrthant_iff, Fin.forall_fin_two] at hxK
    have hxA' : xStar.ofLp 0 + xStar.ofLp 1 = 1 := by simpa [A, b] using hxA
    have hS0 : SStar.ofLp 0 = 1 - yStar := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hAd
      simp [A, c] at h; linarith
    have hS1' : SStar.ofLp 1 = 3 - yStar := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hAd
      simp [A, c] at h; linarith
    have hcomp' : xStar.ofLp 0 * (1 - yStar) + xStar.ofLp 1 * (3 - yStar) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hcomp; simp only [Real.inner_apply] at hcomp
      rw [hS0, hS1'] at hcomp
      exact hcomp
    have hx1_nn : 0 ≤ xStar.ofLp 1 * (3 - yStar) := mul_nonneg hxK.2 (by linarith [hSK.2, hS1'])
    have hx0_nn : 0 ≤ xStar.ofLp 0 * (1 - yStar) := mul_nonneg hxK.1 (by linarith [hSK.1, hS0])
    have hx1_mul : xStar.ofLp 1 * (3 - yStar) = 0 := by linarith
    have hx1 : xStar.ofLp 1 = 0 :=
      (mul_eq_zero.mp hx1_mul).resolve_right (by linarith [hSK.1, hS0])
    have hx0 : xStar.ofLp 0 = 1 := by linarith
    have hy1' : yStar = 1 := by
      have h0 : xStar.ofLp 0 * (1 - yStar) = 0 := by linarith
      rw [hx0, one_mul] at h0; linarith
    refine ⟨by ext i; fin_cases i <;> simp [hx0, hx1], hy1',
      by ext i; fin_cases i <;> simp [hS0, hS1', hy1']; norm_num⟩
  rcases huniq with ⟨rfl, rfl, rfl⟩
  exact ⟨hγ_gt, hγ_lt, hsurj, hP, hD, hyHat0, hy1, hne, hkkt_ex, hconv, hyHat_conv, hproj_conv⟩

/-- **Sharpness witness at `γ = 2`**: on `nonnegOrthant (Fin 2)` with `A(x₀, x₁) = x₀`,
`b = 1`, `c = !₂[1, 1]`, `σ = 1`, and `s₀ = (0, 0, 0)`, both Slater conditions hold, yet at
`γ = 2` the sequence oscillates between `(!₂[2, 0], 2, !₂[0, 1])` and `(!₂[0, 0], 0, !₂[0, 1])`. -/
theorem exists_symAdmm_divergent_gamma_two_fin2 :
    let K := nonnegOrthant (Fin 2)
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
    let b : ℝ := 1; let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    Function.Surjective A ∧ K.HasPrimalSlater A b ∧ K.HasDualSlater A c ∧
      K.IsConicAdmmKKT A b c !₂[1, 0] 1 !₂[0, 1] ∧
      (∀ k : ℕ, K.symAdmmIter A b c 1 2 (0, 0, 0) (2 * k + 1) = (!₂[2, 0], 2, !₂[0, 1])) ∧
      (∀ k : ℕ, K.symAdmmIter A b c 1 2 (0, 0, 0) (2 * k + 2) = (!₂[0, 0], 0, !₂[0, 1])) ∧
      ¬ (∃ p : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2),
          Tendsto (K.symAdmmIter A b c 1 2 (0, 0, 0)) atTop (𝓝 p)) ∧
      ¬ (∃ xLim : EuclideanSpace ℝ (Fin 2),
          Tendsto (fun k ↦ K.proj (K.symAdmmIter A b c 1 2 (0, 0, 0) k).1) atTop (𝓝 xLim)) := by
  let K := nonnegOrthant (Fin 2)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
  let b : ℝ := 1; let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hA : ∀ x : EuclideanSpace ℝ (Fin 2), A x = x.ofLp 0 := fun x ↦ by
    simp [A, PiLp.inner_apply, Fin.sum_univ_two]
  have hAdj : ∀ y : ℝ, A.adjoint y = !₂[y, 0] := fun y ↦ by
    apply ext_inner_left ℝ; intro x; rw [ContinuousLinearMap.adjoint_inner_right, hA]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hsurj : Function.Surjective A := fun y ↦ ⟨!₂[y, 0], by rw [hA]; simp⟩
  have hSPD := isSPD_comp_adjoint_iff_surjective.mpr hsurj
  have hinv : ∀ z : ℝ, Optimization.spdInv (A.comp A.adjoint) z = z := fun z ↦ by
    have hcomp : (A.comp A.adjoint) z = z := by
      simp only [ContinuousLinearMap.comp_apply, hAdj, hA, Matrix.cons_val_zero]
    calc Optimization.spdInv (A.comp A.adjoint) z
        = Optimization.spdInv (A.comp A.adjoint) ((A.comp A.adjoint) z) := by rw [hcomp]
      _ = z := Optimization.spdInv_apply hSPD z
  have hP : K.HasPrimalSlater A b :=
    ⟨!₂[1, 1], by rw [mem_interior_nonnegOrthant_iff, Fin.forall_fin_two]; norm_num,
      by rw [hA]; simp [b]⟩
  have hD : K.HasDualSlater A c := ⟨0, by
    rw [(isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, mem_interior_nonnegOrthant_iff,
      Fin.forall_fin_two]; simp [c, hAdj]⟩
  have hkkt : K.IsConicAdmmKKT A b c !₂[1, 0] 1 !₂[0, 1] := isConicAdmmKKT_iff.mpr
    ⟨mem_nonnegOrthant_iff.mpr (Fin.forall_fin_two.mpr (by norm_num)), by rw [hA]; simp [b],
      by rw [(isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, mem_nonnegOrthant_iff,
        Fin.forall_fin_two]; norm_num,
      by ext i; fin_cases i <;> simp [hAdj, c], by simp [PiLp.inner_apply, Fin.sum_univ_two]⟩
  have hstep_from_00 : K.symAdmmStep A b c 1 2 (0, 0, 0) = (!₂[2, 0], 2, !₂[0, 1]) := by
    rw [symAdmmStep_apply]; dsimp only
    have hyHat : symAdmmStepY A b c 1 0 0 = 2 := by
      rw [symAdmmStepY_def, hinv]; simp [hA, b, c]; norm_num
    have hS : K.symAdmmStepS A c 1 0 2 = !₂[0, 1] := by
      rw [symAdmmStepS_def, inv_one, one_smul, zero_add, one_smul]; dsimp [K, c]
      ext i; fin_cases i <;> simp [nonnegOrthant_proj_apply, hAdj]
    have hyNext : symAdmmStepY A b c 1 0 !₂[0, 1] = 2 := by
      rw [symAdmmStepY_def, hinv]; simp [hA, b, c]; norm_num
    rw [hyHat, hS, hyNext, symAdmmStepX_apply]; refine Prod.ext ?_ rfl
    ext i; fin_cases i <;> simp [hAdj, c]; norm_num
  have hstep_to_0 : K.symAdmmStep A b c 1 2 (!₂[2, 0], 2, !₂[0, 1]) = (!₂[0, 0], 0, !₂[0, 1]) := by
    rw [symAdmmStep_apply]; dsimp only
    have hyHat : symAdmmStepY A b c 1 !₂[2, 0] !₂[0, 1] = 0 := by
      rw [symAdmmStepY_def, hinv]; simp [hA, b, c]; norm_num
    have hS : K.symAdmmStepS A c 1 !₂[2, 0] 0 = !₂[0, 1] := by
      rw [symAdmmStepS_def, inv_one, one_smul, one_smul]; dsimp [K, c]
      ext i; fin_cases i <;> simp [nonnegOrthant_proj_apply, hAdj]
    rw [hyHat, hS, hyHat, symAdmmStepX_apply]; refine Prod.ext ?_ rfl
    ext i; fin_cases i <;> simp [hAdj, c]
  have hstep_to_2 : K.symAdmmStep A b c 1 2 (!₂[0, 0], 0, !₂[0, 1]) = (!₂[2, 0], 2, !₂[0, 1]) := by
    rw [symAdmmStep_apply]; dsimp only
    have hyHat : symAdmmStepY A b c 1 !₂[0, 0] !₂[0, 1] = 2 := by
      rw [symAdmmStepY_def, hinv]; simp [hA, b, c]; norm_num
    have hS : K.symAdmmStepS A c 1 !₂[0, 0] 2 = !₂[0, 1] := by
      rw [symAdmmStepS_def, inv_one, one_smul, one_smul]; dsimp [K, c]
      ext i; fin_cases i <;> simp [nonnegOrthant_proj_apply, hAdj]
    rw [hyHat, hS, hyHat, symAdmmStepX_apply]; refine Prod.ext ?_ rfl
    ext i; fin_cases i <;> simp [hAdj, c]; norm_num
  have hpair : ∀ k : ℕ,
      K.symAdmmIter A b c 1 2 (0, 0, 0) (2 * k + 1) = (!₂[2, 0], 2, !₂[0, 1]) ∧
      K.symAdmmIter A b c 1 2 (0, 0, 0) (2 * k + 2) = (!₂[0, 0], 0, !₂[0, 1]) := by
    intro k; induction k with
    | zero =>
      refine ⟨by rw [show 2 * 0 + 1 = 0 + 1 by rfl, symAdmmIter_succ, symAdmmIter_zero,
        hstep_from_00], ?_⟩
      change K.symAdmmIter A b c 1 2 (0, 0, 0) (1 + 1) = _
      rw [symAdmmIter_succ (k := 1), symAdmmIter_succ (k := 0), symAdmmIter_zero,
        hstep_from_00, hstep_to_0]
    | succ k ih =>
      have h1 : K.symAdmmIter A b c 1 2 (0, 0, 0) (2 * (k + 1) + 1) = (!₂[2, 0], 2, !₂[0, 1]) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, symAdmmIter_succ, ih.2, hstep_to_2]
      have h2 : K.symAdmmIter A b c 1 2 (0, 0, 0) (2 * (k + 1) + 2) = (!₂[0, 0], 0, !₂[0, 1]) := by
        rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, symAdmmIter_succ, h1, hstep_to_0]
      exact ⟨h1, h2⟩
  have hodd := fun k ↦ (hpair k).1; have heven := fun k ↦ (hpair k).2
  have hdiv : ¬ ∃ p : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2),
      Tendsto (K.symAdmmIter A b c 1 2 (0, 0, 0)) atTop (𝓝 p) := by
    rintro ⟨p, hp⟩
    have hp1 := hp.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop)
    have hp2 := hp.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 2 * k + 2) atTop atTop)
    have hp1' := tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hodd k).symm) hp1
    have hp2' := tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (heven k).symm) hp2
    have hcontr : (2 : ℝ) = 0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ×
        EuclideanSpace ℝ (Fin 2) ↦ q.2.1) (hp1'.trans hp2'.symm)
    norm_num at hcontr
  have hdiv_proj : ¬ ∃ xLim : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun k ↦ K.proj (K.symAdmmIter A b c 1 2 (0, 0, 0) k).1) atTop (𝓝 xLim) := by
    rintro ⟨xLim, hx⟩
    have hx1 := hx.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop)
    have hx2 := hx.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 2 * k + 2) atTop atTop)
    have hproj20 : K.proj !₂[2, 0] = !₂[2, 0] :=
      K.proj_of_mem (mem_nonnegOrthant_iff.mpr (Fin.forall_fin_two.mpr (by norm_num)))
    have hproj00 : K.proj !₂[0, 0] = !₂[0, 0] :=
      K.proj_of_mem (mem_nonnegOrthant_iff.mpr (Fin.forall_fin_two.mpr (by norm_num)))
    have h1 := tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ by
      dsimp [Function.comp_def]; rw [hodd k, hproj20]) hx1
    have h2 := tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ by
      dsimp [Function.comp_def]; rw [heven k, hproj00]) hx2
    have hcontr : (2 : ℝ) = 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) (h1.trans h2.symm)
    norm_num at hcontr
  exact ⟨hsurj, hP, hD, hkkt, hodd, heven, hdiv, hdiv_proj⟩

/-- Negative KKT witness on `nonnegOrthant (Fin 2)`: `(0, 0, 0)` fails `IsConicAdmmKKT`. -/
theorem exists_not_isConicAdmmKKT_fin2 :
    ¬ (nonnegOrthant (Fin 2)).IsConicAdmmKKT witnessSumCLM 1 !₂[1, 3] 0 0 0 := by
  intro h; have hA := (isConicAdmmKKT_iff.mp h).2.1; simp at hA

/-- Negative normal-operator SPD witness: `planarCoordZeroProj` is not surjective, so
`planarCoordZeroProj.comp planarCoordZeroProj.adjoint` is not SPD. -/
theorem exists_not_isSPD_comp_adjoint_fin2 :
    ¬ Function.Surjective planarCoordZeroProj ∧
      ¬ Optimization.IsSPD (planarCoordZeroProj.comp planarCoordZeroProj.adjoint) := by
  have hnot_surj : ¬ Function.Surjective planarCoordZeroProj := fun hs ↦ by
    obtain ⟨x, hx⟩ := hs !₂[0, 1]
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hx
    simp [planarCoordZeroProj_apply] at hc
  exact ⟨hnot_surj, mt isSPD_comp_adjoint_iff_surjective.mp hnot_surj⟩

end Witnesses

end ProperCone
