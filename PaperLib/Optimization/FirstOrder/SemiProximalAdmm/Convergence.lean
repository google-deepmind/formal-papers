/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.SemiProximalAdmm.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Two-Block Semi-Proximal ADMM: Golden-Ratio Lyapunov Contraction and Global Convergence

This module establishes the Lyapunov contraction and global convergence theory of the two-block
semi-proximal alternating direction method of multipliers (`spADMM`) for solving `min f(x) + g(y)`
subject to `A x + B y = c` across the full dual step-size interval `τ ∈ (0, (1 + √5) / 2)`
(Fazel, Pong, Sun, and Tseng, *SIAM J. Matrix Anal. Appl.* 34(3), 946–977, 2013, Appendix B):

1. **Golden-Ratio Lyapunov Energy & Contraction (`Optimization.spAdmmLyapunovCoeff`,
   `Optimization.spAdmmLyapunov`, `Optimization.spAdmmLyapunov_contraction`,
   `Optimization.antitone_spAdmmLyapunov_iter`)**: nonnegativity of `max (1 - τ) (1 - τ⁻¹)`,
   one-step energy dissipation for any `τ > 0`, and antitonicity for `0 < τ < (1 + √5) / 2`.
2. **Global Primal–Dual & Nonsmooth Objective Convergence (`Optimization.tendsto_diff_spAdmmIter`,
   `Optimization.tendsto_spAdmmIter`, `Optimization.IsSpAdmmRun.tendsto`)**: vanishing increments
   and primal residual, sequential subdifferential graph closedness, full primal–dual convergence
   to a KKT solution, and extended-real objective convergence `f(x^{l+1}) → f(x^∞)`,
   `g(y^{l+1}) → g(y^∞)`.
3. **Nonsmooth Over-Relaxed Witness & Sharpness Counterexamples**: two-dimensional nonsmooth
   witness at `τ = 3 / 2 ∈ (1, (1 + √5) / 2)`, oscillation counterexample at `τ = 2`, and
   geometric divergence when `S + β A† A ≻ 0` holds without `S ⪰ 0`.

## Main declarations

- **Lyapunov energy & contraction**: `Optimization.spAdmmLyapunovCoeff`,
  `Optimization.spAdmmLyapunovCoeff_def`, `Optimization.spAdmmLyapunovCoeff_nonneg`,
  `Optimization.spAdmmLyapunov`, `Optimization.spAdmmLyapunov_def`,
  `Optimization.spAdmmLyapunov_nonneg`, `Optimization.spAdmmLyapunov_contraction`,
  `Optimization.antitone_spAdmmLyapunov_iter`.
- **Global convergence**: `Optimization.tendsto_diff_spAdmmIter`,
  `Optimization.tendsto_spAdmmIter`, `Optimization.IsSpAdmmRun.tendsto`.
- **Witnesses & hypothesis sharpness**:
  `Optimization.exists_isSpAdmmKKT_and_tendsto_goldenRatio`,
  `Optimization.not_tendsto_spAdmmIter_of_tau_eq_two`,
  `Optimization.not_tendsto_spAdmmIter_of_neg_proximal`.

## References

* Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun, *A double iteratively reweighted algorithm for
  solving group sparse nonconvex optimization models*, arXiv:2511.19163 (2025) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Optimization

/-! ### 1. Golden-ratio Lyapunov energy functional and one-step contraction -/

section Lyapunov

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private lemma exists_coercive_add_norm_sq {H W : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] {S : H →L[ℝ] H} {A : H →L[ℝ] W} {β : ℝ}
    (hQ_pos : ∀ d : H, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ d : H, μ * ‖d‖ ^ 2 ≤ ⟪d, S d⟫_ℝ + β * ‖A d‖ ^ 2 := by
  let Q := S + β • (A.adjoint.comp A)
  have hQ_exp : ∀ d : H, ⟪d, Q d⟫_ℝ = ⟪d, S d⟫_ℝ + β * ‖A d‖ ^ 2 := fun d ↦ by
    simp only [Q, add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  by_cases hnt : Nontrivial H
  · have hcont : Continuous fun d : H ↦ ⟪d, Q d⟫_ℝ := continuous_id.inner Q.continuous
    obtain ⟨d₀, hd₀, hmin⟩ := (isCompact_sphere (0 : H) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
    have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hd₀; norm_num at hd₀
    refine ⟨⟪d₀, Q d₀⟫_ℝ, hQ_pos d₀ hd₀_ne, fun d ↦ ?_⟩
    rw [← hQ_exp]
    by_cases hd : d = 0
    · simp [hd]
    · have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
      have hu : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : H) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm.ne']
      have hle : ⟪d₀, Q d₀⟫_ℝ ≤ ⟪‖d‖⁻¹ • d, Q (‖d‖⁻¹ • d)⟫_ℝ := hmin hu
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖d‖)
      have hsimp : ‖d‖⁻¹ * (‖d‖⁻¹ * ⟪d, Q d⟫_ℝ) * ‖d‖ ^ 2 = ⟪d, Q d⟫_ℝ := by field_simp [hnorm.ne']
      rwa [hsimp] at hmul
  · refine ⟨1, zero_lt_one, fun d ↦ ?_⟩
    rw [not_nontrivial_iff_subsingleton] at hnt; rw [Subsingleton.elim d 0]; simp

private lemma inner_selfAdjoint_polar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : H →L[ℝ] H} (hS : IsSelfAdjoint S) (u v : H) :
    2 * ⟪u, S (u - v)⟫_ℝ = ⟪u, S u⟫_ℝ - ⟪v, S v⟫_ℝ + ⟪u - v, S (u - v)⟫_ℝ := by
  have hcomm : ⟪v, S u⟫_ℝ = ⟪u, S v⟫_ℝ := by
    rw [real_inner_comm (S u) v, ← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq]
  rw [map_sub, inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right, hcomm]; ring

private lemma inner_selfAdjoint_cauchy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : H →L[ℝ] H} (hS : IsSelfAdjoint S) (hS_psd : ∀ u, 0 ≤ ⟪u, S u⟫_ℝ)
    (u v : H) : 2 * ⟪u, S v⟫_ℝ ≤ ⟪u, S u⟫_ℝ + ⟪v, S v⟫_ℝ := by
  have h0 := hS_psd (u - v)
  have hcomm : ⟪v, S u⟫_ℝ = ⟪u, S v⟫_ℝ := by
    rw [real_inner_comm (S u) v, ← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcomm] at h0; linarith

private lemma golden_quad_pos {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < (1 + Real.sqrt 5) / 2) :
    0 < 1 + τ - τ ^ 2 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : (τ - 1 / 2) ^ 2 < (Real.sqrt 5 / 2) ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 5 / 2)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩)
  nlinarith

private lemma subdifferential_monotone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {u₁ u₂ v₁ v₂ : H} (h1 : v₁ ∈ TauCeti.subdifferential (innerₗ H) φ u₁)
    (h2 : v₂ ∈ TauCeti.subdifferential (innerₗ H) φ u₂) : 0 ≤ ⟪v₁ - v₂, u₁ - u₂⟫_ℝ := by
  have h := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) h2 h1
  simp only [innerₗ_apply_apply] at h
  rw [inner_sub_left, real_inner_comm (u₁ - u₂) v₁, real_inner_comm (u₁ - u₂) v₂]; linarith

private lemma spAdmmStep_z (f : X → EReal) (g : Y → EReal) (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z)
    (c : Z) (β τ : ℝ) (S : X →L[ℝ] X) (T : Y →L[ℝ] Y) (s : X × Y × Z) :
    (spAdmmStep f g A B c β τ S T s).2.2 = s.2.2 - (τ * β) •
      (A (spAdmmStep f g A B c β τ S T s).1 + B (spAdmmStep f g A B c β τ S T s).2.1 - c) := by
  rw [spAdmmStep_def]; dsimp only; rw [spAdmmStepZ_def]

/-- Coefficient `max (1 - τ) (1 - τ⁻¹)` multiplying the primal-residual term `β ‖A x + B y - c‖²`
in the two-block semi-proximal ADMM Lyapunov functional. -/
def spAdmmLyapunovCoeff (τ : ℝ) : ℝ := max (1 - τ) (1 - τ⁻¹)

/-- Definitional unfolding of `spAdmmLyapunovCoeff`. -/
theorem spAdmmLyapunovCoeff_def (τ : ℝ) : spAdmmLyapunovCoeff τ = max (1 - τ) (1 - τ⁻¹) := by rfl

/-- Nonnegativity of `spAdmmLyapunovCoeff τ` for every `τ : ℝ`. -/
theorem spAdmmLyapunovCoeff_nonneg (τ : ℝ) : 0 ≤ spAdmmLyapunovCoeff τ := by
  rw [spAdmmLyapunovCoeff_def]
  rcases le_or_gt τ 1 with h | h
  · exact (sub_nonneg.mpr h).trans (le_max_left _ _)
  · exact (sub_nonneg.mpr (inv_le_one_of_one_le₀ h.le)).trans (le_max_right _ _)

/-- Golden-ratio Lyapunov energy functional `Φ_τ(sPrev, s; x*, y*, z*)` for two-block
semi-proximal ADMM: `(1 / (τ * β)) ‖z - z*‖² + β ‖B (y - y*)‖² + ⟪x - x*, S (x - x*)⟫ +`
`⟪y - y*, T (y - y*)⟫ + spAdmmLyapunovCoeff τ * β * ‖A x + B y - c‖² + ⟪y - yPrev, T (y - yPrev)⟫`.
-/
def spAdmmLyapunov (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β τ : ℝ) (S : X →L[ℝ] X)
    (T : Y →L[ℝ] Y) (xStar : X) (yStar : Y) (zStar : Z) (sPrev s : X × Y × Z) : ℝ :=
  (1 / (τ * β)) * ‖s.2.2 - zStar‖ ^ 2 + β * ‖B (s.2.1 - yStar)‖ ^ 2 +
    ⟪s.1 - xStar, S (s.1 - xStar)⟫_ℝ + ⟪s.2.1 - yStar, T (s.2.1 - yStar)⟫_ℝ +
    spAdmmLyapunovCoeff τ * β * ‖A s.1 + B s.2.1 - c‖ ^ 2 +
    ⟪s.2.1 - sPrev.2.1, T (s.2.1 - sPrev.2.1)⟫_ℝ

/-- Definitional unfolding of `spAdmmLyapunov`. -/
theorem spAdmmLyapunov_def (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) (β τ : ℝ) (S : X →L[ℝ] X)
    (T : Y →L[ℝ] Y) (xStar : X) (yStar : Y) (zStar : Z) (sPrev s : X × Y × Z) :
    spAdmmLyapunov A B c β τ S T xStar yStar zStar sPrev s =
      (1 / (τ * β)) * ‖s.2.2 - zStar‖ ^ 2 + β * ‖B (s.2.1 - yStar)‖ ^ 2 +
        ⟪s.1 - xStar, S (s.1 - xStar)⟫_ℝ + ⟪s.2.1 - yStar, T (s.2.1 - yStar)⟫_ℝ +
        spAdmmLyapunovCoeff τ * β * ‖A s.1 + B s.2.1 - c‖ ^ 2 +
        ⟪s.2.1 - sPrev.2.1, T (s.2.1 - sPrev.2.1)⟫_ℝ := by rfl

/-- Nonnegativity of `spAdmmLyapunov` whenever `β > 0`, `τ > 0`, `S ⪰ 0`, and `T ⪰ 0`. -/
theorem spAdmmLyapunov_nonneg (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) {β τ : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ) {S : X →L[ℝ] X} {T : Y →L[ℝ] Y}
    (hS_psd : ∀ d, 0 ≤ ⟪d, S d⟫_ℝ) (hT_psd : ∀ d, 0 ≤ ⟪d, T d⟫_ℝ)
    (xStar : X) (yStar : Y) (zStar : Z) (sPrev s : X × Y × Z) :
    0 ≤ spAdmmLyapunov A B c β τ S T xStar yStar zStar sPrev s := by
  rw [spAdmmLyapunov_def]
  have h1 : 0 ≤ (1 / (τ * β)) * ‖s.2.2 - zStar‖ ^ 2 := by positivity
  have h2 : 0 ≤ β * ‖B (s.2.1 - yStar)‖ ^ 2 := by positivity
  have h5 : 0 ≤ spAdmmLyapunovCoeff τ * β * ‖A s.1 + B s.2.1 - c‖ ^ 2 :=
    mul_nonneg (mul_nonneg (spAdmmLyapunovCoeff_nonneg τ) hβ.le) (sq_nonneg _)
  linarith [hS_psd (s.1 - xStar), hT_psd (s.2.1 - yStar), hT_psd (s.2.1 - sPrev.2.1)]

private lemma spAdmmLyapunov_bounds (A : X →L[ℝ] Z) (B : Y →L[ℝ] Z) (c : Z) {β τ : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ) {S : X →L[ℝ] X} {T : Y →L[ℝ] Y}
    (hS_psd : ∀ d, 0 ≤ ⟪d, S d⟫_ℝ) (hT_psd : ∀ d, 0 ≤ ⟪d, T d⟫_ℝ)
    (xStar : X) (yStar : Y) (zStar : Z) (sPrev s : X × Y × Z) :
    let φ := spAdmmLyapunov A B c β τ S T xStar yStar zStar sPrev s
    ‖s.2.2 - zStar‖ ^ 2 ≤ (τ * β) * φ ∧ β * ‖B (s.2.1 - yStar)‖ ^ 2 ≤ φ ∧
      ⟪s.1 - xStar, S (s.1 - xStar)⟫_ℝ ≤ φ ∧
      ⟪s.2.1 - yStar, T (s.2.1 - yStar)⟫_ℝ + β * ‖B (s.2.1 - yStar)‖ ^ 2 ≤ φ := by
  dsimp only; rw [spAdmmLyapunov_def]
  have h1 : 0 ≤ (1 / (τ * β)) * ‖s.2.2 - zStar‖ ^ 2 := by positivity
  have h2 : 0 ≤ β * ‖B (s.2.1 - yStar)‖ ^ 2 := by positivity
  have h3 := hS_psd (s.1 - xStar); have h4 := hT_psd (s.2.1 - yStar)
  have h5 : 0 ≤ spAdmmLyapunovCoeff τ * β * ‖A s.1 + B s.2.1 - c‖ ^ 2 :=
    mul_nonneg (mul_nonneg (spAdmmLyapunovCoeff_nonneg τ) hβ.le) (sq_nonneg _)
  have h6 := hT_psd (s.2.1 - sPrev.2.1)
  exact ⟨(inv_mul_le_iff₀ (mul_pos hτ hβ)).1
      (by rw [← one_div]; linarith only [h2, h3, h4, h5, h6]),
    by linarith, by linarith, by linarith⟩

private lemma spAdmmLyapunov_master_ineq [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [CompleteSpace Z] {f : X → EReal} {g : Y → EReal} (hf : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z} {β τ : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ) {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ) {T : Y →L[ℝ] Y}
    (hT : IsSelfAdjoint T) (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    {xStar : X} {yStar : Y} {zStar : Z} (hkkt : IsSpAdmmKKT f g A B c xStar yStar zStar)
    (s₁ : X × Y × Z) :
    let s₂ := spAdmmStep f g A B c β τ S T s₁
    let dx₂ := s₂.1 - s₁.1; let dy₂ := s₂.2.1 - s₁.2.1; let r₂ := A s₂.1 + B s₂.2.1 - c
    ⟪dx₂, S dx₂⟫_ℝ + ⟪dy₂, T dy₂⟫_ℝ + β * ‖B dy₂‖ ^ 2 + (2 - τ) * β * ‖r₂‖ ^ 2 -
        2 * β * ⟪B dy₂, r₂⟫_ℝ ≤
      ((1 / (τ * β)) * ‖s₁.2.2 - zStar‖ ^ 2 + β * ‖B (s₁.2.1 - yStar)‖ ^ 2 +
          ⟪s₁.1 - xStar, S (s₁.1 - xStar)⟫_ℝ + ⟪s₁.2.1 - yStar, T (s₁.2.1 - yStar)⟫_ℝ) -
        ((1 / (τ * β)) * ‖s₂.2.2 - zStar‖ ^ 2 + β * ‖B (s₂.2.1 - yStar)‖ ^ 2 +
          ⟪s₂.1 - xStar, S (s₂.1 - xStar)⟫_ℝ + ⟪s₂.2.1 - yStar, T (s₂.2.1 - yStar)⟫_ℝ) := by
  dsimp only
  set s₂ := spAdmmStep f g A B c β τ S T s₁
  set x_e₁ := s₁.1 - xStar; set x_e₂ := s₂.1 - xStar
  set y_e₁ := s₁.2.1 - yStar; set y_e₂ := s₂.2.1 - yStar
  set z_e₁ := s₁.2.2 - zStar; set z_e₂ := s₂.2.2 - zStar
  set dx₂ := s₂.1 - s₁.1; set dy₂ := s₂.2.1 - s₁.2.1; set r₂ := A s₂.1 + B s₂.2.1 - c
  have hmf := subdifferential_monotone
    (mem_subdifferential_spAdmmStepX hf hf_conv hf_lsc B c β hS hQ₁ s₁.2.1 s₁.2.2 s₁.1) hkkt.2.1
  have hmg := subdifferential_monotone
    (mem_subdifferential_spAdmmStepY hg hg_conv hg_lsc A c β hT hQ₂ s₂.1 s₁.2.2 s₁.2.1) hkkt.2.2
  have hr2_err : r₂ = A x_e₂ + B y_e₂ := by
    rw [map_sub, map_sub]; dsimp only [r₂]; rw [← hkkt.1]; abel
  have hAx1 : A s₂.1 + B s₁.2.1 - c = r₂ - B dy₂ := by rw [map_sub]; dsimp only [r₂]; abel
  have hmf_exp : 0 ≤ ⟪z_e₁, A x_e₂⟫_ℝ - β * ⟪r₂ - B dy₂, A x_e₂⟫_ℝ - ⟪S dx₂, x_e₂⟫_ℝ := by
    have hv : A.adjoint s₁.2.2 - β • A.adjoint (A s₂.1 + B s₁.2.1 - c) - S dx₂ -
        A.adjoint zStar = A.adjoint z_e₁ - β • A.adjoint (r₂ - B dy₂) - S dx₂ := by
      rw [hAx1, show A.adjoint z_e₁ = A.adjoint s₁.2.2 - A.adjoint zStar from
        map_sub A.adjoint s₁.2.2 zStar]; abel
    change 0 ≤ ⟪A.adjoint s₁.2.2 - β • A.adjoint (A s₂.1 + B s₁.2.1 - c) - S dx₂ -
      A.adjoint zStar, x_e₂⟫_ℝ at hmf
    rwa [hv, inner_sub_left, inner_sub_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left] at hmf
  have hmg_exp : 0 ≤ ⟪z_e₁, B y_e₂⟫_ℝ - β * ⟪r₂, B y_e₂⟫_ℝ - ⟪T dy₂, y_e₂⟫_ℝ := by
    have hv : B.adjoint s₁.2.2 - β • B.adjoint r₂ - T dy₂ - B.adjoint zStar =
        B.adjoint z_e₁ - β • B.adjoint r₂ - T dy₂ := by
      rw [show B.adjoint z_e₁ = B.adjoint s₁.2.2 - B.adjoint zStar from
        map_sub B.adjoint s₁.2.2 zStar]; abel
    change 0 ≤ ⟪B.adjoint s₁.2.2 - β • B.adjoint r₂ - T dy₂ - B.adjoint zStar, y_e₂⟫_ℝ at hmg
    rwa [hv, inner_sub_left, inner_sub_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left] at hmg
  have hsum_fg : 0 ≤ 2 * ⟪z_e₁, r₂⟫_ℝ - 2 * β * ‖r₂‖ ^ 2 + 2 * β * ⟪B dy₂, r₂⟫_ℝ -
      2 * β * ⟪B dy₂, B y_e₂⟫_ℝ - 2 * ⟪x_e₂, S dx₂⟫_ℝ - 2 * ⟪y_e₂, T dy₂⟫_ℝ := by
    have hz_sum : ⟪z_e₁, A x_e₂⟫_ℝ + ⟪z_e₁, B y_e₂⟫_ℝ = ⟪z_e₁, r₂⟫_ℝ := by
      rw [← inner_add_right, hr2_err]
    have hr_sum : ⟪r₂, A x_e₂⟫_ℝ + ⟪r₂, B y_e₂⟫_ℝ = ‖r₂‖ ^ 2 := by
      rw [← inner_add_right, hr2_err, real_inner_self_eq_norm_sq]
    have hB_Ax : ⟪B dy₂, A x_e₂⟫_ℝ = ⟪B dy₂, r₂⟫_ℝ - ⟪B dy₂, B y_e₂⟫_ℝ := by
      rw [show A x_e₂ = r₂ - B y_e₂ by rw [hr2_err]; abel, inner_sub_right]
    have hB_split : β * ⟪r₂ - B dy₂, A x_e₂⟫_ℝ + β * ⟪r₂, B y_e₂⟫_ℝ =
        β * ‖r₂‖ ^ 2 - β * ⟪B dy₂, r₂⟫_ℝ + β * ⟪B dy₂, B y_e₂⟫_ℝ := by
      rw [inner_sub_left]; linear_combination β * hr_sum - β * hB_Ax
    linarith only [hmf_exp, hmg_exp, hz_sum, hB_split, real_inner_comm x_e₂ (S dx₂),
      real_inner_comm y_e₂ (T dy₂)]
  have hnorm_z : (1 / (τ * β)) * ‖z_e₁‖ ^ 2 - (1 / (τ * β)) * ‖z_e₂‖ ^ 2 =
      2 * ⟪z_e₁, r₂⟫_ℝ - τ * β * ‖r₂‖ ^ 2 := by
    have hz_step : z_e₂ = z_e₁ - (τ * β) • r₂ := by
      dsimp only [z_e₂, z_e₁, s₂, r₂]; rw [spAdmmStep_z]; abel
    rw [hz_step, norm_sub_sq_real z_e₁ ((τ * β) • r₂), norm_smul,
      Real.norm_of_nonneg (mul_pos hτ hβ).le, real_inner_smul_right]
    have hτβ : τ * β ≠ 0 := (mul_pos hτ hβ).ne'
    field_simp [hτβ]; ring
  have hnorm_By : β * ‖B y_e₁‖ ^ 2 - β * ‖B y_e₂‖ ^ 2 =
      -2 * β * ⟪B dy₂, B y_e₂⟫_ℝ + β * ‖B dy₂‖ ^ 2 := by
    have hBy_eq : B y_e₁ = B y_e₂ - B dy₂ := by
      rw [← map_sub]; congr 1; dsimp only [y_e₁, y_e₂, dy₂]; abel
    rw [hBy_eq, norm_sub_sq_real, real_inner_comm (B dy₂) (B y_e₂)]; ring
  have hS_pol := inner_selfAdjoint_polar hS x_e₂ x_e₁
  rw [show x_e₂ - x_e₁ = dx₂ by dsimp only [dx₂, x_e₁, x_e₂]; abel] at hS_pol
  have hT_pol := inner_selfAdjoint_polar hT y_e₂ y_e₁
  rw [show y_e₂ - y_e₁ = dy₂ by dsimp only [dy₂, y_e₁, y_e₂]; abel] at hT_pol
  linarith only [hsum_fg, hnorm_z, hnorm_By, hS_pol, hT_pol,
    show (2 - τ) * β * ‖r₂‖ ^ 2 = 2 * β * ‖r₂‖ ^ 2 - τ * β * ‖r₂‖ ^ 2 by ring]

/-- **One-step golden-ratio Lyapunov energy contraction** (Fazel–Pong–Sun–Tseng, *SIAM J. Matrix
Anal. Appl.* 34(3), 946–977, 2013, Appendix B) for consecutive canonical semi-proximal ADMM
updates `s₀ → s₁ → s₂` and any `τ > 0`. -/
theorem spAdmmLyapunov_contraction [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [CompleteSpace Z] {f : X → EReal} {g : Y → EReal} (hf : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z} {β τ : ℝ}
    (hβ : 0 < β) (hτ : 0 < τ) {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ) {T : Y →L[ℝ] Y}
    (hT : IsSelfAdjoint T) (hT_psd : ∀ d, 0 ≤ ⟪d, T d⟫_ℝ)
    (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    {xStar : X} {yStar : Y} {zStar : Z} (hkkt : IsSpAdmmKKT f g A B c xStar yStar zStar)
    (s₀ : X × Y × Z) :
    let s₁ := spAdmmStep f g A B c β τ S T s₀; let s₂ := spAdmmStep f g A B c β τ S T s₁
    let dx₂ := s₂.1 - s₁.1; let dy₂ := s₂.2.1 - s₁.2.1; let r₂ := A s₂.1 + B s₂.2.1 - c
    ⟪dx₂, S dx₂⟫_ℝ + ⟪dy₂, T dy₂⟫_ℝ + min τ (1 + τ - τ ^ 2) * β * ‖B dy₂‖ ^ 2 +
        min 1 ((1 + τ - τ ^ 2) / τ) * β * ‖r₂‖ ^ 2 ≤
      spAdmmLyapunov A B c β τ S T xStar yStar zStar s₀ s₁ -
        spAdmmLyapunov A B c β τ S T xStar yStar zStar s₁ s₂ := by
  dsimp only
  set s₁ := spAdmmStep f g A B c β τ S T s₀; set s₂ := spAdmmStep f g A B c β τ S T s₁
  set dx₂ := s₂.1 - s₁.1; set dy₁ := s₁.2.1 - s₀.2.1; set dy₂ := s₂.2.1 - s₁.2.1
  set r₁ := A s₁.1 + B s₁.2.1 - c; set r₂ := A s₂.1 + B s₂.2.1 - c
  have hmaster := spAdmmLyapunov_master_ineq hf hf_conv hf_lsc hg hg_conv hg_lsc hβ hτ
    hS hQ₁ hT hQ₂ hkkt s₁
  have hm_consec := subdifferential_monotone
    (mem_subdifferential_spAdmmStepY hg hg_conv hg_lsc A c β hT hQ₂ s₂.1 s₁.2.2 s₁.2.1)
    (mem_subdifferential_spAdmmStepY hg hg_conv hg_lsc A c β hT hQ₂ s₁.1 s₀.2.2 s₀.2.1)
  have hdiff_v : (B.adjoint s₁.2.2 - β • B.adjoint r₂ - T dy₂) -
      (B.adjoint s₀.2.2 - β • B.adjoint r₁ - T dy₁) =
      (-β) • B.adjoint r₂ + ((1 - τ) * β) • B.adjoint r₁ - (T dy₂ - T dy₁) := by
    have hz1 : s₁.2.2 = s₀.2.2 - (τ * β) • r₁ := spAdmmStep_z f g A B c β τ S T s₀
    rw [hz1, map_sub, map_smul]; module
  have hconsec : ⟪dy₂, T dy₂⟫_ℝ - ⟪dy₂, T dy₁⟫_ℝ ≤
      -β * ⟪B dy₂, r₂⟫_ℝ + (1 - τ) * β * ⟪B dy₂, r₁⟫_ℝ := by
    change 0 ≤ ⟪(B.adjoint s₁.2.2 - β • B.adjoint r₂ - T dy₂) -
      (B.adjoint s₀.2.2 - β • B.adjoint r₁ - T dy₁), dy₂⟫_ℝ at hm_consec
    rw [hdiff_v, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm (B dy₂) r₂,
      real_inner_comm (B dy₂) r₁, real_inner_comm dy₂ (T dy₂),
      real_inner_comm dy₂ (T dy₁)] at hm_consec
    linarith only [hm_consec]
  have hT_consec : ⟪dy₂, T dy₂⟫_ℝ - ⟪dy₁, T dy₁⟫_ℝ ≤
      -2 * β * ⟪B dy₂, r₂⟫_ℝ + 2 * (1 - τ) * β * ⟪B dy₂, r₁⟫_ℝ := by
    linarith only [hconsec, inner_selfAdjoint_cauchy hT hT_psd dy₂ dy₁]
  rw [spAdmmLyapunov_def A B c β τ S T xStar yStar zStar s₀ s₁,
    spAdmmLyapunov_def A B c β τ S T xStar yStar zStar s₁ s₂]
  rcases le_or_gt τ 1 with hle | hgt
  · have hcoeff : spAdmmLyapunovCoeff τ = 1 - τ := by
      rw [spAdmmLyapunovCoeff_def, max_eq_left]; linarith only [hle, (one_le_inv₀ hτ).mpr hle]
    have hyoung : 2 * ⟪B dy₂, r₁⟫_ℝ ≤ ‖B dy₂‖ ^ 2 + ‖r₁‖ ^ 2 := by
      have h0 : 0 ≤ ‖B dy₂ - r₁‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at h0; linarith only [h0]
    have hmul := mul_le_mul_of_nonneg_left hyoung (mul_nonneg (sub_nonneg.mpr hle) hβ.le)
    rw [hcoeff, min_eq_left (by nlinarith only [hτ, hle]),
      min_eq_left ((le_div_iff₀ hτ).mpr (by nlinarith only [hτ, hle]))]
    linarith only [hmaster, hT_consec, hmul,
      show (1 - τ) * β * (2 * ⟪B dy₂, r₁⟫_ℝ) = 2 * (1 - τ) * β * ⟪B dy₂, r₁⟫_ℝ by ring,
      show (1 - τ) * β * (‖B dy₂‖ ^ 2 + ‖r₁‖ ^ 2) =
        (1 - τ) * β * ‖B dy₂‖ ^ 2 + (1 - τ) * β * ‖r₁‖ ^ 2 by ring,
      show (1 - τ) * β * ‖B dy₂‖ ^ 2 + τ * β * ‖B dy₂‖ ^ 2 = β * ‖B dy₂‖ ^ 2 by ring,
      show (2 - τ) * β * ‖r₂‖ ^ 2 = (1 - τ) * β * ‖r₂‖ ^ 2 + 1 * β * ‖r₂‖ ^ 2 by ring]
  · have hcoeff : spAdmmLyapunovCoeff τ = 1 - τ⁻¹ := by
      rw [spAdmmLyapunovCoeff_def, max_eq_right]; linarith only [hgt, inv_le_one_of_one_le₀ hgt.le]
    have hyoung : 0 ≤ τ * ‖B dy₂‖ ^ 2 + 2 * ⟪B dy₂, r₁⟫_ℝ + τ⁻¹ * ‖r₁‖ ^ 2 := by
      have h0 : 0 ≤ ‖τ • B dy₂ + r₁‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hτ.le, real_inner_smul_left] at h0
      have hdiv := mul_nonneg (inv_nonneg.mpr hτ.le) (by linarith only [h0] :
        0 ≤ τ ^ 2 * ‖B dy₂‖ ^ 2 + 2 * (τ * ⟪B dy₂, r₁⟫_ℝ) + ‖r₁‖ ^ 2)
      have heq : τ⁻¹ * (τ ^ 2 * ‖B dy₂‖ ^ 2 + 2 * (τ * ⟪B dy₂, r₁⟫_ℝ) + ‖r₁‖ ^ 2) =
          τ * ‖B dy₂‖ ^ 2 + 2 * ⟪B dy₂, r₁⟫_ℝ + τ⁻¹ * ‖r₁‖ ^ 2 := by field_simp [hτ.ne']
      linarith only [hdiv, heq]
    have hmul := mul_nonneg (mul_nonneg (sub_nonneg.mpr hgt.le) hβ.le) hyoung
    rw [hcoeff, min_eq_right (by nlinarith only [hgt]),
      min_eq_right ((div_le_iff₀ hτ).mpr (by nlinarith only [hgt]))]
    linarith only [hmaster, hT_consec, hmul,
      show (τ - 1) * β * (τ⁻¹ * ‖r₁‖ ^ 2) = (1 - τ⁻¹) * β * ‖r₁‖ ^ 2 by field_simp [hτ.ne'],
      show ((1 + τ - τ ^ 2) / τ + (1 - τ⁻¹)) * β * ‖r₂‖ ^ 2 = (2 - τ) * β * ‖r₂‖ ^ 2 by
        field_simp [hτ.ne']; ring,
      show (τ - 1) * β * (τ * ‖B dy₂‖ ^ 2) + (1 + τ - τ ^ 2) * β * ‖B dy₂‖ ^ 2 =
        β * ‖B dy₂‖ ^ 2 by ring,
      show (τ - 1) * β * (2 * ⟪B dy₂, r₁⟫_ℝ) = -(2 * (1 - τ) * β * ⟪B dy₂, r₁⟫_ℝ) by ring]

/-- Antitonicity of the Lyapunov sequence along `spAdmmIter` for `τ ∈ (0, (1 + √5) / 2)`. -/
theorem antitone_spAdmmLyapunov_iter [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [CompleteSpace Z] {f : X → EReal} {g : Y → EReal} (hf : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z} {β τ : ℝ}
    (hβ : 0 < β) (hτ₀ : 0 < τ) (hτ₁ : τ < (1 + Real.sqrt 5) / 2)
    {S : X →L[ℝ] X} (hS : IsSelfAdjoint S) (hS_psd : ∀ d, 0 ≤ ⟪d, S d⟫_ℝ)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ) {T : Y →L[ℝ] Y}
    (hT : IsSelfAdjoint T) (hT_psd : ∀ d, 0 ≤ ⟪d, T d⟫_ℝ)
    (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    {xStar : X} {yStar : Y} {zStar : Z} (hkkt : IsSpAdmmKKT f g A B c xStar yStar zStar)
    (s₀ : X × Y × Z) :
    Antitone fun l ↦ spAdmmLyapunov A B c β τ S T xStar yStar zStar
      (spAdmmIter f g A B c β τ S T s₀ l) (spAdmmIter f g A B c β τ S T s₀ (l + 1)) := by
  refine antitone_nat_of_succ_le fun l ↦ ?_
  have hstep := spAdmmLyapunov_contraction hf hf_conv hf_lsc hg hg_conv hg_lsc hβ hτ₀
    hS hQ₁ hT hT_psd hQ₂ hkkt (spAdmmIter f g A B c β τ S T s₀ l)
  simp only [← spAdmmIter_succ] at hstep
  have hgold := golden_quad_pos hτ₀ hτ₁
  have h1 : 0 ≤ min τ (1 + τ - τ ^ 2) := le_min hτ₀.le hgold.le
  have h2 : 0 ≤ min 1 ((1 + τ - τ ^ 2) / τ) := le_min zero_le_one (div_nonneg hgold.le hτ₀.le)
  have hB_nn : 0 ≤ min τ (1 + τ - τ ^ 2) * β * ‖B ((spAdmmIter f g A B c β τ S T s₀ (l + 2)).2.1 -
      (spAdmmIter f g A B c β τ S T s₀ (l + 1)).2.1)‖ ^ 2 := by positivity
  have hR_nn : 0 ≤ min 1 ((1 + τ - τ ^ 2) / τ) * β *
      ‖A (spAdmmIter f g A B c β τ S T s₀ (l + 2)).1 +
        B (spAdmmIter f g A B c β τ S T s₀ (l + 2)).2.1 - c‖ ^ 2 := by positivity
  linarith only [hstep,
    hS_psd ((spAdmmIter f g A B c β τ S T s₀ (l + 2)).1 -
      (spAdmmIter f g A B c β τ S T s₀ (l + 1)).1),
    hT_psd ((spAdmmIter f g A B c β τ S T s₀ (l + 2)).2.1 -
      (spAdmmIter f g A B c β τ S T s₀ (l + 1)).2.1), hB_nn, hR_nn]

end Lyapunov

/-! ### 2. Global primal–dual and nonsmooth objective convergence -/

section Convergence

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private lemma clm_tendsto {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {u : ℕ → E} {u₀ : E}
    (hu : Tendsto u atTop (𝓝 u₀)) : Tendsto (fun n ↦ L (u n)) atTop (𝓝 (L u₀)) :=
  (L.continuous.tendsto u₀).comp hu

private lemma clm_tendsto_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {u : ℕ → E}
    (hu : Tendsto u atTop (𝓝 0)) : Tendsto (fun n ↦ L (u n)) atTop (𝓝 0) := by
  simpa only [map_zero] using clm_tendsto L hu

private lemma tendsto_zero_of_sq_tendsto_zero {H : Type*} [NormedAddCommGroup H] {u : ℕ → H}
    (h : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun k ↦ √(‖u k‖ ^ 2)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt

private lemma mem_subdifferential_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) {u : ℕ → H} {xLim : H} (hu : Tendsto u atTop (𝓝 xLim))
    {ξ : ℕ → H} {ξLim : H} (hξ : Tendsto ξ atTop (𝓝 ξLim))
    (hmem : ∀ j, ξ j ∈ TauCeti.subdifferential (innerₗ H) φ (u j)) :
    ξLim ∈ TauCeti.subdifferential (innerₗ H) φ xLim := by
  have hbound : ∀ x', φ x' ≠ ⊤ →
      φ xLim ≤ (((φ x').toReal - ⟪x' - xLim, ξLim⟫_ℝ : ℝ) : EReal) := fun x' hx' ↦ by
    set r := (φ x').toReal - ⟪x' - xLim, ξLim⟫_ℝ
    set rSeq : ℕ → ℝ := fun j ↦ (φ x').toReal - ⟪x' - u j, ξ j⟫_ℝ
    have hr_lim : Tendsto rSeq atTop (𝓝 r) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.sub hu).inner hξ)
    have huj_le : ∀ j, φ (u j) ≤ (rSeq j : EReal) := fun j ↦ by
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hmem j) hx'
      rw [innerₗ_apply_apply] at hsub
      rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hmem j))
        (hφ.ne_bot (u j)), EReal.coe_le_coe_iff]
      dsimp only [rSeq]; linarith only [hsub]
    by_contra! hlt
    have hex_m : ∃ m : ℝ, r < m ∧ (m : EReal) < φ xLim := by
      induction hxLim : φ xLim using EReal.rec with
      | bot => rw [hxLim] at hlt; exact (not_lt_bot hlt).elim
      | top => exact ⟨r + 1, lt_add_one r, EReal.coe_lt_top _⟩
      | coe s =>
        rw [hxLim, EReal.coe_lt_coe_iff] at hlt
        exact ⟨(r + s) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨m, hrm, hm_lt⟩ := hex_m
    obtain ⟨j, hj1, hj2⟩ := ((hu.eventually (hφ_lsc xLim (m : EReal) hm_lt)).and
      (hr_lim.eventually (gt_mem_nhds hrm))).exists
    exact lt_irrefl (m : EReal)
      (lt_trans (lt_of_lt_of_le hj1 (huj_le j)) (EReal.coe_lt_coe_iff.2 hj2))
  obtain ⟨u₀, hu₀⟩ := hφ.exists_ne_top
  have hxLim_top : φ xLim ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbound u₀ hu₀)
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hφ.ne_bot
    hxLim_top).2 fun x' hx' ↦ ?_
  rw [innerₗ_apply_apply]
  have hb := hbound x' hx'
  rw [← EReal.coe_toReal hxLim_top (hφ.ne_bot xLim), EReal.coe_le_coe_iff] at hb
  linarith only [hb]

private lemma tendsto_apply_of_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hφ_lsc : LowerSemicontinuous φ) {u : ℕ → H} {xLim : H} (hu : Tendsto u atTop (𝓝 xLim))
    {ξ : ℕ → H} {ξLim : H} (hξ : Tendsto ξ atTop (𝓝 ξLim))
    (hmem : ∀ l, ξ l ∈ TauCeti.subdifferential (innerₗ H) φ (u l))
    (hmemLim : ξLim ∈ TauCeti.subdifferential (innerₗ H) φ xLim) :
    Tendsto (fun l ↦ φ (u l)) atTop (𝓝 (φ xLim)) := by
  have hxLim_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hmemLim
  have ha_lim : Tendsto (fun l ↦ (φ (u l)).toReal) atTop (𝓝 (φ xLim).toReal) := by
    refine tendsto_order.2 ⟨fun low hlow ↦ ?_, fun high hhigh ↦ ?_⟩
    · have hlt : (low : EReal) < φ xLim := by
        rw [← EReal.coe_toReal hxLim_top (hφ.ne_bot xLim), EReal.coe_lt_coe_iff]; exact hlow
      filter_upwards [hu.eventually (hφ_lsc xLim (low : EReal) hlt)] with l hl
      have hl' : (low : EReal) < φ (u l) := hl
      rwa [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hmem l))
        (hφ.ne_bot (u l)), EReal.coe_lt_coe_iff] at hl'
    · have hip : Tendsto (fun l ↦ ⟪xLim - u l, ξ l⟫_ℝ) atTop (𝓝 0) := by
        simpa only [sub_self, inner_zero_left] using
          ((tendsto_const_nhds (x := xLim)).sub hu).inner hξ
      have hr : Tendsto (fun l ↦ (φ xLim).toReal - ⟪xLim - u l, ξ l⟫_ℝ) atTop
          (𝓝 (φ xLim).toReal) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (φ xLim).toReal)).sub hip
      filter_upwards [hr.eventually (gt_mem_nhds hhigh)] with l hl
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
        (hmem l) hxLim_top
      rw [innerₗ_apply_apply] at hsub; linarith only [hsub, hl]
  have hcoe_lim : Tendsto (fun l ↦ (((φ (u l)).toReal : ℝ) : EReal)) atTop
      (𝓝 (((φ xLim).toReal : ℝ) : EReal)) :=
    ((EReal.continuous_coe_iff.mpr continuous_id).tendsto _).comp ha_lim
  have heq : (fun l ↦ (((φ (u l)).toReal : ℝ) : EReal)) = fun l ↦ φ (u l) := funext fun l ↦
    EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hmem l)) (hφ.ne_bot (u l))
  rwa [heq, EReal.coe_toReal hxLim_top (hφ.ne_bot xLim)] at hcoe_lim

/-- **Vanishing successive increments and primal residual** of two-block semi-proximal ADMM across
`τ ∈ (0, (1 + √5) / 2)` on arbitrary Hilbert constraint space `Z`. -/
theorem tendsto_diff_spAdmmIter [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [CompleteSpace Z]
    {f : X → EReal} {g : Y → EReal} (hf : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z} {β τ : ℝ}
    (hβ : 0 < β) (hτ₀ : 0 < τ) (hτ₁ : τ < (1 + Real.sqrt 5) / 2)
    {S : X →L[ℝ] X} (hS : IsSelfAdjoint S) (hS_psd : ∀ d, 0 ≤ ⟪d, S d⟫_ℝ)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ) {T : Y →L[ℝ] Y}
    (hT : IsSelfAdjoint T) (hT_psd : ∀ d, 0 ≤ ⟪d, T d⟫_ℝ)
    (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    (hkkt_ne : ∃ xStar yStar zStar, IsSpAdmmKKT f g A B c xStar yStar zStar) (s₀ : X × Y × Z) :
    Tendsto (fun l ↦ (spAdmmIter f g A B c β τ S T s₀ (l + 1)).1 -
        (spAdmmIter f g A B c β τ S T s₀ l).1) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ (spAdmmIter f g A B c β τ S T s₀ (l + 1)).2.1 -
        (spAdmmIter f g A B c β τ S T s₀ l).2.1) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ (spAdmmIter f g A B c β τ S T s₀ (l + 1)).2.2 -
        (spAdmmIter f g A B c β τ S T s₀ l).2.2) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ A (spAdmmIter f g A B c β τ S T s₀ l).1 +
        B (spAdmmIter f g A B c β τ S T s₀ l).2.1 - c) atTop (𝓝 0) := by
  obtain ⟨x₀, y₀, z₀, hkkt₀⟩ := hkkt_ne
  let iter := spAdmmIter f g A B c β τ S T s₀
  have hiter : ∀ l, iter (l + 1) = spAdmmStep f g A B c β τ S T (iter l) :=
    spAdmmIter_succ f g A B c β τ S T s₀
  let dx : ℕ → X := fun l ↦ (iter (l + 1)).1 - (iter l).1
  let dy : ℕ → Y := fun l ↦ (iter (l + 1)).2.1 - (iter l).2.1
  let dz : ℕ → Z := fun l ↦ (iter (l + 1)).2.2 - (iter l).2.2
  let r : ℕ → Z := fun l ↦ A (iter l).1 + B (iter l).2.1 - c
  have hgold := golden_quad_pos hτ₀ hτ₁
  let cB : ℝ := min τ (1 + τ - τ ^ 2) * β; let cR : ℝ := min 1 ((1 + τ - τ ^ 2) / τ) * β
  have hcB : 0 < cB := mul_pos (lt_min hτ₀ hgold) hβ
  have hcR : 0 < cR := mul_pos (lt_min zero_lt_one (div_pos hgold hτ₀)) hβ
  obtain ⟨μX, hμX, hcoercX⟩ := exists_coercive_add_norm_sq hQ₁
  obtain ⟨μY, hμY, hcoercY⟩ := exists_coercive_add_norm_sq hQ₂
  let φ₀ : ℕ → ℝ := fun l ↦ spAdmmLyapunov A B c β τ S T x₀ y₀ z₀ (iter l) (iter (l + 1))
  have hφ_nn : ∀ l, 0 ≤ φ₀ l := fun l ↦
    spAdmmLyapunov_nonneg A B c hβ hτ₀ hS_psd hT_psd x₀ y₀ z₀ (iter l) (iter (l + 1))
  have hφ_anti := antitone_spAdmmLyapunov_iter hf hf_conv hf_lsc hg hg_conv hg_lsc
    hβ hτ₀ hτ₁ hS hS_psd hQ₁ hT hT_psd hQ₂ hkkt₀ s₀
  have hφ_diff : Tendsto (fun l ↦ φ₀ l - φ₀ (l + 1)) atTop (𝓝 0) := by
    have hconvL := tendsto_atTop_ciInf hφ_anti ⟨0, by rintro _ ⟨l, rfl⟩; exact hφ_nn l⟩
    simpa only [sub_self] using hconvL.sub ((tendsto_add_atTop_iff_nat 1).mpr hconvL)
  have hstep₀ : ∀ l, ⟪dx (l + 1), S (dx (l + 1))⟫_ℝ + ⟪dy (l + 1), T (dy (l + 1))⟫_ℝ +
      cB * ‖B (dy (l + 1))‖ ^ 2 + cR * ‖r (l + 2)‖ ^ 2 ≤ φ₀ l - φ₀ (l + 1) := fun l ↦ by
    have h := spAdmmLyapunov_contraction hf hf_conv hf_lsc hg hg_conv hg_lsc hβ hτ₀
      hS hQ₁ hT hT_psd hQ₂ hkkt₀ (iter l)
    dsimp only at h; rw [← hiter l, ← hiter (l + 1)] at h; exact h
  have hr_zero2 : Tendsto (fun l ↦ r (l + 2)) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_tendsto_zero (squeeze_zero (fun _ ↦ sq_nonneg _) (fun l ↦ ?_)
      (by simpa only [mul_zero] using hφ_diff.const_mul cR⁻¹))
    rw [← div_eq_inv_mul, le_div_iff₀ hcR]
    linarith only [hstep₀ l, hS_psd (dx (l + 1)), hT_psd (dy (l + 1)),
      mul_nonneg hcB.le (sq_nonneg ‖B (dy (l + 1))‖)]
  have hr_zero : Tendsto r atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 2).mp hr_zero2
  have hdz_zero : Tendsto dz atTop (𝓝 0) := by
    have heq : dz = fun l ↦ -(τ * β) • r (l + 1) := funext fun l ↦ by
      have hz1 : (iter (l + 1)).2.2 = (iter l).2.2 - (τ * β) • r (l + 1) := by
        dsimp only [r]; rw [hiter l, spAdmmStep_z]
      dsimp only [dz]; rw [hz1]; module
    rw [heq]
    simpa only [smul_zero] using ((tendsto_add_atTop_iff_nat 1).mpr hr_zero).const_smul (-(τ * β))
  have hdy_zero2 : Tendsto (fun l ↦ dy (l + 1)) atTop (𝓝 0) := by
    let CB : ℝ := max 1 (β / cB)
    have hCB1 : 1 ≤ CB := le_max_left _ _
    have hCB2 : β ≤ CB * cB := (div_le_iff₀ hcB).mp (le_max_right _ _)
    refine tendsto_zero_of_sq_tendsto_zero (squeeze_zero (fun _ ↦ sq_nonneg _) (fun l ↦ ?_)
      (by simpa only [mul_zero] using hφ_diff.const_mul (CB / μY)))
    rw [div_mul_eq_mul_div, le_div_iff₀ hμY]
    nlinarith only [hstep₀ l, hS_psd (dx (l + 1)), hT_psd (dy (l + 1)),
      mul_nonneg hcB.le (sq_nonneg ‖B (dy (l + 1))‖), mul_nonneg hcR.le (sq_nonneg ‖r (l + 2)‖),
      hCB1, hCB2, sq_nonneg ‖B (dy (l + 1))‖, hcoercY (dy (l + 1))]
  have hAdx_sq : Tendsto (fun l ↦ ‖A (dx (l + 1))‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun l ↦ A (dx (l + 1))) = fun l ↦ r (l + 2) - r (l + 1) - B (dy (l + 1)) :=
      funext fun l ↦ by dsimp only [r, dx, dy]; rw [map_sub, map_sub]; abel
    have hAdx : Tendsto (fun l ↦ A (dx (l + 1))) atTop (𝓝 0) := by
      rw [heq]; simpa only [sub_self] using (hr_zero2.sub
        ((tendsto_add_atTop_iff_nat 1).mpr hr_zero)).sub (clm_tendsto_zero B hdy_zero2)
    simpa only [norm_zero, zero_pow two_ne_zero] using hAdx.norm.pow 2
  have hdx_zero2 : Tendsto (fun l ↦ dx (l + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_tendsto_zero (squeeze_zero (fun _ ↦ sq_nonneg _) (fun l ↦ ?_)
      (by simpa only [add_zero, mul_zero] using
        (hφ_diff.add (hAdx_sq.const_mul β)).const_mul μX⁻¹))
    rw [← div_eq_inv_mul, le_div_iff₀ hμX]
    linarith only [hcoercX (dx (l + 1)), hstep₀ l, hT_psd (dy (l + 1)),
      mul_nonneg hcB.le (sq_nonneg ‖B (dy (l + 1))‖), mul_nonneg hcR.le (sq_nonneg ‖r (l + 2)‖)]
  exact ⟨(tendsto_add_atTop_iff_nat 1).mp hdx_zero2, (tendsto_add_atTop_iff_nat 1).mp hdy_zero2,
    hdz_zero, hr_zero⟩

private lemma exists_closedBall_spAdmmIter [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [CompleteSpace Z] {f : X → EReal} {g : Y → EReal} (hf : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z} {β τ : ℝ}
    (hβ : 0 < β) (hτ₀ : 0 < τ) (hτ₁ : τ < (1 + Real.sqrt 5) / 2)
    {S : X →L[ℝ] X} (hS : IsSelfAdjoint S) (hS_psd : ∀ d, 0 ≤ ⟪d, S d⟫_ℝ)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ) {T : Y →L[ℝ] Y}
    (hT : IsSelfAdjoint T) (hT_psd : ∀ d, 0 ≤ ⟪d, T d⟫_ℝ)
    (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    {x₀ : X} {y₀ : Y} {z₀ : Z} (hkkt₀ : IsSpAdmmKKT f g A B c x₀ y₀ z₀) (s₀ : X × Y × Z) :
    ∃ R : ℝ, ∀ l, spAdmmIter f g A B c β τ S T s₀ (l + 2) ∈
      Metric.closedBall (0 : X × Y × Z) R := by
  let iter := spAdmmIter f g A B c β τ S T s₀
  have hgold := golden_quad_pos hτ₀ hτ₁
  let cB : ℝ := min τ (1 + τ - τ ^ 2) * β; let cR : ℝ := min 1 ((1 + τ - τ ^ 2) / τ) * β
  have hcB : 0 < cB := mul_pos (lt_min hτ₀ hgold) hβ
  have hcR : 0 < cR := mul_pos (lt_min zero_lt_one (div_pos hgold hτ₀)) hβ
  obtain ⟨μX, hμX, hcoercX⟩ := exists_coercive_add_norm_sq hQ₁
  obtain ⟨μY, hμY, hcoercY⟩ := exists_coercive_add_norm_sq hQ₂
  have hφ_anti := antitone_spAdmmLyapunov_iter hf hf_conv hf_lsc hg hg_conv hg_lsc
    hβ hτ₀ hτ₁ hS hS_psd hQ₁ hT hT_psd hQ₂ hkkt₀ s₀
  let P := spAdmmLyapunov A B c β τ S T x₀ y₀ z₀ (iter 0) (iter 1)
  let Rz := √((τ * β) * P) + ‖z₀‖; let Rr := √(P / cR); let RBy := √(P / β)
  let Ry := √(P / μY) + ‖y₀‖; let Rx := √((P + β * (RBy + Rr) ^ 2) / μX) + ‖x₀‖
  refine ⟨max Rx (max Ry Rz), fun l ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hφl : spAdmmLyapunov A B c β τ S T x₀ y₀ z₀ (iter (l + 1)) (iter (l + 2)) ≤ P :=
    hφ_anti (Nat.zero_le _)
  obtain ⟨hb_z, hb_By, hb_Sx, hb_Ty⟩ := spAdmmLyapunov_bounds A B c hβ hτ₀ hS_psd hT_psd
    x₀ y₀ z₀ (iter (l + 1)) (iter (l + 2))
  have hz_norm : ‖(iter (l + 2)).2.2‖ ≤ Rz := by
    have hsq : ‖(iter (l + 2)).2.2 - z₀‖ ^ 2 ≤ (τ * β) * P :=
      hb_z.trans (mul_le_mul_of_nonneg_left hφl (mul_pos hτ₀ hβ).le)
    linarith only [Real.le_sqrt_of_sq_le hsq, norm_le_norm_sub_add (iter (l + 2)).2.2 z₀]
  have hBy_norm : ‖B ((iter (l + 2)).2.1 - y₀)‖ ≤ RBy :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ hβ).2 (by linarith only [hb_By, hφl]))
  have hr_norm : ‖A (iter (l + 2)).1 + B (iter (l + 2)).2.1 - c‖ ≤ Rr := by
    have hstep := spAdmmLyapunov_contraction hf hf_conv hf_lsc hg hg_conv hg_lsc hβ hτ₀
      hS hQ₁ hT hT_psd hQ₂ hkkt₀ (iter l)
    dsimp only at hstep; rw [← spAdmmIter_succ, ← spAdmmIter_succ] at hstep
    have hφl0 : spAdmmLyapunov A B c β τ S T x₀ y₀ z₀ (iter l) (iter (l + 1)) ≤ P :=
      hφ_anti (Nat.zero_le _)
    have hφ_nn1 := spAdmmLyapunov_nonneg A B c hβ hτ₀ hS_psd hT_psd x₀ y₀ z₀ (iter (l + 1))
      (iter (l + 2))
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hcR).2 ?_)
    linarith only [hstep, hφl0, hφ_nn1, hS_psd ((iter (l + 2)).1 - (iter (l + 1)).1),
      hT_psd ((iter (l + 2)).2.1 - (iter (l + 1)).2.1),
      mul_nonneg hcB.le (sq_nonneg ‖B ((iter (l + 2)).2.1 - (iter (l + 1)).2.1)‖)]
  have hy_norm : ‖(iter (l + 2)).2.1‖ ≤ Ry := by
    have hsq : ‖(iter (l + 2)).2.1 - y₀‖ ^ 2 ≤ P / μY :=
      (le_div_iff₀ hμY).2 (by linarith only [hcoercY ((iter (l + 2)).2.1 - y₀), hb_Ty, hφl])
    linarith only [Real.le_sqrt_of_sq_le hsq, norm_le_norm_sub_add (iter (l + 2)).2.1 y₀]
  have hx_norm : ‖(iter (l + 2)).1‖ ≤ Rx := by
    have hAx_eq : A ((iter (l + 2)).1 - x₀) =
        (A (iter (l + 2)).1 + B (iter (l + 2)).2.1 - c) - B ((iter (l + 2)).2.1 - y₀) := by
      rw [map_sub, map_sub, ← hkkt₀.1]; abel
    have hAx_norm : ‖A ((iter (l + 2)).1 - x₀)‖ ≤ RBy + Rr := by
      rw [hAx_eq]; exact (norm_sub_le _ _).trans ((add_le_add hr_norm hBy_norm).trans_eq
        (add_comm _ _))
    have hAx_sq : ‖A ((iter (l + 2)).1 - x₀)‖ ^ 2 ≤ (RBy + Rr) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (A ((iter (l + 2)).1 - x₀))]) hAx_norm
    have hsq : ‖(iter (l + 2)).1 - x₀‖ ^ 2 ≤ (P + β * (RBy + Rr) ^ 2) / μX :=
      (le_div_iff₀ hμX).2 (by linarith only [hcoercX ((iter (l + 2)).1 - x₀),
        mul_le_mul_of_nonneg_left hAx_sq hβ.le, hb_Sx, hφl])
    linarith only [Real.le_sqrt_of_sq_le hsq, norm_le_norm_sub_add (iter (l + 2)).1 x₀]
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨hx_norm.trans (le_max_left _ _),
    hy_norm.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hz_norm.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma tendsto_of_spAdmmLyapunov_tendsto_zero [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] [CompleteSpace Z] {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z}
    {β τ : ℝ} (hβ : 0 < β) (hτ₀ : 0 < τ) {S : X →L[ℝ] X} (hS_psd : ∀ d, 0 ≤ ⟪d, S d⟫_ℝ)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ) {T : Y →L[ℝ] Y}
    (hT_psd : ∀ d, 0 ≤ ⟪d, T d⟫_ℝ)
    (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    {xLim : X} {yLim : Y} {zLim : Z} (hfeas : A xLim + B yLim = c) {iter : ℕ → X × Y × Z}
    (hr_zero : Tendsto (fun l ↦ A (iter l).1 + B (iter l).2.1 - c) atTop (𝓝 0))
    (hψ_zero : Tendsto (fun l ↦ spAdmmLyapunov A B c β τ S T xLim yLim zLim
      (iter l) (iter (l + 1))) atTop (𝓝 0)) :
    Tendsto iter atTop (𝓝 (xLim, yLim, zLim)) := by
  obtain ⟨μX, hμX, hcoercX⟩ := exists_coercive_add_norm_sq hQ₁
  obtain ⟨μY, hμY, hcoercY⟩ := exists_coercive_add_norm_sq hQ₂
  have hz_lim1 : Tendsto (fun l ↦ (iter (l + 1)).2.2) atTop (𝓝 zLim) := by
    have hdiff : Tendsto (fun l ↦ (iter (l + 1)).2.2 - zLim) atTop (𝓝 0) :=
      tendsto_zero_of_sq_tendsto_zero <| squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun l ↦ (spAdmmLyapunov_bounds A B c hβ hτ₀ hS_psd hT_psd xLim yLim zLim
          (iter l) (iter (l + 1))).1)
        (by simpa only [mul_zero] using hψ_zero.const_mul (τ * β))
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const zLim
  have hy_diff1 : Tendsto (fun l ↦ (iter (l + 1)).2.1 - yLim) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_tendsto_zero <| squeeze_zero (fun _ ↦ sq_nonneg _) (fun l ↦ ?_)
      (by simpa only [mul_zero] using hψ_zero.const_mul μY⁻¹)
    rw [← div_eq_inv_mul, le_div_iff₀ hμY]
    linarith only [hcoercY ((iter (l + 1)).2.1 - yLim),
      (spAdmmLyapunov_bounds A B c hβ hτ₀ hS_psd hT_psd xLim yLim zLim
        (iter l) (iter (l + 1))).2.2.2]
  have hy_lim1 : Tendsto (fun l ↦ (iter (l + 1)).2.1) atTop (𝓝 yLim) := by
    simpa only [sub_add_cancel, zero_add] using hy_diff1.add_const yLim
  have hx_lim1 : Tendsto (fun l ↦ (iter (l + 1)).1) atTop (𝓝 xLim) := by
    have hAx_sq : Tendsto (fun l ↦ ‖A ((iter (l + 1)).1 - xLim)‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun l ↦ A ((iter (l + 1)).1 - xLim)) =
          fun l ↦ (A (iter (l + 1)).1 + B (iter (l + 1)).2.1 - c) - B ((iter (l + 1)).2.1 - yLim) :=
        funext fun _ ↦ by rw [map_sub, map_sub, ← hfeas]; abel
      have hr1 := (tendsto_add_atTop_iff_nat
        (f := fun l ↦ A (iter l).1 + B (iter l).2.1 - c) 1).mpr hr_zero
      have hAx : Tendsto (fun l ↦ A ((iter (l + 1)).1 - xLim)) atTop (𝓝 0) := by
        rw [heq]; simpa only [sub_self] using hr1.sub (clm_tendsto_zero B hy_diff1)
      simpa only [norm_zero, zero_pow two_ne_zero] using hAx.norm.pow 2
    have hdiff : Tendsto (fun l ↦ (iter (l + 1)).1 - xLim) atTop (𝓝 0) := by
      refine tendsto_zero_of_sq_tendsto_zero <| squeeze_zero (fun _ ↦ sq_nonneg _) (fun l ↦ ?_)
        (by simpa only [add_zero, mul_zero] using
          (hψ_zero.add (hAx_sq.const_mul β)).const_mul μX⁻¹)
      rw [← div_eq_inv_mul, le_div_iff₀ hμX]
      linarith only [hcoercX ((iter (l + 1)).1 - xLim),
        (spAdmmLyapunov_bounds A B c hβ hτ₀ hS_psd hT_psd xLim yLim zLim
          (iter l) (iter (l + 1))).2.2.1]
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const xLim
  exact (Prod.tendsto_iff _ _).2
    ⟨(tendsto_add_atTop_iff_nat (f := fun l ↦ (iter l).1) 1).mp hx_lim1,
      (Prod.tendsto_iff _ _).2
        ⟨(tendsto_add_atTop_iff_nat (f := fun l ↦ (iter l).2.1) 1).mp hy_lim1,
          (tendsto_add_atTop_iff_nat (f := fun l ↦ (iter l).2.2) 1).mp hz_lim1⟩⟩

/-- **Global primal–dual and nonsmooth objective convergence of two-block semi-proximal ADMM**
(Fazel, Pong, Sun, and Tseng, *SIAM J. Matrix Anal. Appl.* 34(3), 946–977, 2013, Appendix B):
for proper, lower semicontinuous, convex `f` and `g`, `β > 0`, `τ ∈ (0, (1 + √5) / 2)`,
self-adjoint PSD `S, T` with strictly positive definite `S + β A† A` and `T + β B† B`, and
nonempty KKT set, the canonical iterates converge globally to a KKT solution `(xLim, yLim, zLim)`
and the extended-real objectives converge along `(x^{l+1}, y^{l+1})` to `(f xLim, g yLim)`. -/
theorem tendsto_spAdmmIter [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    {f : X → EReal} {g : Y → EReal} (hf : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z} {β τ : ℝ}
    (hβ : 0 < β) (hτ₀ : 0 < τ) (hτ₁ : τ < (1 + Real.sqrt 5) / 2)
    {S : X →L[ℝ] X} (hS : IsSelfAdjoint S) (hS_psd : ∀ d, 0 ≤ ⟪d, S d⟫_ℝ)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ) {T : Y →L[ℝ] Y}
    (hT : IsSelfAdjoint T) (hT_psd : ∀ d, 0 ≤ ⟪d, T d⟫_ℝ)
    (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    (hkkt_ne : ∃ xStar yStar zStar, IsSpAdmmKKT f g A B c xStar yStar zStar) (s₀ : X × Y × Z) :
    ∃ xLim yLim zLim, IsSpAdmmKKT f g A B c xLim yLim zLim ∧
      Tendsto (spAdmmIter f g A B c β τ S T s₀) atTop (𝓝 (xLim, yLim, zLim)) ∧
      Tendsto (fun l ↦ f (spAdmmIter f g A B c β τ S T s₀ (l + 1)).1) atTop (𝓝 (f xLim)) ∧
      Tendsto (fun l ↦ g (spAdmmIter f g A B c β τ S T s₀ (l + 1)).2.1) atTop (𝓝 (g yLim)) := by
  obtain ⟨hdx_zero, hdy_zero, -, hr_zero⟩ := tendsto_diff_spAdmmIter hf hf_conv hf_lsc
    hg hg_conv hg_lsc hβ hτ₀ hτ₁ hS hS_psd hQ₁ hT hT_psd hQ₂ hkkt_ne s₀
  obtain ⟨x₀, y₀, z₀, hkkt₀⟩ := hkkt_ne
  obtain ⟨R, hR⟩ := exists_closedBall_spAdmmIter hf hf_conv hf_lsc hg hg_conv hg_lsc
    hβ hτ₀ hτ₁ hS hS_psd hQ₁ hT hT_psd hQ₂ hkkt₀ s₀
  let iter := spAdmmIter f g A B c β τ S T s₀
  have hiter : ∀ l, iter (l + 1) = spAdmmStep f g A B c β τ S T (iter l) :=
    spAdmmIter_succ f g A B c β τ S T s₀
  let dx : ℕ → X := fun l ↦ (iter (l + 1)).1 - (iter l).1
  let dy : ℕ → Y := fun l ↦ (iter (l + 1)).2.1 - (iter l).2.1
  let r : ℕ → Z := fun l ↦ A (iter l).1 + B (iter l).2.1 - c
  obtain ⟨⟨xLim, yLim, zLim⟩, -, κ, hκ_mono, hsub⟩ :=
    (isCompact_closedBall (0 : X × Y × Z) R).tendsto_subseq hR
  have hsub_x : Tendsto (fun j ↦ (iter (κ j + 2)).1) atTop (𝓝 xLim) :=
    continuous_fst.continuousAt.tendsto.comp hsub
  have hsub_y : Tendsto (fun j ↦ (iter (κ j + 2)).2.1) atTop (𝓝 yLim) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hsub
  have hsub_z : Tendsto (fun j ↦ (iter (κ j + 2)).2.2) atTop (𝓝 zLim) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hsub
  have hsub_r : Tendsto (fun j ↦ r (κ j + 2)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat 2).mpr hr_zero).comp hκ_mono.tendsto_atTop
  have hsub_dx : Tendsto (fun j ↦ dx (κ j + 1)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hdx_zero).comp hκ_mono.tendsto_atTop
  have hsub_dy : Tendsto (fun j ↦ dy (κ j + 1)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hdy_zero).comp hκ_mono.tendsto_atTop
  let ξx : ℕ → X := fun l ↦ A.adjoint (iter l).2.2 -
    β • A.adjoint (A (iter (l + 1)).1 + B (iter l).2.1 - c) - S (dx l)
  let ξy : ℕ → Y := fun l ↦ B.adjoint (iter l).2.2 - β • B.adjoint (r (l + 1)) - T (dy l)
  have hξx_mem : ∀ l, ξx l ∈ TauCeti.subdifferential (innerₗ X) f (iter (l + 1)).1 := fun l ↦ by
    have h := mem_subdifferential_spAdmmStepX hf hf_conv hf_lsc B c β hS hQ₁
      (iter l).2.1 (iter l).2.2 (iter l).1
    have hx1 : spAdmmStepX f A B c β S (iter l).2.1 (iter l).2.2 (iter l).1 = (iter (l + 1)).1 := by
      rw [hiter l, spAdmmStep_def]
    rwa [hx1] at h
  have hξy_mem : ∀ l, ξy l ∈ TauCeti.subdifferential (innerₗ Y) g (iter (l + 1)).2.1 := fun l ↦ by
    have h := mem_subdifferential_spAdmmStepY hg hg_conv hg_lsc A c β hT hQ₂
      (iter (l + 1)).1 (iter l).2.2 (iter l).2.1
    have hy1 : spAdmmStepY g A B c β T (iter (l + 1)).1 (iter l).2.2 (iter l).2.1 =
        (iter (l + 1)).2.1 := by rw [hiter l, spAdmmStep_def]
    rwa [hy1] at h
  have hξx_tendsto : ∀ (ι : ℕ → ℕ), A xLim + B yLim = c →
      Tendsto (fun n ↦ (iter (ι n + 1)).1) atTop (𝓝 xLim) →
      Tendsto (fun n ↦ (iter (ι n)).2.1) atTop (𝓝 yLim) →
      Tendsto (fun n ↦ (iter (ι n)).2.2) atTop (𝓝 zLim) →
      Tendsto (fun n ↦ dx (ι n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ ξx (ι n)) atTop (𝓝 (A.adjoint zLim)) := fun ι hfeas hux huy huz hudx ↦ by
    have hres : Tendsto (fun n ↦ A (iter (ι n + 1)).1 + B (iter (ι n)).2.1 - c) atTop (𝓝 0) := by
      simpa only [sub_eq_zero.mpr hfeas] using
        ((clm_tendsto A hux).add (clm_tendsto B huy)).sub (tendsto_const_nhds (x := c))
    change Tendsto (fun n ↦ A.adjoint (iter (ι n)).2.2 -
      β • A.adjoint (A (iter (ι n + 1)).1 + B (iter (ι n)).2.1 - c) - S (dx (ι n)))
      atTop (𝓝 (A.adjoint zLim))
    simpa only [smul_zero, sub_zero] using ((clm_tendsto A.adjoint huz).sub
      ((clm_tendsto_zero A.adjoint hres).const_smul β)).sub (clm_tendsto_zero S hudx)
  have hξy_tendsto : ∀ (ι : ℕ → ℕ), Tendsto (fun n ↦ (iter (ι n)).2.2) atTop (𝓝 zLim) →
      Tendsto (fun n ↦ r (ι n + 1)) atTop (𝓝 0) → Tendsto (fun n ↦ dy (ι n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ ξy (ι n)) atTop (𝓝 (B.adjoint zLim)) := fun ι huz hur hudy ↦ by
    change Tendsto (fun n ↦ B.adjoint (iter (ι n)).2.2 - β • B.adjoint (r (ι n + 1)) - T (dy (ι n)))
      atTop (𝓝 (B.adjoint zLim))
    simpa only [smul_zero, sub_zero] using ((clm_tendsto B.adjoint huz).sub
      ((clm_tendsto_zero B.adjoint hur).const_smul β)).sub (clm_tendsto_zero T hudy)
  have hkktLim : IsSpAdmmKKT f g A B c xLim yLim zLim := by
    have hfeas : A xLim + B yLim = c := sub_eq_zero.mp <| tendsto_nhds_unique
      (((clm_tendsto A hsub_x).add (clm_tendsto B hsub_y)).sub (tendsto_const_nhds (x := c))) hsub_r
    have hsub_y1 : Tendsto (fun j ↦ (iter (κ j + 1)).2.1) atTop (𝓝 yLim) := by
      have heq : (fun j ↦ (iter (κ j + 1)).2.1) = fun j ↦ (iter (κ j + 2)).2.1 - dy (κ j + 1) :=
        funext fun _ ↦ by dsimp only [dy]; abel
      rw [heq]; simpa only [sub_zero] using hsub_y.sub hsub_dy
    have hsub_z1 : Tendsto (fun j ↦ (iter (κ j + 1)).2.2) atTop (𝓝 zLim) := by
      have heq : (fun j ↦ (iter (κ j + 1)).2.2) =
          fun j ↦ (iter (κ j + 2)).2.2 + (τ * β) • r (κ j + 2) := funext fun j ↦ by
        have hz2 : (iter (κ j + 2)).2.2 = (iter (κ j + 1)).2.2 - (τ * β) • r (κ j + 2) := by
          dsimp only [r]; rw [show κ j + 2 = (κ j + 1) + 1 from rfl, hiter (κ j + 1), spAdmmStep_z]
        rw [hz2]; abel
      rw [heq]; simpa only [smul_zero, add_zero] using hsub_z.add (hsub_r.const_smul (τ * β))
    exact ⟨hfeas, mem_subdifferential_of_tendsto hf hf_lsc hsub_x
        (hξx_tendsto (fun j ↦ κ j + 1) hfeas hsub_x hsub_y1 hsub_z1 hsub_dx)
        fun j ↦ hξx_mem (κ j + 1),
      mem_subdifferential_of_tendsto hg hg_lsc hsub_y
        (hξy_tendsto (fun j ↦ κ j + 1) hsub_z1 hsub_r hsub_dy) fun j ↦ hξy_mem (κ j + 1)⟩
  let ψ : ℕ → ℝ := fun l ↦ spAdmmLyapunov A B c β τ S T xLim yLim zLim (iter l) (iter (l + 1))
  have hψ_nn : ∀ l, 0 ≤ ψ l := fun l ↦
    spAdmmLyapunov_nonneg A B c hβ hτ₀ hS_psd hT_psd xLim yLim zLim (iter l) (iter (l + 1))
  have hψ_anti := antitone_spAdmmLyapunov_iter hf hf_conv hf_lsc hg hg_conv hg_lsc
    hβ hτ₀ hτ₁ hS hS_psd hQ₁ hT hT_psd hQ₂ hkktLim s₀
  have hψ_zero : Tendsto ψ atTop (𝓝 0) := by
    have hex_x : Tendsto (fun j ↦ (iter (κ j + 2)).1 - xLim) atTop (𝓝 0) := by
      simpa only [sub_self] using hsub_x.sub_const xLim
    have hex_y : Tendsto (fun j ↦ (iter (κ j + 2)).2.1 - yLim) atTop (𝓝 0) := by
      simpa only [sub_self] using hsub_y.sub_const yLim
    have hex_z : Tendsto (fun j ↦ (iter (κ j + 2)).2.2 - zLim) atTop (𝓝 0) := by
      simpa only [sub_self] using hsub_z.sub_const zLim
    have hψ_sub : Tendsto (fun j ↦ ψ (κ j + 1)) atTop (𝓝 0) := by
      change Tendsto (fun j ↦ (1 / (τ * β)) * ‖(iter (κ j + 2)).2.2 - zLim‖ ^ 2 +
        β * ‖B ((iter (κ j + 2)).2.1 - yLim)‖ ^ 2 +
        ⟪(iter (κ j + 2)).1 - xLim, S ((iter (κ j + 2)).1 - xLim)⟫_ℝ +
        ⟪(iter (κ j + 2)).2.1 - yLim, T ((iter (κ j + 2)).2.1 - yLim)⟫_ℝ +
        spAdmmLyapunovCoeff τ * β * ‖r (κ j + 2)‖ ^ 2 +
        ⟪dy (κ j + 1), T (dy (κ j + 1))⟫_ℝ) atTop (𝓝 0)
      have t1 : Tendsto (fun j ↦ (1 / (τ * β)) * ‖(iter (κ j + 2)).2.2 - zLim‖ ^ 2) atTop (𝓝 0) :=
        by simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
          (hex_z.norm.pow 2).const_mul (1 / (τ * β))
      have t2 : Tendsto (fun j ↦ β * ‖B ((iter (κ j + 2)).2.1 - yLim)‖ ^ 2) atTop (𝓝 0) := by
        simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
          ((clm_tendsto_zero B hex_y).norm.pow 2).const_mul β
      have t3 : Tendsto (fun j ↦ ⟪(iter (κ j + 2)).1 - xLim, S ((iter (κ j + 2)).1 - xLim)⟫_ℝ)
          atTop (𝓝 0) := by
        simpa only [inner_zero_left] using hex_x.inner (clm_tendsto_zero S hex_x)
      have t4 : Tendsto (fun j ↦ ⟪(iter (κ j + 2)).2.1 - yLim, T ((iter (κ j + 2)).2.1 - yLim)⟫_ℝ)
          atTop (𝓝 0) := by
        simpa only [inner_zero_left] using hex_y.inner (clm_tendsto_zero T hex_y)
      have t5 : Tendsto (fun j ↦ spAdmmLyapunovCoeff τ * β * ‖r (κ j + 2)‖ ^ 2) atTop (𝓝 0) := by
        simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
          (hsub_r.norm.pow 2).const_mul (spAdmmLyapunovCoeff τ * β)
      have t6 : Tendsto (fun j ↦ ⟪dy (κ j + 1), T (dy (κ j + 1))⟫_ℝ) atTop (𝓝 0) := by
        simpa only [inner_zero_left] using hsub_dy.inner (clm_tendsto_zero T hsub_dy)
      simpa only [add_zero] using ((((t1.add t2).add t3).add t4).add t5).add t6
    refine tendsto_order.2 ⟨fun a ha ↦ Filter.Eventually.of_forall fun l ↦ ha.trans_le (hψ_nn l),
      fun b hb ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := (hψ_sub.eventually (gt_mem_nhds hb)).exists
    filter_upwards [Filter.eventually_ge_atTop (κ j₀ + 1)] with l hl
    exact (hψ_anti hl).trans_lt hj₀
  have hlim := tendsto_of_spAdmmLyapunov_tendsto_zero hβ hτ₀ hS_psd hQ₁ hT_psd hQ₂ hkktLim.1
    hr_zero hψ_zero
  have hx_lim : Tendsto (fun l ↦ (iter l).1) atTop (𝓝 xLim) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hy_lim : Tendsto (fun l ↦ (iter l).2.1) atTop (𝓝 yLim) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hz_lim : Tendsto (fun l ↦ (iter l).2.2) atTop (𝓝 zLim) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hx_lim1 := (tendsto_add_atTop_iff_nat (f := fun l ↦ (iter l).1) 1).mpr hx_lim
  have hy_lim1 := (tendsto_add_atTop_iff_nat (f := fun l ↦ (iter l).2.1) 1).mpr hy_lim
  exact ⟨xLim, yLim, zLim, hkktLim, hlim,
    tendsto_apply_of_mem_subdifferential hf hf_lsc hx_lim1
      (hξx_tendsto id hkktLim.1 hx_lim1 hy_lim hz_lim hdx_zero) hξx_mem hkktLim.2.1,
    tendsto_apply_of_mem_subdifferential hg hg_lsc hy_lim1
      (hξy_tendsto id hz_lim ((tendsto_add_atTop_iff_nat 1).mpr hr_zero) hdy_zero)
      hξy_mem hkktLim.2.2⟩

/-- **Global convergence of any relational semi-proximal ADMM run `IsSpAdmmRun`**: under the
hypotheses of `tendsto_spAdmmIter`, every run `(xSeq, ySeq, zSeq)` satisfies vanishing successive
increments and primal residual, converges globally to a KKT solution `(xLim, yLim, zLim)`, and
achieves nonsmooth objective convergence `f(xSeq (l + 1)) → f xLim` and `g(ySeq (l + 1)) → g yLim`.
-/
theorem IsSpAdmmRun.tendsto [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    {f : X → EReal} {g : Y → EReal} {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {c : Z} {β τ : ℝ}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} {xSeq : ℕ → X} {ySeq : ℕ → Y} {zSeq : ℕ → Z}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hβ : 0 < β) (hτ₀ : 0 < τ) (hτ₁ : τ < (1 + Real.sqrt 5) / 2)
    (hS : IsSelfAdjoint S) (hS_psd : ∀ d, 0 ≤ ⟪d, S d⟫_ℝ)
    (hQ₁ : ∀ d : X, d ≠ 0 → 0 < ⟪d, (S + β • (A.adjoint.comp A)) d⟫_ℝ)
    (hT : IsSelfAdjoint T) (hT_psd : ∀ d, 0 ≤ ⟪d, T d⟫_ℝ)
    (hQ₂ : ∀ d : Y, d ≠ 0 → 0 < ⟪d, (T + β • (B.adjoint.comp B)) d⟫_ℝ)
    (hkkt_ne : ∃ xStar yStar zStar, IsSpAdmmKKT f g A B c xStar yStar zStar)
    (hrun : IsSpAdmmRun f g A B c β τ S T xSeq ySeq zSeq) :
    Tendsto (fun l ↦ xSeq (l + 1) - xSeq l) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ ySeq (l + 1) - ySeq l) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ zSeq (l + 1) - zSeq l) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ A (xSeq l) + B (ySeq l) - c) atTop (𝓝 0) ∧
      ∃ xLim yLim zLim, IsSpAdmmKKT f g A B c xLim yLim zLim ∧
        Tendsto xSeq atTop (𝓝 xLim) ∧ Tendsto ySeq atTop (𝓝 yLim) ∧
        Tendsto zSeq atTop (𝓝 zLim) ∧
        Tendsto (fun l ↦ f (xSeq (l + 1))) atTop (𝓝 (f xLim)) ∧
        Tendsto (fun l ↦ g (ySeq (l + 1))) atTop (𝓝 (g yLim)) := by
  let s₀ : X × Y × Z := (xSeq 0, ySeq 0, zSeq 0)
  have heq := hrun.eq_spAdmmIter hf hf_conv hf_lsc hg hg_conv hg_lsc hS hQ₁ hT hQ₂
  have hx : xSeq = fun l ↦ (spAdmmIter f g A B c β τ S T s₀ l).1 :=
    funext fun l ↦ congr_arg Prod.fst (heq l)
  have hy : ySeq = fun l ↦ (spAdmmIter f g A B c β τ S T s₀ l).2.1 :=
    funext fun l ↦ congr_arg (fun t ↦ t.2.1) (heq l)
  have hz : zSeq = fun l ↦ (spAdmmIter f g A B c β τ S T s₀ l).2.2 :=
    funext fun l ↦ congr_arg (fun t ↦ t.2.2) (heq l)
  obtain ⟨hdx, hdy, hdz, hr⟩ := tendsto_diff_spAdmmIter hf hf_conv hf_lsc hg hg_conv hg_lsc
    hβ hτ₀ hτ₁ hS hS_psd hQ₁ hT hT_psd hQ₂ hkkt_ne s₀
  obtain ⟨xLim, yLim, zLim, hkkt, hlim, hflim, hglim⟩ := tendsto_spAdmmIter hf hf_conv hf_lsc
    hg hg_conv hg_lsc hβ hτ₀ hτ₁ hS hS_psd hQ₁ hT hT_psd hQ₂ hkkt_ne s₀
  rw [Prod.tendsto_iff, Prod.tendsto_iff] at hlim; rw [hx, hy, hz]
  exact ⟨hdx, hdy, hdz, hr, xLim, yLim, zLim, hkkt, hlim.1, hlim.2.1, hlim.2.2, hflim, hglim⟩

end Convergence

/-! ### 3. Nonsmooth golden-ratio witness and sharpness counterexamples -/

section Witnesses

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private abbrev e₁ : E₂ := EuclideanSpace.single 0 (1 : ℝ)

private abbrev e₂ : E₂ := EuclideanSpace.single 1 (1 : ℝ)

private abbrev zeroFunE₂ : E₂ → EReal := fun _ ↦ ((0 : ℝ) : EReal)

private abbrev zeroIndE₂ : E₂ → EReal := fun y ↦ if y ∈ ({0} : Set E₂) then ((0 : ℝ) : EReal) else ⊤

private lemma norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

private lemma norm_e₂ : ‖e₂‖ = 1 := by simp [e₂]

private lemma e₁_ne_zero : e₁ ≠ 0 := fun h ↦ by have := norm_e₁; simp [h] at this

private lemma e₂_ne_zero : e₂ ≠ 0 := fun h ↦ by have := norm_e₂; simp [h] at this

private lemma isSelfAdjoint_smul_id (r : ℝ) : IsSelfAdjoint (r • ContinuousLinearMap.id ℝ E₂) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  exact ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ by
    simp [smul_apply, real_inner_smul_left, real_inner_smul_right]).symm

private lemma not_differentiableAt_norm_add_drift (x₀ : E₂) :
    ¬ DifferentiableAt ℝ (fun x : E₂ ↦ ‖x - x₀‖ + (1 / 2) * ⟪e₁, x⟫_ℝ) x₀ := fun hdiff ↦ by
  let γ : ℝ → E₂ := fun t ↦ x₀ + t • e₁
  have hγ : DifferentiableAt ℝ γ 0 :=
    (differentiableAt_const x₀).add (differentiableAt_id.smul_const e₁)
  have hcomp : DifferentiableAt ℝ ((fun x : E₂ ↦ ‖x - x₀‖ + (1 / 2) * ⟪e₁, x⟫_ℝ) ∘ γ) 0 :=
    DifferentiableAt.comp (x := 0) ((by simp [γ] : γ 0 = x₀).symm ▸ hdiff) hγ
  have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2) * ⟪e₁, γ t⟫_ℝ) 0 :=
    ((differentiableAt_const e₁).inner ℝ hγ).const_mul (1 / 2)
  have habs_eq : (fun t : ℝ ↦ ((fun x : E₂ ↦ ‖x - x₀‖ + (1 / 2) * ⟪e₁, x⟫_ℝ) ∘ γ) t -
      (1 / 2) * ⟪e₁, γ t⟫_ℝ) = abs := by
    ext t; dsimp only [Function.comp_def, γ]
    rw [add_sub_cancel_right, add_sub_cancel_left, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs]
  exact not_differentiableAt_abs_zero (habs_eq ▸ (hcomp.sub hlin))

private lemma proper_lsc_convex_norm_add_drift (x₀ : E₂) :
    let hFun : E₂ → ℝ := fun x ↦ ‖x - x₀‖ + (1 / 2) * ⟪e₁, x⟫_ℝ
    TauCeti.IsProper (fun x ↦ (hFun x : EReal)) ∧
      Convex ℝ {p : E₂ × ℝ | ((hFun p.1 : ℝ) : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun x ↦ (hFun x : EReal)) ∧
      ((1 / 2 : ℝ) • e₁) ∈ TauCeti.subdifferential (innerₗ E₂) (fun x ↦ (hFun x : EReal)) x₀ := by
  intro hFun
  have hconvOn : ConvexOn ℝ Set.univ hFun := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp only [hFun]
    have hshift : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
      calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by module
    have hnorm : ‖a • x + b • y - x₀‖ ≤ a * ‖x - x₀‖ + b * ‖y - x₀‖ := by
      rw [hshift]; exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]
    linarith only [hnorm]⟩
  have hcont : Continuous (fun x : E₂ ↦ (hFun x : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).comp
      (((continuous_id.sub continuous_const).norm).add
        (continuous_const.mul (continuous_const.inner continuous_id)))
  refine ⟨TauCeti.isProper_coe hFun, ?_, hcont.lowerSemicontinuous, ?_⟩
  · simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using
      convexOn_iff_convex_epigraph.1 hconvOn
  · rw [TauCeti.mem_subdifferential_coe_iff]; intro x'
    rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm e₁ (x' - x₀), inner_sub_right]
    dsimp only [hFun]; rw [sub_self, norm_zero, zero_add]; linarith [norm_nonneg (x' - x₀)]

private lemma zero_zeroInd_props :
    TauCeti.IsProper zeroFunE₂ ∧ Convex ℝ {p : E₂ × ℝ | zeroFunE₂ p.1 ≤ p.2} ∧
      LowerSemicontinuous zeroFunE₂ ∧
      (∀ x : E₂, 0 ∈ TauCeti.subdifferential (innerₗ E₂) zeroFunE₂ x) ∧
      TauCeti.IsProper zeroIndE₂ ∧ Convex ℝ {p : E₂ × ℝ | zeroIndE₂ p.1 ≤ p.2} ∧
      LowerSemicontinuous zeroIndE₂ ∧
      (∀ w : E₂, w ∈ TauCeti.subdifferential (innerₗ E₂) zeroIndE₂ 0) ∧
      (∀ d : E₂, d ≠ 0 → 0 < ⟪d, ((0 : E₂ →L[ℝ] E₂) +
        (1 : ℝ) • ((ContinuousLinearMap.id ℝ E₂).adjoint.comp
          (ContinuousLinearMap.id ℝ E₂))) d⟫_ℝ) := by
  refine ⟨TauCeti.isProper_coe _, ?_, continuous_const.lowerSemicontinuous, fun x ↦ ?_,
    TauCeti.isProper_ite (Set.singleton_nonempty 0) _,
    (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := ({0} : Set E₂)) (u := fun _ ↦ 0)).1
      (convexOn_const 0 (convex_singleton 0)), ?_, fun w ↦ ?_, fun d hd ↦ ?_⟩
  · simpa only [zeroFunE₂, Set.mem_univ, true_and, EReal.coe_le_coe_iff] using
      convexOn_iff_convex_epigraph.1 (convexOn_const (0 : ℝ) convex_univ)
  · rw [TauCeti.mem_subdifferential_coe_iff]; intro x'; simp
  · intro y a ha
    by_cases hy : y = 0
    · subst hy; have ha0 : a < (0 : EReal) := by simpa [zeroIndE₂] using ha
      refine Filter.Eventually.of_forall fun w ↦ ha0.trans_le ?_
      by_cases hw : w = 0 <;> simp [zeroIndE₂, hw]
    · filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hy] with w hw
      have hw0 : w ∉ ({0} : Set E₂) := hw
      have htop : a ≠ ⊤ := fun ht ↦ by subst ht; exact not_top_lt ha
      simpa [zeroIndE₂, hw0] using lt_top_iff_ne_top.2 htop
  · refine (TauCeti.mem_subdifferential_ite_iff (innerₗ E₂) (u := fun _ ↦ 0)
        (Set.mem_singleton 0)).2 fun x' hx' ↦ ?_
    rw [Set.mem_singleton_iff.mp hx']; simp
  · simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp, one_smul, zero_add,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hd)

/-- **Nonsmooth golden-ratio witness on `ℝ²` (`τ = 3 / 2 ∈ (1, (1 + √5) / 2)`)**: for
`f(x) = ‖x - e₁‖₂ + (1/2) ⟪e₁, x⟫` and `g(y) = ‖y - e₂‖₂ + (1/2) ⟪e₁, y⟫` on
`EuclideanSpace ℝ (Fin 2)` with `A = B = S = T = id`, `c = e₁ + e₂`, `β = 1`, and `τ = 3 / 2`,
both objectives are genuinely nonsmooth at their minimizers, `1 < τ < (1 + √5) / 2`, and starting
from `(0, 0, 0)` the canonical iterates converge globally to a KKT solution whose primal
components equal the nonzero pair `(e₁, e₂)`. -/
theorem exists_isSpAdmmKKT_and_tendsto_goldenRatio :
    let E := EuclideanSpace ℝ (Fin 2)
    let u₁ : E := EuclideanSpace.single 0 1; let u₂ : E := EuclideanSpace.single 1 1
    let f₀ : E → ℝ := fun x ↦ ‖x - u₁‖ + (1 / 2) * ⟪u₁, x⟫_ℝ
    let g₀ : E → ℝ := fun y ↦ ‖y - u₂‖ + (1 / 2) * ⟪u₁, y⟫_ℝ
    let f : E → EReal := fun x ↦ (f₀ x : EReal); let g : E → EReal := fun y ↦ (g₀ y : EReal)
    let idE : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    ¬ DifferentiableAt ℝ f₀ u₁ ∧ ¬ DifferentiableAt ℝ g₀ u₂ ∧
      (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < (1 + Real.sqrt 5) / 2 ∧
      ∃ xLim yLim zLim : E, IsSpAdmmKKT f g idE idE (u₁ + u₂) xLim yLim zLim ∧
        xLim = u₁ ∧ yLim = u₂ ∧ xLim ≠ 0 ∧ yLim ≠ 0 ∧
        Tendsto (spAdmmIter f g idE idE (u₁ + u₂) 1 (3 / 2) idE idE (0, 0, 0))
          atTop (𝓝 (xLim, yLim, zLim)) := by
  dsimp only
  obtain ⟨hf_prop, hf_conv, hf_lsc, hf_sub⟩ := proper_lsc_convex_norm_add_drift e₁
  obtain ⟨hg_prop, hg_conv, hg_lsc, hg_sub⟩ := proper_lsc_convex_norm_add_drift e₂
  have htau : (3 / 2 : ℝ) < (1 + Real.sqrt 5) / 2 := by
    have h2 : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  let idE : E₂ →L[ℝ] E₂ := ContinuousLinearMap.id ℝ E₂
  have hid_sa : IsSelfAdjoint idE := by simpa only [one_smul] using isSelfAdjoint_smul_id 1
  have hid_psd : ∀ d : E₂, 0 ≤ ⟪d, idE d⟫_ℝ := fun d ↦ by simp [idE]
  have hid_spd : ∀ d : E₂, d ≠ 0 → 0 < ⟪d, (idE + (1 : ℝ) • (idE.adjoint.comp idE)) d⟫_ℝ :=
    fun d hd ↦ by
      have hpos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
      simp only [idE, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp, one_smul,
        add_apply, ContinuousLinearMap.id_apply, inner_add_right, real_inner_self_eq_norm_sq]
      linarith
  have hkkt₀ : IsSpAdmmKKT (fun x ↦ ((‖x - e₁‖ + (1 / 2) * ⟪e₁, x⟫_ℝ : ℝ) : EReal))
      (fun y ↦ ((‖y - e₂‖ + (1 / 2) * ⟪e₁, y⟫_ℝ : ℝ) : EReal)) idE idE (e₁ + e₂)
      e₁ e₂ ((1 / 2 : ℝ) • e₁) := ⟨rfl,
    by simpa only [idE, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hf_sub,
    by simpa only [idE, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using hg_sub⟩
  obtain ⟨xLim, yLim, zLim, hkktLim, hlim, -, -⟩ := tendsto_spAdmmIter
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc zero_lt_one (by norm_num : (0 : ℝ) < 3 / 2) htau
    hid_sa hid_psd hid_spd hid_sa hid_psd hid_spd ⟨e₁, e₂, (1 / 2 : ℝ) • e₁, hkkt₀⟩ (0, 0, 0)
  have hopt := hkktLim.add_le_of_eq (rfl : idE e₁ + idE e₂ = e₁ + e₂)
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt; dsimp only at hopt
  have hfeas : xLim + yLim = e₁ + e₂ := hkktLim.1
  have hdrift : ⟪e₁, xLim⟫_ℝ + ⟪e₁, yLim⟫_ℝ = ⟪e₁, e₁⟫_ℝ + ⟪e₁, e₂⟫_ℝ := by
    rw [← inner_add_right, ← inner_add_right, hfeas]
  rw [sub_self, sub_self, norm_zero, zero_add, zero_add] at hopt
  have hx_eq : xLim = e₁ := sub_eq_zero.mp <| norm_le_zero_iff.mp
    (by linarith [norm_nonneg (xLim - e₁), norm_nonneg (yLim - e₂)])
  have hy_eq : yLim = e₂ := sub_eq_zero.mp <| norm_le_zero_iff.mp
    (by linarith [norm_nonneg (xLim - e₁), norm_nonneg (yLim - e₂)])
  exact ⟨not_differentiableAt_norm_add_drift e₁, not_differentiableAt_norm_add_drift e₂,
    by norm_num, htau, xLim, yLim, zLim, hkktLim, hx_eq, hy_eq, hx_eq ▸ e₁_ne_zero,
    hy_eq ▸ e₂_ne_zero, hlim⟩

/-- **Necessity of the golden-ratio bound `τ < (1 + √5) / 2`**: on `ℝ²` with `f = 0`, `g = ι_{0}`,
`A = B = id`, `c = 0`, `β = 1`, `S = T = 0`, and `τ = 2 > (1 + √5) / 2`, `(0, 0, 0)` is a KKT
point and all other hypotheses of `tendsto_spAdmmIter` hold, yet starting from `(0, 0, e₁)` the
dual iterates oscillate as `z^{2k} = e₁` and `z^{2k + 1} = -e₁` and fail to converge. -/
theorem not_tendsto_spAdmmIter_of_tau_eq_two :
    let E := EuclideanSpace ℝ (Fin 2); let u₁ : E := EuclideanSpace.single 0 1
    let f : E → EReal := fun _ ↦ ((0 : ℝ) : EReal)
    let g : E → EReal := fun y ↦ if y ∈ ({0} : Set E) then ((0 : ℝ) : EReal) else ⊤
    let idE : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let iter := spAdmmIter f g idE idE 0 1 2 0 0 (0, 0, u₁)
    (1 + Real.sqrt 5) / 2 < (2 : ℝ) ∧ IsSpAdmmKKT f g idE idE 0 0 0 0 ∧
      (∀ k : ℕ, (iter (2 * k)).2.2 = u₁ ∧ (iter (2 * k + 1)).2.2 = -u₁) ∧
      ¬ ∃ zLim : E, Tendsto (fun l ↦ (iter l).2.2) atTop (𝓝 zLim) := by
  dsimp only
  obtain ⟨hf_prop, hf_conv, hf_lsc, -, hg_prop, hg_conv, hg_lsc, hg_sub, hQ⟩ :=
    zero_zeroInd_props
  let idE : E₂ →L[ℝ] E₂ := ContinuousLinearMap.id ℝ E₂
  have h0_sa : IsSelfAdjoint (0 : E₂ →L[ℝ] E₂) := by
    simpa only [zero_smul] using isSelfAdjoint_smul_id 0
  have hstep : ∀ x z : E₂, spAdmmStep zeroFunE₂ zeroIndE₂ idE idE 0 1 2 0 0 (x, 0, z) =
      (z, 0, -z) := fun x z ↦ by
    have hx : spAdmmStepX zeroFunE₂ idE idE 0 1 0 0 z x = z := by
      symm; rw [eq_spAdmmStepX_iff_mem_subdifferential hf_prop hf_conv hf_lsc idE 0 1 h0_sa hQ]
      simp [idE, ContinuousLinearMap.adjoint_id]
    have hy : spAdmmStepY zeroIndE₂ idE idE 0 1 0 z z 0 = 0 := by
      symm; rw [eq_spAdmmStepY_iff_mem_subdifferential hg_prop hg_conv hg_lsc idE 0 1 h0_sa hQ]
      exact hg_sub _
    rw [spAdmmStep_def]; dsimp only; rw [hx, hy, spAdmmStepZ_def]; simp [idE]; module
  let iter := spAdmmIter zeroFunE₂ zeroIndE₂ idE idE 0 1 2 0 0 (0, 0, e₁)
  have hiter : ∀ l, iter (l + 1) = spAdmmStep zeroFunE₂ zeroIndE₂ idE idE 0 1 2 0 0 (iter l) :=
    spAdmmIter_succ zeroFunE₂ zeroIndE₂ idE idE 0 1 2 0 0 (0, 0, e₁)
  have hcycle : ∀ k : ℕ, (∃ x, iter (2 * k) = (x, 0, e₁)) ∧ iter (2 * k + 1) = (e₁, 0, -e₁) := by
    intro k; induction k with
    | zero => exact ⟨⟨0, rfl⟩, by change iter (0 + 1) = _; rw [hiter 0]; exact hstep 0 e₁⟩
    | succ k ih =>
      have heven : iter (2 * (k + 1)) = (-e₁, 0, e₁) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hiter (2 * k + 1), ih.2,
          hstep e₁ (-e₁), neg_neg]
      exact ⟨⟨-e₁, heven⟩, by rw [hiter (2 * (k + 1)), heven, hstep (-e₁) e₁]⟩
  have hgt : (1 + Real.sqrt 5) / 2 < (2 : ℝ) := by
    have h3 : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hkkt : IsSpAdmmKKT zeroFunE₂ zeroIndE₂ idE idE 0 0 0 0 :=
    ⟨by simp, by simp, by simpa using hg_sub 0⟩
  refine ⟨hgt, hkkt, fun k ↦ ?_, ?_⟩
  · obtain ⟨⟨x, hx⟩, hodd⟩ := hcycle k
    change (iter (2 * k)).2.2 = e₁ ∧ (iter (2 * k + 1)).2.2 = -e₁; rw [hx, hodd]; exact ⟨rfl, rfl⟩
  · rintro ⟨zLim, hzLim⟩
    have hev : Tendsto (fun k ↦ (iter (2 * k)).2.2) atTop (𝓝 zLim) :=
      hzLim.comp
        (show StrictMono fun k : ℕ ↦ 2 * k from fun a b h ↦ by dsimp only; omega).tendsto_atTop
    have hod : Tendsto (fun k ↦ (iter (2 * k + 1)).2.2) atTop (𝓝 zLim) :=
      hzLim.comp
        (show StrictMono fun k : ℕ ↦ 2 * k + 1 from fun a b h ↦ by dsimp only; omega).tendsto_atTop
    have h1 : Tendsto (fun _ : ℕ ↦ e₁) atTop (𝓝 zLim) := by
      have heq : (fun k ↦ (iter (2 * k)).2.2) = fun _ ↦ e₁ := funext fun k ↦ by
        obtain ⟨x, hx⟩ := (hcycle k).1; rw [hx]
      rwa [← heq]
    have h2 : Tendsto (fun _ : ℕ ↦ -e₁) atTop (𝓝 zLim) := by
      have heq : (fun k ↦ (iter (2 * k + 1)).2.2) = fun _ ↦ -e₁ :=
        funext fun k ↦ by rw [(hcycle k).2]
      rwa [← heq]
    have heq : e₁ = -e₁ := (tendsto_nhds_unique h1 tendsto_const_nhds).symm.trans
      (tendsto_nhds_unique h2 tendsto_const_nhds)
    have hnorm0 : ‖e₁ + e₁‖ = 0 := by simp [← sub_neg_eq_add, ← heq]
    rw [← two_smul ℝ e₁, norm_smul, norm_e₁] at hnorm0; norm_num at hnorm0

/-- **Necessity of `S ⪰ 0` even when `S + β A† A ≻ 0`**: on `ℝ²` with `f = 0`, `g = ι_{0}`,
`A = B = id`, `c = 0`, `β = 1`, `τ = 1 ∈ (0, (1 + √5) / 2)`, `T = 0`, and `S = -(4 / 9) id`,
the subproblem operator `S + β A† A = (5 / 9) id` is strictly positive definite and `(0, 0, 0)`
is a KKT solution, yet starting from `(3 e₁, 0, -2 e₁)` the `k`-th iterate equals
`((-2)^k • 3 e₁, 0, (-2)^k • (-2) e₁)` and diverges geometrically. -/
theorem not_tendsto_spAdmmIter_of_neg_proximal :
    let E := EuclideanSpace ℝ (Fin 2); let u₁ : E := EuclideanSpace.single 0 1
    let f : E → EReal := fun _ ↦ ((0 : ℝ) : EReal)
    let g : E → EReal := fun y ↦ if y ∈ ({0} : Set E) then ((0 : ℝ) : EReal) else ⊤
    let idE : E →L[ℝ] E := ContinuousLinearMap.id ℝ E; let S : E →L[ℝ] E := (-4 / 9 : ℝ) • idE
    let iter := spAdmmIter f g idE idE 0 1 1 S 0 ((3 : ℝ) • u₁, 0, (-2 : ℝ) • u₁)
    (∀ d : E, d ≠ 0 → 0 < ⟪d, (S + (1 : ℝ) • (idE.adjoint.comp idE)) d⟫_ℝ) ∧
      IsSpAdmmKKT f g idE idE 0 0 0 0 ∧
      (∀ k : ℕ, iter k = ((-2 : ℝ) ^ k • (3 : ℝ) • u₁, 0, (-2 : ℝ) ^ k • (-2 : ℝ) • u₁)) ∧
      ¬ ∃ sLim : E × E × E, Tendsto iter atTop (𝓝 sLim) := by
  dsimp only
  obtain ⟨hf_prop, hf_conv, hf_lsc, hf_sub, hg_prop, hg_conv, hg_lsc, hg_sub, hQ₂⟩ :=
    zero_zeroInd_props
  let idE : E₂ →L[ℝ] E₂ := ContinuousLinearMap.id ℝ E₂
  let S : E₂ →L[ℝ] E₂ := (-4 / 9 : ℝ) • idE
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_smul_id (-4 / 9)
  have h0_sa : IsSelfAdjoint (0 : E₂ →L[ℝ] E₂) := by
    simpa only [zero_smul] using isSelfAdjoint_smul_id 0
  have hQ₁ : ∀ d : E₂, d ≠ 0 → 0 < ⟪d, (S + (1 : ℝ) • (idE.adjoint.comp idE)) d⟫_ℝ := fun d hd ↦ by
    have hpos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    simp only [S, idE, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp, one_smul,
      add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith
  let iter := spAdmmIter zeroFunE₂ zeroIndE₂ idE idE 0 1 1 S 0 ((3 : ℝ) • e₁, 0, (-2 : ℝ) • e₁)
  have hiter : ∀ l, iter (l + 1) = spAdmmStep zeroFunE₂ zeroIndE₂ idE idE 0 1 1 S 0 (iter l) :=
    spAdmmIter_succ zeroFunE₂ zeroIndE₂ idE idE 0 1 1 S 0 ((3 : ℝ) • e₁, 0, (-2 : ℝ) • e₁)
  have hrec : ∀ k : ℕ, iter k =
      ((-2 : ℝ) ^ k • (3 : ℝ) • e₁, 0, (-2 : ℝ) ^ k • (-2 : ℝ) • e₁) := by
    intro k; induction k with
    | zero => simp [iter]
    | succ k ih =>
      set α : ℝ := (-2 : ℝ) ^ k
      have hx : spAdmmStepX zeroFunE₂ idE idE 0 1 S 0 (α • (-2 : ℝ) • e₁) (α • (3 : ℝ) • e₁) =
          ((-2 : ℝ) * α) • (3 : ℝ) • e₁ := by
        symm
        rw [eq_spAdmmStepX_iff_mem_subdifferential hf_prop hf_conv hf_lsc idE 0 1 hS_sa hQ₁]
        have hzero : idE.adjoint (α • (-2 : ℝ) • e₁) -
            (1 : ℝ) • idE.adjoint (idE (((-2 : ℝ) * α) • (3 : ℝ) • e₁) + idE 0 - 0) -
            S (((-2 : ℝ) * α) • (3 : ℝ) • e₁ - α • (3 : ℝ) • e₁) = 0 := by
          simp only [S, idE, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
            smul_apply, map_zero, add_zero, sub_zero, smul_smul, ← sub_smul]
          norm_num; ring_nf
        rw [hzero]; exact hf_sub _
      have hy : spAdmmStepY zeroIndE₂ idE idE 0 1 0 (((-2 : ℝ) * α) • (3 : ℝ) • e₁)
          (α • (-2 : ℝ) • e₁) 0 = 0 := by
        symm; rw [eq_spAdmmStepY_iff_mem_subdifferential hg_prop hg_conv hg_lsc idE 0 1 h0_sa hQ₂]
        exact hg_sub _
      have hz : spAdmmStepZ idE idE 0 1 1 (((-2 : ℝ) * α) • (3 : ℝ) • e₁) 0
          (α • (-2 : ℝ) • e₁) = ((-2 : ℝ) * α) • (-2 : ℝ) • e₁ := by
        rw [spAdmmStepZ_def]
        simp only [idE, ContinuousLinearMap.id_apply, add_zero, sub_zero, mul_one, smul_smul,
          ← sub_smul]
        congr 1; ring
      rw [hiter k, ih, spAdmmStep_def]; dsimp only; rw [hx, hy, hz, pow_succ']
  have hkkt : IsSpAdmmKKT zeroFunE₂ zeroIndE₂ idE idE 0 0 0 0 :=
    ⟨by simp, by simp, by simpa using hg_sub 0⟩
  refine ⟨hQ₁, hkkt, hrec, ?_⟩
  rintro ⟨sLim, hsLim⟩
  have hx : Tendsto (fun k ↦ (iter k).1) atTop (𝓝 sLim.1) :=
    continuous_fst.continuousAt.tendsto.comp hsLim
  have hdx : Tendsto (fun k ↦ ‖(iter (k + 1)).1 - (iter k).1‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (((tendsto_add_atTop_iff_nat 1).2 hx).sub hx).norm
  have hge : ∀ k : ℕ, (9 : ℝ) ≤ ‖(iter (k + 1)).1 - (iter k).1‖ := fun k ↦ by
    rw [hrec (k + 1), hrec k, pow_succ']
    have hv : ((-2 : ℝ) * (-2 : ℝ) ^ k) • (3 : ℝ) • e₁ - (-2 : ℝ) ^ k • (3 : ℝ) • e₁ =
        ((-9 : ℝ) * (-2 : ℝ) ^ k) • e₁ := by simp only [smul_smul, ← sub_smul]; congr 1; ring
    rw [hv, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs, abs_mul, abs_pow]
    have hpow : (1 : ℝ) ≤ |(-2 : ℝ)| ^ k := one_le_pow₀ (by norm_num)
    have h9 : |(-9 : ℝ)| = 9 := by norm_num
    nlinarith only [hpow, h9]
  obtain ⟨k, hk⟩ := (hdx.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  linarith [hge k, hk]

end Witnesses

end Optimization
