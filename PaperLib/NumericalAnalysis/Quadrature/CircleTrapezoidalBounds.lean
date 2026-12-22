/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.CubicTaylor
public import PaperLib.NumericalAnalysis.Quadrature.CircleTrapezoidal

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Local Planar Circle Quadrature Error Bounds and Two-Circle Recovery

Local $C^3$ and $C^4$ error analysis and sharpness witnesses building on
`PaperLib.NumericalAnalysis.Quadrature.CircleTrapezoidal`:

1. **Local Planar Taylor Remainder and Weighted Trapezoidal Error Bounds**: local $C^3$ (`O(r^3)`)
   and $C^4$ (`O(r^4)`) Fréchet Taylor remainder bounds on `closedDisk p₀ R₀`, general weighted
   periodic trapezoidal error estimates (`Quadrature.norm_circleWeightedIntegral_sub_quad_le`,
   `Quadrature.norm_circleWeightedIntegral_sub_quad_le_four`) for trigonometric polynomial weights
   of bounded degree, and unweighted specializations for $n \ge 3$ and $n \ge 4$ (covering $n = 4$
   and $n = 8$).
2. **Two-Circle Point-Value Recovery Estimates**: third-order ($C^3$, sharp constant $1/12$) and
   fourth-order ($C^4$, sharp constant $5/288$) convergence of Richardson-extrapolated two-circle
   recovery `Quadrature.twoCirclePointApprox`, plus $O(|R|^3)$ ($1/4$) error bounds for its fully
   discrete trapezoidal counterpart `Quadrature.twoCircleTrapezoidalApprox`.
3. **Domain-Authentic Exactness and Sharpness Witnesses**: exact recovery on all bivariate cubic
   polynomials (`Quadrature.twoCirclePointApprox_cubic_poly`), quartic saturation witness
   $(3/32) R^4$ on $f(x, y) = x^4$ (`Quadrature.abs_twoCirclePointApprox_quartic_witness`), and
   degree barriers for $n = 2$ unweighted and $n = 4$ second-harmonic weighted rules.

## Main declarations

- Local Taylor & quadrature error estimates: `Quadrature.norm_taylorRemainder2_le_of_closedDisk`,
  `Quadrature.norm_taylorRemainder3_le_of_closedDisk`,
  `Quadrature.norm_circleWeightedIntegral_sub_quad_le`,
  `Quadrature.exists_norm_circleWeightedIntegral_sub_quad_le`,
  `Quadrature.norm_circleWeightedIntegral_sub_quad_le_four`,
  `Quadrature.exists_norm_circleWeightedIntegral_sub_quad_le_four`,
  `Quadrature.norm_circleIntegral_sub_trapezoidalQuad_le`,
  `Quadrature.exists_norm_circleIntegral_sub_trapezoidalQuad_le`,
  `Quadrature.exists_norm_circleIntegral_sub_trapezoidalQuad_le_four`,
  `Quadrature.norm_circleAvg_sub_trapezoidalAvg_le`.
- Two-circle point recovery: `Quadrature.norm_sub_twoCirclePointApprox_le`,
  `Quadrature.exists_norm_sub_twoCirclePointApprox_le`,
  `Quadrature.norm_sub_twoCirclePointApprox_le_four`,
  `Quadrature.exists_norm_sub_twoCirclePointApprox_le_four`,
  `Quadrature.norm_sub_twoCircleTrapezoidalApprox_le`.
- Exactness & sharpness witnesses: `Quadrature.twoCirclePointApprox_cubic_poly`,
  `Quadrature.twoCirclePointApprox_quadratic`,
  `Quadrature.abs_twoCirclePointApprox_quartic_witness`,
  `Quadrature.trapezoidal_quad_two_ne_integral_snd_sq`,
  `Quadrature.trapezoidal_quad_four_ne_weighted_sq`.

## References

* Amelie Porfetye, Zhuyan Tang, Shaoshuai Chu, Christiane Helzel, Maria Lukacova-Medvidova, *New
  Fully Discrete Active Flux Methods with Truly Multi-Dimensional Evolution Operators and WENO
  Reconstruction*, arXiv:2512.16359 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped ContDiff Real

namespace Quadrature

/-! ### 1. Local Planar $C^3$ and $C^4$ Taylor Remainder Bounds and Quadrature Estimates -/

section LocalTaylorBounds

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma circlePoint_segment_subset_closedDisk {p₀ : ℝ × ℝ} {r R₀ : ℝ}
    (hr : |r| ≤ R₀) (θ : ℝ) :
    segment ℝ p₀ (p₀ + (circlePoint p₀ r θ - p₀)) ⊆ closedDisk p₀ R₀ := by
  rw [add_sub_cancel]
  exact (convex_closedDisk p₀ R₀).segment_subset
    (center_mem_closedDisk p₀ R₀) (circlePoint_mem_closedDisk hr θ)

private lemma exists_bound_iteratedFDeriv_on_closedDisk {k : ℕ} {f : ℝ × ℝ → E}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ k f Ω)
    {p₀ : ℝ × ℝ} {R₀ : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedDisk p₀ R₀, ‖iteratedFDeriv ℝ k f z‖ ≤ M := by
  have hcont : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ k f z‖) (closedDisk p₀ R₀) :=
    continuous_norm.comp_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hf hΩ le_rfl).mono hsub)
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedDisk p₀ R₀).exists_isMaxOn
    ⟨p₀, center_mem_closedDisk p₀ R₀⟩ hcont
  exact ⟨‖iteratedFDeriv ℝ k f z₀‖, norm_nonneg _, fun z hz ↦ hz₀ hz⟩

private def taylorPoly2At (f : ℝ × ℝ → E) (p₀ h : ℝ × ℝ) : E :=
  f p₀ + fderiv ℝ f p₀ h + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ h h

private def taylorPoly3At (f : ℝ × ℝ → E) (p₀ h : ℝ × ℝ) : E :=
  taylorPoly2At f p₀ h + (1 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ h h h

private lemma add_taylorRemainder2_eq (f : ℝ × ℝ → E) (p₀ h : ℝ × ℝ) :
    f (p₀ + h) = taylorPoly2At f p₀ h + ContDiff.taylorRemainder2 f p₀ h := by
  rw [taylorPoly2At, ContDiff.taylorRemainder2_def]; abel

private lemma add_taylorRemainder3_eq (f : ℝ × ℝ → E) (p₀ h : ℝ × ℝ) :
    f (p₀ + h) = taylorPoly3At f p₀ h + ContDiff.taylorRemainder3 f p₀ h := by
  rw [taylorPoly3At, taylorPoly2At, ContDiff.taylorRemainder3_def]; abel

private lemma circlePoint_sub_eq_basis (p₀ : ℝ × ℝ) (r θ : ℝ) :
    circlePoint p₀ r θ - p₀ =
      (r * Real.cos θ) • ((1, 0) : ℝ × ℝ) + (r * Real.sin θ) • ((0, 1) : ℝ × ℝ) := by
  ext <;> simp [circlePoint_def]

private lemma taylorPoly2At_circlePoint_eq (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r θ : ℝ) :
    taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀) =
      f p₀ +
      Real.cos θ • (r • fderiv ℝ f p₀ (1, 0)) +
      Real.sin θ • (r • fderiv ℝ f p₀ (0, 1)) +
      Real.cos θ ^ 2 • ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0)) +
      (Real.cos θ * Real.sin θ) • ((r ^ 2 / 2 : ℝ) •
        (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (0, 1) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (1, 0))) +
      Real.sin θ ^ 2 • ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1)) := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let a : ℝ := r * Real.cos θ
  let b : ℝ := r * Real.sin θ
  let B := fderiv ℝ (fderiv ℝ f) p₀
  have hh : circlePoint p₀ r θ - p₀ = a • e₁ + b • e₂ := circlePoint_sub_eq_basis p₀ r θ
  have h1 : fderiv ℝ f p₀ (a • e₁ + b • e₂) =
      Real.cos θ • (r • fderiv ℝ f p₀ e₁) + Real.sin θ • (r • fderiv ℝ f p₀ e₂) := by
    simp only [map_add, map_smul, a, b, smul_smul, mul_comm]
  have h2 : (1 / 2 : ℝ) • B (a • e₁ + b • e₂) (a • e₁ + b • e₂) =
      Real.cos θ ^ 2 • ((r ^ 2 / 2 : ℝ) • B e₁ e₁) +
      (Real.cos θ * Real.sin θ) • ((r ^ 2 / 2 : ℝ) • (B e₁ e₂ + B e₂ e₁)) +
      Real.sin θ ^ 2 • ((r ^ 2 / 2 : ℝ) • B e₂ e₂) := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul, a, b]
    rw [show (1 / 2 : ℝ) * (r * Real.cos θ * (r * Real.cos θ)) =
        Real.cos θ ^ 2 * (r ^ 2 / 2) by ring,
      show (1 / 2 : ℝ) * (r * Real.cos θ * (r * Real.sin θ)) =
        (Real.cos θ * Real.sin θ) * (r ^ 2 / 2) by ring,
      show (1 / 2 : ℝ) * (r * Real.sin θ * (r * Real.cos θ)) =
        (Real.cos θ * Real.sin θ) * (r ^ 2 / 2) by ring,
      show (1 / 2 : ℝ) * (r * Real.sin θ * (r * Real.sin θ)) =
        Real.sin θ ^ 2 * (r ^ 2 / 2) by ring]
    abel
  rw [taylorPoly2At, hh, h1]
  change f p₀ + _ + (1 / 2 : ℝ) • B (a • e₁ + b • e₂) (a • e₁ + b • e₂) = _
  rw [h2]
  abel

private lemma taylorPoly3At_circlePoint_eq (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r θ : ℝ) :
    taylorPoly3At f p₀ (circlePoint p₀ r θ - p₀) =
      taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀) +
      Real.cos θ ^ 3 •
        ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (1, 0)) +
      (Real.cos θ ^ 2 * Real.sin θ) • ((r ^ 3 / 6 : ℝ) •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (1, 0) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (1, 0))) +
      (Real.cos θ * Real.sin θ ^ 2) • ((r ^ 3 / 6 : ℝ) •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (1, 0))) +
      Real.sin θ ^ 3 •
        ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (0, 1)) := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let a : ℝ := r * Real.cos θ
  let b : ℝ := r * Real.sin θ
  let T := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀
  have hh : circlePoint p₀ r θ - p₀ = a • e₁ + b • e₂ := circlePoint_sub_eq_basis p₀ r θ
  have h3 : (1 / 6 : ℝ) • T (a • e₁ + b • e₂) (a • e₁ + b • e₂) (a • e₁ + b • e₂) =
      Real.cos θ ^ 3 • ((r ^ 3 / 6 : ℝ) • T e₁ e₁ e₁) +
      (Real.cos θ ^ 2 * Real.sin θ) • ((r ^ 3 / 6 : ℝ) •
        (T e₁ e₁ e₂ + T e₁ e₂ e₁ + T e₂ e₁ e₁)) +
      (Real.cos θ * Real.sin θ ^ 2) • ((r ^ 3 / 6 : ℝ) •
        (T e₁ e₂ e₂ + T e₂ e₁ e₂ + T e₂ e₂ e₁)) +
      Real.sin θ ^ 3 • ((r ^ 3 / 6 : ℝ) • T e₂ e₂ e₂) := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul, a, b]
    rw [show (1 / 6 : ℝ) * (r * Real.cos θ * (r * Real.cos θ * (r * Real.cos θ))) =
        Real.cos θ ^ 3 * (r ^ 3 / 6) by ring,
      show (1 / 6 : ℝ) * (r * Real.cos θ * (r * Real.cos θ * (r * Real.sin θ))) =
        (Real.cos θ ^ 2 * Real.sin θ) * (r ^ 3 / 6) by ring,
      show (1 / 6 : ℝ) * (r * Real.cos θ * (r * Real.sin θ * (r * Real.cos θ))) =
        (Real.cos θ ^ 2 * Real.sin θ) * (r ^ 3 / 6) by ring,
      show (1 / 6 : ℝ) * (r * Real.sin θ * (r * Real.cos θ * (r * Real.cos θ))) =
        (Real.cos θ ^ 2 * Real.sin θ) * (r ^ 3 / 6) by ring,
      show (1 / 6 : ℝ) * (r * Real.cos θ * (r * Real.sin θ * (r * Real.sin θ))) =
        (Real.cos θ * Real.sin θ ^ 2) * (r ^ 3 / 6) by ring,
      show (1 / 6 : ℝ) * (r * Real.sin θ * (r * Real.cos θ * (r * Real.sin θ))) =
        (Real.cos θ * Real.sin θ ^ 2) * (r ^ 3 / 6) by ring,
      show (1 / 6 : ℝ) * (r * Real.sin θ * (r * Real.sin θ * (r * Real.cos θ))) =
        (Real.cos θ * Real.sin θ ^ 2) * (r ^ 3 / 6) by ring,
      show (1 / 6 : ℝ) * (r * Real.sin θ * (r * Real.sin θ * (r * Real.sin θ))) =
        Real.sin θ ^ 3 * (r ^ 3 / 6) by ring]
    abel
  rw [taylorPoly3At, hh]
  change taylorPoly2At f p₀ (a • e₁ + b • e₂) +
      (1 / 6 : ℝ) • T (a • e₁ + b • e₂) (a • e₁ + b • e₂) (a • e₁ + b • e₂) = _
  rw [h3]
  abel

private lemma norm_circleAvg_sub_laplacian_le {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} {R₀ r : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) (hf_c : ContinuousOn f Ω)
    (hr : |r| ≤ R₀) (P R : ℝ → E)
    (hf_eq : ∀ θ : ℝ, f (circlePoint p₀ r θ) = P θ + R θ)
    (hP_c : Continuous P)
    (hP_avg : (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ =
      f p₀ + (r ^ 2 / 4 : ℝ) •
        (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1)))
    {B : ℝ} (hB : ∀ θ : ℝ, ‖R θ‖ ≤ B) :
    ‖circleAvg f p₀ r - (f p₀ + (r ^ 2 / 4 : ℝ) •
      (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1)))‖ ≤ B := by
  have hf_cont : Continuous fun θ ↦ f (circlePoint p₀ r θ) :=
    (hf_c.mono hsub).comp_continuous (continuous_circlePoint p₀ r)
      (fun θ ↦ circlePoint_mem_closedDisk hr θ)
  have hR_c : Continuous R := by
    rw [show R = fun θ ↦ f (circlePoint p₀ r θ) - P θ from
      funext fun θ ↦ by rw [hf_eq θ, add_sub_cancel_left]]
    exact hf_cont.sub hP_c
  rw [← hP_avg, circleAvg_def]
  simp_rw [hf_eq]
  rw [intervalIntegral.integral_add (hP_c.intervalIntegrable _ _) (hR_c.intervalIntegrable _ _),
    smul_add, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), R θ‖ ≤ (2 * Real.pi) * B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Filter.Eventually.of_forall fun θ _ ↦ hB θ) (intervalIntegrable_const (c := B))).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul])

private lemma norm_sub_twoCirclePointApprox_le_of_avg {f : ℝ × ℝ → E} {p₀ : ℝ × ℝ}
    {R₀ R : ℝ} (hR : |R| ≤ R₀) (L : E) {c : ℝ} {k : ℕ}
    (havg : ∀ {r : ℝ}, |r| ≤ R₀ →
      ‖circleAvg f p₀ r - (f p₀ + (r ^ 2 / 4 : ℝ) • L)‖ ≤ c * |r| ^ k) :
    ‖f p₀ - twoCirclePointApprox f p₀ R‖ ≤
      (1 / 3 : ℝ) * (1 + 4 / (2 : ℝ) ^ k) * c * |R| ^ k := by
  have hR2 : |R / 2| ≤ R₀ := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg R]
  let A := circleAvg f p₀ (R / 2) - (f p₀ + ((R / 2) ^ 2 / 4 : ℝ) • L)
  let B := circleAvg f p₀ R - (f p₀ + (R ^ 2 / 4 : ℝ) • L)
  have hdiff : f p₀ - twoCirclePointApprox f p₀ R = (1 / 3 : ℝ) • (B - (4 : ℝ) • A) := by
    dsimp [A, B]
    rw [twoCirclePointApprox_def]
    have hL : (4 : ℝ) * ((R / 2) ^ 2 / 4) = R ^ 2 / 4 := by ring
    simp only [smul_sub, smul_add, smul_smul, hL]
    norm_num
    module
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hA := havg hR2
  have hB := havg hR
  have ha_pow : |R / 2| ^ k = |R| ^ k / (2 : ℝ) ^ k := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_pow]
  have h4A : ‖(4 : ℝ) • A‖ ≤ (4 / (2 : ℝ) ^ k) * c * |R| ^ k := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc 4 * ‖A‖ ≤ 4 * (c * |R / 2| ^ k) := mul_le_mul_of_nonneg_left hA (by norm_num)
      _ = (4 / (2 : ℝ) ^ k) * c * |R| ^ k := by rw [ha_pow]; ring
  calc (1 / 3 : ℝ) * ‖B - (4 : ℝ) • A‖
      ≤ (1 / 3 : ℝ) * (‖B‖ + ‖(4 : ℝ) • A‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (1 / 3 : ℝ) * (c * |R| ^ k + (4 / (2 : ℝ) ^ k) * c * |R| ^ k) := by gcongr
    _ = (1 / 3 : ℝ) * (1 + 4 / (2 : ℝ) ^ k) * c * |R| ^ k := by ring

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integral_one_sub_pow (k : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ k) = 1 / ((k : ℝ) + 1) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ k) (a := (0 : ℝ)) (b := 1) 1
  simp only [sub_zero, sub_self, integral_pow, one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, not_false_eq_true, zero_pow] at hsub
  simpa using hsub

private lemma norm_taylorRemainder2_le_sixth_of_segment {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) {p₀ h : ℝ × ℝ}
    (hseg : segment ℝ p₀ (p₀ + h) ⊆ Ω) {M₃ : ℝ}
    (hM₃ : ∀ z ∈ segment ℝ p₀ (p₀ + h), ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) :
    ‖ContDiff.taylorRemainder2 f p₀ h‖ ≤ (1 / 6 : ℝ) * M₃ * ‖h‖ ^ 3 := by
  have hcdAt : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (2 + 1) f (p₀ + t • h) := fun t ht ↦
    hf.contDiffAt (hΩ.mem_nhds (hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t,
      by module⟩))
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv hcdAt
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply] at hT
  have hrem : ContDiff.taylorRemainder2 f p₀ h =
      (1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 • iteratedFDeriv ℝ 3 f (p₀ + t • h) (fun _ ↦ h) := by
    rw [ContDiff.taylorRemainder2_def, hT, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
    abel
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ 2 • iteratedFDeriv ℝ 3 f (p₀ + t • h) (fun _ ↦ h)‖ ≤
        (1 - t) ^ 2 * (M₃ * ‖h‖ ^ 3) := fun t ht ↦ by
    have hz : p₀ + t • h ∈ segment ℝ p₀ (p₀ + h) :=
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1.le, sub_add_cancel 1 t, by module⟩
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg (1 - t))]
    have hD3 : ‖iteratedFDeriv ℝ 3 f (p₀ + t • h) (fun _ ↦ h)‖ ≤ M₃ * ‖h‖ ^ 3 := by
      have hop : ‖iteratedFDeriv ℝ 3 f (p₀ + t • h) (fun _ ↦ h)‖ ≤
          ‖iteratedFDeriv ℝ 3 f (p₀ + t • h)‖ * ‖h‖ ^ 3 := by
        simpa [Finset.prod_const, Finset.card_fin] using
          (iteratedFDeriv ℝ 3 f (p₀ + t • h)).le_opNorm (fun _ : Fin 3 ↦ h)
      exact hop.trans (mul_le_mul_of_nonneg_right (hM₃ _ hz) (by positivity))
    exact mul_le_mul_of_nonneg_left hD3 (sq_nonneg (1 - t))
  have hint :
      ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ 3 f (p₀ + t • h) (fun _ ↦ h)‖ ≤
        (1 / 3 : ℝ) * (M₃ * ‖h‖ ^ 3) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hpt)
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2 * (M₃ * ‖h‖ ^ 3)).intervalIntegrable
        0 1)).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow 2]
    norm_num
  rw [hrem, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)

private lemma norm_taylorRemainder3_le_twentyFourth_of_segment {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 4 f Ω) {p₀ h : ℝ × ℝ}
    (hseg : segment ℝ p₀ (p₀ + h) ⊆ Ω) {M₄ : ℝ}
    (hM₄ : ∀ z ∈ segment ℝ p₀ (p₀ + h), ‖iteratedFDeriv ℝ 4 f z‖ ≤ M₄) :
    ‖ContDiff.taylorRemainder3 f p₀ h‖ ≤ (1 / 24 : ℝ) * M₄ * ‖h‖ ^ 4 := by
  have hcdAt : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (3 + 1) f (p₀ + t • h) := fun t ht ↦
    hf.contDiffAt (hΩ.mem_nhds (hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t,
      by module⟩))
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv hcdAt
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, show Nat.factorial 3 = 6 by decide, Nat.cast_one,
    Nat.cast_ofNat, inv_one, one_smul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
    iteratedFDeriv_two_apply] at hT
  have h3p : iteratedFDeriv ℝ 3 f p₀ (fun _ ↦ h) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ h h h := by
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]; rfl
  rw [h3p] at hT
  have hrem : ContDiff.taylorRemainder3 f p₀ h =
      (1 / 6 : ℝ) • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 3 • iteratedFDeriv ℝ 4 f (p₀ + t • h) (fun _ ↦ h) := by
    rw [ContDiff.taylorRemainder3_def, hT, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num,
      show (6 : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num]
    abel
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ 3 • iteratedFDeriv ℝ 4 f (p₀ + t • h) (fun _ ↦ h)‖ ≤
        (1 - t) ^ 3 * (M₄ * ‖h‖ ^ 4) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1t3 : 0 ≤ (1 - t) ^ 3 := pow_nonneg h1t 3
    have hz : p₀ + t • h ∈ segment ℝ p₀ (p₀ + h) :=
      ⟨1 - t, t, h1t, ht.1.le, sub_add_cancel 1 t, by module⟩
    rw [norm_smul, Real.norm_of_nonneg h1t3]
    have hD4 : ‖iteratedFDeriv ℝ 4 f (p₀ + t • h) (fun _ ↦ h)‖ ≤ M₄ * ‖h‖ ^ 4 := by
      have hop : ‖iteratedFDeriv ℝ 4 f (p₀ + t • h) (fun _ ↦ h)‖ ≤
          ‖iteratedFDeriv ℝ 4 f (p₀ + t • h)‖ * ‖h‖ ^ 4 := by
        simpa [Finset.prod_const, Finset.card_fin] using
          (iteratedFDeriv ℝ 4 f (p₀ + t • h)).le_opNorm (fun _ : Fin 4 ↦ h)
      exact hop.trans (mul_le_mul_of_nonneg_right (hM₄ _ hz) (by positivity))
    exact mul_le_mul_of_nonneg_left hD4 h1t3
  have hint :
      ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 3 • iteratedFDeriv ℝ 4 f (p₀ + t • h) (fun _ ↦ h)‖ ≤
        (1 / 4 : ℝ) * (M₄ * ‖h‖ ^ 4) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hpt)
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 3 * (M₄ * ‖h‖ ^ 4)).intervalIntegrable
        0 1)).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow 3]
    norm_num
  rw [hrem, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 6)]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)

/-- Local $C^3$ Taylor remainder bound on a circle inside `closedDisk p₀ R₀`:
`‖ContDiff.taylorRemainder2 f p₀ (circlePoint p₀ r θ - p₀)‖ ≤ (1 / 6) * M₃ * |r| ^ 3`. -/
theorem norm_taylorRemainder2_le_of_closedDisk {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) {p₀ : ℝ × ℝ} {R₀ r M₃ : ℝ}
    (hsub : closedDisk p₀ R₀ ⊆ Ω) (hr : |r| ≤ R₀)
    (hM₃ : ∀ z ∈ closedDisk p₀ R₀, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) (θ : ℝ) :
    ‖ContDiff.taylorRemainder2 f p₀ (circlePoint p₀ r θ - p₀)‖ ≤ (1 / 6 : ℝ) * M₃ * |r| ^ 3 := by
  have hM0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ p₀ (center_mem_closedDisk p₀ R₀))
  have hseg : segment ℝ p₀ (p₀ + (circlePoint p₀ r θ - p₀)) ⊆ closedDisk p₀ R₀ :=
    circlePoint_segment_subset_closedDisk hr θ
  have hle := norm_taylorRemainder2_le_sixth_of_segment hΩ hf (hseg.trans hsub)
    (fun z hz ↦ hM₃ z (hseg hz))
  have hnorm3 : ‖circlePoint p₀ r θ - p₀‖ ^ 3 ≤ |r| ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_circlePoint_sub_le p₀ r θ) 3
  exact hle.trans (mul_le_mul_of_nonneg_left hnorm3 (by positivity))

/-- Local $C^4$ Taylor remainder bound on a circle inside `closedDisk p₀ R₀`:
`‖ContDiff.taylorRemainder3 f p₀ (circlePoint p₀ r θ - p₀)‖ ≤ (1 / 24) * M₄ * |r| ^ 4`. -/
theorem norm_taylorRemainder3_le_of_closedDisk {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 4 f Ω) {p₀ : ℝ × ℝ} {R₀ r M₄ : ℝ}
    (hsub : closedDisk p₀ R₀ ⊆ Ω) (hr : |r| ≤ R₀)
    (hM₄ : ∀ z ∈ closedDisk p₀ R₀, ‖iteratedFDeriv ℝ 4 f z‖ ≤ M₄) (θ : ℝ) :
    ‖ContDiff.taylorRemainder3 f p₀ (circlePoint p₀ r θ - p₀)‖ ≤ (1 / 24 : ℝ) * M₄ * |r| ^ 4 := by
  have hM0 : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ p₀ (center_mem_closedDisk p₀ R₀))
  have hseg : segment ℝ p₀ (p₀ + (circlePoint p₀ r θ - p₀)) ⊆ closedDisk p₀ R₀ :=
    circlePoint_segment_subset_closedDisk hr θ
  have hle := norm_taylorRemainder3_le_twentyFourth_of_segment hΩ hf (hseg.trans hsub)
    (fun z hz ↦ hM₄ z (hseg hz))
  have hnorm4 : ‖circlePoint p₀ r θ - p₀‖ ^ 4 ≤ |r| ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_circlePoint_sub_le p₀ r θ) 4
  exact hle.trans (mul_le_mul_of_nonneg_left hnorm4 (by positivity))

private lemma trig_monomial_weighted_eq_quad {n d_w : ℕ} (a b : ℕ) {w : ℝ → ℝ}
    (hw : IsTrigPolyDeg d_w w) (hdeg : d_w + (a + b) < n) (v : E) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • ((Real.cos θ ^ a * Real.sin θ ^ b) • v)) =
      ((2 * Real.pi) / (n : ℝ)) •
        ∑ k : Fin n, w (circleTrapezoidalNode n k) •
          ((Real.cos (circleTrapezoidalNode n k) ^ a *
            Real.sin (circleTrapezoidalNode n k) ^ b) • v) := by
  have hmono : IsTrigPolyDeg (a + b) (fun θ ↦ Real.cos θ ^ a * Real.sin θ ^ b) := by
    simpa using IsTrigPolyDeg.monomial (d := a + b) (a := a) (b := b) le_rfl 1
  have hw_mul : IsTrigPolyDeg (d_w + (a + b))
      (fun θ ↦ w θ * (Real.cos θ ^ a * Real.sin θ ^ b)) := hw.mul hmono
  have hL : (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • ((Real.cos θ ^ a * Real.sin θ ^ b) • v)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * (Real.cos θ ^ a * Real.sin θ ^ b)) • v := by
    simp_rw [smul_smul, intervalIntegral.integral_smul_const]
  have hR : ((2 * Real.pi) / (n : ℝ)) •
        ∑ k : Fin n, w (circleTrapezoidalNode n k) •
          ((Real.cos (circleTrapezoidalNode n k) ^ a *
            Real.sin (circleTrapezoidalNode n k) ^ b) • v) =
      (((2 * Real.pi) / (n : ℝ)) *
        ∑ k : Fin n, w (circleTrapezoidalNode n k) *
          (Real.cos (circleTrapezoidalNode n k) ^ a *
            Real.sin (circleTrapezoidalNode n k) ^ b)) • v := by
    simp_rw [smul_smul, ← Finset.sum_smul, smul_smul]
  rw [hL, hR, integral_trigPoly_eq_trapezoidal hw_mul hdeg]

private lemma taylorPoly2_weighted_eq_quad {n d_w : ℕ} {w : ℝ → ℝ} (hw : IsTrigPolyDeg d_w w)
    (hd : d_w + 2 < n) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        w θ • taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀)) =
      ((2 * Real.pi) / (n : ℝ)) •
        ∑ k : Fin n, w (circleTrapezoidalNode n k) •
          taylorPoly2At f p₀ (circlePoint p₀ r (circleTrapezoidalNode n k) - p₀) := by
  simp_rw [taylorPoly2At_circlePoint_eq]
  have hsplit : ∀ θ : ℝ, w θ • (f p₀ +
      Real.cos θ • (r • fderiv ℝ f p₀ (1, 0)) +
      Real.sin θ • (r • fderiv ℝ f p₀ (0, 1)) +
      Real.cos θ ^ 2 • ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0)) +
      (Real.cos θ * Real.sin θ) • ((r ^ 2 / 2 : ℝ) •
        (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (0, 1) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (1, 0))) +
      Real.sin θ ^ 2 • ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1))) =
      w θ • f p₀ +
      w θ • (Real.cos θ • (r • fderiv ℝ f p₀ (1, 0))) +
      w θ • (Real.sin θ • (r • fderiv ℝ f p₀ (0, 1))) +
      w θ • (Real.cos θ ^ 2 • ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0))) +
      w θ • ((Real.cos θ * Real.sin θ) • ((r ^ 2 / 2 : ℝ) •
        (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (0, 1) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (1, 0)))) +
      w θ • (Real.sin θ ^ 2 • ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1))) :=
    fun θ ↦ by simp only [smul_add]
  simp_rw [hsplit]
  have h00 := trig_monomial_weighted_eq_quad (n := n) (d_w := d_w) 0 0 hw (by omega) (f p₀)
  simp only [pow_zero, mul_one, one_smul] at h00
  have h10 := trig_monomial_weighted_eq_quad (n := n) (d_w := d_w) 1 0 hw (by omega)
    (r • fderiv ℝ f p₀ (1, 0))
  simp only [pow_one, pow_zero, mul_one] at h10
  have h01 := trig_monomial_weighted_eq_quad (n := n) (d_w := d_w) 0 1 hw (by omega)
    (r • fderiv ℝ f p₀ (0, 1))
  simp only [pow_zero, one_mul, pow_one] at h01
  have h20 := trig_monomial_weighted_eq_quad (n := n) (d_w := d_w) 2 0 hw (by omega)
    ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0))
  simp only [pow_zero, mul_one] at h20
  have h11 := trig_monomial_weighted_eq_quad (n := n) (d_w := d_w) 1 1 hw (by omega)
    ((r ^ 2 / 2 : ℝ) •
      (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (0, 1) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (1, 0)))
  simp only [pow_one] at h11
  have h02 := trig_monomial_weighted_eq_quad (n := n) (d_w := d_w) 0 2 hw (by omega)
    ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1))
  simp only [pow_zero, one_mul] at h02
  have hw_c : Continuous w := hw.continuous
  have hi0 : IntervalIntegrable (fun θ ↦ w θ • f p₀) volume 0 (2 * Real.pi) :=
    (hw_c.smul continuous_const).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun θ ↦ w θ • Real.cos θ • (r • fderiv ℝ f p₀ (1, 0)))
      volume 0 (2 * Real.pi) :=
    (hw_c.smul (Real.continuous_cos.smul continuous_const)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ w θ • Real.sin θ • (r • fderiv ℝ f p₀ (0, 1)))
      volume 0 (2 * Real.pi) :=
    (hw_c.smul (Real.continuous_sin.smul continuous_const)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ ↦ w θ • Real.cos θ ^ 2 •
      ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0))) volume 0 (2 * Real.pi) :=
    (hw_c.smul ((Real.continuous_cos.pow 2).smul continuous_const)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun θ ↦ w θ • (Real.cos θ * Real.sin θ) • ((r ^ 2 / 2 : ℝ) •
      (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (0, 1) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (1, 0))))
      volume 0 (2 * Real.pi) :=
    (hw_c.smul ((Real.continuous_cos.mul Real.continuous_sin).smul
      continuous_const)).intervalIntegrable _ _
  have hi5 : IntervalIntegrable (fun θ ↦ w θ • Real.sin θ ^ 2 •
      ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1))) volume 0 (2 * Real.pi) :=
    (hw_c.smul ((Real.continuous_sin.pow 2).smul continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((((hi0.add hi1).add hi2).add hi3).add hi4) hi5,
    intervalIntegral.integral_add (((hi0.add hi1).add hi2).add hi3) hi4,
    intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1]
  rw [h00, h10, h01, h20, h11, h02]
  simp_rw [Finset.sum_add_distrib, smul_add]

private lemma taylorPoly3_weighted_eq_quad {n d_w : ℕ} {w : ℝ → ℝ} (hw : IsTrigPolyDeg d_w w)
    (hd : d_w + 3 < n) (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        w θ • taylorPoly3At f p₀ (circlePoint p₀ r θ - p₀)) =
      ((2 * Real.pi) / (n : ℝ)) •
        ∑ k : Fin n, w (circleTrapezoidalNode n k) •
          taylorPoly3At f p₀ (circlePoint p₀ r (circleTrapezoidalNode n k) - p₀) := by
  have h2 := taylorPoly2_weighted_eq_quad (n := n) (d_w := d_w) hw (by omega) f p₀ r
  simp_rw [taylorPoly3At_circlePoint_eq]
  have hsplit : ∀ θ : ℝ, w θ • (taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀) +
      Real.cos θ ^ 3 •
        ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (1, 0)) +
      (Real.cos θ ^ 2 * Real.sin θ) • ((r ^ 3 / 6 : ℝ) •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (1, 0) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (1, 0))) +
      (Real.cos θ * Real.sin θ ^ 2) • ((r ^ 3 / 6 : ℝ) •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (1, 0))) +
      Real.sin θ ^ 3 •
        ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (0, 1))) =
      w θ • taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀) +
      w θ • (Real.cos θ ^ 3 •
        ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (1, 0))) +
      w θ • ((Real.cos θ ^ 2 * Real.sin θ) • ((r ^ 3 / 6 : ℝ) •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (1, 0) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (1, 0)))) +
      w θ • ((Real.cos θ * Real.sin θ ^ 2) • ((r ^ 3 / 6 : ℝ) •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (1, 0)))) +
      w θ • (Real.sin θ ^ 3 •
        ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (0, 1))) :=
    fun θ ↦ by simp only [smul_add]
  simp_rw [hsplit]
  have h30 := trig_monomial_weighted_eq_quad (n := n) (d_w := d_w) 3 0 hw (by omega)
    ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (1, 0))
  simp only [pow_zero, mul_one] at h30
  have h21 := trig_monomial_weighted_eq_quad (n := n) (d_w := d_w) 2 1 hw (by omega)
    ((r ^ 3 / 6 : ℝ) •
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (0, 1) +
       fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (1, 0) +
       fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (1, 0)))
  simp only [pow_one] at h21
  have h12 := trig_monomial_weighted_eq_quad (n := n) (d_w := d_w) 1 2 hw (by omega)
    ((r ^ 3 / 6 : ℝ) •
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (0, 1) +
       fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (0, 1) +
       fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (1, 0)))
  simp only [pow_one] at h12
  have h03 := trig_monomial_weighted_eq_quad (n := n) (d_w := d_w) 0 3 hw (by omega)
    ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (0, 1))
  simp only [pow_zero, one_mul] at h03
  have hw_c : Continuous w := hw.continuous
  have hc2 : Continuous fun θ ↦ taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀) := by
    simp_rw [taylorPoly2At_circlePoint_eq]; fun_prop
  have hi2 : IntervalIntegrable
      (fun θ ↦ w θ • taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀)) volume 0 (2 * Real.pi) :=
    (hw_c.smul hc2).intervalIntegrable _ _
  have hi30 : IntervalIntegrable (fun θ ↦ w θ • Real.cos θ ^ 3 •
      ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (1, 0)))
      volume 0 (2 * Real.pi) :=
    (hw_c.smul ((Real.continuous_cos.pow 3).smul continuous_const)).intervalIntegrable _ _
  have hi21 : IntervalIntegrable (fun θ ↦ w θ • (Real.cos θ ^ 2 * Real.sin θ) •
      ((r ^ 3 / 6 : ℝ) •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (1, 0) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (1, 0))))
      volume 0 (2 * Real.pi) :=
    (hw_c.smul (((Real.continuous_cos.pow 2).mul Real.continuous_sin).smul
      continuous_const)).intervalIntegrable _ _
  have hi12 : IntervalIntegrable (fun θ ↦ w θ • (Real.cos θ * Real.sin θ ^ 2) •
      ((r ^ 3 / 6 : ℝ) •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (1, 0))))
      volume 0 (2 * Real.pi) :=
    (hw_c.smul ((Real.continuous_cos.mul (Real.continuous_sin.pow 2)).smul
      continuous_const)).intervalIntegrable _ _
  have hi03 : IntervalIntegrable (fun θ ↦ w θ • Real.sin θ ^ 3 •
      ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (0, 1)))
      volume 0 (2 * Real.pi) :=
    (hw_c.smul ((Real.continuous_sin.pow 3).smul continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (((hi2.add hi30).add hi21).add hi12) hi03,
    intervalIntegral.integral_add ((hi2.add hi30).add hi21) hi12,
    intervalIntegral.integral_add (hi2.add hi30) hi21,
    intervalIntegral.integral_add hi2 hi30]
  rw [h2, h30, h21, h12, h03]
  simp_rw [Finset.sum_add_distrib, smul_add]

omit [CompleteSpace E] in
private lemma norm_circleWeightedIntegral_sub_quad_le_of_split {n : ℕ} (hn : 0 < n)
    {w : ℝ → ℝ} {W : ℝ} (hW : ∀ θ : ℝ, |w θ| ≤ W)
    {f : ℝ × ℝ → E} {p₀ : ℝ × ℝ} {r : ℝ} (P R : ℝ → E)
    (hf_eq : ∀ θ : ℝ, f (circlePoint p₀ r θ) = P θ + R θ)
    (hP_int : IntervalIntegrable (fun θ ↦ w θ • P θ) volume 0 (2 * Real.pi))
    (hR_int : IntervalIntegrable (fun θ ↦ w θ • R θ) volume 0 (2 * Real.pi))
    (hP_exact : (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • P θ) =
      ((2 * Real.pi) / (n : ℝ)) •
        ∑ k : Fin n, w (circleTrapezoidalNode n k) • P (circleTrapezoidalNode n k))
    {B : ℝ} (hB : ∀ θ : ℝ, ‖R θ‖ ≤ B) :
    ‖circleWeightedIntegral w f p₀ r - circleWeightedQuad n w f p₀ r‖ ≤ 4 * Real.pi * W * B := by
  have hW0 : 0 ≤ W := (abs_nonneg (w 0)).trans (hW 0)
  have hsplit : circleWeightedIntegral w f p₀ r - circleWeightedQuad n w f p₀ r =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • R θ) -
        ((2 * Real.pi) / (n : ℝ)) •
          ∑ k : Fin n, w (circleTrapezoidalNode n k) • R (circleTrapezoidalNode n k) := by
    rw [circleWeightedIntegral_def, circleWeightedQuad_def]
    simp_rw [hf_eq, smul_add, Finset.sum_add_distrib]
    have hadd : (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • P θ + w θ • R θ) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • P θ) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • R θ :=
      intervalIntegral.integral_add hP_int hR_int
    rw [hadd, hP_exact, smul_add]
    abel
  have hR_bd : ∀ θ : ℝ, ‖w θ • R θ‖ ≤ W * B := fun θ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hW θ) (hB θ) (norm_nonneg _) hW0
  have hint_bd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), w θ • R θ‖ ≤ 2 * Real.pi * W * B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Filter.Eventually.of_forall fun θ _ ↦ hR_bd θ)
      (intervalIntegrable_const (c := W * B))).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hsum_bd : ‖((2 * Real.pi) / (n : ℝ)) •
      ∑ k : Fin n, w (circleTrapezoidalNode n k) • R (circleTrapezoidalNode n k)‖ ≤
      2 * Real.pi * W * B := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖∑ k : Fin n, w (circleTrapezoidalNode n k) • R (circleTrapezoidalNode n k)‖ ≤
        (n : ℝ) * (W * B) := by
      calc ‖∑ k : Fin n, w (circleTrapezoidalNode n k) • R (circleTrapezoidalNode n k)‖
          ≤ ∑ k : Fin n, ‖w (circleTrapezoidalNode n k) • R (circleTrapezoidalNode n k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k : Fin n, W * B := Finset.sum_le_sum fun k _ ↦ hR_bd (circleTrapezoidalNode n k)
        _ = (n : ℝ) * (W * B) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc ((2 * Real.pi) / (n : ℝ)) *
          ‖∑ k : Fin n, w (circleTrapezoidalNode n k) • R (circleTrapezoidalNode n k)‖
        ≤ ((2 * Real.pi) / (n : ℝ)) * ((n : ℝ) * (W * B)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * Real.pi * W * B := by field_simp [hn_ne]
  rw [hsplit]
  exact (norm_sub_le _ _).trans ((add_le_add hint_bd hsum_bd).trans_eq (by ring))

/-- **General $C^3$ weighted periodic trapezoidal error bound**: for any trigonometric polynomial
weight `w` of degree `≤ d_w` bounded by `|w θ| ≤ W`, any `n > d_w + 2`, and `f ∈ C^3(Ω)` with
`closedDisk p₀ R₀ ⊆ Ω` and `‖D³ f‖ ≤ M₃` on `closedDisk p₀ R₀`,
`‖circleWeightedIntegral w f p₀ r - circleWeightedQuad n w f p₀ r‖ ≤ (2π / 3) * W * M₃ * |r|^3`. -/
theorem norm_circleWeightedIntegral_sub_quad_le {n d_w : ℕ} {w : ℝ → ℝ}
    (hw : IsTrigPolyDeg d_w w) (hd : d_w + 2 < n) {W : ℝ} (hW : ∀ θ : ℝ, |w θ| ≤ W)
    {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω)
    {p₀ : ℝ × ℝ} {R₀ r M₃ : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) (hr : |r| ≤ R₀)
    (hM₃ : ∀ z ∈ closedDisk p₀ R₀, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) :
    ‖circleWeightedIntegral w f p₀ r - circleWeightedQuad n w f p₀ r‖ ≤
      (2 * Real.pi / 3 : ℝ) * W * M₃ * |r| ^ 3 := by
  let P : ℝ → E := fun θ ↦ taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀)
  let R : ℝ → E := fun θ ↦ ContDiff.taylorRemainder2 f p₀ (circlePoint p₀ r θ - p₀)
  have hf_eq : ∀ θ : ℝ, f (circlePoint p₀ r θ) = P θ + R θ := fun θ ↦ by
    simpa only [add_sub_cancel] using add_taylorRemainder2_eq f p₀ (circlePoint p₀ r θ - p₀)
  have hP_c : Continuous P := by dsimp [P]; simp_rw [taylorPoly2At_circlePoint_eq]; fun_prop
  have hf_c : Continuous fun θ ↦ f (circlePoint p₀ r θ) :=
    (hf.continuousOn.mono hsub).comp_continuous (continuous_circlePoint p₀ r)
      (fun θ ↦ circlePoint_mem_closedDisk hr θ)
  have hR_c : Continuous R := by
    rw [show R = fun θ ↦ f (circlePoint p₀ r θ) - P θ from
      funext fun θ ↦ by rw [hf_eq θ, add_sub_cancel_left]]
    exact hf_c.sub hP_c
  refine (norm_circleWeightedIntegral_sub_quad_le_of_split (by omega) hW P R hf_eq
    ((hw.continuous.smul hP_c).intervalIntegrable _ _)
    ((hw.continuous.smul hR_c).intervalIntegrable _ _)
    (taylorPoly2_weighted_eq_quad hw hd f p₀ r)
    (fun θ ↦ norm_taylorRemainder2_le_of_closedDisk hΩ hf hsub hr hM₃ θ)).trans_eq (by ring)

/-- Existential $C^3$ weighted periodic trapezoidal error bound on `closedDisk p₀ R₀`:
there exists `C ≥ 0` such that
`‖circleWeightedIntegral w f p₀ r - circleWeightedQuad n w f p₀ r‖ ≤ C * |r| ^ 3`
for all `|r| ≤ R₀`. -/
theorem exists_norm_circleWeightedIntegral_sub_quad_le {n d_w : ℕ} {w : ℝ → ℝ}
    (hw : IsTrigPolyDeg d_w w) (hd : d_w + 2 < n) {W : ℝ} (hW : ∀ θ : ℝ, |w θ| ≤ W)
    {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω)
    {p₀ : ℝ × ℝ} {R₀ : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R₀ →
      ‖circleWeightedIntegral w f p₀ r - circleWeightedQuad n w f p₀ r‖ ≤ C * |r| ^ 3 := by
  have hW0 : 0 ≤ W := (abs_nonneg (w 0)).trans (hW 0)
  obtain ⟨M₃, hM₃0, hM₃⟩ := exists_bound_iteratedFDeriv_on_closedDisk hΩ hf hsub
  exact ⟨(2 * Real.pi / 3 : ℝ) * W * M₃, by positivity,
    fun r hr ↦ norm_circleWeightedIntegral_sub_quad_le hw hd hW hΩ hf hsub hr hM₃⟩

/-- **General $C^4$ weighted periodic trapezoidal error bound**: for any trigonometric polynomial
weight `w` of degree `≤ d_w` bounded by `|w θ| ≤ W`, any `n > d_w + 3`, and `f ∈ C^4(Ω)` with
`closedDisk p₀ R₀ ⊆ Ω` and `‖D⁴ f‖ ≤ M₄` on `closedDisk p₀ R₀`,
`‖circleWeightedIntegral w f p₀ r - circleWeightedQuad n w f p₀ r‖ ≤ (π / 6) * W * M₄ * |r|^4`. -/
theorem norm_circleWeightedIntegral_sub_quad_le_four {n d_w : ℕ} {w : ℝ → ℝ}
    (hw : IsTrigPolyDeg d_w w) (hd : d_w + 3 < n) {W : ℝ} (hW : ∀ θ : ℝ, |w θ| ≤ W)
    {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 4 f Ω)
    {p₀ : ℝ × ℝ} {R₀ r M₄ : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) (hr : |r| ≤ R₀)
    (hM₄ : ∀ z ∈ closedDisk p₀ R₀, ‖iteratedFDeriv ℝ 4 f z‖ ≤ M₄) :
    ‖circleWeightedIntegral w f p₀ r - circleWeightedQuad n w f p₀ r‖ ≤
      (Real.pi / 6 : ℝ) * W * M₄ * |r| ^ 4 := by
  let P : ℝ → E := fun θ ↦ taylorPoly3At f p₀ (circlePoint p₀ r θ - p₀)
  let R : ℝ → E := fun θ ↦ ContDiff.taylorRemainder3 f p₀ (circlePoint p₀ r θ - p₀)
  have hf_eq : ∀ θ : ℝ, f (circlePoint p₀ r θ) = P θ + R θ := fun θ ↦ by
    simpa only [add_sub_cancel] using add_taylorRemainder3_eq f p₀ (circlePoint p₀ r θ - p₀)
  have hP_c : Continuous P := by
    dsimp [P]; simp_rw [taylorPoly3At_circlePoint_eq, taylorPoly2At_circlePoint_eq]; fun_prop
  have hf_c : Continuous fun θ ↦ f (circlePoint p₀ r θ) :=
    (hf.continuousOn.mono hsub).comp_continuous (continuous_circlePoint p₀ r)
      (fun θ ↦ circlePoint_mem_closedDisk hr θ)
  have hR_c : Continuous R := by
    rw [show R = fun θ ↦ f (circlePoint p₀ r θ) - P θ from
      funext fun θ ↦ by rw [hf_eq θ, add_sub_cancel_left]]
    exact hf_c.sub hP_c
  refine (norm_circleWeightedIntegral_sub_quad_le_of_split (by omega) hW P R hf_eq
    ((hw.continuous.smul hP_c).intervalIntegrable _ _)
    ((hw.continuous.smul hR_c).intervalIntegrable _ _)
    (taylorPoly3_weighted_eq_quad hw hd f p₀ r)
    (fun θ ↦ norm_taylorRemainder3_le_of_closedDisk hΩ hf hsub hr hM₄ θ)).trans_eq (by ring)

/-- Existential $C^4$ weighted periodic trapezoidal error bound on `closedDisk p₀ R₀`. -/
theorem exists_norm_circleWeightedIntegral_sub_quad_le_four {n d_w : ℕ} {w : ℝ → ℝ}
    (hw : IsTrigPolyDeg d_w w) (hd : d_w + 3 < n) {W : ℝ} (hW : ∀ θ : ℝ, |w θ| ≤ W)
    {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 4 f Ω)
    {p₀ : ℝ × ℝ} {R₀ : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R₀ →
      ‖circleWeightedIntegral w f p₀ r - circleWeightedQuad n w f p₀ r‖ ≤ C * |r| ^ 4 := by
  have hW0 : 0 ≤ W := (abs_nonneg (w 0)).trans (hW 0)
  obtain ⟨M₄, hM₄0, hM₄⟩ := exists_bound_iteratedFDeriv_on_closedDisk hΩ hf hsub
  exact ⟨(Real.pi / 6 : ℝ) * W * M₄, by positivity,
    fun r hr ↦ norm_circleWeightedIntegral_sub_quad_le_four hw hd hW hΩ hf hsub hr hM₄⟩

/-- Unweighted $C^3$ periodic trapezoidal circle quadrature error bound for all `n ≥ 3`
(in particular `n = 4` and `n = 8`). -/
theorem norm_circleIntegral_sub_trapezoidalQuad_le {n : ℕ} (hn : 2 < n)
    {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω)
    {p₀ : ℝ × ℝ} {R₀ r M₃ : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) (hr : |r| ≤ R₀)
    (hM₃ : ∀ z ∈ closedDisk p₀ R₀, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) :
    ‖(∫ θ in (0 : ℝ)..(2 * Real.pi), f (circlePoint p₀ r θ)) -
        circleTrapezoidalQuad n f p₀ r‖ ≤ (2 * Real.pi / 3 : ℝ) * M₃ * |r| ^ 3 := by
  have h := norm_circleWeightedIntegral_sub_quad_le (n := n) (d_w := 0)
    (isTrigPolyDeg_const 1 0) hn (W := 1) (fun _ ↦ by norm_num) hΩ hf hsub hr hM₃
  simpa only [circleWeightedIntegral_def, one_smul, circleWeightedQuad_one, mul_one] using h

/-- Existential unweighted $C^3$ circle trapezoidal error bound for all `n ≥ 3`
(including `n = 4` and `n = 8`). -/
theorem exists_norm_circleIntegral_sub_trapezoidalQuad_le {n : ℕ} (hn : 2 < n)
    {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω)
    {p₀ : ℝ × ℝ} {R₀ : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R₀ →
      ‖(∫ θ in (0 : ℝ)..(2 * Real.pi), f (circlePoint p₀ r θ)) -
          circleTrapezoidalQuad n f p₀ r‖ ≤ C * |r| ^ 3 := by
  obtain ⟨M₃, hM₃0, hM₃⟩ := exists_bound_iteratedFDeriv_on_closedDisk hΩ hf hsub
  exact ⟨(2 * Real.pi / 3 : ℝ) * M₃, by positivity,
    fun r hr ↦ norm_circleIntegral_sub_trapezoidalQuad_le hn hΩ hf hsub hr hM₃⟩

/-- Existential unweighted $C^4$ circle trapezoidal error bound for all `n ≥ 4`. -/
theorem exists_norm_circleIntegral_sub_trapezoidalQuad_le_four {n : ℕ} (hn : 3 < n)
    {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 4 f Ω)
    {p₀ : ℝ × ℝ} {R₀ : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R₀ →
      ‖(∫ θ in (0 : ℝ)..(2 * Real.pi), f (circlePoint p₀ r θ)) -
          circleTrapezoidalQuad n f p₀ r‖ ≤ C * |r| ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_circleWeightedIntegral_sub_quad_le_four (n := n) (d_w := 0)
    (isTrigPolyDeg_const 1 0) hn (W := 1) (fun _ ↦ by norm_num) hΩ hf hsub
  refine ⟨C, hC0, fun r hr ↦ ?_⟩
  simpa only [circleWeightedIntegral_def, one_smul, circleWeightedQuad_one] using hC r hr

/-- Normalized circle average trapezoidal error bound:
`‖circleAvg f p₀ r - circleTrapezoidalAvg n f p₀ r‖ ≤ (1 / 3) * M₃ * |r| ^ 3` for `n ≥ 3`. -/
theorem norm_circleAvg_sub_trapezoidalAvg_le {n : ℕ} (hn : 2 < n)
    {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω)
    {p₀ : ℝ × ℝ} {R₀ r M₃ : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) (hr : |r| ≤ R₀)
    (hM₃ : ∀ z ∈ closedDisk p₀ R₀, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) :
    ‖circleAvg f p₀ r - circleTrapezoidalAvg n f p₀ r‖ ≤ (1 / 3 : ℝ) * M₃ * |r| ^ 3 := by
  have hM0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ p₀ (center_mem_closedDisk p₀ R₀))
  have hscale : circleAvg f p₀ r - circleTrapezoidalAvg n f p₀ r =
      (2 * Real.pi)⁻¹ •
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), f (circlePoint p₀ r θ)) -
          circleTrapezoidalQuad n f p₀ r) := by
    rw [circleAvg_def, circleTrapezoidalQuad_eq_two_pi_smul_avg, smul_sub, smul_smul,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint := norm_circleIntegral_sub_trapezoidalQuad_le hn hΩ hf hsub hr hM₃
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
  field_simp [Real.pi_ne_zero]

private lemma circleAvg_taylorPoly2At_eq (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleAvg (fun q ↦ taylorPoly2At f p₀ (q - p₀)) p₀ r =
      f p₀ + (r ^ 2 / 4 : ℝ) •
        (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1)) := by
  rw [circleAvg_def]
  simp_rw [taylorPoly2At_circlePoint_eq]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ f p₀) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun θ ↦ Real.cos θ • (r • fderiv ℝ f p₀ (1, 0)))
      volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.smul continuous_const).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ Real.sin θ • (r • fderiv ℝ f p₀ (0, 1)))
      volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.smul continuous_const).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2 •
      ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0))) volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).smul continuous_const).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun θ ↦ (Real.cos θ * Real.sin θ) • ((r ^ 2 / 2 : ℝ) •
      (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (0, 1) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (1, 0))))
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.mul Real.continuous_sin).smul continuous_const).intervalIntegrable _ _
  have hi5 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2 •
      ((r ^ 2 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1))) volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.pow 2).smul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((((hi0.add hi1).add hi2).add hi3).add hi4) hi5,
    intervalIntegral.integral_add (((hi0.add hi1).add hi2).add hi3) hi4,
    intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1]
  simp only [intervalIntegral.integral_smul_const, intervalIntegral.integral_const, sub_zero,
    integral_cos_two_pi, integral_sin_two_pi, integral_cos_sq_two_pi, integral_sin_sq_two_pi,
    integral_cos_mul_sin_two_pi, zero_smul, add_zero]
  simp only [smul_add, smul_smul]
  have hpi0 : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'
  have hpi1 : (2 * Real.pi)⁻¹ * (Real.pi * (r ^ 2 / 2)) = r ^ 2 / 4 := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hpi0, hpi1, one_smul]
  abel

private lemma circleAvg_taylorPoly3At_eq (f : ℝ × ℝ → E) (p₀ : ℝ × ℝ) (r : ℝ) :
    circleAvg (fun q ↦ taylorPoly3At f p₀ (q - p₀)) p₀ r =
      f p₀ + (r ^ 2 / 4 : ℝ) •
        (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1)) := by
  rw [circleAvg_def]
  simp_rw [taylorPoly3At_circlePoint_eq]
  have hc2 : Continuous fun θ ↦ taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀) := by
    simp_rw [taylorPoly2At_circlePoint_eq]; fun_prop
  have hi2 : IntervalIntegrable (fun θ ↦ taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀))
      volume 0 (2 * Real.pi) :=
    hc2.intervalIntegrable _ _
  have hi30 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 3 •
      ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (1, 0)))
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.pow 3).smul continuous_const).intervalIntegrable _ _
  have hi21 : IntervalIntegrable (fun θ ↦ (Real.cos θ ^ 2 * Real.sin θ) •
      ((r ^ 3 / 6 : ℝ) •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (1, 0) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (1, 0) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (1, 0))))
      volume 0 (2 * Real.pi) :=
    (((Real.continuous_cos.pow 2).mul Real.continuous_sin).smul
      continuous_const).intervalIntegrable _ _
  have hi12 : IntervalIntegrable (fun θ ↦ (Real.cos θ * Real.sin θ ^ 2) •
      ((r ^ 3 / 6 : ℝ) •
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (1, 0) (0, 1) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (1, 0) (0, 1) +
         fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (1, 0))))
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.mul (Real.continuous_sin.pow 2)).smul
      continuous_const).intervalIntegrable _ _
  have hi03 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 3 •
      ((r ^ 3 / 6 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p₀ (0, 1) (0, 1) (0, 1)))
      volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.pow 3).smul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (((hi2.add hi30).add hi21).add hi12) hi03,
    intervalIntegral.integral_add ((hi2.add hi30).add hi21) hi12,
    intervalIntegral.integral_add (hi2.add hi30) hi21,
    intervalIntegral.integral_add hi2 hi30]
  simp only [intervalIntegral.integral_smul_const, integral_cos_cube_two_pi,
    integral_sin_cube_two_pi, integral_cos_sq_mul_sin_two_pi, integral_cos_mul_sin_sq_two_pi,
    zero_smul, add_zero]
  simpa only [circleAvg_def] using circleAvg_taylorPoly2At_eq f p₀ r

/-- **Two-circle third-order point recovery (`$C^3$` sharp constant $1/12$)**:
if `f ∈ C^3(Ω)` with `closedDisk p₀ R₀ ⊆ Ω`, `|R| ≤ R₀`, and `‖D³ f‖ ≤ M₃` on `closedDisk p₀ R₀`,
then `‖f p₀ - twoCirclePointApprox f p₀ R‖ ≤ (1 / 12) * M₃ * |R| ^ 3`. -/
theorem norm_sub_twoCirclePointApprox_le {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) {p₀ : ℝ × ℝ} {R₀ R M₃ : ℝ}
    (hsub : closedDisk p₀ R₀ ⊆ Ω) (hR : |R| ≤ R₀)
    (hM₃ : ∀ z ∈ closedDisk p₀ R₀, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) :
    ‖f p₀ - twoCirclePointApprox f p₀ R‖ ≤ (1 / 12 : ℝ) * M₃ * |R| ^ 3 := by
  have hM0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ p₀ (center_mem_closedDisk p₀ R₀))
  have havg : ∀ {r : ℝ}, |r| ≤ R₀ →
      ‖circleAvg f p₀ r - (f p₀ + (r ^ 2 / 4 : ℝ) •
        (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1)))‖ ≤
        ((1 / 6 : ℝ) * M₃) * |r| ^ 3 := fun {r} hr ↦ by
    have hP_c : Continuous fun θ ↦ taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀) := by
      simp_rw [taylorPoly2At_circlePoint_eq]; fun_prop
    refine (norm_circleAvg_sub_laplacian_le hsub hf.continuousOn hr
      (fun θ ↦ taylorPoly2At f p₀ (circlePoint p₀ r θ - p₀))
      (fun θ ↦ ContDiff.taylorRemainder2 f p₀ (circlePoint p₀ r θ - p₀))
      (fun θ ↦ by
        simpa only [add_sub_cancel] using add_taylorRemainder2_eq f p₀ (circlePoint p₀ r θ - p₀))
      hP_c
      (by simpa only [circleAvg_def] using circleAvg_taylorPoly2At_eq f p₀ r)
      (fun θ ↦ norm_taylorRemainder2_le_of_closedDisk hΩ hf hsub hr hM₃ θ)).trans_eq (by ring)
  exact (norm_sub_twoCirclePointApprox_le_of_avg (k := 3) hR _ havg).trans_eq (by ring)

/-- Existential $C^3$ two-circle point recovery bound: there exists `C ≥ 0` such that
`‖f p₀ - twoCirclePointApprox f p₀ R‖ ≤ C * |R| ^ 3` for all `|R| ≤ R₀`. -/
theorem exists_norm_sub_twoCirclePointApprox_le {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) {p₀ : ℝ × ℝ} {R₀ : ℝ}
    (hsub : closedDisk p₀ R₀ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, |R| ≤ R₀ → ‖f p₀ - twoCirclePointApprox f p₀ R‖ ≤ C * |R| ^ 3 := by
  obtain ⟨M₃, hM₃0, hM₃⟩ := exists_bound_iteratedFDeriv_on_closedDisk hΩ hf hsub
  exact ⟨(1 / 12 : ℝ) * M₃, by positivity,
    fun R hR ↦ norm_sub_twoCirclePointApprox_le hΩ hf hsub hR hM₃⟩

/-- **Two-circle fourth-order point recovery (`$C^4$` sharp constant $5/288$)**:
if `f ∈ C^4(Ω)` with `closedDisk p₀ R₀ ⊆ Ω`, `|R| ≤ R₀`, and `‖D⁴ f‖ ≤ M₄` on `closedDisk p₀ R₀`,
then `‖f p₀ - twoCirclePointApprox f p₀ R‖ ≤ (5 / 288) * M₄ * |R| ^ 4`. -/
theorem norm_sub_twoCirclePointApprox_le_four {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 4 f Ω) {p₀ : ℝ × ℝ} {R₀ R M₄ : ℝ}
    (hsub : closedDisk p₀ R₀ ⊆ Ω) (hR : |R| ≤ R₀)
    (hM₄ : ∀ z ∈ closedDisk p₀ R₀, ‖iteratedFDeriv ℝ 4 f z‖ ≤ M₄) :
    ‖f p₀ - twoCirclePointApprox f p₀ R‖ ≤ (5 / 288 : ℝ) * M₄ * |R| ^ 4 := by
  have hM0 : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ p₀ (center_mem_closedDisk p₀ R₀))
  have havg : ∀ {r : ℝ}, |r| ≤ R₀ →
      ‖circleAvg f p₀ r - (f p₀ + (r ^ 2 / 4 : ℝ) •
        (fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (1, 0) + fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (0, 1)))‖ ≤
        ((1 / 24 : ℝ) * M₄) * |r| ^ 4 := fun {r} hr ↦ by
    have hP_c : Continuous fun θ ↦ taylorPoly3At f p₀ (circlePoint p₀ r θ - p₀) := by
      simp_rw [taylorPoly3At_circlePoint_eq, taylorPoly2At_circlePoint_eq]; fun_prop
    refine (norm_circleAvg_sub_laplacian_le hsub hf.continuousOn hr
      (fun θ ↦ taylorPoly3At f p₀ (circlePoint p₀ r θ - p₀))
      (fun θ ↦ ContDiff.taylorRemainder3 f p₀ (circlePoint p₀ r θ - p₀))
      (fun θ ↦ by
        simpa only [add_sub_cancel] using add_taylorRemainder3_eq f p₀ (circlePoint p₀ r θ - p₀))
      hP_c
      (by simpa only [circleAvg_def] using circleAvg_taylorPoly3At_eq f p₀ r)
      (fun θ ↦ norm_taylorRemainder3_le_of_closedDisk hΩ hf hsub hr hM₄ θ)).trans_eq (by ring)
  exact (norm_sub_twoCirclePointApprox_le_of_avg (k := 4) hR _ havg).trans_eq (by ring)

/-- Existential $C^4$ two-circle point recovery bound: there exists `C ≥ 0` such that
`‖f p₀ - twoCirclePointApprox f p₀ R‖ ≤ C * |R| ^ 4` for all `|R| ≤ R₀`. -/
theorem exists_norm_sub_twoCirclePointApprox_le_four {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 4 f Ω) {p₀ : ℝ × ℝ} {R₀ : ℝ}
    (hsub : closedDisk p₀ R₀ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, |R| ≤ R₀ → ‖f p₀ - twoCirclePointApprox f p₀ R‖ ≤ C * |R| ^ 4 := by
  obtain ⟨M₄, hM₄0, hM₄⟩ := exists_bound_iteratedFDeriv_on_closedDisk hΩ hf hsub
  exact ⟨(5 / 288 : ℝ) * M₄, by positivity,
    fun R hR ↦ norm_sub_twoCirclePointApprox_le_four hΩ hf hsub hR hM₄⟩

/-- **Fully discrete two-circle trapezoidal point recovery bound**: for all `n ≥ 3`
(in particular `n = 4, 8`) and `f ∈ C^3(Ω)` with `closedDisk p₀ R₀ ⊆ Ω`,
`‖f p₀ - twoCircleTrapezoidalApprox n f p₀ R‖ ≤ (1 / 4) * M₃ * |R| ^ 3`. -/
theorem norm_sub_twoCircleTrapezoidalApprox_le {n : ℕ} (hn : 2 < n)
    {f : ℝ × ℝ → E} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω)
    {p₀ : ℝ × ℝ} {R₀ R M₃ : ℝ} (hsub : closedDisk p₀ R₀ ⊆ Ω) (hR : |R| ≤ R₀)
    (hM₃ : ∀ z ∈ closedDisk p₀ R₀, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) :
    ‖f p₀ - twoCircleTrapezoidalApprox n f p₀ R‖ ≤ (1 / 4 : ℝ) * M₃ * |R| ^ 3 := by
  have hM0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ p₀ (center_mem_closedDisk p₀ R₀))
  have hR2 : |R / 2| ≤ R₀ := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg R]
  have h1 := norm_sub_twoCirclePointApprox_le hΩ hf hsub hR hM₃
  have hA := norm_circleAvg_sub_trapezoidalAvg_le hn hΩ hf hsub hR2 hM₃
  have hB := norm_circleAvg_sub_trapezoidalAvg_le hn hΩ hf hsub hR hM₃
  have hdiff : twoCirclePointApprox f p₀ R - twoCircleTrapezoidalApprox n f p₀ R =
      (1 / 3 : ℝ) • ((4 : ℝ) • (circleAvg f p₀ (R / 2) - circleTrapezoidalAvg n f p₀ (R / 2)) -
        (circleAvg f p₀ R - circleTrapezoidalAvg n f p₀ R)) := by
    rw [twoCirclePointApprox_def, twoCircleTrapezoidalApprox_def]; module
  have hdisc : ‖twoCirclePointApprox f p₀ R - twoCircleTrapezoidalApprox n f p₀ R‖ ≤
      (1 / 6 : ℝ) * M₃ * |R| ^ 3 := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have ha3 : |R / 2| ^ 3 = |R| ^ 3 / 8 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_pow]; norm_num
    have h4A : ‖(4 : ℝ) • (circleAvg f p₀ (R / 2) - circleTrapezoidalAvg n f p₀ (R / 2))‖ ≤
        (1 / 6 : ℝ) * M₃ * |R| ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc 4 * ‖circleAvg f p₀ (R / 2) - circleTrapezoidalAvg n f p₀ (R / 2)‖
          ≤ 4 * ((1 / 3 : ℝ) * M₃ * |R / 2| ^ 3) :=
            mul_le_mul_of_nonneg_left hA (by norm_num)
        _ = (1 / 6 : ℝ) * M₃ * |R| ^ 3 := by rw [ha3]; ring
    calc (1 / 3 : ℝ) * ‖(4 : ℝ) • (circleAvg f p₀ (R / 2) - circleTrapezoidalAvg n f p₀ (R / 2)) -
            (circleAvg f p₀ R - circleTrapezoidalAvg n f p₀ R)‖
        ≤ (1 / 3 : ℝ) * (‖(4 : ℝ) • (circleAvg f p₀ (R / 2) -
              circleTrapezoidalAvg n f p₀ (R / 2))‖ +
            ‖circleAvg f p₀ R - circleTrapezoidalAvg n f p₀ R‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (1 / 3 : ℝ) * ((1 / 6 : ℝ) * M₃ * |R| ^ 3 + (1 / 3 : ℝ) * M₃ * |R| ^ 3) := by gcongr
      _ = (1 / 6 : ℝ) * M₃ * |R| ^ 3 := by ring
  calc ‖f p₀ - twoCircleTrapezoidalApprox n f p₀ R‖
      ≤ ‖f p₀ - twoCirclePointApprox f p₀ R‖ +
          ‖twoCirclePointApprox f p₀ R - twoCircleTrapezoidalApprox n f p₀ R‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 / 12 : ℝ) * M₃ * |R| ^ 3 + (1 / 6 : ℝ) * M₃ * |R| ^ 3 := add_le_add h1 hdisc
    _ = (1 / 4 : ℝ) * M₃ * |R| ^ 3 := by ring

end LocalTaylorBounds

/-! ### 2. Domain-Authentic Exactness and Sharpness Witnesses -/

section Witnesses

private lemma integral_add_continuous {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ + g θ) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) + ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- **Exactness of `twoCirclePointApprox` on all bivariate cubic polynomials**:
every degree-`≤ 3` polynomial on `ℝ × ℝ` is recovered with zero error by `twoCirclePointApprox`
for every center `p₀` and radius `R`. -/
theorem twoCirclePointApprox_cubic_poly (c₀ c₁ c₂ c₂₀ c₁₁ c₀₂ c₃₀ c₂₁ c₁₂ c₀₃ : ℝ)
    (p₀ : ℝ × ℝ) (R : ℝ) :
    let f : ℝ × ℝ → ℝ := fun q ↦
      c₀ + c₁ * q.1 + c₂ * q.2 + c₂₀ * q.1 ^ 2 + c₁₁ * (q.1 * q.2) + c₀₂ * q.2 ^ 2 +
        c₃₀ * q.1 ^ 3 + c₂₁ * (q.1 ^ 2 * q.2) + c₁₂ * (q.1 * q.2 ^ 2) + c₀₃ * q.2 ^ 3
    twoCirclePointApprox f p₀ R = f p₀ := by
  intro f
  have havg : ∀ r : ℝ, circleAvg f p₀ r =
      f p₀ + (r ^ 2 / 2 : ℝ) * (c₂₀ + c₀₂ + 3 * c₃₀ * p₀.1 + c₂₁ * p₀.2 + c₁₂ * p₀.1 +
        3 * c₀₃ * p₀.2) := fun r ↦ by
    rw [circleAvg_def]
    have hpoly : ∀ θ : ℝ, f (circlePoint p₀ r θ) =
        f p₀ +
        Real.cos θ * (r * (c₁ + 2 * c₂₀ * p₀.1 + c₁₁ * p₀.2 + 3 * c₃₀ * p₀.1 ^ 2 +
          2 * c₂₁ * p₀.1 * p₀.2 + c₁₂ * p₀.2 ^ 2)) +
        Real.sin θ * (r * (c₂ + c₁₁ * p₀.1 + 2 * c₀₂ * p₀.2 + c₂₁ * p₀.1 ^ 2 +
          2 * c₁₂ * p₀.1 * p₀.2 + 3 * c₀₃ * p₀.2 ^ 2)) +
        Real.cos θ ^ 2 * (r ^ 2 * (c₂₀ + 3 * c₃₀ * p₀.1 + c₂₁ * p₀.2)) +
        (Real.cos θ * Real.sin θ) * (r ^ 2 * (c₁₁ + 2 * c₂₁ * p₀.1 + 2 * c₁₂ * p₀.2)) +
        Real.sin θ ^ 2 * (r ^ 2 * (c₀₂ + c₁₂ * p₀.1 + 3 * c₀₃ * p₀.2)) +
        Real.cos θ ^ 3 * (r ^ 3 * c₃₀) +
        (Real.cos θ ^ 2 * Real.sin θ) * (r ^ 3 * c₂₁) +
        (Real.cos θ * Real.sin θ ^ 2) * (r ^ 3 * c₁₂) +
        Real.sin θ ^ 3 * (r ^ 3 * c₀₃) := fun θ ↦ by
      simp only [f, circlePoint_def]; ring
    simp_rw [hpoly]
    repeat rw [integral_add_continuous (by fun_prop) (by fun_prop)]
    simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, integral_cos_two_pi, integral_sin_two_pi, integral_cos_sq_two_pi,
      integral_sin_sq_two_pi, integral_cos_mul_sin_two_pi, integral_cos_cube_two_pi,
      integral_sin_cube_two_pi, integral_cos_sq_mul_sin_two_pi, integral_cos_mul_sin_sq_two_pi,
      zero_mul, add_zero]
    field_simp [Real.pi_ne_zero]
    ring
  rw [twoCirclePointApprox_def, havg (R / 2), havg R, smul_eq_mul, smul_eq_mul]
  ring

/-- **Exactness of `twoCirclePointApprox` on all bivariate quadratic polynomials**:
eliminates the quadratic Laplacian term for every `(c₀, c₁, c₂, c₂₀, c₁₁, c₀₂)` and `R`. -/
theorem twoCirclePointApprox_quadratic (c₀ c₁ c₂ c₂₀ c₁₁ c₀₂ : ℝ) (p₀ : ℝ × ℝ) (R : ℝ) :
    twoCirclePointApprox
      (fun q : ℝ × ℝ ↦ c₀ + c₁ * q.1 + c₂ * q.2 + c₂₀ * q.1 ^ 2 + c₁₁ * (q.1 * q.2) +
        c₀₂ * q.2 ^ 2) p₀ R =
      c₀ + c₁ * p₀.1 + c₂ * p₀.2 + c₂₀ * p₀.1 ^ 2 + c₁₁ * (p₀.1 * p₀.2) + c₀₂ * p₀.2 ^ 2 := by
  simpa using twoCirclePointApprox_cubic_poly c₀ c₁ c₂ c₂₀ c₁₁ c₀₂ 0 0 0 0 p₀ R

/-- **Quartic saturation witness for `twoCirclePointApprox`**: on $f(x, y) = x^4$ at `(0, 0)`,
the approximation error is exact $(3 / 32) R^4$, witnessing sharpness of $O(R^4)$ under $C^4$. -/
theorem abs_twoCirclePointApprox_quartic_witness (R : ℝ) :
    |(fun q : ℝ × ℝ ↦ q.1 ^ 4) (0, 0) - twoCirclePointApprox (fun q : ℝ × ℝ ↦ q.1 ^ 4) (0, 0) R| =
      (3 / 32 : ℝ) * R ^ 4 := by
  have havg : ∀ r : ℝ, circleAvg (fun q : ℝ × ℝ ↦ q.1 ^ 4) (0, 0) r =
      (3 / 8 : ℝ) * r ^ 4 := fun r ↦ by
    rw [circleAvg_def]
    have hfun : ∀ θ : ℝ, (circlePoint (0, 0) r θ).1 ^ 4 = r ^ 4 * Real.cos θ ^ 4 := fun θ ↦ by
      simp [circlePoint_def, mul_pow]
    simp_rw [hfun, intervalIntegral.integral_const_mul, integral_cos_pow_four_two_pi, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
    ring
  rw [twoCirclePointApprox_def, havg (R / 2), havg R]
  simp only [zero_pow (by decide : 4 ≠ 0), zero_sub, abs_neg, smul_eq_mul]
  have hval : (1 / 3 : ℝ) * (4 * ((3 / 8 : ℝ) * (R / 2) ^ 4) - (3 / 8 : ℝ) * R ^ 4) =
      -(3 / 32 : ℝ) * R ^ 4 := by ring
  rw [hval, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 32),
    abs_of_nonneg (by positivity : 0 ≤ R ^ 4)]

/-- **Degree barrier for $n = 2$ unweighted trapezoidal quadrature**: on $f(x, y) = y^2$,
`circleTrapezoidalQuad 2` vanishes identically, whereas the exact angular integral is $\pi r^2$. -/
theorem trapezoidal_quad_two_ne_integral_snd_sq (p₀ : ℝ × ℝ) {r : ℝ} (hr : r ≠ 0) :
    circleTrapezoidalQuad 2 (fun q : ℝ × ℝ ↦ q.2 ^ 2) p₀ r ≠
      circleWeightedIntegral (fun _ ↦ 1) (fun q : ℝ × ℝ ↦ q.2 ^ 2) p₀ r := by
  have hQ : circleTrapezoidalQuad 2 (fun q : ℝ × ℝ ↦ q.2 ^ 2) p₀ r =
      Real.pi * p₀.2 ^ 2 * 2 := by
    rw [circleTrapezoidalQuad_def, Fin.sum_univ_two]
    have h0 : circleTrapezoidalNode 2 0 = 0 := by simp [circleTrapezoidalNode_def]
    have h1 : circleTrapezoidalNode 2 1 = Real.pi := by simp [circleTrapezoidalNode_def]
    rw [h0, h1]
    simp only [circlePoint_def, Real.sin_zero, Real.sin_pi, mul_zero, add_zero, smul_eq_mul]
    ring
  have hI : circleWeightedIntegral (fun _ ↦ 1) (fun q : ℝ × ℝ ↦ q.2 ^ 2) p₀ r =
      2 * Real.pi * p₀.2 ^ 2 + Real.pi * r ^ 2 := by
    rw [circleWeightedIntegral_def]
    have hfun : ∀ θ : ℝ, (1 : ℝ) • (circlePoint p₀ r θ).2 ^ 2 =
        p₀.2 ^ 2 + Real.sin θ * (2 * p₀.2 * r) + Real.sin θ ^ 2 * r ^ 2 := fun θ ↦ by
      simp [circlePoint_def]; ring
    simp_rw [hfun]
    repeat rw [integral_add_continuous (by fun_prop) (by fun_prop)]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const, sub_zero, integral_sin_two_pi, integral_sin_sq_two_pi,
      smul_eq_mul]
    ring
  rw [hQ, hI]
  intro hEq
  have hpi : Real.pi * r ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hpi with h0 | h0
  · exact Real.pi_ne_zero h0
  · exact hr (sq_eq_zero_iff.mp h0)

/-- **Degree barrier for $n = 4$ second-harmonic weighted trapezoidal quadrature**: for weight
$w(\theta) = 2\cos^2\theta - 1/2$ ($d_w = 2$) and $f(x, y) = x^2$ at `(0, 0)`,
`circleWeightedQuad 4` gives $\frac{3}{2}\pi r^2 \ne \pi r^2$, witnessing $n > d_w + 2$. -/
theorem trapezoidal_quad_four_ne_weighted_sq {r : ℝ} (hr : r ≠ 0) :
    circleWeightedQuad 4 (fun θ ↦ 2 * Real.cos θ ^ 2 - 1 / 2) (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        (0, 0) r ≠
      circleWeightedIntegral (fun θ ↦ 2 * Real.cos θ ^ 2 - 1 / 2) (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        (0, 0) r := by
  have hQ : circleWeightedQuad 4 (fun θ ↦ 2 * Real.cos θ ^ 2 - 1 / 2)
      (fun q : ℝ × ℝ ↦ q.1 ^ 2) (0, 0) r = (3 / 2 : ℝ) * Real.pi * r ^ 2 := by
    rw [circleWeightedQuad_def, Fin.sum_univ_four]
    have h0 : circleTrapezoidalNode 4 0 = 0 := by simp [circleTrapezoidalNode_def]
    have h1 : circleTrapezoidalNode 4 1 = Real.pi / 2 := by simp [circleTrapezoidalNode_def]; ring
    have h2 : circleTrapezoidalNode 4 2 = Real.pi := by simp [circleTrapezoidalNode_def]; ring
    have h3 : circleTrapezoidalNode 4 3 = Real.pi + Real.pi / 2 := by
      simp [circleTrapezoidalNode_def]; ring
    rw [h0, h1, h2, h3]
    simp [circlePoint_def, Real.cos_pi_div_two, Real.cos_add]
    ring
  have hI : circleWeightedIntegral (fun θ ↦ 2 * Real.cos θ ^ 2 - 1 / 2)
      (fun q : ℝ × ℝ ↦ q.1 ^ 2) (0, 0) r = Real.pi * r ^ 2 := by
    rw [circleWeightedIntegral_def]
    have hfun : ∀ θ : ℝ, (2 * Real.cos θ ^ 2 - 1 / 2) • (circlePoint (0, 0) r θ).1 ^ 2 =
        Real.cos θ ^ 4 * (2 * r ^ 2) - Real.cos θ ^ 2 * (r ^ 2 / 2) := fun θ ↦ by
      simp [circlePoint_def]; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 4 * (2 * r ^ 2)).intervalIntegrable
          0 (2 * Real.pi))
        ((by fun_prop : Continuous fun θ ↦ Real.cos θ ^ 2 * (r ^ 2 / 2)).intervalIntegrable
          0 (2 * Real.pi)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_cos_pow_four_two_pi, integral_cos_sq_two_pi]
    ring
  rw [hQ, hI]
  intro hEq
  have hpi : Real.pi * r ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hpi with h0 | h0
  · exact Real.pi_ne_zero h0
  · exact hr (sq_eq_zero_iff.mp h0)

end Witnesses

end Quadrature
