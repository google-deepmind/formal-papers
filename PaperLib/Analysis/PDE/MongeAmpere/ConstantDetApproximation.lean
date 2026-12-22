/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import PaperLib.Analysis.PDE.MongeAmpere.GradientSmoothBootstrap
import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
import PaperLib.Analysis.PDE.MongeAmpere.Sb.DirichletExistence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Analysis.Convex.MongeAmpere.Comparison

/-!
# Smooth Constant-Determinant Dirichlet Approximations for `C^{1,1}` Monge–Ampère Solutions

Under standard Lean axioms, this module provides the quadratic rescaling, boundary mollification,
Aleksandrov comparison, and smooth constant-determinant Dirichlet approximation lemmas used in
Caffarelli's perturbation proof of interior `C^{2,α}` regularity for `C^{1,1}` Monge–Ampère
solutions.

## Main declarations

- `PaperLib.MongeAmpere.exists_smooth_const_det_approx`: constructs a smooth strictly convex
  solution `w` on the unit ball with constant determinant `c` that is uniformly close to a
  rescaled `C^{1,1}` Aleksandrov solution `u_r`.
- `PaperLib.MongeAmpere.quadratic_poly_norm_bounds`,
  `PaperLib.MongeAmpere.taylor_order3_bound_ball`,
  `PaperLib.MongeAmpere.eq_at_center_of_withDensity_eq`,
  `PaperLib.MongeAmpere.iteratedFDeriv_two_holderOnWith_of_fderiv_grad`: elementary Taylor,
  polynomial, and density comparison tools.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal Gradient Matrix NNReal Real RealInnerProductSpace

namespace PaperLib.MongeAmpere

section ElementaryHelpers

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- First-order supporting-hyperplane inequality for a convex differentiable function. -/
theorem inner_grad_le_sub_of_convex {u : E → ℝ} (hu_conv : ConvexOn ℝ Set.univ u)
    {x y : E} (hdiff : DifferentiableAt ℝ u x) :
    ⟪∇ u x, y - x⟫_ℝ ≤ u y - u x := by
  have hline : HasDerivAt (fun t : ℝ ↦ u (x + t • (y - x))) ⟪∇ u x, y - x⟫_ℝ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have h2 : HasFDerivAt u (toDual ℝ E (∇ u x)) (x + (0 : ℝ) • (y - x)) := by
      simpa using hdiff.hasGradientAt.hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ ↦ u (x + t • (y - x))) ((toDual ℝ E (∇ u x)) (y - x)) 0 :=
      h2.comp_hasDerivAt 0 h1
    simpa [toDual_apply_apply] using h3
  have hslope : Tendsto (fun t : ℝ ↦ (u (x + t • (y - x)) - u x) / t) (𝓝[>] 0)
      (𝓝 ⟪∇ u x, y - x⟫_ℝ) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hline).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ ht ↦ ne_of_gt ht)
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hconv := hu_conv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
  rw [show x + t • (y - x) = (1 - t) • x + t • y by module, div_le_iff₀ ht.1]
  simp only [smul_eq_mul] at hconv; linarith

/-- Upper quadratic Taylor bound from a globally `L`-Lipschitz gradient. -/
theorem quad_upper_bound_of_grad_lip {u : E → ℝ} {L : ℝ}
    (hu_cd : ContDiff ℝ 1 u) (hu_lip : ∀ x y : E, ‖∇ u x - ∇ u y‖ ≤ L * ‖x - y‖) (x z : E) :
    u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ (L / 2) * ‖z - x‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦
    u (x + t • (z - x)) - u x - t * ⟪∇ u x, z - x⟫_ℝ - (L / 2) * t ^ 2 * ‖z - x‖ ^ 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (⟪∇ u (x + t • (z - x)) - ∇ u x, z - x⟫_ℝ - L * t * ‖z - x‖ ^ 2) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (z - x)) (z - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - x)).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ u (x + s • (z - x)))
        ⟪∇ u (x + t • (z - x)), z - x⟫_ℝ t := by
      have h := (hu_cd.differentiable one_ne_zero _).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
        hline
      rwa [toDual_apply_apply] at h
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ u x, z - x⟫_ℝ) ⟪∇ u x, z - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪∇ u x, z - x⟫_ℝ
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖z - x‖ ^ 2)
        (L * t * ‖z - x‖ ^ 2) t :=
      (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖z - x‖ ^ 2)).congr_deriv (by ring)
    exact (((hcomp.sub_const (u x)).sub hlin).sub hquad).congr_deriv (by rw [inner_sub_left])
  have hanti : AntitoneOn g (Icc 0 1) := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hg_deriv t).deriv]
      have hcs := real_inner_le_norm (∇ u (x + t • (z - x)) - ∇ u x) (z - x)
      have hlip : ‖∇ u (x + t • (z - x)) - ∇ u x‖ ≤ L * (t * ‖z - x‖) := by
        simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (interior_subset ht).1] using
          hu_lip (x + t • (z - x)) x
      nlinarith [norm_nonneg (z - x)]
  have h10 := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [g, one_smul, add_sub_cancel, one_mul, one_pow, zero_smul, add_zero, zero_mul,
    sub_self, mul_one] at h10
  linarith

/-- Coefficient bounds for a symmetric quadratic polynomial bounded by `M` on `closedBall 0 t`. -/
theorem quadratic_poly_norm_bounds {a : ℝ} {b : E} {A : E →L[ℝ] E} {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M)
    (hAsymm : ∀ v w : E, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ)
    (hbound : ∀ h : E, ‖h‖ ≤ t → |a + ⟪b, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A h, h⟫_ℝ| ≤ M) :
    |a| ≤ M ∧ ‖b‖ ≤ M / t ∧ ‖A‖ ≤ 4 * M / t ^ 2 := by
  have ha : |a| ≤ M := by simpa using hbound 0 (by simp [ht.le])
  have hb : ‖b‖ ≤ M / t := by
    by_cases hb0 : b = 0
    · simp [hb0, div_nonneg hM ht.le]
    · have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb0
      set h : E := (t / ‖b‖) • b
      have hh : ‖h‖ ≤ t := by
        simp [h, norm_smul, Real.norm_of_nonneg (div_nonneg ht.le hbn.le),
          div_mul_cancel₀ _ hbn.ne']
      have h1 := hbound h hh; have h2 := hbound (-h) (by simpa using hh)
      have hcomb : 2 * ⟪b, h⟫_ℝ = (a + ⟪b, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A h, h⟫_ℝ) -
          (a + ⟪b, -h⟫_ℝ + (1 / 2 : ℝ) * ⟪A (-h), -h⟫_ℝ) := by
        simp only [inner_neg_right, map_neg, inner_neg_left, neg_neg]; ring
      have hbi : |⟪b, h⟫_ℝ| ≤ M := by
        have habs : |2 * ⟪b, h⟫_ℝ| ≤ 2 * M := by rw [hcomb]; exact (abs_sub _ _).trans (by linarith)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs; linarith
      rw [show ⟪b, h⟫_ℝ = t * ‖b‖ by
        simp only [h, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp,
        abs_of_nonneg (mul_nonneg ht.le hbn.le)] at hbi
      exact (le_div_iff₀ ht).2 (by linarith)
  have hA_quad : ∀ v : E, |⟪A v, v⟫_ℝ| ≤ (4 * M / t ^ 2) * ‖v‖ ^ 2 := fun v ↦ by
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      set h : E := (t / ‖v‖) • v
      have hh : ‖h‖ ≤ t := by
        simp [h, norm_smul, Real.norm_of_nonneg (div_nonneg ht.le hvn.le),
          div_mul_cancel₀ _ hvn.ne']
      have h1 := hbound h hh; have h2 := hbound (-h) (by simpa using hh)
      have hcomb : ⟪A h, h⟫_ℝ = (a + ⟪b, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A h, h⟫_ℝ) +
          (a + ⟪b, -h⟫_ℝ + (1 / 2 : ℝ) * ⟪A (-h), -h⟫_ℝ) - 2 * a := by
        simp only [inner_neg_right, map_neg, inner_neg_left, neg_neg]; ring
      have hAh : |⟪A h, h⟫_ℝ| ≤ 4 * M := by
        rw [hcomb]
        have htri := abs_sub ((a + ⟪b, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A h, h⟫_ℝ) +
          (a + ⟪b, -h⟫_ℝ + (1 / 2 : ℝ) * ⟪A (-h), -h⟫_ℝ)) (2 * a)
        have hadd := abs_add_le (a + ⟪b, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A h, h⟫_ℝ)
          (a + ⟪b, -h⟫_ℝ + (1 / 2 : ℝ) * ⟪A (-h), -h⟫_ℝ)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri; linarith
      rw [show ⟪A h, h⟫_ℝ = (t / ‖v‖) ^ 2 * ⟪A v, v⟫_ℝ by
        simp only [h, map_smul, real_inner_smul_left, real_inner_smul_right]; ring,
        abs_mul, abs_of_nonneg (sq_nonneg _)] at hAh
      have hsq : 0 < (t / ‖v‖) ^ 2 := by positivity
      calc |⟪A v, v⟫_ℝ| = ((t / ‖v‖) ^ 2)⁻¹ * ((t / ‖v‖) ^ 2 * |⟪A v, v⟫_ℝ|) := by field_simp
        _ ≤ ((t / ‖v‖) ^ 2)⁻¹ * (4 * M) := mul_le_mul_of_nonneg_left hAh (inv_nonneg.2 hsq.le)
        _ = (4 * M / t ^ 2) * ‖v‖ ^ 2 := by field_simp
  have hA : ‖A‖ ≤ 4 * M / t ^ 2 := ContinuousLinearMap.opNorm_le_bound A (by positivity) fun v ↦ by
    by_cases hAv0 : A v = 0
    · simp [hAv0, mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * M / t ^ 2) (norm_nonneg v)]
    · by_cases hv0 : v = 0
      · simp [hv0]
      · set K : ℝ := 4 * M / t ^ 2
        have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
        have hAvn : 0 < ‖A v‖ := norm_pos_iff.2 hAv0
        set u₁ : E := (‖v‖⁻¹) • v; set u₂ : E := (‖A v‖⁻¹) • (A v)
        have hu₁ : ‖u₁‖ = 1 := by
          simp [u₁, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
        have hu₂ : ‖u₂‖ = 1 := by
          simp [u₂, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hAvn.le), inv_mul_cancel₀ hAvn.ne']
        have hpol : 4 * ⟪A u₁, u₂⟫_ℝ =
            ⟪A (u₁ + u₂), u₁ + u₂⟫_ℝ - ⟪A (u₁ - u₂), u₁ - u₂⟫_ℝ := by
          simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
            inner_sub_right]
          linarith [show ⟪A u₂, u₁⟫_ℝ = ⟪A u₁, u₂⟫_ℝ by rw [hAsymm u₂ u₁, real_inner_comm]]
        have hpar : ‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 = 4 := by
          have hp := parallelogram_law_with_norm ℝ u₁ u₂; rw [hu₁, hu₂] at hp; nlinarith
        have h4 : 4 * |⟪A u₁, u₂⟫_ℝ| ≤ 4 * K := by
          have h1 : |4 * ⟪A u₁, u₂⟫_ℝ| ≤ K * (‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) := by
            rw [hpol]
            exact (abs_sub _ _).trans <|
              (add_le_add (hA_quad (u₁ + u₂)) (hA_quad (u₁ - u₂))).trans (le_of_eq (by ring))
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hpar] at h1; linarith
        rw [show ⟪A u₁, u₂⟫_ℝ = ‖A v‖ / ‖v‖ by
          simp only [u₁, u₂, map_smul, real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq]; field_simp,
          abs_of_nonneg (div_nonneg hAvn.le hvn.le)] at h4
        exact (div_le_iff₀ hvn).1 (by linarith)
  exact ⟨ha, hb, hA⟩

/-- One-sided order-3 Taylor remainder bound on `[0, 1]` via three monotonicity steps. -/
private lemma taylor2_le_of_third_deriv_le {f₀ f₁ f₂ f₃ : ℝ → ℝ} {M : ℝ}
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₀ (f₁ t) t)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ t) t)
    (h3 : ∀ t ∈ Icc (0 : ℝ) 1, f₃ t ≤ M) :
    f₀ 1 - (f₀ 0 + f₁ 0 + (1 / 2 : ℝ) * f₂ 0) ≤ M / 6 := by
  have hstep : ∀ {g g' : ℝ → ℝ}, g 0 = 0 → (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ 0) → ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ 0 := fun hg0 hgd hgle t ht ↦ by
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs ↦ (hgd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hgd s (interior_subset hs)).deriv]; exact hgle s (interior_subset hs))
    simpa [hg0] using hanti (left_mem_Icc.2 zero_le_one) ht ht.1
  let ψ₂ : ℝ → ℝ := fun t ↦ f₂ t - f₂ 0 - M * t
  let ψ₁ : ℝ → ℝ := fun t ↦ f₁ t - f₁ 0 - t * f₂ 0 - (M / 2) * t ^ 2
  let ψ₀ : ℝ → ℝ := fun t ↦
    f₀ t - f₀ 0 - t * f₁ 0 - (1 / 2 : ℝ) * t ^ 2 * f₂ 0 - (M / 6) * t ^ 3
  have hψ₂_le := hstep (g := ψ₂) (g' := fun t ↦ f₃ t - M) (by simp [ψ₂])
    (fun t ht ↦ (((h2 t ht).sub_const (f₂ 0)).sub ((hasDerivAt_id t).const_mul M)).congr_deriv
      (by ring))
    (fun t ht ↦ by linarith [h3 t ht])
  have hψ₁_le := hstep (g := ψ₁) (by simp [ψ₁])
    (fun t ht ↦ ((((h1 t ht).sub_const (f₁ 0)).sub ((hasDerivAt_id t).mul_const (f₂ 0))).sub
      ((hasDerivAt_pow 2 t).const_mul (M / 2))).congr_deriv (by simp only [ψ₂]; ring)) hψ₂_le
  have hψ₀_le := hstep (g := ψ₀) (by simp [ψ₀])
    (fun t ht ↦ (((((h0 t ht).sub_const (f₀ 0)).sub ((hasDerivAt_id t).mul_const (f₁ 0))).sub
      (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (f₂ 0))).sub
      ((hasDerivAt_pow 3 t).const_mul (M / 6))).congr_deriv (by simp only [ψ₁]; ring)) hψ₁_le
    1 (right_mem_Icc.2 zero_le_one)
  simp only [ψ₀, one_mul, one_pow, mul_one] at hψ₀_le; linarith

/-- Order-3 Taylor remainder bound along rays from `0` in `ball 0 ρ`. -/
theorem taylor_order3_bound_ball {w : E → ℝ} {ρ C₃ : ℝ} (hρ1 : ρ ≤ 1)
    (hw_cd : ContDiffOn ℝ ∞ w (Metric.ball 0 1))
    (hw_c3 : ∀ z ∈ Metric.ball 0 ρ, ‖iteratedFDeriv ℝ 3 w z‖ ≤ C₃)
    {z : E} (hz : z ∈ Metric.ball 0 ρ) :
    |w z - (w 0 + ⟪∇ w 0, z⟫_ℝ + (1 / 2 : ℝ) * ⟪fderiv ℝ (∇ w) 0 z, z⟫_ℝ)| ≤
      (C₃ / 6) * ‖z‖ ^ 3 := by
  have hball_sub : Metric.ball (0 : E) ρ ⊆ Metric.ball 0 1 := Metric.ball_subset_ball hρ1
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ Metric.ball 0 ρ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hz)
  have hcd_at : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ w (t • z) := fun t ht ↦
    hw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hball_sub (hmem t ht)))
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • z) z t := fun t ↦ by
    simpa using (hasDerivAt_id t).smul_const z
  let φ₀ : ℝ → ℝ := fun t ↦ w (t • z)
  let φ₁ : ℝ → ℝ := fun t ↦ ⟪∇ w (t • z), z⟫_ℝ
  let φ₂ : ℝ → ℝ := fun t ↦ ⟪fderiv ℝ (∇ w) (t • z) z, z⟫_ℝ
  let φ₃ : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 3 w (t • z) ![z, z, z]
  have hφ₀_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ₀ (φ₁ t) t := fun t ht ↦ by
    have h := ((hcd_at t ht).differentiableAt (by simp)).hasGradientAt.hasFDerivAt.comp_hasDerivAt
      t (hline t)
    rwa [toDual_apply_apply] at h
  have hφ₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ₁ (φ₂ t) t := fun t ht ↦ by
    have hgrad_cd : ContDiffAt ℝ 2 (∇ w) (t • z) :=
      (toDual ℝ E).symm.contDiff.contDiffAt.comp (t • z)
        ((hcd_at t ht).fderiv_right (m := 2) (by simp))
    have hcomp := (hgrad_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hlin : HasFDerivAt (fun y : E ↦ ⟪y, z⟫_ℝ) ((toDual ℝ E) z) (∇ w (t • z)) := by
      have : (fun y : E ↦ ⟪y, z⟫_ℝ) = (toDual ℝ E z : E → ℝ) := by
        ext y; simp [toDual_apply_apply, real_inner_comm]
      rw [this]; exact (toDual ℝ E z).hasFDerivAt
    have h := hlin.comp_hasDerivAt t hcomp
    rwa [toDual_apply_apply, real_inner_comm] at h
  have hφ₂_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ₂ (φ₃ t) t := fun t ht ↦ by
    have hcd3 : ContDiffAt ℝ 3 w (t • z) := (hcd_at t ht).of_le (by simp)
    have hφ2_eq : (fun y : E ↦ ⟪fderiv ℝ (∇ w) y z, z⟫_ℝ) =ᶠ[𝓝 (t • z)]
        (fun y : E ↦ iteratedFDeriv ℝ 2 w y ![z, z]) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hball_sub (hmem t ht))] with y hy
      have hfd_at : DifferentiableAt ℝ (fderiv ℝ w) y :=
        (((hw_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (m := (2 : WithTop ℕ∞))
          (by simp)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hcomp : fderiv ℝ (∇ w) y =
          (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ w) y) :=
        ((toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp y hfd_at.hasFDerivAt).fderiv
      rw [hcomp, ContinuousLinearMap.comp_apply]
      have h1 := DFunLike.congr_fun ((toDual ℝ E).apply_symm_apply (fderiv ℝ (fderiv ℝ w) y z)) z
      rw [toDual_apply_apply] at h1
      change ⟪(toDual ℝ E).symm (fderiv ℝ (fderiv ℝ w) y z), z⟫_ℝ = _
      rw [h1, iteratedFDeriv_two_apply]; rfl
    have hit2_fd : HasFDerivAt (iteratedFDeriv ℝ 2 w)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ E) ℝ)
          (iteratedFDeriv ℝ 3 w (t • z))) (t • z) := by
      have h := ((hcd3.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt
      rwa [fderiv_iteratedFDeriv] at h
    have hcomp_y :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![z, z]).hasFDerivAt.comp
      (t • z) hit2_fd).congr_of_eventuallyEq hφ2_eq
    exact (hcomp_y.comp_hasDerivAt t (hline t)).congr_deriv rfl
  have hφ₃_bound : ∀ t ∈ Icc (0 : ℝ) 1, |φ₃ t| ≤ C₃ * ‖z‖ ^ 3 := fun t ht ↦ by
    have hle := (iteratedFDeriv ℝ 3 w (t • z)).le_opNorm ![z, z, z]
    rw [show (∏ i : Fin 3, ‖(![z, z, z] : Fin 3 → E) i‖) = ‖z‖ ^ 3 by
      simp [Fin.prod_univ_three, pow_three, mul_assoc]] at hle
    exact ((Real.norm_eq_abs _).symm.trans_le hle).trans
      (mul_le_mul_of_nonneg_right (hw_c3 (t • z) (hmem t ht)) (by positivity))
  have hup := taylor2_le_of_third_deriv_le (M := C₃ * ‖z‖ ^ 3) hφ₀_deriv hφ₁_deriv hφ₂_deriv
    (fun t ht ↦ (abs_le.1 (hφ₃_bound t ht)).2)
  have hlow := taylor2_le_of_third_deriv_le (M := C₃ * ‖z‖ ^ 3)
    (fun t ht ↦ (hφ₀_deriv t ht).neg) (fun t ht ↦ (hφ₁_deriv t ht).neg)
    (fun t ht ↦ (hφ₂_deriv t ht).neg) (fun t ht ↦ by linarith [(abs_le.1 (hφ₃_bound t ht)).1])
  simp only [Pi.neg_apply] at hlow
  have habs : |φ₀ 1 - (φ₀ 0 + φ₁ 0 + (1 / 2 : ℝ) * φ₂ 0)| ≤ C₃ * ‖z‖ ^ 3 / 6 :=
    abs_le.2 ⟨by linarith, hup⟩
  simpa only [φ₀, φ₁, φ₂, one_smul, zero_smul, mul_div_right_comm] using habs

/-- A convex `C²` function with strictly positive Hessian determinant has strictly
positive-definite Hessian `fderiv ℝ (∇ w) z`. -/
private lemma posDef_hessian_of_convex_det_pos {B : Set E} (hB : IsOpen B)
    {w : E → ℝ} (hw_conv : ConvexOn ℝ B w) (hw_cd : ContDiffOn ℝ 2 w B)
    {z : E} (hz : z ∈ B) (hdet : 0 < (fderiv ℝ (∇ w) z).det) :
    ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ w) z v, v⟫_ℝ := by
  have hpsd := PaperLib.PDE.mongeAmpereHessian_posSemidef_of_convexOn hB hw_conv hw_cd hz
  have hpdM : (PaperLib.PDE.mongeAmpereHessian w z).PosDef := hpsd.posDef_iff_det_ne_zero.2 <| by
    rw [PaperLib.PDE.det_mongeAmpereHessian, PaperLib.PDE.mongeAmpereDet_apply]; exact hdet.ne'
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ w) z :=
    ((hw_cd.contDiffAt (hB.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hcomp : fderiv ℝ (∇ w) z =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ w) z) :=
    ((toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp z hfd_at.hasFDerivAt).fderiv
  intro v hv
  let x : Fin n → ℝ := WithLp.ofLp v
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hpdM).2
    (show x ≠ 0 from fun h0 ↦ hv (WithLp.ofLp_injective 2 h0))
  have hdot : star x ⬝ᵥ (PaperLib.PDE.mongeAmpereHessian w z *ᵥ x) =
      ⟪fderiv ℝ (∇ w) z v, v⟫_ℝ := by
    simp only [x, star_trivial]
    rw [PaperLib.PDE.dotProduct_mongeAmpereHessian_mulVec, hcomp, ContinuousLinearMap.comp_apply]
    have h := DFunLike.congr_fun ((toDual ℝ E).apply_symm_apply (fderiv ℝ (fderiv ℝ w) z v)) v
    rw [toDual_apply_apply] at h; exact h.symm
  rwa [← hdot]

/-- Two continuous nonnegative densities with identical `withDensity` measures on a ball agree
at the center. -/
theorem eq_at_center_of_withDensity_eq {g₁ g₂ : E → ℝ} {x₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hg₁_cont : ContinuousAt g₁ x₀) (hg₂_cont : ContinuousAt g₂ x₀)
    (hg₁_nn : ∀ x ∈ Metric.ball x₀ ρ, 0 ≤ g₁ x) (hg₂_nn : ∀ x ∈ Metric.ball x₀ ρ, 0 ≤ g₂ x)
    (heq : (volume.restrict (Metric.ball x₀ ρ)).withDensity (fun x ↦ ENNReal.ofReal (g₁ x)) =
      (volume.restrict (Metric.ball x₀ ρ)).withDensity (fun x ↦ ENNReal.ofReal (g₂ x))) :
    g₁ x₀ = g₂ x₀ := by
  have haux : ∀ (a b : E → ℝ), ContinuousAt a x₀ → ContinuousAt b x₀ →
      (∀ x ∈ Metric.ball x₀ ρ, 0 ≤ a x) → (∀ x ∈ Metric.ball x₀ ρ, 0 ≤ b x) →
      (volume.restrict (Metric.ball x₀ ρ)).withDensity (fun x ↦ ENNReal.ofReal (a x)) =
        (volume.restrict (Metric.ball x₀ ρ)).withDensity (fun x ↦ ENNReal.ofReal (b x)) →
      a x₀ ≤ b x₀ := fun a b ha hb ha_nn hb_nn hab ↦ by
    by_contra hlt; push Not at hlt
    set m₁ : ℝ := (a x₀ + 2 * b x₀) / 3; set m₂ : ℝ := (2 * a x₀ + b x₀) / 3
    have hm₁₂ : m₁ < m₂ := by dsimp only [m₁, m₂]; linarith
    have hm₁_nn : 0 ≤ m₁ := by
      have := ha_nn x₀ (Metric.mem_ball_self hρ); have := hb_nn x₀ (Metric.mem_ball_self hρ)
      dsimp only [m₁]; linarith
    obtain ⟨r, hr_pos, hr_mem⟩ := Metric.eventually_nhds_iff.1 <|
      (ha.eventually (lt_mem_nhds (show m₂ < a x₀ by dsimp only [m₂]; linarith))).and
        (hb.eventually (gt_mem_nhds (show b x₀ < m₁ by dsimp only [m₁]; linarith)))
    set r' : ℝ := min r ρ
    have hr'_pos : 0 < r' := lt_min hr_pos hρ
    have hmeas := congrArg (fun μ : Measure E ↦ μ (Metric.ball x₀ r')) hab
    rw [withDensity_apply _ measurableSet_ball, withDensity_apply _ measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 (Metric.ball_subset_ball (min_le_right _ _))] at hmeas
    have hle1 : ∫⁻ x in Metric.ball x₀ r', ENNReal.ofReal (b x) ∂volume ≤
        ENNReal.ofReal m₁ * volume (Metric.ball x₀ r') :=
      (setLIntegral_mono' measurableSet_ball fun x hx ↦ ENNReal.ofReal_le_ofReal
        (hr_mem (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_left _ _))).2.le).trans_eq
          (setLIntegral_const _ _)
    have hge2 : ENNReal.ofReal m₂ * volume (Metric.ball x₀ r') ≤
        ∫⁻ x in Metric.ball x₀ r', ENNReal.ofReal (a x) ∂volume :=
      (setLIntegral_const _ _).symm.trans_le
        (setLIntegral_mono' measurableSet_ball fun x hx ↦ ENNReal.ofReal_le_ofReal
          (hr_mem (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_left _ _))).1.le)
    have hstrict : ENNReal.ofReal m₁ * volume (Metric.ball x₀ r') <
        ENNReal.ofReal m₂ * volume (Metric.ball x₀ r') := by
      rw [mul_comm (ENNReal.ofReal m₁), mul_comm (ENNReal.ofReal m₂)]
      exact ENNReal.mul_lt_mul_right (measure_ball_pos volume x₀ hr'_pos).ne'
        measure_ball_lt_top.ne ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hm₁₂)
    rw [hmeas] at hge2; exact not_lt_of_ge (hge2.trans hle1) hstrict
  exact le_antisymm (haux g₁ g₂ hg₁_cont hg₂_cont hg₁_nn hg₂_nn heq)
    (haux g₂ g₁ hg₂_cont hg₁_cont hg₂_nn hg₁_nn heq.symm)

/-- On any set where `fderiv ℝ u` is differentiable, `α`-Hölder continuity of `fderiv ℝ (∇ u)`
transfers to `iteratedFDeriv ℝ 2 u` with the same Hölder constant. -/
theorem iteratedFDeriv_two_holderOnWith_of_fderiv_grad {u : E → ℝ} {S : Set E}
    {K α : ℝ≥0} (hu : ∀ x ∈ S, DifferentiableAt ℝ (fderiv ℝ u) x)
    (hH : HolderOnWith K α (fderiv ℝ (∇ u)) S) :
    HolderOnWith K α (iteratedFDeriv ℝ 2 u) S := by
  have hnorm_comp : ∀ {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂)
      (_hL : ∀ v, ‖L v‖ = ‖v‖) (T : E →L[ℝ] F₁), ‖L.comp T‖ = ‖T‖ := by
    intro F₁ F₂ _ _ _ _ L hL T
    exact le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ by simp [hL, T.le_opNorm])
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        simpa [hL] using (L.comp T).le_opNorm v)
  intro x hx y hy
  have hrel : ∀ z ∈ S, fderiv ℝ (fderiv ℝ u) z =
      (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (∇ u) z) :=
    fun z hz ↦ by
      have heq : fderiv ℝ u =
          (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap ∘ ∇ u := by
        ext w v; simp [gradient]
      rw [heq]
      exact ((toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
        ((toDual ℝ E).symm.differentiableAt.comp z (hu z hz)).hasFDerivAt).fderiv
  have hnorm : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ =
      ‖fderiv ℝ (∇ u) x - fderiv ℝ (∇ u) y‖ := by
    let e₁ := (continuousMultilinearCurryFin1 ℝ E ℝ).symm
    have h1 : ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ =
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ := by
      have hcurry := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) ℝ).norm_map
        (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y)
      rw [← hcurry, LinearIsometryEquiv.map_sub]
      have heq_fn : ∀ z, continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) ℝ
          (iteratedFDeriv ℝ 2 u z) =
          e₁.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ u) z) :=
        fun z ↦ by ext v w; simp [e₁, iteratedFDeriv_two_apply]
      rw [heq_fn x, heq_fn y, ← ContinuousLinearMap.comp_sub]
      exact hnorm_comp _ (fun v ↦ e₁.norm_map v) _
    rw [h1, hrel x hx, hrel y hy, ← ContinuousLinearMap.comp_sub]
    exact hnorm_comp _ (fun v ↦ (toDual ℝ E).norm_map v) _
  have hedist : edist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) =
      edist (fderiv ℝ (∇ u) x) (fderiv ℝ (∇ u) y) := by
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, eNorm_eq_nnNorm, eNorm_eq_nnNorm,
      ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnNorm, coe_nnNorm]
    exact hnorm
  rw [hedist]; exact hH x hx y hy

end ElementaryHelpers

section DirichletApproximation

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- Global convexity of the quadratic rescaling
`u_r(y) = (u(x + r • y) - u x - ⟪∇ u x, r • y⟫) / r²`. -/
theorem convexOn_rescale {u : E → ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hu_conv : ConvexOn ℝ Set.univ u) :
    ConvexOn ℝ Set.univ (fun y : E ↦ (u (x + r • y) - u x - ⟪∇ u x, r • y⟫_ℝ) / r ^ 2) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab ↦ ?_⟩
  have h1 := hu_conv.2 (Set.mem_univ (x + r • y)) (Set.mem_univ (x + r • y')) ha hb hab
  have hlin : x + r • (a • y + b • y') = a • (x + r • y) + b • (x + r • y') := by
    calc x + r • (a • y + b • y')
        = (a + b) • x + r • (a • y + b • y') := by rw [hab, one_smul]
      _ = a • (x + r • y) + b • (x + r • y') := by module
  have hux : (a + b) * u x = u x := by rw [hab, one_mul]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  dsimp only
  rw [hlin, smul_eq_mul, smul_eq_mul, div_le_iff₀ hr2]
  simp only [smul_add, inner_add_right, real_inner_smul_right, smul_eq_mul] at h1 ⊢
  have hrhs : (a * ((u (x + r • y) - u x - r * ⟪∇ u x, y⟫_ℝ) / r ^ 2) +
      b * ((u (x + r • y') - u x - r * ⟪∇ u x, y'⟫_ℝ) / r ^ 2)) * r ^ 2 =
      a * (u (x + r • y) - u x - r * ⟪∇ u x, y⟫_ℝ) +
      b * (u (x + r • y') - u x - r * ⟪∇ u x, y'⟫_ℝ) := by field_simp
  rw [hrhs]
  have hlin_u : u (a • (x + r • y) + b • (x + r • y')) ≤
      a * u (x + r • y) + b * u (x + r • y') := by
    simpa [smul_add] using h1
  linarith

/-- Compactly supported smooth mollification uniformly within `r` of a continuous function on
the closed unit ball. -/
private lemma exists_smooth_mollification_close {u : E → ℝ} (hu_cont : Continuous u)
    {r : ℝ} (hr : 0 < r) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧
      ∀ y ∈ Metric.closedBall (0 : E) 1, |φ y - u y| ≤ r := by
  have : HasContDiffBump E := ⟨⟨ContDiffBumpBase.ofInnerProductSpace E⟩⟩
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hρ_tend : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hthick_sub : Metric.thickening (1 / 2 : ℝ) (Metric.closedBall (0 : E) 1) ⊆
      Metric.closedBall (0 : E) 2 := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := Metric.mem_thickening_iff.1 hy
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
      _ ≤ dist y z + dist z 0 := dist_triangle y z 0
      _ ≤ 1 / 2 + 1 := add_le_add hzy.le (by simpa [dist_zero_right] using hz)
      _ ≤ 2 := by norm_num
  have hunif : UniformContinuousOn u
      (Metric.thickening (1 / 2 : ℝ) (Metric.closedBall (0 : E) 1)) :=
    ((isCompact_closedBall (0 : E) 2).uniformContinuousOn_of_continuous
      hu_cont.continuousOn).mono hthick_sub
  have htend := ContDiffBump.tendstoUniformlyOn_normed_convolution (μ := (volume : Measure E))
    hρ_tend (by norm_num : (0 : ℝ) < 1 / 2) hunif
  rw [Metric.tendstoUniformlyOn_iff] at htend
  obtain ⟨k, hk⟩ := (htend r hr).exists
  refine ⟨(ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u, ?_, fun y hy ↦ ?_⟩
  · exact (ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).contDiff_normed hu_cont.locallyIntegrable
  · have h := hk y hy
    rw [dist_comm, Real.dist_eq] at h
    exact h.le

/-- Bounds on the Monge–Ampère measure of the quadratic rescaling `u_r` on the unit ball. -/
theorem mongeAmpereMeasure_rescale_bounds
    {u f : E → ℝ} {x : E} {r c η : ℝ}
    (hr : 0 < r)
    (hMA : TauCeti.mongeAmpereMeasure volume (fun y ↦ (u y : EReal)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    (hf_bnd : ∀ y ∈ Metric.ball (0 : E) 1,
      (1 - η) * c ≤ f (x + r • y) ∧ f (x + r • y) ≤ (1 + η) * c) :
    let u_r : E → ℝ := fun y ↦ (u (x + r • y) - u x - ⟪∇ u x, r • y⟫_ℝ) / r ^ 2
    (volume.restrict (Metric.ball 0 1)).withDensity
        (fun _ ↦ ENNReal.ofReal ((1 - η) * c)) ≤
      (TauCeti.mongeAmpereMeasure volume (fun y ↦ (u_r y : EReal))).restrict
        (Metric.ball 0 1) ∧
    (TauCeti.mongeAmpereMeasure volume (fun y ↦ (u_r y : EReal))).restrict
        (Metric.ball 0 1) ≤
      (volume.restrict (Metric.ball 0 1)).withDensity
        (fun _ ↦ ENNReal.ofReal ((1 + η) * c)) := by
  intro u_r
  let A : E ≃ᵃ[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ E r hr.ne').toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E x)
  have hA_apply : ∀ y : E, A y = x + r • y := fun y ↦ by simp [A]
  have hA_symm_cont : Continuous A.symm := by
    have : (A.symm : E → E) = fun z ↦ r⁻¹ • (z - x) := funext fun z ↦ by
      apply A.injective
      rw [AffineEquiv.apply_symm_apply, hA_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    rw [this]; fun_prop
  have hA_img_meas : ∀ {s : Set E}, MeasurableSet s → MeasurableSet (A '' s) := fun {s} hs ↦ by
    rw [show A '' s = A.symm ⁻¹' s from A.toEquiv.image_eq_preimage_symm s]
    exact hs.preimage hA_symm_cont.measurable
  have hA_det : LinearMap.det (A.linear : E →ₗ[ℝ] E) = r ^ (m + 1) := by
    have hlin : (A.linear : E →ₗ[ℝ] E) = r • LinearMap.id := LinearMap.ext fun y ↦ by
      have h := A.map_vadd (0 : E) y
      simp only [vadd_eq_add, add_zero, hA_apply, smul_zero] at h
      have := congrArg (· - x) h
      simpa [add_comm] using this.symm
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hMA_global : ∀ s : Set E, MeasurableSet s →
      TauCeti.mongeAmpereMeasure volume (fun y ↦ (u_r y : EReal)) s =
        ENNReal.ofReal (r⁻¹ ^ (m + 1)) *
          ∫⁻ z in A '' s, ENNReal.ofReal (f z) ∂volume := fun s hs ↦ by
    have hfun : (fun y ↦ (u_r y : EReal)) =
        fun y ↦ ((((r ^ 2)⁻¹ : ℝ) : EReal)) *
          ((fun z ↦ (u z : EReal)) (A y) +
            ((inner ℝ y (-(r • ∇ u x)) + (-u x) : ℝ) : EReal)) := by
      funext y
      rw [← EReal.coe_add, ← EReal.coe_mul]
      congr 1
      simp only [u_r, hA_apply, inner_neg_right, real_inner_smul_right, real_inner_comm]
      ring
    rw [hfun, TauCeti.mongeAmpereMeasure_mul_of_pos volume
        (fun y ↦ (fun z ↦ (u z : EReal)) (A y) +
          ((inner ℝ y (-(r • ∇ u x)) + (-u x) : ℝ) : EReal))
        (inv_pos.2 (sq_pos_of_pos hr)),
      TauCeti.mongeAmpereMeasure_add_affine volume (fun y ↦ (u (A y) : EReal)),
      smul_apply, smul_eq_mul]
    change ENNReal.ofReal ((r ^ 2)⁻¹ ^ Module.finrank ℝ E) *
        TauCeti.mongeAmpereMeasure volume ((fun z ↦ (u z : EReal)) ∘ A) s = _
    rw [TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume (fun z ↦ (u z : EReal)) A hs,
      hA_det, abs_of_pos (pow_pos hr _), finrank_euclideanSpace_fin, hMA,
      withDensity_apply _ (hA_img_meas hs), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← mul_pow]; congr 1; field_simp
  have hvol_A : ∀ t : Set E, volume (A '' t) = ENNReal.ofReal (r ^ (m + 1)) * volume t := fun t ↦ by
    open scoped Pointwise in
    have h1 : A '' t = (fun z ↦ (-x) + z) ⁻¹' (r • t) := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul_set, hA_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by abel⟩
      · rintro ⟨y, hy, h⟩; exact ⟨y, hy, by rw [h]; abel⟩
    rw [h1, measure_preimage_add, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hr _)]
  have hscale_id : ∀ (d : ℝ) (t : Set E),
      ENNReal.ofReal (r⁻¹ ^ (m + 1)) * (ENNReal.ofReal d * volume (A '' t)) =
        ENNReal.ofReal d * volume t := fun d t ↦ by
    rw [hvol_A]
    calc ENNReal.ofReal (r⁻¹ ^ (m + 1)) * (ENNReal.ofReal d * (ENNReal.ofReal (r ^ (m +
      1)) * volume t))
        = (ENNReal.ofReal (r⁻¹ ^ (m + 1)) * ENNReal.ofReal (r ^ (m + 1))) *
            (ENNReal.ofReal d * volume t) := by ring
      _ = ENNReal.ofReal d * volume t := by
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow,
            ENNReal.ofReal_one, one_mul]
  constructor
  · refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, setLIntegral_const,
      Measure.restrict_apply hs, hMA_global _ (hs.inter measurableSet_ball),
      ← hscale_id ((1 - η) * c) (s ∩ Metric.ball 0 1)]
    gcongr
    calc ENNReal.ofReal ((1 - η) * c) * volume (A '' (s ∩ Metric.ball 0 1))
        = ∫⁻ _ in A '' (s ∩ Metric.ball 0 1), ENNReal.ofReal ((1 - η) * c) ∂volume :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in A '' (s ∩ Metric.ball 0 1), ENNReal.ofReal (f z) ∂volume :=
          setLIntegral_mono' (hA_img_meas (hs.inter measurableSet_ball)) fun z hz ↦ by
            obtain ⟨y, hy, rfl⟩ :=
              hz; rw [hA_apply]; exact ENNReal.ofReal_le_ofReal (hf_bnd y hy.2).1
  · refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, setLIntegral_const,
      Measure.restrict_apply hs, hMA_global _ (hs.inter measurableSet_ball),
      ← hscale_id ((1 + η) * c) (s ∩ Metric.ball 0 1)]
    gcongr
    calc ∫⁻ z in A '' (s ∩ Metric.ball 0 1), ENNReal.ofReal (f z) ∂volume
        ≤ ∫⁻ _ in A '' (s ∩ Metric.ball 0 1), ENNReal.ofReal ((1 + η) * c) ∂volume :=
          setLIntegral_mono' (hA_img_meas (hs.inter measurableSet_ball)) fun z hz ↦ by
            obtain ⟨y, hy, rfl⟩ :=
              hz; rw [hA_apply]; exact ENNReal.ofReal_le_ofReal (hf_bnd y hy.2).2
      _ = ENNReal.ofReal ((1 + η) * c) * volume (A '' (s ∩ Metric.ball 0 1)) :=
          setLIntegral_const _ _

/-- Given a rescaled solution `u_r` on `ball 0 1` with `MA(u_r)` sandwiched between `(1 ± η) c`,
construct a smooth strictly convex solution `w` of `det (D² w) = c` on `ball 0 1` satisfying the
Aleksandrov comparison bound `|w y - u_r y| ≤ C_comp * r` on `ball 0 1`. -/
theorem exists_smooth_const_det_approx
    {u_r : E → ℝ} {L c c_hi R r K_ratio : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hc_hi : c ≤ c_hi) (hr : 0 < r) (hrR : r ≤ R)
    (hKr : 0 ≤ K_ratio) (hη_le : K_ratio * r ≤ 1 / 2)
    (hu_conv : ConvexOn ℝ Set.univ u_r) (hu_cont : Continuous u_r)
    (hu_bnd : ∀ y ∈ Metric.closedBall (0 : E) 1, 0 ≤ u_r y ∧ u_r y ≤ L / 2)
    (hMA_low : (volume.restrict (Metric.ball 0 1)).withDensity
        (fun _ ↦ ENNReal.ofReal ((1 - K_ratio * r) * c)) ≤
      (TauCeti.mongeAmpereMeasure volume (fun y ↦ (u_r y : EReal))).restrict (Metric.ball 0 1))
    (hMA_high : (TauCeti.mongeAmpereMeasure volume (fun y ↦ (u_r y : EReal))).restrict
        (Metric.ball 0 1) ≤
      (volume.restrict (Metric.ball 0 1)).withDensity
        (fun _ ↦ ENNReal.ofReal ((1 + K_ratio * r) * c))) :
    ∃ w : E → ℝ,
      ContDiffOn ℝ ∞ w (Metric.ball 0 1) ∧
      ConvexOn ℝ (Metric.ball 0 1) w ∧
      (∀ z ∈ Metric.ball 0 1, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ w) z v, v⟫_ℝ) ∧
      (∀ z ∈ Metric.ball 0 1, (fderiv ℝ (∇ w) z).det = c) ∧
      (∀ z ∈ Metric.ball 0 1,
        |w z - u_r z| ≤
          ((L / 2 + R + c_hi ^ (((m + 1 : ℕ) : ℝ)⁻¹) / 2 + R) * K_ratio + 1) * r) := by
  classical
  set B : Set E := Metric.ball (0 : E) 1
  set U : TopologicalSpace.Opens E := ⟨B, isOpen_ball⟩
  set η : ℝ := K_ratio * r
  have hη0 : 0 ≤ η := mul_nonneg hKr hr.le
  obtain ⟨φ, hφ_cd_inf, hφ_close⟩ := exists_smooth_mollification_close hu_cont hr
  have hB_uc : PaperLib.PDE.IsUniformlyConvexDomainOfClass 5 B :=
    PaperLib.PDE.isUniformlyConvexDomainOfClass_ball (Nat.succ_pos m) 5 0 one_pos
  have hφ_bdd_each : ∀ j : Fin 6, ∃ C : ℝ, ∀ y ∈ B, ‖iteratedFDeriv ℝ j φ y‖ ≤ C := fun j ↦ by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      (hφ_cd_inf.continuous_iteratedFDeriv (m := (j : ℕ)) (by simp)).continuousOn
    exact ⟨C, fun y hy ↦ hC y (Metric.ball_subset_closedBall hy)⟩
  choose Cφ hCφ using hφ_bdd_each
  let Mφ : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty Cφ)
  have hφ_bdd : ∀ j ≤ 5, ∀ y ∈ B, ‖iteratedFDeriv ℝ j φ y‖ ≤ Mφ := fun j hj y hy ↦
    (hCφ ⟨j, by omega⟩ y hy).trans
      ((Finset.le_sup' Cφ (Finset.mem_univ _)).trans (le_max_right _ _))
  have hα0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hg_bdd : ∀ i ≤ 2, ∃ C, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ i (fun _ : E ↦ c) x‖ ≤ C := by
    intro i _
    cases i with
    | zero => exact ⟨|c|, fun _ _ ↦ by simp [iteratedFDeriv_zero_eq_comp]⟩
    | succ j => exact ⟨0, fun _ _ ↦ by simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]⟩
  have hg_hol : HolderOnWith 0 (1 / 2) (iteratedFDeriv ℝ 2 (fun _ : E ↦ c)) (U : Set E) := by
    intro x _ y _; simp [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
  let g_c : PaperLib.PDE.DomainCkHolderSpace 2 (1 / 2) U ℝ :=
    PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn (k := 2) (U := U) (convex_ball 0 1)
      (fun _ : E ↦ c) contDiffOn_const hg_bdd hα0 hg_hol
  have hg_c_apply : ∀ y : closure B, g_c y = c := fun y ↦
    PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn_apply_closure (k := 2) (U := U)
      (convex_ball 0 1) (fun _ : E ↦ c) continuousOn_const contDiffOn_const hg_bdd hα0 hg_hol y
  obtain ⟨W, ⟨hW_conv, hW_bdry, hW_det⟩, _⟩ :=
    TauCeti.PDE.existsUnique_mongeAmpere_dirichlet_c4alpha hB_uc hα0 hα1 (le_max_left _ _)
      hφ_cd_inf.continuous.continuousOn (hφ_cd_inf.of_le (by simp)).contDiffOn hφ_bdd g_c hc
      (fun x hx ↦ (hg_c_apply ⟨x, subset_closure hx⟩).ge)
  set w : E → ℝ := W.toAmbientFun
  have hw_cont : ContinuousOn w (closure B) := W.continuousOn_closure
  have hw_cd4 : ContDiffOn ℝ 4 w B := W.contDiffOn
  have hw_cd2 : ContDiffOn ℝ 2 w B := hw_cd4.of_le (by norm_num)
  have hw_det : ∀ z ∈ B, (fderiv ℝ (∇ w) z).det = c := fun z hz ↦ by
    have h := hW_det z hz
    rwa [PaperLib.PDE.mongeAmpereDet_apply, hg_c_apply ⟨z, subset_closure hz⟩] at h
  have hw_pd : ∀ z ∈ B, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ w) z v, v⟫_ℝ := fun z hz ↦
    posDef_hessian_of_convex_det_pos isOpen_ball hW_conv hw_cd2 hz (by rw [hw_det z hz]; exact hc)
  have hw_hol2 : ∀ z ∈ B, ∃ ρ > 0, Metric.closedBall z ρ ⊆ B ∧
      ∃ K : ℝ≥0, HolderOnWith K (1 / 2) (iteratedFDeriv ℝ 2 w) (Metric.closedBall z ρ) := by
    intro z hz
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
    refine ⟨ρ / 2, half_pos hρ, (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hsub, ?_⟩
    have hlip : LipschitzOnWith ‖W‖₊ (iteratedFDeriv ℝ 2 w) (Metric.closedBall z (ρ / 2)) := by
      refine (convex_closedBall z (ρ / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y hy ↦ ((hw_cd4.contDiffAt (isOpen_ball.mem_nhds
          (hsub (Metric.closedBall_subset_ball (half_lt_self hρ) hy)))).iteratedFDeriv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        (fun y hy ↦ by
          rw [fderiv_iteratedFDeriv, Function.comp_apply, ← NNReal.coe_le_coe, coe_nnNorm,
            coe_nnNorm, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ E) ℝ).norm_map]
          exact W.norm_iteratedFDeriv_apply_le (i := 3) (by norm_num)
            (hsub (Metric.closedBall_subset_ball (half_lt_self hρ) hy)))
    refine ⟨‖W‖₊ * (Real.sqrt ρ).toNNReal, fun x hx y hy ↦ ?_⟩
    have hdiam : edist x y ≤ ENNReal.ofReal ρ := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal <| (dist_triangle x z y).trans (by
        rw [dist_comm z y]; linarith [Metric.mem_closedBall.1 hx, Metric.mem_closedBall.1 hy])
    have hhalf_coe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    have h2 : edist x y = edist x y ^ (1 / 2 : ℝ) * edist x y ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg (x := edist x y) (y := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)]
      norm_num
    have h3 : edist x y ^ (1 / 2 : ℝ) ≤ ((Real.sqrt ρ).toNNReal : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hρ.le (by norm_num)]
      exact ENNReal.rpow_le_rpow hdiam (by norm_num)
    calc edist (iteratedFDeriv ℝ 2 w x) (iteratedFDeriv ℝ 2 w y)
        ≤ ‖W‖₊ * edist x y := hlip hx hy
      _ = ‖W‖₊ * (edist x y ^ (1 / 2 : ℝ) * edist x y ^ (1 / 2 : ℝ)) := by rw [← h2]
      _ ≤ ‖W‖₊ * (edist x y ^ (1 / 2 : ℝ) * ((Real.sqrt ρ).toNNReal : ℝ≥0∞)) := by gcongr
      _ = (↑(‖W‖₊ * (Real.sqrt ρ).toNNReal) : ℝ≥0∞) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
          rw [hhalf_coe, ENNReal.coe_mul]; ring
  have hw_cd_inf : ContDiffOn ℝ ∞ w B :=
    contDiffOn_infty_of_mongeAmpere_exp_grad (Nat.succ_pos m) hα0 hα1 isOpen_ball hw_cd2 hw_hol2
      hw_pd (V := fun _ ↦ -Real.log c) (W := fun _ ↦ 0) contDiff_const contDiff_const
      (fun z hz ↦ by rw [hw_det z hz]; simp [Real.exp_log hc])
  have hw_bdry : ∀ z ∈ frontier B, w z = φ z := fun z hz ↦ by
    dsimp only [w]; rw [W.toAmbientFun_of_mem (frontier_subset_closure hz)]; exact hW_bdry z hz
  have hMA_w : TauCeti.mongeAmpereMeasure volume
      (fun y ↦ if y ∈ B then (w y : EReal) else ⊤) =
      (volume.restrict B).withDensity (fun _ ↦ ENNReal.ofReal c) := by
    have hd1 : DifferentiableOn ℝ w B := hw_cd2.differentiableOn (by norm_num)
    have hd2 : DifferentiableOn ℝ (∇ w) B := fun z hz ↦
      ((toDual ℝ E).symm.differentiableAt.comp z
        (((hw_cd2.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero)).differentiableWithinAt
    rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball hW_conv hd1 hd2]
    exact withDensity_congr_ae <| (ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by
      dsimp only; rw [hw_det z hz]
  -- Lower bound on `w` on `B` via the quadratic bowl `q`.
  set α_b : ℝ := c ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  have hα_b_pos : 0 < α_b := Real.rpow_pos_of_pos hc _
  have hα_b_pow : α_b ^ (m + 1) = c := by
    dsimp only [α_b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  let q : E → ℝ := fun y ↦ (α_b / 2) * (‖y‖ ^ 2 - 1) - r
  have hq_grad : ∇ q = fun z : E ↦ α_b • z := funext fun y ↦ by
    have hnorm_fd : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • toDual ℝ E y) y := by
      have h2 := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
      have heq : (fun z : E ↦ ‖z‖ ^ 2) = fun z : E ↦ ⟪z, z⟫_ℝ :=
        funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
      rw [heq]
      have hderiv_eq : fderivInnerCLM ℝ (y, y) ∘L
          (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E) =
          (2 : ℝ) • toDual ℝ E y := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
          smul_eq_mul, toDual_apply_apply, real_inner_comm]
        ring
      rwa [show id y = y from rfl, hderiv_eq] at h2
    have hq_fd : HasFDerivAt q (toDual ℝ E (α_b • y)) y := by
      have h2 := ((hnorm_fd.sub_const 1).const_mul (α_b / 2)).sub_const r
      have hderiv_eq : (α_b / 2) • ((2 : ℝ) • toDual ℝ E y) = toDual ℝ E (α_b • y) := by
        ext v
        simp only [smul_apply, smul_eq_mul, toDual_apply_apply,
          real_inner_smul_left]
        ring
      rwa [hderiv_eq] at h2
    exact (hasGradientAt_iff_hasFDerivAt.2 hq_fd).gradient
  have hq_conv : ConvexOn ℝ B q := by
    refine ⟨convex_ball 0 1, fun y _ y' _ a b ha hb hab ↦ ?_⟩
    have hsq := (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).2
      (Set.mem_univ y) (Set.mem_univ y') ha hb hab
    simp only [q, Pi.pow_apply, smul_eq_mul] at hsq ⊢; nlinarith [hα_b_pos]
  have hMA_q : TauCeti.mongeAmpereMeasure volume
      (fun y ↦ if y ∈ B then (q y : EReal) else ⊤) =
      (volume.restrict B).withDensity (fun _ ↦ ENNReal.ofReal c) := by
    have hq_cd : ContDiff ℝ 2 q :=
      ((contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)).sub contDiff_const).of_le
        le_top
    rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball hq_conv
      (hq_cd.differentiable (by norm_num)).differentiableOn
      (by rw [hq_grad]; exact (differentiable_id.const_smul α_b).differentiableOn)]
    refine withDensity_congr_ae <| (ae_restrict_mem measurableSet_ball).mono fun z _ ↦ ?_
    have hfd : fderiv ℝ (∇ q) z = α_b • ContinuousLinearMap.id ℝ E := by
      rw [hq_grad]; exact (α_b • ContinuousLinearMap.id ℝ E).hasFDerivAt.fderiv
    dsimp only
    rw [hfd, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
      finrank_euclideanSpace_fin, hα_b_pow]
  have hw_lower : ∀ y ∈ B, -(c_hi ^ (((m + 1 : ℕ) : ℝ)⁻¹) / 2 + R) ≤ w y := fun y hy ↦ by
    have hq_le := TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier (μ := volume) isOpen_ball
      isBounded_ball hW_conv hq_conv hw_cont
      (((continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).sub
        continuous_const).continuousOn)
      (by rw [hMA_w, hMA_q]) (fun z hz ↦ by
        have hz_norm : ‖z‖ = 1 := by
          rw [frontier_ball (0 : E) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hz; exact hz
        have hz_cl : z ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, hz_norm]
        rw [hw_bdry z hz]
        simp only [q, hz_norm, one_pow, sub_self, mul_zero, zero_sub]
        linarith [(abs_le.1 (hφ_close z hz_cl)).1, (hu_bnd z hz_cl).1]) hy
    have hα_le : α_b ≤ c_hi ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow hc.le hc_hi (by positivity)
    simp only [q] at hq_le; nlinarith [sq_nonneg ‖y‖]
  -- Comparison barriers `v₁ ≤ u_r ≤ v₂` on `B`.
  set a : ℝ := (1 + η) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  set b : ℝ := (1 - η) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  have hinv_le1 : (((m + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
  have ha_ge1 : 1 ≤ a := Real.one_le_rpow (by linarith) (by positivity)
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
  have ha_sub : a - 1 ≤ η := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + η) hinv_le1
    rw [Real.rpow_one] at this; linarith
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hb_le1 : b ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by positivity)
  have hb_sub : 1 - b ≤ η := by
    have := Real.rpow_le_rpow_of_exponent_ge (by linarith : (0 : ℝ) < 1 - η) (by linarith) hinv_le1
    rw [Real.rpow_one] at this; linarith
  have hscale_MA : ∀ (s d : ℝ), 0 < s → s ^ (m + 1) = d → 0 ≤ d → ∀ (k : ℝ),
      TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ B then ((s * w y + k : ℝ) : EReal) else ⊤) =
        (volume.restrict B).withDensity (fun _ ↦ ENNReal.ofReal (d * c)) := fun s d hs hsp hd k ↦ by
    rw [MeasureTheory.Measure.mongeAmpereMeasure_ite_mul_add_of_pos volume hs,
      finrank_euclideanSpace_fin, hsp, hMA_w]
    ext t ht
    rw [smul_apply, smul_eq_mul, withDensity_apply _ ht, withDensity_apply _ ht,
      setLIntegral_const, setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul hd]
  set M_u : ℝ := L / 2
  let v₁ : E → ℝ := fun y ↦ a * w y + (-(a - 1) * (M_u + r) - r)
  let v₂ : E → ℝ := fun y ↦ b * w y + ((1 - b) * (M_u + r) + r)
  have hv₁_conv : ConvexOn ℝ B v₁ := by
    simpa [v₁, Pi.add_def, smul_eq_mul] using
      (hW_conv.smul ha_pos.le).add_const (-(a - 1) * (M_u + r) - r)
  have hv₂_conv : ConvexOn ℝ B v₂ := by
    simpa [v₂, Pi.add_def, smul_eq_mul] using
      (hW_conv.smul hb_pos.le).add_const ((1 - b) * (M_u + r) + r)
  have hv₁_cont : ContinuousOn v₁ (closure B) :=
    (continuousOn_const.mul hw_cont).add continuousOn_const
  have hv₂_cont : ContinuousOn v₂ (closure B) :=
    (continuousOn_const.mul hw_cont).add continuousOn_const
  have hMA_u_ite : TauCeti.mongeAmpereMeasure volume
      (fun y ↦ if y ∈ B then (u_r y : EReal) else ⊤) =
      (TauCeti.mongeAmpereMeasure volume (fun y ↦ (u_r y : EReal))).restrict B := by
    have h1 := TauCeti.mongeAmpereMeasure_ite_eq_restrict (μ := (volume : Measure E))
      isOpen_ball (convex_ball 0 1) (Set.subset_univ _) hu_conv
    simpa only [Set.mem_univ, ↓reduceIte] using h1
  have hv₁_le_u : ∀ y ∈ B, v₁ y ≤ u_r y := fun y hy ↦
    TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier (μ := volume) isOpen_ball isBounded_ball
      (hu_conv.subset (Set.subset_univ B) (convex_ball 0 1)) hv₁_conv hu_cont.continuousOn hv₁_cont
      (by
        rw [hscale_MA a (1 + η) ha_pos (by
          dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            inv_mul_cancel₀ (by positivity), Real.rpow_one]) (by linarith), hMA_u_ite]
        convert hMA_high)
      (fun z hz ↦ by
        have hz_cl : z ∈ Metric.closedBall (0 : E) 1 := by
          rw [← closure_ball (0 : E) one_ne_zero]; exact frontier_subset_closure hz
        dsimp only [v₁]; rw [hw_bdry z hz]
        nlinarith [(abs_le.1 (hφ_close z hz_cl)).2, (hu_bnd z hz_cl).2, ha_ge1]) hy
  have hu_le_v₂ : ∀ y ∈ B, u_r y ≤ v₂ y := fun y hy ↦
    TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier (μ := volume) isOpen_ball isBounded_ball
      hv₂_conv (hu_conv.subset (Set.subset_univ B) (convex_ball 0 1)) hv₂_cont hu_cont.continuousOn
      (by
        rw [hscale_MA b (1 - η) hb_pos (by
          dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            inv_mul_cancel₀ (by positivity), Real.rpow_one]) (by linarith), hMA_u_ite]
        convert hMA_low)
      (fun z hz ↦ by
        have hz_cl : z ∈ Metric.closedBall (0 : E) 1 := by
          rw [← closure_ball (0 : E) one_ne_zero]; exact frontier_subset_closure hz
        dsimp only [v₂]; rw [hw_bdry z hz]
        nlinarith [(abs_le.1 (hφ_close z hz_cl)).1, (abs_le.1 (hφ_close z hz_cl)).2,
          (hu_bnd z hz_cl).2, hb_le1]) hy
  refine ⟨w, hw_cd_inf, hW_conv, hw_pd, hw_det, fun z hz ↦ ?_⟩
  have hgap : M_u + r - w z ≤ M_u + R + c_hi ^ (((m + 1 : ℕ) : ℝ)⁻¹) / 2 + R := by
    linarith [hw_lower z hz]
  have hgap_nn : 0 ≤ M_u + R + c_hi ^ (((m + 1 : ℕ) : ℝ)⁻¹) / 2 + R := by
    have : 0 ≤ c_hi ^ (((m + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg (hc.le.trans hc_hi) _
    dsimp only [M_u]; linarith
  have hmul_gap : ∀ s : ℝ, 0 ≤ s → s ≤ η →
      s * (M_u + r - w z) ≤ η * (M_u + R + c_hi ^ (((m + 1 : ℕ) : ℝ)⁻¹) / 2 + R) :=
        fun s hs0 hsη ↦ by
    by_cases hneg : M_u + r - w z ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hs0 hneg).trans (mul_nonneg hη0 hgap_nn)
    · push Not at hneg; exact mul_le_mul hsη hgap hneg.le hη0
  rw [abs_le]
  constructor
  · have h2 := hu_le_v₂ z hz; dsimp only [v₂, M_u] at h2
    have hm := hmul_gap (1 - b) (by linarith) hb_sub
    dsimp only [η, M_u] at hm ⊢; nlinarith
  · have h1 := hv₁_le_u z hz; dsimp only [v₁, M_u] at h1
    have hm := hmul_gap (a - 1) (by linarith) ha_sub
    dsimp only [η, M_u] at hm ⊢; nlinarith

end DirichletApproximation


end PaperLib.MongeAmpere
