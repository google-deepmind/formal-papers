/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.UpperHessianComparison

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Hinged Law of Cosines and Riemannian Logarithm Distortion Bounds

This module defines the curvature-dependent geometric constants governing geodesic triangles and
logarithm distortion on a geodesically convex domain of diameter `D` in a Riemannian manifold with
sectional curvature bounds `K_min ≤ K ≤ K_max`, and proves:

1. The **Upper and Lower Hinged Laws of Cosines** on geodesically convex normal domains, derived
   from upper and lower Hessian comparison for the squared distance function.
2. The **Lower and Upper Riemannian Logarithm Distortion Bounds**, derived from radial comparison
   potentials and one-dimensional hyperbolic and trigonometric Sturm–Liouville ODE comparisons.

## Main declarations
* `Riemannian.hingedCosineUpperConst`, `Riemannian.hingedCosineUpperConst_def`,
  `Riemannian.one_le_hingedCosineUpperConst`, `Riemannian.hingedCosineUpperConst_of_nonneg`,
  `Riemannian.mul_curvatureCotangent_le_hingedCosineUpperConst`:
  upper hinged cosine law curvature constant `ζ(K_min, D)` and monotonicity bounds.
* `Riemannian.hingedCosineLowerConst`, `Riemannian.hingedCosineLowerConst_def`,
  `Riemannian.hingedCosineLowerConst_pos`, `Riemannian.hingedCosineLowerConst_le_one`,
  `Riemannian.hingedCosineLowerConst_of_nonpos`,
  `Riemannian.hingedCosineLowerConst_le_mul_curvatureCotangent`:
  lower hinged cosine law curvature constant `η(K_max, D)` and monotonicity bounds.
* `Riemannian.logDistortionLowerConst`, `Riemannian.logDistortionLowerConst_def`,
  `Riemannian.logDistortionLowerConst_nonneg`,
  `Riemannian.one_add_logDistortionLowerConst_mul_sq`:
  lower logarithm distortion constant and multiplicative factor identity.
* `Riemannian.logDistortionUpperConst`, `Riemannian.logDistortionUpperConst_def`,
  `Riemannian.logDistortionUpperConst_nonneg`,
  `Riemannian.one_add_logDistortionUpperConst_mul_sq`:
  upper logarithm distortion constant and multiplicative factor identity.
* `Riemannian.hinged_cosine_law_le`, `Riemannian.hinged_cosine_law_ge`:
  upper and lower hinged laws of cosines on geodesically convex domains.
* `Riemannian.dist_le_one_add_logDistortionLowerConst_mul_norm_sub_riemannianLog`,
  `Riemannian.norm_sub_riemannianLog_le_one_add_logDistortionUpperConst_mul_dist`:
  bilipschitz distortion bounds comparing Riemannian distance with tangent-space chord length
  `‖log_x y - log_x z‖`.
* `Riemannian.euclideanSpace_hingedCosine_witness`,
  `Riemannian.curved_hingedCosine_logDistortion_strict_witness`:
  concrete flat Euclidean triangle and curved strict-inequality witnesses.

## References

* Duc Toan Nguyen, César A. Uribe, *Intrinsic Decentralized Stochastic Riemannian Optimization
  on Manifolds with Bounded Sectional Curvature*, arXiv:2603.17096 (2026) (source licensed under
  CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Riemannian

/-! ### 1. Scalar hyperbolic, trigonometric, and 1D ODE comparison helpers -/

section ScalarHelpers

private theorem strictMonoOn_Ici_zero_of_hasDerivAt_pos {f f' : ℝ → ℝ}
    (h : ∀ t : ℝ, HasDerivAt f (f' t) t) (h' : ∀ t : ℝ, 0 < t → 0 < f' t) :
    StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ ↦ (h t).continuousAt.continuousWithinAt)
    fun t ht ↦ by rw [interior_Ici] at ht; rw [(h t).deriv]; exact h' t ht

private theorem monotoneOn_Ici_zero_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (h : ∀ t : ℝ, HasDerivAt f (f' t) t) (h' : ∀ t : ℝ, 0 ≤ f' t) :
    MonotoneOn f (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (h t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (h t).differentiableAt.differentiableWithinAt)
    fun t _ ↦ by rw [(h t).deriv]; exact h' t

private theorem antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h' : ∀ t ∈ Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (h t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(h t (Ioo_subset_Icc_self ht)).deriv]; exact h' t ht

private theorem monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h' : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (h t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(h t (Ioo_subset_Icc_self ht)).deriv]; exact h' t ht

private theorem one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x]

private theorem lt_sinh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hmono := strictMonoOn_Ici_zero_of_hasDerivAt_pos
    (f := fun t ↦ Real.sinh t - t) (f' := fun t ↦ Real.cosh t - 1)
    (fun t ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t))
    (fun t ht ↦ sub_pos.mpr (one_lt_cosh_of_pos ht))
  have hlt := hmono (mem_Ici.mpr le_rfl) hx.le hx
  simp only [Real.sinh_zero, sub_zero] at hlt
  linarith

private theorem le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x :=
  hx.eq_or_lt.elim (fun h ↦ by subst h; simp) fun h ↦ (lt_sinh_of_pos h).le

private theorem sinh_lt_mul_cosh_of_pos {x : ℝ} (hx : 0 < x) :
    Real.sinh x < x * Real.cosh x := by
  have hmono := strictMonoOn_Ici_zero_of_hasDerivAt_pos
    (f := fun t ↦ t * Real.cosh t - Real.sinh t) (f' := fun t ↦ t * Real.sinh t)
    (fun t ↦ (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub
      (Real.hasDerivAt_sinh t)).congr_deriv (by ring))
    (fun t ht ↦ mul_pos ht (Real.sinh_pos_iff.mpr ht))
  have hlt := hmono (mem_Ici.mpr le_rfl) hx.le hx
  simp only [zero_mul, Real.sinh_zero, sub_zero] at hlt
  linarith

private theorem le_sinh_mul_cosh_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ≤ Real.sinh x * Real.cosh x := by
  have hmono := monotoneOn_Ici_zero_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.sinh t * Real.cosh t - t) (f' := fun t ↦ 2 * Real.sinh t ^ 2)
    (fun t ↦ (((Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)).sub
      (hasDerivAt_id' t)).congr_deriv (by nlinarith [Real.cosh_sq_sub_sinh_sq t]))
    (fun _ ↦ by positivity)
  have hle := hmono (mem_Ici.mpr le_rfl) hx hx
  simp only [Real.sinh_zero, zero_mul, sub_zero] at hle
  linarith

private theorem monotoneOn_mul_cosh_div_sinh :
    MonotoneOn (fun x : ℝ ↦ x * Real.cosh x / Real.sinh x) (Ioi 0) := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t * Real.cosh t / Real.sinh t)
        ((Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 2) x := fun x hx ↦ by
    have hsh : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ t * Real.cosh t) (Real.cosh x + x * Real.sinh x) x :=
      ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).congr_deriv (by ring)
    refine (hnum.div (Real.hasDerivAt_sinh x) hsh).congr_deriv ?_
    field_simp [hsh]
    linear_combination -x * Real.cosh_sq_sub_sinh_sq x
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioi] at hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hderiv x hx).deriv]
  exact div_nonneg (sub_nonneg.mpr (le_sinh_mul_cosh_of_nonneg hx.le)) (sq_nonneg _)

private theorem monotoneOn_sinh_div :
    MonotoneOn (fun x : ℝ ↦ Real.sinh x / x) (Ioi 0) := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.sinh t / t)
        ((x * Real.cosh x - Real.sinh x) / x ^ 2) x := fun x hx ↦
    ((Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) hx.ne').congr_deriv (by ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioi] at hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hderiv x hx).deriv]
  exact div_nonneg (sub_nonneg.mpr (sinh_lt_mul_cosh_of_pos hx).le) (sq_nonneg _)

private theorem mul_cos_lt_sin_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    x * Real.cos x < Real.sin x := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sin t) t := fun t ↦
    ((Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
  have hmono : StrictMonoOn f (Icc 0 (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hderiv t).deriv]
        exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  have hlt := hmono (left_mem_Icc.mpr (by positivity)) ⟨hx0.le, hxpi.le⟩ hx0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at hlt
  linarith

private theorem sin_mul_cos_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x * Real.cos x ≤ x := by
  have hmono := monotoneOn_Ici_zero_of_hasDerivAt_nonneg
    (f := fun t ↦ t - Real.sin t * Real.cos t) (f' := fun t ↦ 2 * Real.sin t ^ 2)
    (fun t ↦ ((hasDerivAt_id' t).sub
      ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))).congr_deriv
        (by nlinarith [Real.sin_sq_add_cos_sq t]))
    (fun _ ↦ by positivity)
  have hle := hmono (mem_Ici.mpr le_rfl) hx hx
  simp only [Real.sin_zero, zero_mul, sub_zero] at hle
  linarith

private theorem antitoneOn_mul_cos_div_sin :
    AntitoneOn (fun x : ℝ ↦ x * Real.cos x / Real.sin x) (Ioo 0 (Real.pi / 2)) := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ t * Real.cos t / Real.sin t)
        ((Real.sin x * Real.cos x - x) / Real.sin x ^ 2) x := fun x hx ↦ by
    have hsn : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
    have hnum : HasDerivAt (fun t : ℝ ↦ t * Real.cos t) (Real.cos x - x * Real.sin x) x :=
      ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).congr_deriv (by ring)
    refine (hnum.div (Real.hasDerivAt_sin x) hsn).congr_deriv ?_
    field_simp [hsn]
    linear_combination -x * Real.sin_sq_add_cos_sq x
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.pi / 2))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioo] at hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hderiv x hx).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sin_mul_cos_le_of_nonneg hx.1.le))
    (sq_nonneg _)

private theorem antitoneOn_sin_div :
    AntitoneOn (fun x : ℝ ↦ Real.sin x / x) (Ioo 0 (Real.pi / 2)) := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ Real.sin t / t)
        ((x * Real.cos x - Real.sin x) / x ^ 2) x := fun x hx ↦
    ((Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx.1.ne').congr_deriv (by ring)
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.pi / 2))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioo] at hx; exact (hderiv x hx).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hderiv x hx).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (mul_cos_lt_sin_of_mem_Ioo hx.1 hx.2).le) (sq_nonneg _)

private theorem le_of_secondDeriv_le_const {g g' g'' : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, g'' t ≤ M) :
    g 1 ≤ g 0 + g' 0 + M / 2 := by
  let p : ℝ → ℝ := fun t ↦ g' t - g' 0 - M * t
  have hp_anti : AntitoneOn p (Icc 0 1) :=
    antitoneOn_Icc_of_hasDerivAt_nonpos
      (fun t ht ↦ (((h2 t ht).sub (hasDerivAt_const t (g' 0))).sub
        ((hasDerivAt_id' t).const_mul M)).congr_deriv (by ring))
      (fun t ht ↦ sub_nonpos.mpr (hM t (Ioo_subset_Icc_self ht)))
  let h : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t - M / 2 * t ^ 2
  have hh_anti : AntitoneOn h (Icc 0 1) :=
    antitoneOn_Icc_of_hasDerivAt_nonpos (f' := p)
      (fun t ht ↦ by
        have hsq : HasDerivAt (fun s : ℝ ↦ M / 2 * s ^ 2) (M * t) t :=
          ((hasDerivAt_pow 2 t).const_mul (M / 2)).congr_deriv (by ring)
        refine ((((h1 t ht).sub (hasDerivAt_const t (g 0))).sub
          ((hasDerivAt_id' t).const_mul (g' 0))).sub hsq).congr_deriv ?_
        dsimp only [p]; ring)
      (fun t ht ↦ by
        have hle := hp_anti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1.le
        simpa only [p, sub_self, mul_zero] using hle)
  have h10 := hh_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [h, mul_zero, zero_pow two_ne_zero, sub_self, mul_one, one_pow] at h10
  linarith

private theorem ge_of_const_le_secondDeriv {g g' g'' : ℝ → ℝ} {m : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ g'' t) :
    g 0 + g' 0 + m / 2 ≤ g 1 := by
  have hle := le_of_secondDeriv_le_const (g := fun t ↦ -g t) (g' := fun t ↦ -g' t)
    (g'' := fun t ↦ -g'' t) (M := -m)
    (fun t ht ↦ (h1 t ht).neg) (fun t ht ↦ (h2 t ht).neg) (fun t ht ↦ neg_le_neg (hm t ht))
  linarith

private theorem nonpos_of_secondDeriv_le_sq_mul {w w' w'' : ℝ → ℝ} {κ b : ℝ} (hb : 0 ≤ b)
    (h1 : ∀ t ∈ Icc 0 b, HasDerivAt w (w' t) t)
    (h2 : ∀ t ∈ Icc 0 b, HasDerivAt w' (w'' t) t)
    (hw0 : w 0 = 0) (hw'0 : w' 0 = 0)
    (hode : ∀ t ∈ Icc 0 b, w'' t ≤ κ ^ 2 * w t) :
    w b ≤ 0 := by
  let p : ℝ → ℝ := fun t ↦ Real.exp (-κ * t) * (w' t + κ * w t)
  have hp_anti : AntitoneOn p (Icc 0 b) :=
    antitoneOn_Icc_of_hasDerivAt_nonpos
      (fun t ht ↦ by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-κ * s)) (-κ * Real.exp (-κ * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-κ)).exp
        refine (hexp.mul ((h2 t ht).add ((h1 t ht).const_mul κ))).congr_deriv ?_
        dsimp only [Pi.add_apply]; ring)
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hode t (Ioo_subset_Icc_self ht))))
  have hp_nonpos : ∀ t ∈ Icc 0 b, w' t + κ * w t ≤ 0 := fun t ht ↦ by
    have hle := hp_anti (left_mem_Icc.mpr hb) ht ht.1
    simp only [p, hw0, hw'0, mul_zero, add_zero] at hle
    exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  let q : ℝ → ℝ := fun t ↦ Real.exp (κ * t) * w t
  have hq_anti : AntitoneOn q (Icc 0 b) :=
    antitoneOn_Icc_of_hasDerivAt_nonpos
      (fun t ht ↦ by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (κ * s)) (κ * Real.exp (κ * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id' t).const_mul κ).exp
        exact (hexp.mul (h1 t ht)).congr_deriv (by ring))
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (hp_nonpos t (Ioo_subset_Icc_self ht)))
  have hqb := hq_anti (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  simp only [q, hw0, mul_zero] at hqb
  exact nonpos_of_mul_nonpos_right hqb (Real.exp_pos _)

private theorem nonneg_of_neg_sq_mul_le_secondDeriv {w w' w'' : ℝ → ℝ} {κ b : ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b) (hκb : κ * b < Real.pi)
    (h1 : ∀ t ∈ Icc 0 b, HasDerivAt w (w' t) t)
    (h2 : ∀ t ∈ Icc 0 b, HasDerivAt w' (w'' t) t)
    (hw0 : w 0 = 0) (hw'0 : w' 0 = 0)
    (hode : ∀ t ∈ Icc 0 b, 0 ≤ w'' t + κ ^ 2 * w t) :
    0 ≤ w b := by
  let ψ : ℝ → ℝ := fun t ↦
    w' t * Real.sin (κ * (b - t)) + κ * w t * Real.cos (κ * (b - t))
  have hψ_mono : MonotoneOn ψ (Icc 0 b) :=
    monotoneOn_Icc_of_hasDerivAt_nonneg
      (fun t ht ↦ by
        have harg : HasDerivAt (fun s : ℝ ↦ κ * (b - s)) (-κ) t :=
          (((hasDerivAt_const t b).sub (hasDerivAt_id' t)).const_mul κ).congr_deriv (by ring)
        exact (((h2 t ht).mul harg.sin).add (((h1 t ht).const_mul κ).mul harg.cos)).congr_deriv
          (by ring))
      (fun t ht ↦ mul_nonneg (hode t (Ioo_subset_Icc_self ht))
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hκ.le (sub_nonneg.mpr ht.2.le))
          (by nlinarith [ht.1, hκ, hκb])))
  have h0b := hψ_mono (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  simp only [ψ, hw0, hw'0, zero_mul, mul_zero, sub_self, Real.sin_zero, Real.cos_zero,
    add_zero, zero_add, mul_one] at h0b
  exact nonneg_of_mul_nonneg_right h0b hκ

private theorem hyperbolic_cosine_to_chord {κ D a b c cosθ chord : ℝ}
    (hκ : 0 < κ) (hD : 0 < D) (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 ≤ c) (hch0 : 0 ≤ chord)
    (haD : a ≤ D) (hbD : b ≤ D) (hcos : cosθ ≤ 1)
    (hchord_sq : (a - b) ^ 2 + 2 * a * b * (1 - cosθ) = chord ^ 2)
    (hcosh : Real.cosh (κ * c) ≤
      Real.cosh (κ * a) * Real.cosh (κ * b) - Real.sinh (κ * a) * Real.sinh (κ * b) * cosθ) :
    c ≤ (Real.sinh (κ * D) / (κ * D)) * chord := by
  have hκD : 0 < κ * D := mul_pos hκ hD
  have hcosh_sub_id : ∀ u : ℝ, Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := fun u ↦ by
    have h2 := Real.cosh_add (u / 2) (u / 2); rw [add_halves] at h2
    nlinarith [Real.cosh_sq_sub_sinh_sq (u / 2)]
  have hsinh_ineq : Real.sinh (κ * c / 2) ^ 2 ≤
      Real.sinh (κ * (a - b) / 2) ^ 2 +
        (1 / 2) * Real.sinh (κ * a) * Real.sinh (κ * b) * (1 - cosθ) := by
    have hdiff : Real.cosh (κ * (a - b)) =
        Real.cosh (κ * a) * Real.cosh (κ * b) - Real.sinh (κ * a) * Real.sinh (κ * b) := by
      rw [mul_sub, Real.cosh_sub]
    linarith [hcosh_sub_id (κ * c), hcosh_sub_id (κ * (a - b))]
  set S : ℝ := Real.sinh (κ * D) / (κ * D)
  have hS_pos : 0 < S := div_pos (Real.sinh_pos_iff.mpr hκD) hκD
  have hS_bound : ∀ u : ℝ, 0 ≤ u → u ≤ κ * D → Real.sinh u ≤ S * u := fun u hu0 huD ↦
    hu0.eq_or_lt.elim (fun h ↦ by subst h; simp)
      fun hu_pos ↦ (div_le_iff₀ hu_pos).mp (monotoneOn_sinh_div hu_pos hκD huD)
  have hab_abs : |a - b| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm1 : Real.sinh (κ * (a - b) / 2) ^ 2 ≤ S ^ 2 * (κ ^ 2 / 4) * (a - b) ^ 2 := by
    have hsq_eq : Real.sinh (κ * (a - b) / 2) ^ 2 = Real.sinh (κ * |a - b| / 2) ^ 2 := by
      rcases le_total 0 (a - b) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, show κ * -(a - b) / 2 = -(κ * (a - b) / 2) by ring,
          Real.sinh_neg, neg_sq]
    have hsq := pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity))
      (hS_bound (κ * |a - b| / 2) (by positivity) (by nlinarith)) 2
    rw [← hsq_eq] at hsq
    calc Real.sinh (κ * (a - b) / 2) ^ 2 ≤ (S * (κ * |a - b| / 2)) ^ 2 := hsq
      _ = S ^ 2 * (κ ^ 2 / 4) * |a - b| ^ 2 := by ring
      _ = S ^ 2 * (κ ^ 2 / 4) * (a - b) ^ 2 := by rw [sq_abs]
  have hterm2 : (1 / 2) * Real.sinh (κ * a) * Real.sinh (κ * b) * (1 - cosθ) ≤
      S ^ 2 * (κ ^ 2 / 4) * (2 * a * b * (1 - cosθ)) := by
    have hprod := mul_le_mul
      (hS_bound (κ * a) (by positivity) (mul_le_mul_of_nonneg_left haD hκ.le))
      (hS_bound (κ * b) (by positivity) (mul_le_mul_of_nonneg_left hbD hκ.le))
      (Real.sinh_nonneg_iff.mpr (by positivity)) (by positivity)
    linarith [mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hcos)]
  have hlhs : (κ ^ 2 / 4) * c ^ 2 ≤ Real.sinh (κ * c / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity)
      (le_sinh_of_nonneg (by positivity : 0 ≤ κ * c / 2)) 2
    linarith [show (κ * c / 2) ^ 2 = (κ ^ 2 / 4) * c ^ 2 by ring]
  have hcomb : (κ ^ 2 / 4) * c ^ 2 ≤ (κ ^ 2 / 4) * (S * chord) ^ 2 := by
    have hfactor : S ^ 2 * (κ ^ 2 / 4) * (a - b) ^ 2 +
        S ^ 2 * (κ ^ 2 / 4) * (2 * a * b * (1 - cosθ)) = (κ ^ 2 / 4) * (S * chord) ^ 2 := by
      calc _ = S ^ 2 * (κ ^ 2 / 4) * ((a - b) ^ 2 + 2 * a * b * (1 - cosθ)) := by ring
        _ = S ^ 2 * (κ ^ 2 / 4) * chord ^ 2 := by rw [hchord_sq]
        _ = (κ ^ 2 / 4) * (S * chord) ^ 2 := by ring
    linarith
  have hsq_final : c ^ 2 ≤ (S * chord) ^ 2 := le_of_mul_le_mul_left hcomb (by positivity)
  nlinarith [mul_nonneg hS_pos.le hch0]

private theorem spherical_cosine_to_chord {κ D a b c cosθ chord : ℝ}
    (hκ : 0 < κ) (hD : 0 < D) (hκD_lt : κ * D < Real.pi / 2)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 ≤ c) (_hch0 : 0 ≤ chord)
    (haD : a ≤ D) (hbD : b ≤ D) (hcD : c ≤ D) (hcos : cosθ ≤ 1)
    (hchord_sq : (a - b) ^ 2 + 2 * a * b * (1 - cosθ) = chord ^ 2)
    (hcos_le : Real.cos (κ * c) ≤
      Real.cos (κ * a) * Real.cos (κ * b) + Real.sin (κ * a) * Real.sin (κ * b) * cosθ) :
    chord ≤ (κ * D / Real.sin (κ * D)) * c := by
  have hκD_pos : 0 < κ * D := mul_pos hκ hD
  have hsinD_pos : 0 < Real.sin (κ * D) :=
    Real.sin_pos_of_pos_of_lt_pi hκD_pos (by linarith [Real.pi_pos])
  have hcos_sub_id : ∀ u : ℝ, 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := fun u ↦ by
    have h2 := Real.cos_add (u / 2) (u / 2); rw [add_halves] at h2
    nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
  have hsin_ineq :
      Real.sin (κ * (a - b) / 2) ^ 2 +
        (1 / 2) * Real.sin (κ * a) * Real.sin (κ * b) * (1 - cosθ) ≤
      Real.sin (κ * c / 2) ^ 2 := by
    have hdiff : Real.cos (κ * (a - b)) =
        Real.cos (κ * a) * Real.cos (κ * b) + Real.sin (κ * a) * Real.sin (κ * b) := by
      rw [mul_sub, Real.cos_sub]
    linarith [hcos_sub_id (κ * c), hcos_sub_id (κ * (a - b))]
  set T : ℝ := Real.sin (κ * D) / (κ * D)
  have hT_pos : 0 < T := div_pos hsinD_pos hκD_pos
  have hT_bound : ∀ u : ℝ, 0 ≤ u → u ≤ κ * D → T * u ≤ Real.sin u := fun u hu0 huD ↦
    hu0.eq_or_lt.elim (fun h ↦ by subst h; simp) fun hu_pos ↦
      (le_div_iff₀ hu_pos).mp
        (antitoneOn_sin_div ⟨hu_pos, huD.trans_lt hκD_lt⟩ ⟨hκD_pos, hκD_lt⟩ huD)
  have hab_abs : |a - b| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm1 : T ^ 2 * (κ ^ 2 / 4) * (a - b) ^ 2 ≤ Real.sin (κ * (a - b) / 2) ^ 2 := by
    have hsq_eq : Real.sin (κ * (a - b) / 2) ^ 2 = Real.sin (κ * |a - b| / 2) ^ 2 := by
      rcases le_total 0 (a - b) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, show κ * -(a - b) / 2 = -(κ * (a - b) / 2) by ring,
          Real.sin_neg, neg_sq]
    have hsq := pow_le_pow_left₀ (by positivity)
      (hT_bound (κ * |a - b| / 2) (by positivity) (by nlinarith)) 2
    rw [← hsq_eq] at hsq
    calc T ^ 2 * (κ ^ 2 / 4) * (a - b) ^ 2 = T ^ 2 * (κ ^ 2 / 4) * |a - b| ^ 2 := by rw [sq_abs]
      _ = (T * (κ * |a - b| / 2)) ^ 2 := by ring
      _ ≤ Real.sin (κ * (a - b) / 2) ^ 2 := hsq
  have hterm2 : T ^ 2 * (κ ^ 2 / 4) * (2 * a * b * (1 - cosθ)) ≤
      (1 / 2) * Real.sin (κ * a) * Real.sin (κ * b) * (1 - cosθ) := by
    have hprod := mul_le_mul
      (hT_bound (κ * a) (by positivity) (mul_le_mul_of_nonneg_left haD hκ.le))
      (hT_bound (κ * b) (by positivity) (mul_le_mul_of_nonneg_left hbD hκ.le))
      (by positivity)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))
    linarith [mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hcos)]
  have hrhs : Real.sin (κ * c / 2) ^ 2 ≤ (κ ^ 2 / 4) * c ^ 2 := by
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ κ * c / 2)
      (by nlinarith [Real.pi_pos])
    have hsq := pow_le_pow_left₀ hnn (Real.sin_le (by positivity : 0 ≤ κ * c / 2)) 2
    linarith [show (κ * c / 2) ^ 2 = (κ ^ 2 / 4) * c ^ 2 by ring]
  have hcomb : (κ ^ 2 / 4) * (T * chord) ^ 2 ≤ (κ ^ 2 / 4) * c ^ 2 := by
    have hfactor : T ^ 2 * (κ ^ 2 / 4) * (a - b) ^ 2 +
        T ^ 2 * (κ ^ 2 / 4) * (2 * a * b * (1 - cosθ)) = (κ ^ 2 / 4) * (T * chord) ^ 2 := by
      calc _ = T ^ 2 * (κ ^ 2 / 4) * ((a - b) ^ 2 + 2 * a * b * (1 - cosθ)) := by ring
        _ = T ^ 2 * (κ ^ 2 / 4) * chord ^ 2 := by rw [hchord_sq]
        _ = (κ ^ 2 / 4) * (T * chord) ^ 2 := by ring
    linarith
  have hsq_final : (T * chord) ^ 2 ≤ c ^ 2 := le_of_mul_le_mul_left hcomb (by positivity)
  have hT_mul : T * chord ≤ c := by nlinarith [hc0]
  have hinv : κ * D / Real.sin (κ * D) = T⁻¹ := by simp [T]
  rw [hinv, inv_mul_eq_div, le_div_iff₀' hT_pos]
  exact hT_mul

end ScalarHelpers

/-! ### 2. Canonical geometric curvature constants and properties -/

section CurvatureConstants

/-- Upper hinged cosine law curvature constant: `D * curvatureCotangent K_min D` when
`K_min < 0` and `0 < D`, and `1` otherwise. -/
def hingedCosineUpperConst (K_min D : ℝ) : ℝ :=
  if K_min < 0 ∧ 0 < D then D * curvatureCotangent K_min D else 1

/-- Definitional unfolding of `hingedCosineUpperConst`. -/
theorem hingedCosineUpperConst_def (K_min D : ℝ) :
    hingedCosineUpperConst K_min D =
      if K_min < 0 ∧ 0 < D then D * curvatureCotangent K_min D else 1 := by
  rfl

/-- The upper hinged cosine law constant is always at least `1`. -/
theorem one_le_hingedCosineUpperConst (K_min D : ℝ) :
    1 ≤ hingedCosineUpperConst K_min D := by
  rw [hingedCosineUpperConst_def]
  split_ifs with h
  · rcases h with ⟨hK, hD⟩
    have hκ : 0 < Real.sqrt (-K_min) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
    set x : ℝ := Real.sqrt (-K_min) * D
    have hx : 0 < x := mul_pos hκ hD
    rw [curvatureCotangent_of_neg hK,
      show D * (Real.sqrt (-K_min) * (Real.cosh x / Real.sinh x)) =
        x * Real.cosh x / Real.sinh x by dsimp [x]; ring]
    exact (one_le_div (Real.sinh_pos_iff.mpr hx)).mpr (sinh_lt_mul_cosh_of_pos hx).le
  · exact le_rfl

/-- For nonnegative lower curvature bound `0 ≤ K_min`, `hingedCosineUpperConst K_min D = 1`. -/
theorem hingedCosineUpperConst_of_nonneg {K_min : ℝ} (hK : 0 ≤ K_min) (D : ℝ) :
    hingedCosineUpperConst K_min D = 1 := by
  rw [hingedCosineUpperConst_def, ite_eq_right_iff]
  intro h
  exact absurd h.1 hK.not_gt

/-- Monotonicity bound `s * curvatureCotangent (min 0 K_min) s ≤ hingedCosineUpperConst K_min D`
for `0 < s ≤ D`. -/
theorem mul_curvatureCotangent_le_hingedCosineUpperConst {K_min D s : ℝ} (hs : 0 < s)
    (hsD : s ≤ D) :
    s * curvatureCotangent (min 0 K_min) s ≤ hingedCosineUpperConst K_min D := by
  rcases le_or_gt 0 K_min with hK | hK
  · rw [min_eq_left hK, curvatureCotangent_zero_left, mul_inv_cancel₀ hs.ne',
      hingedCosineUpperConst_of_nonneg hK]
  · have hD : 0 < D := hs.trans_le hsD
    rw [min_eq_right hK.le, hingedCosineUpperConst_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hK, hD⟩ h),
      curvatureCotangent_of_neg hK, curvatureCotangent_of_neg hK]
    have hκ : 0 < Real.sqrt (-K_min) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
    have hle := monotoneOn_mul_cosh_div_sinh (mul_pos hκ hs) (mul_pos hκ hD)
      (mul_le_mul_of_nonneg_left hsD hκ.le)
    have h1 : s * (Real.sqrt (-K_min) * (Real.cosh (Real.sqrt (-K_min) * s) /
        Real.sinh (Real.sqrt (-K_min) * s))) =
        Real.sqrt (-K_min) * s * Real.cosh (Real.sqrt (-K_min) * s) /
        Real.sinh (Real.sqrt (-K_min) * s) := by ring
    have h2 : D * (Real.sqrt (-K_min) * (Real.cosh (Real.sqrt (-K_min) * D) /
        Real.sinh (Real.sqrt (-K_min) * D))) =
        Real.sqrt (-K_min) * D * Real.cosh (Real.sqrt (-K_min) * D) /
        Real.sinh (Real.sqrt (-K_min) * D) := by ring
    rw [h1, h2]
    exact hle

/-- Lower hinged cosine law curvature constant: `D * curvatureCotangent K_max D` when
`0 < K_max` and `0 < D`, and `1` otherwise. -/
def hingedCosineLowerConst (K_max D : ℝ) : ℝ :=
  if 0 < K_max ∧ 0 < D then D * curvatureCotangent K_max D else 1

/-- Definitional unfolding of `hingedCosineLowerConst`. -/
theorem hingedCosineLowerConst_def (K_max D : ℝ) :
    hingedCosineLowerConst K_max D =
      if 0 < K_max ∧ 0 < D then D * curvatureCotangent K_max D else 1 := by
  rfl

/-- For `0 < D` inside the positive-curvature comparison radius `D < π / (2√K_max)`,
`hingedCosineLowerConst K_max D` is strictly positive. -/
theorem hingedCosineLowerConst_pos {K_max D : ℝ} (hD : 0 < D)
    (hpi : 0 < K_max → D < Real.pi / (2 * Real.sqrt K_max)) :
    0 < hingedCosineLowerConst K_max D := by
  rw [hingedCosineLowerConst_def]
  split_ifs with h
  · exact mul_pos hD (curvatureCotangent_pos hD hpi)
  · exact zero_lt_one

/-- Inside the positive-curvature comparison radius, `hingedCosineLowerConst K_max D ≤ 1`. -/
theorem hingedCosineLowerConst_le_one {K_max D : ℝ}
    (hpi : 0 < K_max → D < Real.pi / (2 * Real.sqrt K_max)) :
    hingedCosineLowerConst K_max D ≤ 1 := by
  rw [hingedCosineLowerConst_def]
  split_ifs with h
  · rcases h with ⟨hK, hD⟩
    have hκ : 0 < Real.sqrt K_max := Real.sqrt_pos.mpr hK
    set x : ℝ := Real.sqrt K_max * D
    have hx0 : 0 < x := mul_pos hκ hD
    have hxpi : x < Real.pi / 2 := by
      have h1 := (lt_div_iff₀ (mul_pos two_pos hκ)).mp (hpi hK)
      dsimp [x]; linarith
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
    rw [curvatureCotangent_of_pos hK, Real.cot_eq_cos_div_sin,
      show D * (Real.sqrt K_max * (Real.cos x / Real.sin x)) =
        x * Real.cos x / Real.sin x by dsimp [x]; ring]
    exact (div_le_one hsin).mpr (mul_cos_lt_sin_of_mem_Ioo hx0 hxpi).le
  · exact le_rfl

/-- For nonpositive upper curvature bound `K_max ≤ 0`, `hingedCosineLowerConst K_max D = 1`. -/
theorem hingedCosineLowerConst_of_nonpos {K_max : ℝ} (hK : K_max ≤ 0) (D : ℝ) :
    hingedCosineLowerConst K_max D = 1 := by
  rw [hingedCosineLowerConst_def, ite_eq_right_iff]
  intro h
  exact absurd h.1 hK.not_gt

/-- Monotonicity bound `hingedCosineLowerConst K_max D ≤ s * curvatureCotangent (max 0 K_max) s`
for `0 < s ≤ D` within the positive-curvature comparison radius. -/
theorem hingedCosineLowerConst_le_mul_curvatureCotangent {K_max D s : ℝ} (hs : 0 < s)
    (hsD : s ≤ D) (hpi : 0 < K_max → D < Real.pi / (2 * Real.sqrt K_max)) :
    hingedCosineLowerConst K_max D ≤ s * curvatureCotangent (max 0 K_max) s := by
  rcases le_or_gt K_max 0 with hK | hK
  · rw [max_eq_left hK, curvatureCotangent_zero_left, mul_inv_cancel₀ hs.ne',
      hingedCosineLowerConst_of_nonpos hK]
  · have hD : 0 < D := hs.trans_le hsD
    rw [max_eq_right hK.le, hingedCosineLowerConst_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hK, hD⟩ h),
      curvatureCotangent_of_pos hK, curvatureCotangent_of_pos hK, Real.cot_eq_cos_div_sin,
      Real.cot_eq_cos_div_sin]
    have hκ : 0 < Real.sqrt K_max := Real.sqrt_pos.mpr hK
    have hκD : Real.sqrt K_max * D < Real.pi / 2 := by
      have h1 := (lt_div_iff₀ (mul_pos two_pos hκ)).mp (hpi hK)
      linarith
    have hκs : Real.sqrt K_max * s < Real.pi / 2 :=
      (mul_le_mul_of_nonneg_left hsD hκ.le).trans_lt hκD
    have hle := antitoneOn_mul_cos_div_sin ⟨mul_pos hκ hs, hκs⟩ ⟨mul_pos hκ hD, hκD⟩
      (mul_le_mul_of_nonneg_left hsD hκ.le)
    have h1 : D * (Real.sqrt K_max * (Real.cos (Real.sqrt K_max * D) /
        Real.sin (Real.sqrt K_max * D))) =
        Real.sqrt K_max * D * Real.cos (Real.sqrt K_max * D) /
        Real.sin (Real.sqrt K_max * D) := by ring
    have h2 : s * (Real.sqrt K_max * (Real.cos (Real.sqrt K_max * s) /
        Real.sin (Real.sqrt K_max * s))) =
        Real.sqrt K_max * s * Real.cos (Real.sqrt K_max * s) /
        Real.sin (Real.sqrt K_max * s) := by ring
    rw [h1, h2]
    exact hle

/-- Lower logarithm distortion curvature constant: `(curvatureSine K_min D / D - 1) / D ^ 2` when
`K_min < 0` and `0 < D`, and `0` otherwise. -/
def logDistortionLowerConst (K_min D : ℝ) : ℝ :=
  if K_min < 0 ∧ 0 < D then (curvatureSine K_min D / D - 1) / D ^ 2 else 0

/-- Definitional unfolding of `logDistortionLowerConst`. -/
theorem logDistortionLowerConst_def (K_min D : ℝ) :
    logDistortionLowerConst K_min D =
      if K_min < 0 ∧ 0 < D then (curvatureSine K_min D / D - 1) / D ^ 2 else 0 := by
  rfl

/-- The lower logarithm distortion constant is always nonnegative. -/
theorem logDistortionLowerConst_nonneg (K_min D : ℝ) :
    0 ≤ logDistortionLowerConst K_min D := by
  rw [logDistortionLowerConst_def]
  split_ifs with h
  · rcases h with ⟨hK, hD⟩
    have hκ : 0 < Real.sqrt (-K_min) := Real.sqrt_pos.mpr (neg_pos.mpr hK)
    set x : ℝ := Real.sqrt (-K_min) * D
    have hx : 0 < x := mul_pos hκ hD
    have hratio : curvatureSine K_min D / D = Real.sinh x / x := by
      rw [curvatureSine_of_neg hK, div_div]
    rw [hratio]
    exact div_nonneg (sub_nonneg.mpr ((one_le_div hx).mpr (lt_sinh_of_pos hx).le)) (sq_nonneg D)
  · exact le_rfl

/-- Multiplicative factor identity for `logDistortionLowerConst` when `0 < D`. -/
theorem one_add_logDistortionLowerConst_mul_sq {K_min D : ℝ} (hD : 0 < D) :
    1 + logDistortionLowerConst K_min D * D ^ 2 =
      if K_min < 0 then curvatureSine K_min D / D else 1 := by
  rw [logDistortionLowerConst_def]
  split_ifs with h1 h2 h2
  · rw [div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne')]; ring
  · exact absurd h1.1 h2
  · exact absurd ⟨h2, hD⟩ h1
  · ring

/-- Upper logarithm distortion curvature constant: `(D / curvatureSine K_max D - 1) / D ^ 2` when
`0 < K_max` and `0 < D`, and `0` otherwise. -/
def logDistortionUpperConst (K_max D : ℝ) : ℝ :=
  if 0 < K_max ∧ 0 < D then (D / curvatureSine K_max D - 1) / D ^ 2 else 0

/-- Definitional unfolding of `logDistortionUpperConst`. -/
theorem logDistortionUpperConst_def (K_max D : ℝ) :
    logDistortionUpperConst K_max D =
      if 0 < K_max ∧ 0 < D then (D / curvatureSine K_max D - 1) / D ^ 2 else 0 := by
  rfl

/-- Inside the positive-curvature comparison radius, `logDistortionUpperConst K_max D` is
nonnegative. -/
theorem logDistortionUpperConst_nonneg {K_max D : ℝ} (hD : 0 < D)
    (hpi : 0 < K_max → D < Real.pi / (2 * Real.sqrt K_max)) :
    0 ≤ logDistortionUpperConst K_max D := by
  rw [logDistortionUpperConst_def]
  split_ifs with h
  · rcases h with ⟨hK, _⟩
    have hκ : 0 < Real.sqrt K_max := Real.sqrt_pos.mpr hK
    set x : ℝ := Real.sqrt K_max * D
    have hx0 : 0 < x := mul_pos hκ hD
    have hxpi : x < Real.pi / 2 := by
      have h1 := (lt_div_iff₀ (mul_pos two_pos hκ)).mp (hpi hK)
      dsimp [x]; linarith
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
    have hratio : D / curvatureSine K_max D = x / Real.sin x := by
      rw [curvatureSine_of_pos hK, div_div_eq_mul_div, mul_comm]
    rw [hratio]
    exact div_nonneg (sub_nonneg.mpr ((one_le_div hsin).mpr (Real.sin_lt hx0).le)) (sq_nonneg D)
  · exact le_rfl

/-- Multiplicative factor identity for `logDistortionUpperConst` when `0 < D`. -/
theorem one_add_logDistortionUpperConst_mul_sq {K_max D : ℝ} (hD : 0 < D) :
    1 + logDistortionUpperConst K_max D * D ^ 2 =
      if 0 < K_max then D / curvatureSine K_max D else 1 := by
  rw [logDistortionUpperConst_def]
  split_ifs with h1 h2 h2
  · rw [div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne')]; ring
  · exact absurd h1.1 h2
  · exact absurd ⟨h2, hD⟩ h1
  · ring

/-- At zero curvature, `hingedCosineUpperConst 0 D = 1`. -/
@[simp]
theorem hingedCosineUpperConst_zero_left (D : ℝ) : hingedCosineUpperConst 0 D = 1 :=
  hingedCosineUpperConst_of_nonneg le_rfl D

/-- At zero curvature, `hingedCosineLowerConst 0 D = 1`. -/
@[simp]
theorem hingedCosineLowerConst_zero_left (D : ℝ) : hingedCosineLowerConst 0 D = 1 :=
  hingedCosineLowerConst_of_nonpos le_rfl D

/-- At zero curvature, `logDistortionLowerConst 0 D = 0`. -/
@[simp]
theorem logDistortionLowerConst_zero_left (D : ℝ) : logDistortionLowerConst 0 D = 0 := by
  rw [logDistortionLowerConst_def, ite_eq_right_iff]
  intro h; exact absurd h.1 (lt_irrefl 0)

/-- At zero curvature, `logDistortionUpperConst 0 D = 0`. -/
@[simp]
theorem logDistortionUpperConst_zero_left (D : ℝ) : logDistortionUpperConst 0 D = 0 := by
  rw [logDistortionUpperConst_def, ite_eq_right_iff]
  intro h; exact absurd h.1 (lt_irrefl 0)

end CurvatureConstants

/-! ### 3. Local geodesic helpers on convex normal domains -/

section GeodesicCalculus

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
private theorem inner_mgradient_curveVelocity_exp_smul_zero (f : M → ℝ) (b : M)
    (v : TangentSpace I b) :
    inner ℝ (mgradient I f (riemannianExp I M b ((0 : ℝ) • v)))
      (curveVelocity I (fun t : ℝ ↦ riemannianExp I M b (t • v)) 0) =
    inner ℝ (mgradient I f b) v := by
  rw [curveVelocity_riemannianExp_smul_zero b v]
  have htr : ∀ (q : M) (hq : q = b),
      inner ℝ (mgradient I f q) (v : TangentSpace I q) = inner ℝ (mgradient I f b) v := by
    intro q hq; subst hq; rfl
  exact htr (riemannianExp I M b ((0 : ℝ) • v)) (by simp)

private theorem ray_mem_of_convex {X : Set M} {r : ℝ} {p q : M}
    (hUp : IsNormalDomain I M p (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    (hp : p ∈ X) (hq : q ∈ X) (hq_ball : q ∈ Metric.ball p r)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (dist p q)) :
    let v := riemannianLog I M p (Metric.ball 0 r) q
    let u := ‖v‖⁻¹ • v
    riemannianExp I M p (t • u) ∈ X := by
  intro v u
  have hv_norm : ‖v‖ = dist p q := norm_riemannianLog_eq_dist hUp hq_ball
  have hd_pos : 0 < dist p q := ht.1.trans ht.2
  have hs_mem : t / dist p q ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1.le hd_pos.le, (div_le_one hd_pos).mpr ht.2.le⟩
  have htu : t • u = (t / dist p q) • v := by
    dsimp only [u]; rw [hv_norm, smul_smul, div_eq_mul_inv]
  rw [htu]
  exact hconv p hp q hq (t / dist p q) hs_mem

end GeodesicCalculus

/-! ### 4. Hinged Law of Cosines on geodesically convex domains -/

section HingedCosineLaw

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
private theorem hessian_radialPotentialOnNormalBall_zero_of_eq {a q : M} {r : ℝ}
    (hUa : IsNormalDomain I M a (Metric.ball 0 r)) (hqa : q = a) (u : TangentSpace I q) :
    hessian I (radialPotentialOnNormalBall I M 0 a r) q u u = 2 * ‖u‖ ^ 2 := by
  subst hqa
  rw [hessian_radialPotentialOnNormalBall_self hUa u, radialDistancePotentialSecondDeriv_zero_left]

private theorem inner_mgradient_dist_sq_le {a q : M} {r : ℝ}
    (hUa : IsNormalDomain I M a (Metric.ball 0 r)) (hq : q ∈ Metric.ball a r) (hne : q ≠ a)
    (w : TangentSpace I q) :
    (inner ℝ (mgradient I (dist a) q) w) ^ 2 ≤ ‖w‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm (mgradient I (dist a) q) w
  rw [norm_mgradient_dist_eq_one hUa hq hne, one_mul] at h1
  calc (inner ℝ (mgradient I (dist a) q) w) ^ 2
      = |inner ℝ (mgradient I (dist a) q) w| ^ 2 := (sq_abs _).symm
    _ ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2

private theorem hinged_cosine_geodesic_data {X : Set M} {D r : ℝ} (hDr : D < r)
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D)
    {a b c : M} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    let v := riemannianLog I M b (Metric.ball 0 r) c
    let γ : ℝ → M := fun t ↦ riemannianExp I M b (t • v)
    let f : M → ℝ := radialPotentialOnNormalBall I M 0 a r
    (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ X) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball a r) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) (deriv (f ∘ γ) t) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (deriv (f ∘ γ))
      (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ‖curveVelocity I γ t‖ = dist b c) ∧
    (f ∘ γ) 0 = dist a b ^ 2 ∧
    (f ∘ γ) 1 = dist a c ^ 2 ∧
    deriv (f ∘ γ) 0 =
      -2 * inner ℝ (riemannianLog I M b (Metric.ball 0 r) a)
        (riemannianLog I M b (Metric.ball 0 r) c) := by
  have hUa := hU a ha
  have hUb := hU b hb
  have hball : ∀ x ∈ X, ∀ y ∈ X, y ∈ Metric.ball x r := fun x hx y hy ↦ by
    rw [Metric.mem_ball, dist_comm]; exact (hdiam x hx y hy).trans_lt hDr
  set v : TangentSpace I b := riemannianLog I M b (Metric.ball 0 r) c
  have hv_norm : ‖v‖ = dist b c := norm_riemannianLog_eq_dist hUb (hball b hb c hc)
  have hv_ball : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Metric.ball (0 : TangentSpace I b) r := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv_norm]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt ((hdiam b hb c hc).trans_lt hDr)
  let γ : ℝ → M := fun t ↦ riemannianExp I M b (t • v)
  have hγ_X : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ X := fun t ht ↦ hconv b hb c hc t ht
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball a r := fun t ht ↦
    hball a ha (γ t) (hγ_X t ht)
  obtain ⟨h1, h2, hspeed⟩ := hasDerivAt_radialPotential_comp_exp_smul (κ := 0) hUa hUb hv_ball
    hγ_ball
  refine ⟨hγ_X, hγ_ball, fun t ht ↦ (h1 t ht).deriv.symm ▸ h1 t ht, h2,
    fun t ht ↦ (hspeed t ht).trans hv_norm, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, zero_smul, riemannianExp_zero,
      radialPotentialOnNormalBall_eq_radialDistancePotential hUa (hball a ha b hb),
      radialDistancePotential_zero_left]
  · simp only [Function.comp_apply, one_smul, v,
      riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hUb (hball b hb c hc)),
      radialPotentialOnNormalBall_eq_radialDistancePotential hUa (hball a ha c hc),
      radialDistancePotential_zero_left]
  · rw [(h1 0 (left_mem_Icc.mpr zero_le_one)).deriv, inner_mgradient_curveVelocity_exp_smul_zero,
      mgradient_radialPotentialOnNormalBall_zero_eq_neg_two_smul hUa hUb (hball a ha b hb),
      real_inner_smul_left]

/-- **Upper Hinged Law of Cosines.** On a geodesically convex set `X` of diameter at most `D < r`
covered by normal balls of radius `r` where all sectional curvatures are bounded below by `K_min`,
every geodesic triangle `a, b, c ∈ X` hinged at `b` satisfies
`dist a c ^ 2 ≤ hingedCosineUpperConst K_min D * dist b c ^ 2 + dist a b ^ 2 -`
`2 * ⟪log_b a, log_b c⟫`. -/
theorem hinged_cosine_law_le {X : Set M} {D r K_min : ℝ} (hDr : D < r)
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D)
    (hK : ∀ x ∈ X, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      K_min ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    {a b c : M} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    dist a c ^ 2 ≤
      hingedCosineUpperConst K_min D * dist b c ^ 2 + dist a b ^ 2 -
        2 * inner ℝ (riemannianLog I M b (Metric.ball 0 r) a)
          (riemannianLog I M b (Metric.ball 0 r) c) := by
  have hUa := hU a ha
  obtain ⟨hγ_X, hγ_ball, h1, h2, hspeed, hg0, hg1, hg'0⟩ :=
    hinged_cosine_geodesic_data hDr hU hconv hdiam ha hb hc
  set v := riemannianLog I M b (Metric.ball 0 r) c
  let γ : ℝ → M := fun t ↦ riemannianExp I M b (t • v)
  let f : M → ℝ := radialPotentialOnNormalBall I M 0 a r
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t) ≤
        2 * hingedCosineUpperConst K_min D * dist b c ^ 2 := by
    intro t ht
    set q : M := γ t
    set w : TangentSpace I q := curveVelocity I γ t
    have hq_X : q ∈ X := hγ_X t ht
    have hq_ball : q ∈ Metric.ball a r := hγ_ball t ht
    have hw_norm : ‖w‖ = dist b c := hspeed t ht
    rcases eq_or_ne q a with hqa | hne
    · rw [show hessian I f q w w = 2 * ‖w‖ ^ 2 from
        hessian_radialPotentialOnNormalBall_zero_of_eq hUa hqa w, hw_norm]
      nlinarith [one_le_hingedCosineUpperConst K_min D, sq_nonneg (dist b c)]
    · have hd_pos : 0 < dist a q := dist_pos.mpr hne.symm
      have hK_ray : let v₀ := riemannianLog I M a (Metric.ball 0 r) q
          let u₀ := ‖v₀‖⁻¹ • v₀
          ∀ τ ∈ Ioo (0 : ℝ) (dist a q),
            ∀ z : TangentSpace I (riemannianExp I M a (τ • u₀)),
              LinearIndependent ℝ
                ![z, curveVelocity I (fun s : ℝ ↦ riemannianExp I M a (s • u₀)) τ] →
              min 0 K_min ≤ (leviCivitaConnection I M).sectionalCurvature
                (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M a (τ • u₀)) z
                (curveVelocity I (fun s : ℝ ↦ riemannianExp I M a (s • u₀)) τ) :=
        fun _ hτ _ hli ↦
          (min_le_right 0 K_min).trans
            (hK _ (ray_mem_of_convex hUa hconv ha hq_X hq_ball hτ) _ _ hli)
      have hupper := hessian_dist_le_curvatureCotangent_sub_sq hUa hq_ball hne (min_le_left 0 K_min)
        hK_ray w
      have hcs := inner_mgradient_dist_sq_le hUa hq_ball hne w
      have hC1_ge := one_le_hingedCosineUpperConst K_min D
      have hcot_le :=
        mul_curvatureCotangent_le_hingedCosineUpperConst (K_min := K_min) hd_pos (hdiam a ha q hq_X)
      have hmul1 : 2 * dist a q * hessian I (dist a) q w w ≤
          2 * (dist a q * curvatureCotangent (min 0 K_min) (dist a q)) *
            (‖w‖ ^ 2 - (inner ℝ (mgradient I (dist a) q) w) ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hupper (by positivity : (0 : ℝ) ≤ 2 * dist a q)]
      rw [show hessian I f q w w = 2 * (inner ℝ (mgradient I (dist a) q) w) ^ 2 +
          2 * dist a q * hessian I (dist a) q w w from
        hessian_radialPotentialOnNormalBall_zero_of_ne hUa hq_ball hne w, ← hw_norm]
      nlinarith [sq_nonneg (inner ℝ (mgradient I (dist a) q) w)]
  have htaylor := le_of_secondDeriv_le_const h1 h2 hbound
  linarith [htaylor, hg0, hg1, hg'0]

/-- **Lower Hinged Law of Cosines.** On a geodesically convex set `X` of diameter at most `D < r`
covered by normal balls of radius `r` where all sectional curvatures are bounded above by `K_max`
and `0 < K_max → D < π / (2√K_max)`, every geodesic triangle `a, b, c ∈ X` hinged at `b` satisfies
`hingedCosineLowerConst K_max D * dist b c ^ 2 + dist a b ^ 2 -`
`2 * ⟪log_b a, log_b c⟫ ≤ dist a c ^ 2`. -/
theorem hinged_cosine_law_ge {X : Set M} {D r K_max : ℝ} (hDr : D < r)
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D)
    (hK : ∀ x ∈ X, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ K_max)
    (hpi : 0 < K_max → D < Real.pi / (2 * Real.sqrt K_max))
    {a b c : M} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    hingedCosineLowerConst K_max D * dist b c ^ 2 + dist a b ^ 2 -
        2 * inner ℝ (riemannianLog I M b (Metric.ball 0 r) a)
          (riemannianLog I M b (Metric.ball 0 r) c) ≤
      dist a c ^ 2 := by
  have hUa := hU a ha
  obtain ⟨hγ_X, hγ_ball, h1, h2, hspeed, hg0, hg1, hg'0⟩ :=
    hinged_cosine_geodesic_data hDr hU hconv hdiam ha hb hc
  set v := riemannianLog I M b (Metric.ball 0 r) c
  let γ : ℝ → M := fun t ↦ riemannianExp I M b (t • v)
  let f : M → ℝ := radialPotentialOnNormalBall I M 0 a r
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * hingedCosineLowerConst K_max D * dist b c ^ 2 ≤
        hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t) := by
    intro t ht
    set q : M := γ t
    set w : TangentSpace I q := curveVelocity I γ t
    have hq_X : q ∈ X := hγ_X t ht
    have hq_ball : q ∈ Metric.ball a r := hγ_ball t ht
    have hw_norm : ‖w‖ = dist b c := hspeed t ht
    rcases eq_or_ne q a with hqa | hne
    · rw [show hessian I f q w w = 2 * ‖w‖ ^ 2 from
        hessian_radialPotentialOnNormalBall_zero_of_eq hUa hqa w, hw_norm]
      nlinarith [hingedCosineLowerConst_le_one hpi, sq_nonneg (dist b c)]
    · have hd_pos : 0 < dist a q := dist_pos.mpr hne.symm
      have hd_le : dist a q ≤ D := hdiam a ha q hq_X
      have hdom_max : 0 < max 0 K_max → dist a q < Real.pi / Real.sqrt (max 0 K_max) := fun hm ↦ by
        have hKpos : 0 < K_max := by
          by_contra hle; push Not at hle; rw [max_eq_left hle] at hm; exact lt_irrefl _ hm
        rw [max_eq_right hKpos.le]
        refine (hd_le.trans_lt (hpi hKpos)).trans ?_
        rw [mul_comm, ← div_div]
        exact half_lt_self (div_pos Real.pi_pos (Real.sqrt_pos.mpr hKpos))
      have hK_ray : let v₀ := riemannianLog I M a (Metric.ball 0 r) q
          let u₀ := ‖v₀‖⁻¹ • v₀
          ∀ τ ∈ Ioo (0 : ℝ) (dist a q),
            ∀ z : TangentSpace I (riemannianExp I M a (τ • u₀)),
              LinearIndependent ℝ
                ![z, curveVelocity I (fun s : ℝ ↦ riemannianExp I M a (s • u₀)) τ] →
              (leviCivitaConnection I M).sectionalCurvature
                (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M a (τ • u₀)) z
                (curveVelocity I (fun s : ℝ ↦ riemannianExp I M a (s • u₀)) τ) ≤
                max 0 K_max :=
        fun _ hτ _ hli ↦
          (hK _ (ray_mem_of_convex hUa hconv ha hq_X hq_ball hτ) _ _ hli).trans
            (le_max_right 0 K_max)
      have hlower := hessian_dist_ge_curvatureCotangent_sub_sq hUa hq_ball hne hdom_max hK_ray w
      have hcs := inner_mgradient_dist_sq_le hUa hq_ball hne w
      have hC2_le := hingedCosineLowerConst_le_one hpi
      have hcot_ge := hingedCosineLowerConst_le_mul_curvatureCotangent hd_pos hd_le hpi
      have hmul1 : 2 * (dist a q * curvatureCotangent (max 0 K_max) (dist a q)) *
            (‖w‖ ^ 2 - (inner ℝ (mgradient I (dist a) q) w) ^ 2) ≤
          2 * dist a q * hessian I (dist a) q w w := by
        linarith [mul_le_mul_of_nonneg_left hlower (by positivity : (0 : ℝ) ≤ 2 * dist a q)]
      rw [show hessian I f q w w = 2 * (inner ℝ (mgradient I (dist a) q) w) ^ 2 +
          2 * dist a q * hessian I (dist a) q w w from
        hessian_radialPotentialOnNormalBall_zero_of_ne hUa hq_ball hne w, ← hw_norm]
      nlinarith [sq_nonneg (inner ℝ (mgradient I (dist a) q) w)]
  have htaylor := ge_of_const_le_secondDeriv h1 h2 hbound
  linarith [htaylor, hg0, hg1, hg'0]

end HingedCosineLaw

/-! ### 5. Riemannian logarithm distortion bounds -/

section LogDistortion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem mem_ball_of_diam_lt {X : Set M} {D r : ℝ} (hDr : D < r)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) (p : M) (hp : p ∈ X) (q : M) (hq : q ∈ X) :
    q ∈ Metric.ball p r := by
  rw [Metric.mem_ball, dist_comm]
  exact (hdiam p hp q hq).trans_lt hDr

private theorem norm_riemannianLog_of_diam_lt {X : Set M} {D r : ℝ} (hDr : D < r)
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D) {x y : M} (hx : x ∈ X) (hy : y ∈ X) :
    ‖riemannianLog I M x (Metric.ball 0 r) y‖ = dist x y :=
  norm_riemannianLog_eq_dist (hU x hx) (mem_ball_of_diam_lt hDr hdiam x hx y hy)

private theorem logDistortion_geodesic_data {X : Set M} {D r κ_param : ℝ} (hDr : D < r)
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D)
    {x y z : M} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hyx : y ≠ x) (hzx : z ≠ x) :
    let vy := riemannianLog I M x (Metric.ball 0 r) y
    let vz := riemannianLog I M x (Metric.ball 0 r) z
    let a := dist x y
    let b := dist x z
    let uz := b⁻¹ • vz
    let σ : ℝ → M := fun s ↦ riemannianExp I M x (s • uz)
    let f : M → ℝ := radialPotentialOnNormalBall I M κ_param y r
    let cosθ := inner ℝ vy vz / (a * b)
    (∀ s ∈ Icc 0 b, σ s ∈ X) ∧
    (∀ s ∈ Icc 0 b, σ s ∈ Metric.ball y r) ∧
    (∀ s ∈ Icc 0 b, HasDerivAt (f ∘ σ) (deriv (f ∘ σ) s) s) ∧
    (∀ s ∈ Icc 0 b, HasDerivAt (deriv (f ∘ σ))
      (hessian I f (σ s) (curveVelocity I σ s) (curveVelocity I σ s)) s) ∧
    (∀ s ∈ Icc 0 b, ‖curveVelocity I σ s‖ = 1) ∧
    σ b = z ∧
    cosθ ≤ 1 ∧
    (a - b) ^ 2 + 2 * a * b * (1 - cosθ) = ‖vy - vz‖ ^ 2 ∧
    (f ∘ σ) 0 = radialDistancePotential κ_param a ∧
    deriv (f ∘ σ) 0 = -radialDistancePotentialDeriv κ_param a * cosθ := by
  have hUx := hU x hx
  have hUy := hU y hy
  set vy := riemannianLog I M x (Metric.ball 0 r) y
  set vz := riemannianLog I M x (Metric.ball 0 r) z
  set a := dist x y
  set b := dist x z
  have ha_pos : 0 < a := dist_pos.mpr hyx.symm
  have hb_pos : 0 < b := dist_pos.mpr hzx.symm
  have hvy_norm : ‖vy‖ = a := norm_riemannianLog_of_diam_lt hDr hU hdiam hx hy
  have hvz_norm : ‖vz‖ = b := norm_riemannianLog_of_diam_lt hDr hU hdiam hx hz
  have hball := mem_ball_of_diam_lt hDr hdiam
  set uz : TangentSpace I x := b⁻¹ • vz
  have huz_norm : ‖uz‖ = 1 := by
    dsimp only [uz]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb_pos, hvz_norm,
      inv_mul_cancel₀ hb_pos.ne']
  have huv_ball : ∀ s ∈ Icc 0 b, s • uz ∈ Metric.ball (0 : TangentSpace I x) r := fun s hs ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, huz_norm, mul_one]
    exact (hs.2.trans (hdiam x hx z hz)).trans_lt hDr
  let σ : ℝ → M := fun s ↦ riemannianExp I M x (s • uz)
  have hσ_X : ∀ s ∈ Icc 0 b, σ s ∈ X := fun s hs ↦ by
    have hsu : s • uz = (s / b) • vz := by dsimp only [uz]; rw [smul_smul, div_eq_mul_inv]
    dsimp only [σ]; rw [hsu]
    exact hconv x hx z hz (s / b) ⟨div_nonneg hs.1 hb_pos.le, (div_le_one hb_pos).mpr hs.2⟩
  have hσ_ball : ∀ s ∈ Icc 0 b, σ s ∈ Metric.ball y r := fun s hs ↦ hball y hy (σ s) (hσ_X s hs)
  obtain ⟨hf1, hf2, hspeed⟩ := hasDerivAt_radialPotential_comp_exp_smul (κ := κ_param) hUy hUx
    huv_ball hσ_ball
  set cosθ : ℝ := inner ℝ vy vz / (a * b)
  refine ⟨hσ_X, hσ_ball, fun s hs ↦ (hf1 s hs).deriv.symm ▸ hf1 s hs, hf2,
    fun s hs ↦ (hspeed s hs).trans huz_norm, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [σ, uz]
    rw [smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul,
      riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hUx (hball x hx z hz))]
  · rw [div_le_one (mul_pos ha_pos hb_pos)]
    calc inner ℝ vy vz ≤ |inner ℝ vy vz| := le_abs_self _
      _ ≤ ‖vy‖ * ‖vz‖ := abs_real_inner_le_norm vy vz
      _ = a * b := by rw [hvy_norm, hvz_norm]
  · rw [norm_sub_sq_real, hvy_norm, hvz_norm]
    have hcos_mul : a * b * cosθ = inner ℝ vy vz := by
      dsimp only [cosθ]; field_simp [ha_pos.ne', hb_pos.ne']
    linarith
  · simp only [Function.comp_apply, zero_smul, riemannianExp_zero,
      radialPotentialOnNormalBall_eq_radialDistancePotential hUy (hball y hy x hx), dist_comm y x]
    rfl
  · rw [(hf1 0 (left_mem_Icc.mpr hb_pos.le)).deriv, inner_mgradient_curveVelocity_exp_smul_zero,
      mgradient_radialPotentialOnNormalBall_eq_smul_riemannianLog hUy hUx (hball y hy x hx)
        hyx.symm,
      dist_comm y x]
    simp only [real_inner_smul_left, uz, real_inner_smul_right, vy, vz, a, b]
    field_simp [ha_pos.ne', hb_pos.ne']

/-- **Lower Riemannian Logarithm Distortion Bound.** On a geodesically convex set `X` of diameter
at most `D < r` covered by normal balls of radius `r` where all sectional curvatures are bounded
below by `K_min`, for every `x, y, z ∈ X`,
`(1 + logDistortionLowerConst K_min D * D ^ 2)⁻¹ * dist y z ≤ ‖log_x y - log_x z‖`. -/
theorem dist_le_one_add_logDistortionLowerConst_mul_norm_sub_riemannianLog
    {X : Set M} {D r K_min : ℝ} (hDr : D < r)
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D)
    (hK : ∀ x ∈ X, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      K_min ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    {x y z : M} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) :
    (1 + logDistortionLowerConst K_min D * D ^ 2)⁻¹ * dist y z ≤
      ‖riemannianLog I M x (Metric.ball 0 r) y - riemannianLog I M x (Metric.ball 0 r) z‖ := by
  rcases eq_or_ne y z with rfl | hyz
  · simp
  have hD : 0 < D := (dist_pos.mpr hyz).trans_le (hdiam y hy z hz)
  have hUx := hU x hx
  have hUy := hU y hy
  have hball := mem_ball_of_diam_lt hDr hdiam
  set vy := riemannianLog I M x (Metric.ball 0 r) y
  set vz := riemannianLog I M x (Metric.ball 0 r) z
  have hvy_norm : ‖vy‖ = dist x y := norm_riemannianLog_eq_dist hUx (hball x hx y hy)
  have hvz_norm : ‖vz‖ = dist x z := norm_riemannianLog_eq_dist hUx (hball x hx z hz)
  rw [one_add_logDistortionLowerConst_mul_sq hD]
  rcases le_or_gt 0 K_min with hK0 | hKneg
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hK0.not_gt), inv_one, one_mul]
    have hcos := hinged_cosine_law_le hDr hU hconv hdiam hK hy hx hz
    rw [hingedCosineUpperConst_of_nonneg hK0, one_mul, dist_comm y x] at hcos
    have hsub_sq : ‖vy - vz‖ ^ 2 = dist x y ^ 2 + dist x z ^ 2 - 2 * inner ℝ vy vz := by
      rw [norm_sub_sq_real, hvy_norm, hvz_norm]; ring
    nlinarith [dist_nonneg (x := y) (y := z), norm_nonneg (vy - vz)]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hKneg h)]
    set κ : ℝ := Real.sqrt (-K_min)
    have hκ : 0 < κ := Real.sqrt_pos.mpr (neg_pos.mpr hKneg)
    have hκD : 0 < κ * D := mul_pos hκ hD
    have hS_eq : curvatureSine K_min D / D = Real.sinh (κ * D) / (κ * D) := by
      rw [curvatureSine_of_neg hKneg, div_div]
    have hS_ge1 : 1 ≤ curvatureSine K_min D / D := by
      rw [hS_eq]; exact (one_le_div hκD).mpr (lt_sinh_of_pos hκD).le
    rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hS_ge1)]
    rcases eq_or_ne y x with rfl | hyx
    · rw [show vy = 0 from hUx.riemannianLog_self, zero_sub, norm_neg, hvz_norm]
      exact le_mul_of_one_le_left dist_nonneg hS_ge1
    rcases eq_or_ne z x with rfl | hzx
    · rw [show vz = 0 from hUx.riemannianLog_self, sub_zero, hvy_norm, dist_comm]
      exact le_mul_of_one_le_left dist_nonneg hS_ge1
    set a := dist x y
    set b := dist x z
    have ha_pos : 0 < a := dist_pos.mpr hyx.symm
    have hb_pos : 0 < b := dist_pos.mpr hzx.symm
    set uz := b⁻¹ • vz
    let σ : ℝ → M := fun s ↦ riemannianExp I M x (s • uz)
    let f : M → ℝ := radialPotentialOnNormalBall I M K_min y r
    set cosθ : ℝ := inner ℝ vy vz / (a * b)
    obtain ⟨hσ_X, hσ_ball, hf1, hf2, hspeed, hσb, hcosθ_le, hchord_sq, hf0, hf'0⟩ :=
      logDistortion_geodesic_data (κ_param := K_min) hDr hU hconv hdiam hx hy hz hyx hzx
    let h₀ : ℝ → ℝ := fun s ↦
      Real.cosh (κ * a) * Real.cosh (κ * s) - Real.sinh (κ * a) * Real.sinh (κ * s) * cosθ
    let h₀' : ℝ → ℝ := fun s ↦
      κ * Real.cosh (κ * a) * Real.sinh (κ * s) - κ * Real.sinh (κ * a) * Real.cosh (κ * s) * cosθ
    have hh₀1 : ∀ s : ℝ, HasDerivAt h₀ (h₀' s) s := fun s ↦
      ((((hasDerivAt_id' s).const_mul κ).cosh.const_mul (Real.cosh (κ * a))).sub
        ((((hasDerivAt_id' s).const_mul κ).sinh.const_mul (Real.sinh (κ * a))).mul_const
          cosθ)).congr_deriv (by dsimp only [h₀']; ring)
    have hh₀2 : ∀ s : ℝ, HasDerivAt h₀' (κ ^ 2 * h₀ s) s := fun s ↦
      ((((hasDerivAt_id' s).const_mul κ).sinh.const_mul (κ * Real.cosh (κ * a))).sub
        ((((hasDerivAt_id' s).const_mul κ).cosh.const_mul (κ * Real.sinh (κ * a))).mul_const
          cosθ)).congr_deriv (by dsimp only [h₀]; ring)
    have hw0 : (f ∘ σ) 0 - h₀ 0 = 0 := by
      rw [hf0, radialDistancePotential_of_neg hKneg]
      simp [h₀, κ, a]
    have hw'0 : deriv (f ∘ σ) 0 - h₀' 0 = 0 := by
      rw [hf'0, radialDistancePotentialDeriv_of_neg hKneg]
      simp [h₀', κ, a, b, vy, vz, cosθ]
    have hode : ∀ s ∈ Icc 0 b,
        (hessian I f (σ s) (curveVelocity I σ s) (curveVelocity I σ s) - κ ^ 2 * h₀ s) ≤
          κ ^ 2 * ((f ∘ σ) s - h₀ s) := fun s hs ↦ by
      have hK_ray : let v₀ := riemannianLog I M y (Metric.ball 0 r) (σ s)
          let u₀ := ‖v₀‖⁻¹ • v₀
          ∀ τ ∈ Ioo (0 : ℝ) (dist y (σ s)),
            ∀ q : TangentSpace I (riemannianExp I M y (τ • u₀)),
              LinearIndependent ℝ
                ![q, curveVelocity I (fun t : ℝ ↦ riemannianExp I M y (t • u₀)) τ] →
              K_min ≤ (leviCivitaConnection I M).sectionalCurvature
                (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M y (τ • u₀)) q
                (curveVelocity I (fun t : ℝ ↦ riemannianExp I M y (t • u₀)) τ) :=
        fun _ hτ _ hli ↦
          hK _ (ray_mem_of_convex hUy hconv hy (hσ_X s hs) (hσ_ball s hs) hτ) _ _ hli
      have hhess := hessian_radialPotentialOnNormalBall_le hUy hKneg.le (hσ_ball s hs) hK_ray
        (curveVelocity I σ s)
      rw [hspeed s hs, one_pow, mul_one, radialDistancePotentialSecondDeriv_of_neg hKneg] at hhess
      have hsq : Real.sqrt (-K_min) = κ := rfl
      have hK_eq : -K_min = κ ^ 2 := (Real.sq_sqrt (neg_nonneg.mpr hKneg.le)).symm
      rw [hsq] at hhess
      have hhess' : hessian I f (σ s) (curveVelocity I σ s) (curveVelocity I σ s) ≤
          κ ^ 2 * Real.cosh (κ * dist y (σ s)) := by
        simpa only [f, σ, uz, b, vy, vz, hK_eq] using hhess
      have hfs : (f ∘ σ) s = Real.cosh (κ * dist y (σ s)) := by
        change radialPotentialOnNormalBall I M K_min y r (σ s) = Real.cosh (κ * dist y (σ s))
        rw [radialPotentialOnNormalBall_eq_radialDistancePotential hUy (hσ_ball s hs),
          radialDistancePotential_of_neg hKneg, hsq]
      rw [hfs]
      linarith
    have hwb : (f ∘ σ) b - h₀ b ≤ 0 := nonpos_of_secondDeriv_le_sq_mul
      (w := fun s ↦ (f ∘ σ) s - h₀ s) (κ := κ) hb_pos.le
      (fun s hs ↦ (hf1 s hs).sub (hh₀1 s)) (fun s hs ↦ (hf2 s hs).sub (hh₀2 s)) hw0 hw'0 hode
    have hcosh_le : Real.cosh (κ * dist y z) ≤
        Real.cosh (κ * a) * Real.cosh (κ * b) - Real.sinh (κ * a) * Real.sinh (κ * b) * cosθ := by
      have hfb : (f ∘ σ) b = Real.cosh (κ * dist y z) := by
        change radialPotentialOnNormalBall I M K_min y r (σ b) = Real.cosh (κ * dist y z)
        rw [show σ b = z from hσb,
          radialPotentialOnNormalBall_eq_radialDistancePotential hUy (hball y hy z hz),
          radialDistancePotential_of_neg hKneg]
      dsimp only [h₀] at hwb; linarith
    rw [hS_eq]
    exact hyperbolic_cosine_to_chord hκ hD ha_pos hb_pos dist_nonneg (norm_nonneg _)
      (hdiam x hx y hy) (hdiam x hx z hz) hcosθ_le hchord_sq hcosh_le

/-- **Upper Riemannian Logarithm Distortion Bound.** On a geodesically convex set `X` of diameter
at most `D < r` covered by normal balls of radius `r` where all sectional curvatures are bounded
above by `K_max` and `0 < K_max → D < π / (2√K_max)`, for every `x, y, z ∈ X`,
`‖log_x y - log_x z‖ ≤ (1 + logDistortionUpperConst K_max D * D ^ 2) * dist y z`. -/
theorem norm_sub_riemannianLog_le_one_add_logDistortionUpperConst_mul_dist
    {X : Set M} {D r K_max : ℝ} (hDr : D < r)
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D)
    (hK : ∀ x ∈ X, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ K_max)
    (hpi : 0 < K_max → D < Real.pi / (2 * Real.sqrt K_max))
    {x y z : M} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) :
    ‖riemannianLog I M x (Metric.ball 0 r) y - riemannianLog I M x (Metric.ball 0 r) z‖ ≤
      (1 + logDistortionUpperConst K_max D * D ^ 2) * dist y z := by
  rcases eq_or_ne y z with rfl | hyz
  · simp
  have hD : 0 < D := (dist_pos.mpr hyz).trans_le (hdiam y hy z hz)
  have hUx := hU x hx
  have hUy := hU y hy
  have hball := mem_ball_of_diam_lt hDr hdiam
  set vy := riemannianLog I M x (Metric.ball 0 r) y
  set vz := riemannianLog I M x (Metric.ball 0 r) z
  have hvy_norm : ‖vy‖ = dist x y := norm_riemannianLog_eq_dist hUx (hball x hx y hy)
  have hvz_norm : ‖vz‖ = dist x z := norm_riemannianLog_eq_dist hUx (hball x hx z hz)
  rw [one_add_logDistortionUpperConst_mul_sq hD]
  rcases le_or_gt K_max 0 with hK0 | hKpos
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hK0.not_gt), one_mul]
    have hcos := hinged_cosine_law_ge hDr hU hconv hdiam hK hpi hy hx hz
    rw [hingedCosineLowerConst_of_nonpos hK0, one_mul, dist_comm y x] at hcos
    have hsub_sq : ‖vy - vz‖ ^ 2 = dist x y ^ 2 + dist x z ^ 2 - 2 * inner ℝ vy vz := by
      rw [norm_sub_sq_real, hvy_norm, hvz_norm]; ring
    nlinarith [dist_nonneg (x := y) (y := z), norm_nonneg (vy - vz)]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hKpos h)]
    set κ : ℝ := Real.sqrt K_max
    have hκ : 0 < κ := Real.sqrt_pos.mpr hKpos
    have hκD_pos : 0 < κ * D := mul_pos hκ hD
    have hκD_lt : κ * D < Real.pi / 2 := by
      linarith [(lt_div_iff₀ (mul_pos two_pos hκ)).mp (hpi hKpos)]
    have hsinD_pos : 0 < Real.sin (κ * D) :=
      Real.sin_pos_of_pos_of_lt_pi hκD_pos (by linarith [Real.pi_pos])
    have hR_eq : D / curvatureSine K_max D = κ * D / Real.sin (κ * D) := by
      rw [curvatureSine_of_pos hKpos, div_div_eq_mul_div, mul_comm]
    have hR_ge1 : 1 ≤ D / curvatureSine K_max D := by
      rw [hR_eq]; exact (one_le_div hsinD_pos).mpr (Real.sin_lt hκD_pos).le
    rcases eq_or_ne y x with rfl | hyx
    · rw [show vy = 0 from hUx.riemannianLog_self, zero_sub, norm_neg, hvz_norm]
      exact le_mul_of_one_le_left dist_nonneg hR_ge1
    rcases eq_or_ne z x with rfl | hzx
    · rw [show vz = 0 from hUx.riemannianLog_self, sub_zero, hvy_norm, dist_comm]
      exact le_mul_of_one_le_left dist_nonneg hR_ge1
    set a := dist x y
    set b := dist x z
    have ha_pos : 0 < a := dist_pos.mpr hyx.symm
    have hb_pos : 0 < b := dist_pos.mpr hzx.symm
    set uz := b⁻¹ • vz
    let σ : ℝ → M := fun s ↦ riemannianExp I M x (s • uz)
    let f : M → ℝ := radialPotentialOnNormalBall I M K_max y r
    set cosθ : ℝ := inner ℝ vy vz / (a * b)
    obtain ⟨hσ_X, hσ_ball, hf1, hf2, hspeed, hσb, hcosθ_le, hchord_sq, hf0, hf'0⟩ :=
      logDistortion_geodesic_data (κ_param := K_max) hDr hU hconv hdiam hx hy hz hyx hzx
    let h₀ : ℝ → ℝ := fun s ↦
      1 - (Real.cos (κ * a) * Real.cos (κ * s) + Real.sin (κ * a) * Real.sin (κ * s) * cosθ)
    let h₀' : ℝ → ℝ := fun s ↦
      κ * Real.cos (κ * a) * Real.sin (κ * s) - κ * Real.sin (κ * a) * Real.cos (κ * s) * cosθ
    have hh₀1 : ∀ s : ℝ, HasDerivAt h₀ (h₀' s) s := fun s ↦
      ((hasDerivAt_const s (1 : ℝ)).sub
        ((((hasDerivAt_id' s).const_mul κ).cos.const_mul (Real.cos (κ * a))).add
          ((((hasDerivAt_id' s).const_mul κ).sin.const_mul (Real.sin (κ * a))).mul_const
            cosθ))).congr_deriv (by dsimp only [h₀']; ring)
    have hh₀2 : ∀ s : ℝ, HasDerivAt h₀' (κ ^ 2 * (1 - h₀ s)) s := fun s ↦
      ((((hasDerivAt_id' s).const_mul κ).sin.const_mul (κ * Real.cos (κ * a))).sub
        ((((hasDerivAt_id' s).const_mul κ).cos.const_mul (κ * Real.sin (κ * a))).mul_const
          cosθ)).congr_deriv (by dsimp only [h₀]; ring)
    have hw0 : (f ∘ σ) 0 - h₀ 0 = 0 := by
      rw [hf0, radialDistancePotential_of_pos hKpos]
      simp [h₀, κ, a]
    have hw'0 : deriv (f ∘ σ) 0 - h₀' 0 = 0 := by
      rw [hf'0, radialDistancePotentialDeriv_of_pos hKpos]
      simp [h₀', κ, a, b, vy, vz, cosθ]
    have hode : ∀ s ∈ Icc 0 b,
        0 ≤ (hessian I f (σ s) (curveVelocity I σ s) (curveVelocity I σ s) -
          κ ^ 2 * (1 - h₀ s)) + κ ^ 2 * ((f ∘ σ) s - h₀ s) := fun s hs ↦ by
      have hK_ray : let v₀ := riemannianLog I M y (Metric.ball 0 r) (σ s)
          let u₀ := ‖v₀‖⁻¹ • v₀
          ∀ τ ∈ Ioo (0 : ℝ) (dist y (σ s)),
            ∀ q : TangentSpace I (riemannianExp I M y (τ • u₀)),
              LinearIndependent ℝ
                ![q, curveVelocity I (fun t : ℝ ↦ riemannianExp I M y (t • u₀)) τ] →
              (leviCivitaConnection I M).sectionalCurvature
                (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M y (τ • u₀)) q
                (curveVelocity I (fun t : ℝ ↦ riemannianExp I M y (t • u₀)) τ) ≤ K_max :=
        fun _ hτ _ hli ↦
          hK _ (ray_mem_of_convex hUy hconv hy (hσ_X s hs) (hσ_ball s hs) hτ) _ _ hli
      have hdom_s : 0 < K_max → dist y (σ s) < Real.pi / (2 * Real.sqrt K_max) := fun hKp ↦
        (hdiam y hy (σ s) (hσ_X s hs)).trans_lt (hpi hKp)
      have hhess := hessian_radialPotentialOnNormalBall_ge_of_ray hUy (hσ_ball s hs) hdom_s hK_ray
        (curveVelocity I σ s)
      rw [hspeed s hs, one_pow, mul_one, radialDistancePotentialSecondDeriv_of_pos hKpos] at hhess
      have hsq : Real.sqrt K_max = κ := rfl
      have hK_eq : K_max = κ ^ 2 := (Real.sq_sqrt hKpos.le).symm
      rw [hsq] at hhess
      have hhess' : κ ^ 2 * Real.cos (κ * dist y (σ s)) ≤
          hessian I f (σ s) (curveVelocity I σ s) (curveVelocity I σ s) := by
        calc κ ^ 2 * Real.cos (κ * dist y (σ s))
            = K_max * Real.cos (κ * dist y (σ s)) := by rw [← hK_eq]
          _ ≤ hessian I f (σ s) (curveVelocity I σ s) (curveVelocity I σ s) := hhess
      have hfs : (f ∘ σ) s = 1 - Real.cos (κ * dist y (σ s)) := by
        change radialPotentialOnNormalBall I M K_max y r (σ s) = 1 - Real.cos (κ * dist y (σ s))
        rw [radialPotentialOnNormalBall_eq_radialDistancePotential hUy (hσ_ball s hs),
          radialDistancePotential_of_pos hKpos, hsq]
      rw [hfs]
      linarith
    have hκb_lt : κ * b < Real.pi := by
      linarith [mul_le_mul_of_nonneg_left (hdiam x hx z hz) hκ.le, hκD_lt, Real.pi_pos]
    have hwb : 0 ≤ (f ∘ σ) b - h₀ b := nonneg_of_neg_sq_mul_le_secondDeriv
      (w := fun s ↦ (f ∘ σ) s - h₀ s) hκ hb_pos.le hκb_lt
      (fun s hs ↦ (hf1 s hs).sub (hh₀1 s)) (fun s hs ↦ (hf2 s hs).sub (hh₀2 s)) hw0 hw'0 hode
    have hcos_le : Real.cos (κ * dist y z) ≤
        Real.cos (κ * a) * Real.cos (κ * b) + Real.sin (κ * a) * Real.sin (κ * b) * cosθ := by
      have hfb : (f ∘ σ) b = 1 - Real.cos (κ * dist y z) := by
        change radialPotentialOnNormalBall I M K_max y r (σ b) = 1 - Real.cos (κ * dist y z)
        rw [show σ b = z from hσb,
          radialPotentialOnNormalBall_eq_radialDistancePotential hUy (hball y hy z hz),
          radialDistancePotential_of_pos hKpos]
      dsimp only [h₀] at hwb; linarith
    rw [hR_eq]
    exact spherical_cosine_to_chord hκ hD hκD_lt ha_pos hb_pos dist_nonneg (norm_nonneg _)
      (hdiam x hx y hy) (hdiam x hx z hz) (hdiam y hy z hz) hcosθ_le hchord_sq hcos_le

end LogDistortion

/-! ### 6. Concrete flat and curved witnesses -/

section Witnesses

/-- **Flat Euclidean witness (`EuclideanSpace ℝ (Fin 2)`).** All curvature constants reduce to
their Euclidean values (`1` and `0`), and the right triangle with vertices `e₀`, `0`, `e₁` attains
exact equality in the hinged law of cosines. -/
theorem euclideanSpace_hingedCosine_witness (D : ℝ) :
    hingedCosineUpperConst 0 D = 1 ∧
    hingedCosineLowerConst 0 D = 1 ∧
    logDistortionLowerConst 0 D = 0 ∧
    logDistortionUpperConst 0 D = 0 ∧
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    dist a c ^ 2 =
      hingedCosineUpperConst 0 D * dist b c ^ 2 + dist a b ^ 2 -
        2 * inner ℝ (riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
            b (Metric.ball 0 3) a)
          (riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
            b (Metric.ball 0 3) c) := by
  refine ⟨hingedCosineUpperConst_of_nonneg le_rfl D,
    hingedCosineLowerConst_of_nonpos le_rfl D,
    by simp [logDistortionLowerConst_def],
    by simp [logDistortionUpperConst_def], ?_⟩
  intro a b c
  rw [hingedCosineUpperConst_of_nonneg le_rfl D, one_mul]
  have hU := isNormalDomain_ball_model_space (F := EuclideanSpace ℝ (Fin 2)) b
    (by norm_num : (0 : ℝ) < 3)
  let va : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) b :=
    (NormedSpace.fromTangentSpace b).symm a
  let vc : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) b :=
    (NormedSpace.fromTangentSpace b).symm c
  have hva_mem : va ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) b) 3 := by
    rw [mem_ball_zero_iff, norm_tangentSpace_vectorSpace]
    change ‖a‖ < 3
    rw [show ‖a‖ = 1 from (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0]
    norm_num
  have hvc_mem : vc ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) b) 3 := by
    rw [mem_ball_zero_iff, norm_tangentSpace_vectorSpace]
    change ‖c‖ < 3
    rw [show ‖c‖ = 1 from (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1]
    norm_num
  have hlog_a : riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      b (Metric.ball 0 3) a = va := by
    have hexp :
        riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) b va = a := by
      simp [va, b, riemannianExp_model_space]
    rw [← hexp]; exact hU.riemannianLog_riemannianExp hva_mem
  have hlog_c : riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      b (Metric.ball 0 3) c = vc := by
    have hexp :
        riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) b vc = c := by
      simp [vc, b, riemannianExp_model_space]
    rw [← hexp]; exact hU.riemannianLog_riemannianExp hvc_mem
  rw [hlog_a, hlog_c, inner_tangentSpace_vectorSpace,
    (NormedSpace.fromTangentSpace b).apply_symm_apply a,
    (NormedSpace.fromTangentSpace b).apply_symm_apply c]
  have hinner : inner ℝ a c = 0 := by simp [a, c, EuclideanSpace.inner_single_left]
  rw [hinner, mul_zero, sub_zero, dist_eq_norm, dist_zero_left, dist_zero_right,
    norm_sub_sq_real, hinner]
  ring

/-- **Strict curvature-constant witnesses for positive and negative sectional curvature.**
For `K_max = 1` and `D = 1 < π / 2`, `0 < hingedCosineLowerConst 1 1 < 1` and
`0 < logDistortionUpperConst 1 1`; for `K_min = -1` and `D = 1`,
`1 < hingedCosineUpperConst (-1) 1` and `0 < logDistortionLowerConst (-1) 1`. -/
theorem curved_hingedCosine_logDistortion_strict_witness :
    0 < hingedCosineLowerConst 1 1 ∧
    hingedCosineLowerConst 1 1 < 1 ∧
    0 < logDistortionUpperConst 1 1 ∧
    1 < hingedCosineUpperConst (-1) 1 ∧
    0 < logDistortionLowerConst (-1) 1 := by
  have h1pi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hpi : 0 < (1 : ℝ) → (1 : ℝ) < Real.pi / (2 * Real.sqrt 1) := fun _ ↦ by
    simpa [Real.sqrt_one] using h1pi
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hsinh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  refine ⟨hingedCosineLowerConst_pos one_pos hpi, ?_, ?_, ?_, ?_⟩
  · rw [hingedCosineLowerConst_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨one_pos, one_pos⟩ h),
      one_mul, curvatureCotangent_of_pos one_pos, Real.sqrt_one, one_mul, one_mul,
      Real.cot_eq_cos_div_sin]
    exact (div_lt_one hsin1).mpr (by simpa using mul_cos_lt_sin_of_mem_Ioo one_pos h1pi)
  · rw [logDistortionUpperConst_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨one_pos, one_pos⟩ h),
      one_pow, div_one, curvatureSine_of_pos one_pos, Real.sqrt_one, one_mul, div_one, sub_pos]
    exact (one_lt_div hsin1).mpr (Real.sin_lt one_pos)
  · rw [hingedCosineUpperConst_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by norm_num, one_pos⟩ h), one_mul,
      curvatureCotangent_of_neg (by norm_num), neg_neg, Real.sqrt_one, one_mul, one_mul]
    exact (one_lt_div hsinh1).mpr (by simpa using sinh_lt_mul_cosh_of_pos one_pos)
  · rw [logDistortionLowerConst_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by norm_num, one_pos⟩ h), one_pow, div_one,
      curvatureSine_of_neg (by norm_num), neg_neg, Real.sqrt_one, one_mul, div_one, div_one,
      sub_pos]
    exact lt_sinh_of_pos one_pos

end Witnesses

end Riemannian
