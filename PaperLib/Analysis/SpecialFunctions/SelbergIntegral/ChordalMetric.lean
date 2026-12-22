/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Chordal Metric on the Riemann Sphere and Annulus Bounds

This module defines the normalized chordal metric `Complex.onePointChordalDist` on `OnePoint ℂ`
(via `OnePoint.homeomorphSphere` to $S^2 \subset \mathbb{R}^3$), the spherical measure
`Complex.sphericalMeasure` on $\mathbb{C}$, and the real unit-interval distances
`Real.realRootDist` and `Real.realPairDist`, together with their sharp positive- and
negative-exponent radial annulus bounds.

## Main declarations

* `Complex.onePointChordalDist`, `Complex.sphericalDensityReal`, `Complex.sphericalDensity`,
  `Complex.sphericalMeasure`: normalized chordal metric on `OnePoint ℂ` and spherical area measure.
* `Complex.spherical_annulus_bound_pos`, `Complex.spherical_annulus_bound_neg`,
  `Complex.lintegral_pi_sphericalMeasure`: radial annulus bounds and product-measure density bridge.
* `Real.realRootDist`, `Real.realPairDist`, `Real.real_root_annulus_bound_pos`,
  `Real.real_root_annulus_bound_neg`, `Real.real_pair_annulus_bound_pos`,
  `Real.real_pair_annulus_bound_neg`: $(0, 1)$-restricted root/pair distances and annulus bounds.

## References

* Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, arXiv:2212.09112 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal OnePoint Real

namespace Complex

/-! ### Stereographic projection, chordal distance, and spherical radial bounds -/

/-- Normalized chordal distance on the Riemann sphere `OnePoint ℂ`, taking values in $[0, 1]$,
defined via `OnePoint.homeomorphSphere` into the unit sphere in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def onePointChordalDist (u v : OnePoint ℂ) : ℝ :=
  (1 / 2 : ℝ) * dist (OnePoint.homeomorphSphere u : EuclideanSpace ℝ (Fin 3))
    (OnePoint.homeomorphSphere v : EuclideanSpace ℝ (Fin 3))

/-- `Complex.onePointChordalDist` is everywhere nonnegative. -/
theorem onePointChordalDist_nonneg (u v : OnePoint ℂ) : 0 ≤ onePointChordalDist u v :=
  mul_nonneg (by positivity) dist_nonneg

/-- `Complex.onePointChordalDist` is bounded above by $1$. -/
theorem onePointChordalDist_le_one (u v : OnePoint ℂ) : onePointChordalDist u v ≤ 1 := by
  have hu : ‖(OnePoint.homeomorphSphere u : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa using (OnePoint.homeomorphSphere u).property
  have hv : ‖(OnePoint.homeomorphSphere v : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa using (OnePoint.homeomorphSphere v).property
  have h : dist (OnePoint.homeomorphSphere u : EuclideanSpace ℝ (Fin 3))
      (OnePoint.homeomorphSphere v : EuclideanSpace ℝ (Fin 3)) ≤ 2 :=
    (dist_le_norm_add_norm _ _).trans_eq (by rw [hu, hv]; norm_num)
  rw [onePointChordalDist]; linarith

/-- Symmetry of `Complex.onePointChordalDist`. -/
theorem onePointChordalDist_comm (u v : OnePoint ℂ) : onePointChordalDist u v =
    onePointChordalDist v u := by
  simp only [onePointChordalDist, dist_comm]

/-- Self-distance of `Complex.onePointChordalDist` is zero. -/
@[simp, grind =]
theorem onePointChordalDist_self (u : OnePoint ℂ) : onePointChordalDist u u = 0 := by
  simp only [onePointChordalDist, dist_self, mul_zero]

/-- Triangle inequality for `Complex.onePointChordalDist`. -/
theorem onePointChordalDist_triangle (u v w : OnePoint ℂ) :
    onePointChordalDist u w ≤ onePointChordalDist u v + onePointChordalDist v w := by
  simp only [onePointChordalDist, ← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (by positivity)

private lemma continuous_homeomorphSphere_coe :
    Continuous (fun z : ℂ ↦ (OnePoint.homeomorphSphere (z : OnePoint ℂ) :
      EuclideanSpace ℝ (Fin 3))) :=
  continuous_subtypeVal.comp (OnePoint.homeomorphSphere.continuous.comp OnePoint.continuous_coe)

/-- Measurability of `fun z : ℂ ↦ onePointChordalDist z u`. -/
theorem measurable_chordalDist_coe (u : OnePoint ℂ) :
    Measurable (fun z : ℂ ↦ onePointChordalDist z u) :=
  (continuous_const.mul (continuous_homeomorphSphere_coe.dist continuous_const)).measurable

/-- Joint measurability of `fun p : ℂ × ℂ ↦ onePointChordalDist p.1 p.2`. -/
theorem measurable_chordalDist_pair :
    Measurable (fun p : ℂ × ℂ ↦ onePointChordalDist p.1 p.2) :=
  (continuous_const.mul ((continuous_homeomorphSphere_coe.comp continuous_fst).dist
    (continuous_homeomorphSphere_coe.comp continuous_snd))).measurable

/-- Explicit Euclidean formula for `Complex.onePointChordalDist` between two finite points. -/
theorem chordalDist_coe_coe (z w : ℂ) :
    onePointChordalDist z w =
      ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := by
  have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hw : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [← sq_eq_sq₀ (onePointChordalDist_nonneg _ _) (by positivity), onePointChordalDist, mul_pow,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [OnePoint.coe_homeomorphSphere, OnePoint.sphereCoords_coe, ← Complex.sq_norm,
    Pi.smul_apply, smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.dist_eq, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt hz.le, Real.sq_sqrt hw.le]
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [h3]; field_simp [hz.ne', hw.ne']; rw [h1, h2]; ring

/-- Explicit formula for `Complex.onePointChordalDist` to the point at infinity `∞ : OnePoint ℂ`. -/
theorem chordalDist_coe_infty (z : ℂ) :
    onePointChordalDist z (∞ : OnePoint ℂ) = 1 / Real.sqrt (1 + ‖z‖ ^ 2) := by
  have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [← sq_eq_sq₀ (onePointChordalDist_nonneg _ _) (by positivity), onePointChordalDist, mul_pow,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [OnePoint.coe_homeomorphSphere, OnePoint.sphereCoords_coe, OnePoint.sphereCoords_infty,
    ← Complex.sq_norm, Pi.smul_apply, smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.dist_eq, sq_abs, div_pow, one_pow,
    Real.sq_sqrt hz.le]
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  field_simp [hz.ne']; rw [h1]; ring

/-- Explicit formula for `Complex.onePointChordalDist` to `0 : OnePoint ℂ`. -/
theorem chordalDist_coe_zero (z : ℂ) :
    onePointChordalDist z ((0 : ℂ) : OnePoint ℂ) = ‖z‖ / Real.sqrt (1 + ‖z‖ ^ 2) := by
  simp [chordalDist_coe_coe]

/-- Explicit formula for `Complex.onePointChordalDist` to `1 : OnePoint ℂ`. -/
theorem chordalDist_coe_one (z : ℂ) :
    onePointChordalDist z ((1 : ℂ) : OnePoint ℂ) =
      ‖1 - z‖ / (Real.sqrt 2 * Real.sqrt (1 + ‖z‖ ^ 2)) := by
  rw [chordalDist_coe_coe, norm_sub_rev, norm_one, one_pow, one_add_one_eq_two, mul_comm]

/-- Positivity of `Complex.onePointChordalDist` for distinct finite points. -/
theorem chordalDist_pos_of_ne {z w : ℂ} (h : z ≠ w) :
    0 < onePointChordalDist z w := by
  rw [chordalDist_coe_coe]; exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (by positivity)

/-- Every finite point has positive `Complex.onePointChordalDist` to `∞ : OnePoint ℂ`. -/
theorem chordalDist_infty_pos (z : ℂ) : 0 < onePointChordalDist z (∞ : OnePoint ℂ) := by
  rw [chordalDist_coe_infty]; positivity

/-- Pairwise separation of the three poles `0`, `1`, and `∞` in `onePointChordalDist`. -/
theorem chordalDist_pole_ge (p q : Fin 3) (hpq : p ≠ q) :
    let poles : Fin 3 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞]
    (1 / 2 : ℝ) ≤ onePointChordalDist (poles p) (poles q) := by
  intro poles
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg 2) (by norm_num), Real.sq_sqrt zero_le_two]; norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr zero_lt_two) hsqrt
  have h01 : (1 / 2 : ℝ) ≤ onePointChordalDist ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) := by
    simpa only [chordalDist_coe_one, norm_sub_rev, sub_zero, norm_one, norm_zero, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero, Real.sqrt_one, mul_one,
      one_div] using h1
  have h02 : (1 / 2 : ℝ) ≤ onePointChordalDist ((0 : ℂ) : OnePoint ℂ) (∞ : OnePoint ℂ) := by
    rw [chordalDist_coe_infty]; norm_num
  have h12 : (1 / 2 : ℝ) ≤ onePointChordalDist ((1 : ℂ) : OnePoint ℂ) (∞ : OnePoint ℂ) := by
    simpa only [chordalDist_coe_infty, norm_one, one_pow, one_add_one_eq_two] using h1
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · exact h01
  · exact h02
  · rw [onePointChordalDist_comm]; exact h01
  · exact absurd rfl hpq
  · exact h12
  · rw [onePointChordalDist_comm]; exact h02
  · rw [onePointChordalDist_comm]; exact h12
  · exact absurd rfl hpq

/-- Real-valued spherical density $(1 + \|z\|^2)^{-2}$ on $\mathbb{C}$. -/
@[expose] noncomputable def sphericalDensityReal (z : ℂ) : ℝ :=
  (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)

/-- Definitional unfolding of `Complex.sphericalDensityReal`. -/
theorem sphericalDensityReal_def (z : ℂ) :
    sphericalDensityReal z = (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) := rfl

/-- `Complex.sphericalDensityReal` is everywhere nonnegative. -/
theorem sphericalDensityReal_nonneg (z : ℂ) : 0 ≤ sphericalDensityReal z := by
  rw [sphericalDensityReal_def]; positivity

/-- `ℝ≥0∞`-valued spherical density $(1 + \|z\|^2)^{-2}$ on $\mathbb{C}$. -/
@[expose] noncomputable def sphericalDensity (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (sphericalDensityReal z)

/-- Definitional unfolding of `Complex.sphericalDensity`. -/
theorem sphericalDensity_def (z : ℂ) :
    sphericalDensity z = ENNReal.ofReal (sphericalDensityReal z) := rfl

/-- Measurability of `Complex.sphericalDensity`. -/
theorem measurable_sphericalDensity : Measurable sphericalDensity :=
  ENNReal.measurable_ofReal.comp
    (((continuous_const.add (continuous_norm.pow 2)).measurable).pow_const _)

/-- Spherical area measure `volume.withDensity sphericalDensity` on $\mathbb{C}$. -/
@[expose] noncomputable def sphericalMeasure : Measure ℂ :=
  volume.withDensity sphericalDensity

/-- Definitional unfolding of `Complex.sphericalMeasure`. -/
theorem sphericalMeasure_def : sphericalMeasure = volume.withDensity sphericalDensity := rfl

private lemma lintegral_spherical_eq_setLIntegral {U : Set ℂ} (hU : volume Uᶜ = 0)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : ℂ, f z ∂sphericalMeasure) = ∫⁻ z in U, sphericalDensity z * f z := by
  rw [sphericalMeasure, lintegral_withDensity_eq_lintegral_mul volume
    measurable_sphericalDensity hf, ← setLIntegral_univ]
  refine setLIntegral_congr ?_
  rw [ae_eq_set]; simp [Set.sdiff_eq_compl_inter, hU]

private lemma volume_compl_linear_ne_zero (a b : ℂ) (hb : b ≠ 0) :
    volume ({z : ℂ | a + b * z ≠ 0}ᶜ) = 0 := by
  have heq : ({z : ℂ | a + b * z ≠ 0}ᶜ) = {-a / b} := by
    ext z; simp only [mem_compl_iff, mem_ofPred_eq, not_not, mem_singleton_iff]
    constructor
    · intro h; calc z = b⁻¹ * (b * z) := by field_simp [hb]
        _ = b⁻¹ * (-a) := by rw [eq_neg_of_add_eq_zero_right h]
        _ = -a / b := by ring
    · intro h; rw [h]; field_simp [hb]; ring
  rw [heq, measure_singleton]

private lemma lintegral_chordalDist_coe_eq_zero (w : ℂ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z : ℂ, g (onePointChordalDist z w) ∂sphericalMeasure) =
      ∫⁻ z : ℂ, g (onePointChordalDist z ((0 : ℂ) : OnePoint ℂ)) ∂sphericalMeasure := by
  let M : ℂ → ℂ := fun z ↦ (z - w) / (1 + star w * z)
  let U : Set ℂ := {z : ℂ | 1 + star w * z ≠ 0}
  let V : Set ℂ := {u : ℂ | 1 - star w * u ≠ 0}
  have hU_meas : MeasurableSet U :=
    (isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))).measurableSet
  have hU_compl : volume Uᶜ = 0 := by
    by_cases hw : w = 0
    · subst hw; simp [U]
    · exact volume_compl_linear_ne_zero 1 (star w) (star_ne_zero.mpr hw)
  have hV_compl : volume Vᶜ = 0 := by
    by_cases hw : w = 0
    · subst hw; simp [V]
    · simpa [V, sub_eq_add_neg, neg_mul] using
        volume_compl_linear_ne_zero 1 (-star w) (neg_ne_zero.mpr (star_ne_zero.mpr hw))
  have hw2 : (1 + star w * w : ℂ) ≠ 0 := by
    have hre : (1 + star w * w).re = 1 + ‖w‖ ^ 2 := by simp [Complex.normSq_apply, Complex.sq_norm]
    intro h; rw [h, zero_re] at hre; linarith [sq_nonneg ‖w‖]
  have himg : M '' U = V := by
    ext u; simp only [mem_image, mem_ofPred_eq, U, V]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [show 1 - star w * M z = (1 + star w * w) / (1 + star w * z) by
        simp only [M]; field_simp [hz]; ring]
      exact div_ne_zero hw2 hz
    · intro hu
      have hu' : 1 - u * star w ≠ 0 := by simpa [mul_comm] using hu
      refine ⟨(u + w) / (1 - star w * u), ?_, ?_⟩
      · rw [show 1 + star w * ((u + w) / (1 - star w * u)) =
            (1 + star w * w) / (1 - star w * u) by field_simp [hu']; ring]
        exact div_ne_zero hw2 hu
      · have hden : 1 + star w * ((u + w) / (1 - star w * u)) =
            (1 + star w * w) / (1 - star w * u) := by field_simp [hu']; ring
        have hnum : (u + w) / (1 - star w * u) - w =
            u * (1 + star w * w) / (1 - star w * u) := by field_simp [hu']; ring
        simp only [M]; rw [hnum, hden, div_div_div_cancel_right₀ hu, mul_div_cancel_right₀ _ hw2]
  have hinj : InjOn M U := fun z₁ hz₁ z₂ hz₂ h ↦ by
    have heq : M z₁ = M z₂ ↔ (1 + star w * w) * (z₁ - z₂) = 0 := by
      simp only [M]; rw [div_eq_div_iff hz₁ hz₂]; constructor <;> intro h' <;> linear_combination h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (heq.mp h)).resolve_left hw2)
  have hdiff : ∀ z ∈ U, DifferentiableAt ℂ M z := fun z hz ↦
    (differentiableAt_id.sub_const w).div ((differentiableAt_id.const_mul (star w)).const_add 1) hz
  have hderiv : ∀ z ∈ U, deriv M z = (1 + star w * w) / (1 + star w * z) ^ 2 := fun z hz ↦ by
    have hd : HasDerivAt M ((1 * (1 + star w * z) - (z - w) * star w) / (1 + star w * z) ^ 2) z :=
      ((hasDerivAt_id z).sub_const w).div
        (by simpa using ((hasDerivAt_id z).const_mul (star w)).const_add 1) hz
    rw [hd.deriv]; ring
  have hnorm_sq_id : ∀ z : ℂ,
      ‖1 + star w * z‖ ^ 2 + ‖z - w‖ ^ 2 = (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := fun z ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, add_re, one_re, mul_re,
      conj_re, conj_im, add_im, one_im, mul_im, sub_re, sub_im]
    ring
  have hnorm_id : ∀ z ∈ U,
      (1 + ‖M z‖ ^ 2) * ‖1 + star w * z‖ ^ 2 = (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := fun z hz ↦ by
    have hnz : ‖1 + z * star w‖ ≠ 0 := by
      rw [mul_comm z (star w)]; exact norm_ne_zero_iff.mpr hz
    have hns : ‖1 + z * star w‖ ^ 2 + ‖z - w‖ ^ 2 = (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
      rw [mul_comm z (star w)]; exact hnorm_sq_id z
    simp only [M, norm_div, div_pow, mul_comm (star w) z]
    field_simp [hnz]; exact hns
  have hdist : ∀ z ∈ U, onePointChordalDist (M z) ((0 : ℂ) : OnePoint ℂ) =
    onePointChordalDist z w := by
    intro z hz
    rw [chordalDist_coe_zero, chordalDist_coe_coe]
    have hnz : ‖1 + z * star w‖ ≠ 0 := by
      rw [mul_comm z (star w)]; exact norm_ne_zero_iff.mpr hz
    have hns : ‖1 + z * star w‖ ^ 2 + ‖z - w‖ ^ 2 = (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
      rw [mul_comm z (star w)]; exact hnorm_sq_id z
    rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, div_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp only [M, norm_div, div_pow, mul_comm (star w) z]
    field_simp [hnz]; rw [hns]; ring
  have hjac : ∀ z ∈ U, ‖deriv M z‖ₑ ^ 2 * sphericalDensity (M z) = sphericalDensity z := by
    intro z hz
    rw [hderiv z hz, sphericalDensity, sphericalDensity, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) 2)]
    congr 1
    have h1w : ‖1 + star w * w‖ = 1 + ‖w‖ ^ 2 := by
      have hre : (1 + star w * w : ℂ) = (((1 + ‖w‖ ^ 2 : ℝ)) : ℂ) := Complex.ext
        (by simp [Complex.sq_norm, Complex.normSq_apply])
        (by simp only [add_im, one_im, mul_im, Complex.star_def, conj_re, conj_im,
          Complex.ofReal_im]; ring)
      rw [hre, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := hnorm_id z hz
    have hnz : ‖1 + star w * z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have h1M : 0 < 1 + ‖M z‖ ^ 2 := by positivity
    have h1z : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have h1w' : 0 < 1 + ‖w‖ ^ 2 := by positivity
    simp only [sphericalDensityReal, norm_div, norm_pow, h1w, Real.rpow_neg h1M.le,
      Real.rpow_neg h1z.le, Real.rpow_two]
    rw [show (1 + ‖M z‖ ^ 2) ^ 2 = ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) / ‖1 + star w * z‖ ^ 2) ^ 2 by
      congr 1; exact eq_div_of_mul_eq (pow_ne_zero 2 hnz) h1]
    field_simp [hnz, h1z.ne', h1w'.ne']
  rw [lintegral_spherical_eq_setLIntegral hV_compl
      (f := fun z : ℂ ↦ g (onePointChordalDist z ((0 : ℂ) : OnePoint ℂ)))
      (hg.comp (measurable_chordalDist_coe ((0 : ℂ) : OnePoint ℂ))),
    ← himg, TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hdiff hU_meas hinj,
    lintegral_spherical_eq_setLIntegral hU_compl
      (f := fun z : ℂ ↦ g (onePointChordalDist z w))
      (hg.comp (measurable_chordalDist_coe w))]
  refine setLIntegral_congr_fun hU_meas fun z hz ↦ ?_
  rw [← mul_assoc, hjac z hz, hdist z hz]

private lemma lintegral_chordalDist_infty_eq_zero {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z : ℂ, g (onePointChordalDist z (∞ : OnePoint ℂ)) ∂sphericalMeasure) =
      ∫⁻ z : ℂ, g (onePointChordalDist z ((0 : ℂ) : OnePoint ℂ)) ∂sphericalMeasure := by
  let invF : ℂ → ℂ := fun z ↦ z⁻¹
  let U : Set ℂ := {0}ᶜ
  have hU_meas : MeasurableSet U := (measurableSet_singleton 0).compl
  have hU_compl : volume Uᶜ = 0 := by simp [U]
  have himg : invF '' U = U := by
    ext u; simp only [mem_image, mem_compl_iff, mem_singleton_iff, U, invF]
    exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ inv_ne_zero hz, fun hu ↦ ⟨u⁻¹, inv_ne_zero hu, inv_inv u⟩⟩
  have hdist : ∀ z ∈ U, onePointChordalDist (invF z) ((0 : ℂ) : OnePoint ℂ) =
      onePointChordalDist z (∞ : OnePoint ℂ) := by
    intro z hz; rw [chordalDist_coe_zero, chordalDist_coe_infty]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, div_pow, one_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp only [invF, norm_inv, inv_pow]; field_simp [hz_pos.ne']; ring
  have hjac : ∀ z ∈ U, ‖deriv invF z‖ₑ ^ 2 * sphericalDensity (invF z) = sphericalDensity z := by
    intro z hz
    rw [(hasDerivAt_inv hz).deriv, sphericalDensity, sphericalDensity, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) 2)]
    congr 1
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h1z : 0 < 1 + ‖z‖ ^ 2 := by positivity
    simp only [sphericalDensityReal, invF, norm_neg, norm_inv, norm_pow]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg h1z.le, Real.rpow_two, Real.rpow_two]
    field_simp [hz_pos.ne', h1z.ne']
    ring
  rw [lintegral_spherical_eq_setLIntegral hU_compl
      (f := fun z : ℂ ↦ g (onePointChordalDist z ((0 : ℂ) : OnePoint ℂ)))
      (hg.comp (measurable_chordalDist_coe ((0 : ℂ) : OnePoint ℂ))),
    ← himg, TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun z hz ↦ differentiableAt_inv hz) hU_meas (fun _ _ _ _ h ↦ inv_injective h),
    lintegral_spherical_eq_setLIntegral hU_compl
      (f := fun z : ℂ ↦ g (onePointChordalDist z (∞ : OnePoint ℂ)))
      (hg.comp (measurable_chordalDist_coe (∞ : OnePoint ℂ)))]
  refine setLIntegral_congr_fun hU_meas fun z hz ↦ ?_
  rw [← mul_assoc, hjac z hz, hdist z hz]

private lemma lintegral_chordalDist_eq (u : OnePoint ℂ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z : ℂ, g (onePointChordalDist z u) ∂sphericalMeasure) =
      ENNReal.ofReal (2 * π) * ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal s * g s := by
  have h0 : (∫⁻ z : ℂ, g (onePointChordalDist z u) ∂sphericalMeasure) =
      ∫⁻ z : ℂ, g (onePointChordalDist z ((0 : ℂ) : OnePoint ℂ)) ∂sphericalMeasure := by
    induction u using OnePoint.rec with
    | infty => exact lintegral_chordalDist_infty_eq_zero hg
    | coe w => exact lintegral_chordalDist_coe_eq_zero w hg
  rw [h0, sphericalMeasure, lintegral_withDensity_eq_lintegral_mul volume
    measurable_sphericalDensity (f := sphericalDensity)
    (g := fun z ↦ g (onePointChordalDist z ((0 : ℂ) : OnePoint ℂ)))
    (hg.comp (measurable_chordalDist_coe ((0 : ℂ) : OnePoint ℂ)))]
  change (∫⁻ z : ℂ, sphericalDensity z * g (onePointChordalDist z ((0 : ℂ) : OnePoint ℂ))) = _
  rw [← Complex.lintegral_comp_polarCoord_symm]
  let φ : ℝ → ℝ := fun r ↦ r / Real.sqrt (1 + r ^ 2)
  have hpolar : (∫⁻ p in _root_.polarCoord.target,
        ENNReal.ofReal p.1 •
          (sphericalDensity (Complex.polarCoord.symm p) *
            g (onePointChordalDist (Complex.polarCoord.symm p) ((0 : ℂ) : OnePoint ℂ)))) =
      ENNReal.ofReal (2 * π) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / (1 + r ^ 2) ^ 2) * g (φ r) := by
    rw [_root_.polarCoord_target]
    have hmeas_p : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 / (1 + p.1 ^ 2) ^ 2) * g (φ p.1) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦ p.1 / (1 + p.1 ^ 2) ^ 2) :=
        continuous_fst.div ((continuous_const.add (continuous_fst.pow 2)).pow 2)
          (fun p ↦ by positivity)
      have h2 : Continuous (fun p : ℝ × ℝ ↦ φ p.1) :=
        continuous_fst.div (continuous_const.add (continuous_fst.pow 2)).sqrt
          (fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
      exact (ENNReal.measurable_ofReal.comp h1.measurable).mul (hg.comp h2.measurable)
    have hcongr : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 • (sphericalDensity (Complex.polarCoord.symm p) *
            g (onePointChordalDist (Complex.polarCoord.symm p) ((0 : ℂ) : OnePoint ℂ)))) =
        ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          ENNReal.ofReal (p.1 / (1 + p.1 ^ 2) ^ 2) * g (φ p.1) := by
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
      have hr : 0 < p.1 := hp.1
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
      rw [smul_eq_mul, sphericalDensity, ← mul_assoc, ← ENNReal.ofReal_mul hr.le]
      congr 2
      · unfold sphericalDensityReal
        rw [hnorm, Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv]
      · rw [chordalDist_coe_zero, hnorm]
    rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hmeas_p.aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      show π - -π = 2 * π by ring]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun r ↦ mul_comm _ _
  rw [hpolar]; congr 1
  have himg : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext s; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hden : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
      exact ⟨div_pos hr hden, (div_lt_one hden).mpr ((Real.lt_sqrt hr.le).mpr (lt_one_add _))⟩
    · rintro ⟨hs0, hs1⟩
      have hs2 : 0 < 1 - s ^ 2 := by nlinarith
      refine ⟨s / Real.sqrt (1 - s ^ 2), div_pos hs0 (Real.sqrt_pos.mpr hs2), ?_⟩
      have h1r : 1 + (s / Real.sqrt (1 - s ^ 2)) ^ 2 = (1 - s ^ 2)⁻¹ := by
        rw [div_pow, Real.sq_sqrt hs2.le]; field_simp [hs2.ne']; ring
      rw [h1r, Real.sqrt_inv, div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hs2).ne', mul_one]
  have hinj : InjOn φ (Ioi (0 : ℝ)) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    have hsq := congrArg (· ^ 2) h
    simp only [φ, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + r₁ ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ 1 + r₂ ^ 2)] at hsq
    have hcross := (div_eq_div_iff (by positivity : 1 + r₁ ^ 2 ≠ 0)
      (by positivity : 1 + r₂ ^ 2 ≠ 0)).mp hsq
    exact (sq_eq_sq₀ (le_of_lt hr₁) (le_of_lt hr₂)).mp (by linarith)
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ ((1 + r ^ 2) * Real.sqrt (1 + r ^ 2))⁻¹ (Ioi 0) r := fun r _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
        ((2 * r) / (2 * Real.sqrt (1 + r ^ 2))) r := by
      simpa [div_eq_inv_mul] using hd1.sqrt (by positivity)
    have hd : HasDerivAt φ ((1 + r ^ 2) * Real.sqrt (1 + r ^ 2))⁻¹ r := by
      refine ((hasDerivAt_id r).div hd2 (Real.sqrt_pos.mpr (by positivity)).ne').congr_deriv ?_
      have hs : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hs]; simp only [id_eq]; nlinarith [hsq]
    exact hd.hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hs : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_nonneg (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  simp only [φ]; field_simp [hs.ne']; nlinarith [hsq]

private lemma lintegral_chordalDist_Ioo_cap (u : OnePoint ℂ) {S : Set ℝ} (hS : MeasurableSet S)
    (γ : ℝ) :
    (∫⁻ z : ℂ, ({z : ℂ | onePointChordalDist z u ∈ S}).indicator
        (fun z ↦ ENNReal.ofReal (onePointChordalDist z u ^ γ)) z ∂sphericalMeasure) =
      ENNReal.ofReal (2 * π) * ∫⁻ s in Ioo (0 : ℝ) 1 ∩ S, ENNReal.ofReal (s ^ (γ + 1)) := by
  let g : ℝ → ℝ≥0∞ := S.indicator (fun s ↦ ENNReal.ofReal (s ^ γ))
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const γ)).indicator hS
  have heq : (fun z : ℂ ↦ ({z : ℂ | onePointChordalDist z u ∈ S}).indicator
        (fun z ↦ ENNReal.ofReal (onePointChordalDist z u ^ γ)) z) =
      fun z : ℂ ↦ g (onePointChordalDist z u) := by
    ext z; by_cases hz : onePointChordalDist (z : OnePoint ℂ) u ∈ S <;> simp [g, hz]
  rw [heq, lintegral_chordalDist_eq u hg_meas]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator (measurableSet_Ioo.inter hS)]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ Ioo (0 : ℝ) 1 <;> by_cases hmem : s ∈ S
  · simp only [indicator_of_mem hs, indicator_of_mem (show s ∈ Ioo 0 1 ∩ S from ⟨hs, hmem⟩),
      g, indicator_of_mem hmem, ← ENNReal.ofReal_mul hs.1.le]
    congr 1; rw [Real.rpow_add hs.1, Real.rpow_one, mul_comm]
  · simp [g, hs, hmem]
  · simp [g, hs, hmem]
  · simp [g, hs, hmem]

/-- Spherical small-ball radial integral bound for `0 < γ + 2`. -/
theorem spherical_annulus_bound_pos (u : OnePoint ℂ) {b γ : ℝ} (hb0 : 0 ≤ b)
    (hγ : 0 < γ + 2) :
    (∫⁻ z : ℂ, ({z : ℂ | 0 < onePointChordalDist z u ∧ onePointChordalDist z u ≤ b}).indicator
        (fun z ↦ ENNReal.ofReal (onePointChordalDist z u ^ γ)) z ∂sphericalMeasure) ≤
      ENNReal.ofReal ((2 * π) / (γ + 2)) * ENNReal.ofReal (b ^ (γ + 2)) := by
  rw [show {z : ℂ | 0 < onePointChordalDist z u ∧ onePointChordalDist z u ≤ b} =
      {z : ℂ | onePointChordalDist z u ∈ Ioi 0 ∩ Iic b} from rfl,
    lintegral_chordalDist_Ioo_cap u (measurableSet_Ioi.inter measurableSet_Iic) γ]
  have h_le : (∫⁻ s in Ioo (0 : ℝ) 1 ∩ (Ioi 0 ∩ Iic b), ENNReal.ofReal (s ^ (γ + 1))) ≤
      ENNReal.ofReal (b ^ (γ + 2) / (γ + 2)) := by
    rcases hb0.eq_or_lt with rfl | hb_pos
    · have hemp : Ioo (0 : ℝ) 1 ∩ (Ioi 0 ∩ Iic (0 : ℝ)) = ∅ := by
        ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioi, mem_Iic, mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, h2⟩; linarith
      simp [hemp, Real.zero_rpow hγ.ne']
    · have hint : IntegrableOn (fun s : ℝ ↦ s ^ (γ + 1)) (Ioc 0 b) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      calc (∫⁻ s in Ioo (0 : ℝ) 1 ∩ (Ioi 0 ∩ Iic b), ENNReal.ofReal (s ^ (γ + 1)))
          ≤ ∫⁻ s in Ioc (0 : ℝ) b, ENNReal.ofReal (s ^ (γ + 1)) :=
            lintegral_mono_set fun s ⟨hs, hsb⟩ ↦ ⟨hs.1, hsb.2⟩
        _ = ENNReal.ofReal (∫ s in (0 : ℝ)..b, s ^ (γ + 1)) := by
            rw [intervalIntegral.integral_of_le hb_pos.le,
              ofReal_integral_eq_lintegral_ofReal hint
                (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ Real.rpow_nonneg hs.1.le _)]
        _ = ENNReal.ofReal (b ^ (γ + 2) / (γ + 2)) := by
            rw [integral_rpow (Or.inl (by linarith)), show γ + 1 + 1 = γ + 2 by ring,
              Real.zero_rpow hγ.ne', sub_zero]
  calc ENNReal.ofReal (2 * π) *
        ∫⁻ s in Ioo (0 : ℝ) 1 ∩ (Ioi 0 ∩ Iic b), ENNReal.ofReal (s ^ (γ + 1))
      ≤ ENNReal.ofReal (2 * π) * ENNReal.ofReal (b ^ (γ + 2) / (γ + 2)) :=
        mul_le_mul_of_nonneg_left h_le (by simp)
    _ = ENNReal.ofReal ((2 * π) / (γ + 2)) * ENNReal.ofReal (b ^ (γ + 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (div_nonneg (by positivity) hγ.le)]
        congr 1; ring

/-- Spherical outer-annulus radial integral bound for `γ + 2 < 0`. -/
theorem spherical_annulus_bound_neg (u : OnePoint ℂ) {a γ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hγ : γ + 2 < 0) :
    (∫⁻ z : ℂ, ({z : ℂ | a ≤ onePointChordalDist z u}).indicator
        (fun z ↦ ENNReal.ofReal (onePointChordalDist z u ^ γ)) z ∂sphericalMeasure) ≤
      ENNReal.ofReal ((2 * π) / (-(γ + 2))) * ENNReal.ofReal (a ^ (γ + 2)) := by
  rw [show {z : ℂ | a ≤ onePointChordalDist z u} =
    {z : ℂ | onePointChordalDist z u ∈ Ici a} from rfl,
    lintegral_chordalDist_Ioo_cap u measurableSet_Ici γ]
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (γ + 1)) (Ioc a 1) :=
    (ContinuousOn.integrableOn_Icc (continuousOn_id.rpow_const fun s hs ↦
      Or.inl (ha0.trans_le hs.1).ne')).mono_set Ioc_subset_Icc_self
  have h0_not : (0 : ℝ) ∉ uIcc a 1 := by
    rw [Set.uIcc_of_le ha1]; exact fun ⟨h, _⟩ ↦ by linarith
  have h_le : (∫⁻ s in Ioo (0 : ℝ) 1 ∩ Ici a, ENNReal.ofReal (s ^ (γ + 1))) ≤
      ENNReal.ofReal (a ^ (γ + 2) / (-(γ + 2))) := by
    calc (∫⁻ s in Ioo (0 : ℝ) 1 ∩ Ici a, ENNReal.ofReal (s ^ (γ + 1)))
        ≤ ∫⁻ s in Icc a 1, ENNReal.ofReal (s ^ (γ + 1)) :=
          lintegral_mono_set fun s ⟨hs, hsa⟩ ↦ ⟨hsa, hs.2.le⟩
      _ = ∫⁻ s in Ioc a 1, ENNReal.ofReal (s ^ (γ + 1)) := setLIntegral_congr Ioc_ae_eq_Icc.symm
      _ = ENNReal.ofReal (∫ s in a..1, s ^ (γ + 1)) := by
          rw [intervalIntegral.integral_of_le ha1, ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
              Real.rpow_nonneg (ha0.trans hs.1).le _)]
      _ ≤ ENNReal.ofReal (a ^ (γ + 2) / (-(γ + 2))) := by
          rw [integral_rpow (Or.inr ⟨by linarith, h0_not⟩), Real.one_rpow,
            show γ + 1 + 1 = γ + 2 by ring]
          refine ENNReal.ofReal_le_ofReal ?_
          have hneg : 0 < -(γ + 2) := neg_pos.mpr hγ
          rw [show (1 - a ^ (γ + 2)) / (γ + 2) = (a ^ (γ + 2) - 1) / (-(γ + 2)) by
            field_simp [hγ.ne, hneg.ne']; ring]
          exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg ha0.le (γ + 2)]) hneg.le
  calc ENNReal.ofReal (2 * π) * ∫⁻ s in Ioo (0 : ℝ) 1 ∩ Ici a, ENNReal.ofReal (s ^ (γ + 1))
      ≤ ENNReal.ofReal (2 * π) * ENNReal.ofReal (a ^ (γ + 2) / (-(γ + 2))) :=
        mul_le_mul_of_nonneg_left h_le (by simp)
    _ = ENNReal.ofReal ((2 * π) / (-(γ + 2))) * ENNReal.ofReal (a ^ (γ + 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (div_nonneg (by positivity) (neg_pos.mpr hγ).le)]
        congr 1; ring

/-- Finiteness of the spherical area measure `Complex.sphericalMeasure`. -/
theorem isFiniteMeasure_sphericalMeasure : IsFiniteMeasure sphericalMeasure := by
  refine ⟨?_⟩
  have hbnd := spherical_annulus_bound_pos (∞ : OnePoint ℂ) (b := 1) (γ := 0) zero_le_one
    (by norm_num)
  have hfull : sphericalMeasure univ =
    ∫⁻ z : ℂ, ({z : ℂ | 0 < onePointChordalDist z (∞ : OnePoint ℂ) ∧
        onePointChordalDist z (∞ : OnePoint ℂ) ≤ 1}).indicator
      (fun z ↦ ENNReal.ofReal (onePointChordalDist z (∞ : OnePoint ℂ) ^ (0 : ℝ)))
      z ∂sphericalMeasure := by
    rw [← lintegral_one]
    refine lintegral_congr fun z ↦ ?_
    have hmem : z ∈ {z : ℂ | 0 < onePointChordalDist z (∞ : OnePoint ℂ) ∧
        onePointChordalDist z (∞ : OnePoint ℂ) ≤ 1} :=
      ⟨chordalDist_infty_pos z, onePointChordalDist_le_one _ _⟩
    rw [indicator_of_mem hmem, Real.rpow_zero, ENNReal.ofReal_one]
  rw [hfull]
  exact hbnd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Product-measure integration identity relating `Measure.pi (fun _ ↦ sphericalMeasure)` to
the weighted Lebesgue integral on $\mathbb{C}^n$. -/
theorem lintegral_pi_sphericalMeasure :
    ∀ (n : ℕ) (f : (Fin n → ℂ) → ℝ≥0∞), Measurable f →
      (∫⁻ z : Fin n → ℂ, f z ∂(Measure.pi fun _ ↦ sphericalMeasure)) =
        ∫⁻ z : Fin n → ℂ, (∏ i : Fin n, sphericalDensity (z i)) * f z := by
  intro n
  have hsig : SigmaFinite sphericalMeasure :=
    @IsFiniteMeasure.toSigmaFinite _ _ sphericalMeasure isFiniteMeasure_sphericalMeasure
  induction n with
  | zero =>
      intro f _
      have h0 : (Measure.pi fun _ : Fin 0 ↦ sphericalMeasure) = volume := by
        ext s _
        by_cases hs : (0 : Fin 0 → ℂ) ∈ s
        · have h1 : s = univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim z 0 ▸ hs
          rw [h1, @Measure.pi_univ (Fin 0) (fun _ ↦ ℂ) _ _ (fun _ ↦ sphericalMeasure)
            (fun _ ↦ hsig), volume_pi, Measure.pi_univ]; simp
        · have h1 : s = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
            hs (Subsingleton.elim z 0 ▸ hz)
          rw [h1, measure_empty, measure_empty]
      rw [h0]; simp
  | succ m ih =>
      intro f hf
      let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
      have hE_sph := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ sphericalMeasure) 0
      have hE_vol := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
      have h1 := (hE_sph.symm).lintegral_comp_emb E.symm.measurableEmbedding (f := f)
      have h2 := (hE_vol.symm).lintegral_comp_emb E.symm.measurableEmbedding
        (f := fun z ↦ (∏ i : Fin (m + 1), sphericalDensity (z i)) * f z)
      rw [Measure.volume_eq_prod] at h2
      rw [← h1, ← h2]
      have hf' : Measurable (fun p : ℂ × (Fin m → ℂ) ↦ f (E.symm p)) := hf.comp E.symm.measurable
      have hf'' : Measurable (fun p : ℂ × (Fin m → ℂ) ↦
          (∏ i : Fin (m + 1), sphericalDensity (E.symm p i)) * f (E.symm p)) :=
        ((Finset.measurable_prod Finset.univ fun i _ ↦
          measurable_sphericalDensity.comp ((measurable_pi_apply i).comp E.symm.measurable)).mul
          hf')
      rw [lintegral_prod_symm' _ hf', lintegral_prod_symm' _ hf'']
      have hprod_eq : ∀ (y : ℂ) (z' : Fin m → ℂ),
          (∏ i : Fin (m + 1), sphericalDensity (E.symm (y, z') i)) =
            sphericalDensity y * ∏ j : Fin m, sphericalDensity (z' j) := fun y z' ↦ by
        rw [Fin.prod_univ_succ]
        have h0 : E.symm (y, z') 0 = y := by simp [E]
        have hs : ∀ j : Fin m, E.symm (y, z') j.succ = z' j := fun j ↦ by simp [E]
        simp_rw [h0, hs]
      simp_rw [hprod_eq]
      have hinner : ∀ z' : Fin m → ℂ,
          (∫⁻ y : ℂ, f (E.symm (y, z')) ∂sphericalMeasure) =
            ∫⁻ y : ℂ, sphericalDensity y * f (E.symm (y, z')) := fun z' ↦
        lintegral_withDensity_eq_lintegral_mul volume measurable_sphericalDensity
          (hf'.comp measurable_prodMk_right)
      simp_rw [hinner]
      have houter : (∫⁻ z' : Fin m → ℂ, (∫⁻ y : ℂ, sphericalDensity y * f (E.symm (y, z')))
            ∂(Measure.pi fun _ ↦ sphericalMeasure)) =
          ∫⁻ z' : Fin m → ℂ, (∏ j : Fin m, sphericalDensity (z' j)) *
            ∫⁻ y : ℂ, sphericalDensity y * f (E.symm (y, z')) := by
        refine ih (fun z' ↦ ∫⁻ y : ℂ, sphericalDensity y * f (E.symm (y, z'))) ?_
        exact Measurable.lintegral_prod_left'
          ((measurable_sphericalDensity.comp measurable_fst).mul hf')
      rw [houter]
      refine lintegral_congr fun z' ↦ ?_
      have hne : (∏ j : Fin m, sphericalDensity (z' j)) ≠ ⊤ :=
        (ENNReal.prod_lt_top fun _ _ ↦ by
          rw [sphericalDensity_def]; exact ENNReal.ofReal_lt_top).ne
      rw [← lintegral_const_mul' _ _ hne]
      refine lintegral_congr fun y ↦ ?_; ring

end Complex

namespace Real

/-! ### Real radial annulus bounds on $(0, 1)$ -/

/-- Distance from a point $x \in \mathbb{R}$ to $\{0, 1\}$: $\min(|x|, |1 - x|)$. -/
@[expose] noncomputable def realRootDist (x : ℝ) : ℝ := min |x| |1 - x|

/-- Definitional unfolding of `Real.realRootDist`. -/
theorem realRootDist_def (x : ℝ) : realRootDist x = min |x| |1 - x| := rfl

/-- Symmetric pair distance $|x - y|$ on $\mathbb{R}$. -/
@[expose] noncomputable def realPairDist (x y : ℝ) : ℝ := |x - y|

/-- Definitional unfolding of `Real.realPairDist`. -/
theorem realPairDist_def (x y : ℝ) : realPairDist x y = |x - y| := rfl

/-- Measurability of `Real.realRootDist`. -/
theorem measurable_realRootDist : Measurable realRootDist :=
  (continuous_abs.min (continuous_const.sub continuous_id).abs).measurable

/-- Joint measurability of `Real.realPairDist`. -/
theorem measurable_realPairDist : Measurable (Function.uncurry realPairDist) :=
  (continuous_fst.sub continuous_snd).abs.measurable

/-- Symmetry of `Real.realPairDist`. -/
theorem realPairDist_comm (x y : ℝ) : realPairDist x y = realPairDist y x :=
  abs_sub_comm x y

/-- Self-distance of `Real.realPairDist` is zero. -/
@[simp, grind =]
theorem realPairDist_self (x : ℝ) : realPairDist x x = 0 := by
  simp only [realPairDist_def, sub_self, abs_zero]

/-- Positivity of `Real.realRootDist` on $(0, 1)$. -/
theorem realRootDist_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < realRootDist x := by
  simp only [realRootDist, lt_min_iff, abs_pos]; exact ⟨hx.1.ne', (sub_pos.mpr hx.2).ne'⟩

/-- Upper bound `Real.realRootDist x ≤ 1` on $(0, 1)$. -/
theorem realRootDist_le_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : realRootDist x ≤ 1 := by
  simp only [realRootDist, min_le_iff, abs_le]
  exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Upper bound `Real.realPairDist x y ≤ 1` on $(0, 1)^2$. -/
theorem realPairDist_le_one {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    realPairDist x y ≤ 1 := by
  simp only [realPairDist, abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma lintegral_Ioc_rpow_two_mul_le {b γ : ℝ} (hb : 0 ≤ b) (hγ : 0 < γ + 1) :
    2 * (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ γ)) ≤
      ENNReal.ofReal (2 / (γ + 1)) * ENNReal.ofReal (b ^ (γ + 1)) := by
  have h1 : (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ γ)) ≤
      ENNReal.ofReal (1 / (γ + 1)) * ENNReal.ofReal (b ^ (γ + 1)) := by
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp [Real.zero_rpow hγ.ne']
    · have hint : IntegrableOn (fun t : ℝ ↦ t ^ γ) (Ioc 0 b) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _),
        ← intervalIntegral.integral_of_le hb_pos.le, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow hγ.ne', sub_zero, ← ENNReal.ofReal_mul (div_nonneg zero_le_one hγ.le)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  calc 2 * ∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ γ)
      ≤ 2 * (ENNReal.ofReal (1 / (γ + 1)) * ENNReal.ofReal (b ^ (γ + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by simp)
    _ = ENNReal.ofReal (2 / (γ + 1)) * ENNReal.ofReal (b ^ (γ + 1)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring

private lemma lintegral_Ioi_rpow_two_mul_le {a γ : ℝ} (ha : 0 < a) (hγ : γ + 1 < 0) :
    2 * (∫⁻ t in Ioi a, ENNReal.ofReal (t ^ γ)) ≤
      ENNReal.ofReal (2 / -(γ + 1)) * ENNReal.ofReal (a ^ (γ + 1)) := by
  have h1 : (∫⁻ t in Ioi a, ENNReal.ofReal (t ^ γ)) ≤
      ENNReal.ofReal (1 / -(γ + 1)) * ENNReal.ofReal (a ^ (γ + 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) ha)
        (ae_restrict_of_forall_mem measurableSet_Ioi
          fun t ht ↦ Real.rpow_nonneg (ha.trans ht).le _),
      integral_Ioi_rpow_of_lt (by linarith) ha,
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one (neg_pos.mpr hγ).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hneg : 0 < -(γ + 1) := neg_pos.mpr hγ
    rw [show -a ^ (γ + 1) / (γ + 1) = (1 / -(γ + 1)) * a ^ (γ + 1) by
      field_simp [hγ.ne, hneg.ne'] ]
  calc 2 * ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ γ)
      ≤ 2 * (ENNReal.ofReal (1 / -(γ + 1)) * ENNReal.ofReal (a ^ (γ + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by simp)
    _ = ENNReal.ofReal (2 / -(γ + 1)) * ENNReal.ofReal (a ^ (γ + 1)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2; ring

/-- Small-radius root-distance annulus bound on $(0, 1)$ for `0 < γ + 1`. -/
theorem real_root_annulus_bound_pos {b γ : ℝ} (hb0 : 0 ≤ b)
    (hγ : 0 < γ + 1) :
    (∫⁻ y : ℝ, ({y : ℝ | 0 < realRootDist y ∧ realRootDist y ≤ b}).indicator
        (fun y ↦ ENNReal.ofReal (realRootDist y ^ γ)) y ∂(volume.restrict (Ioo 0 1))) ≤
      ENNReal.ofReal (2 / (γ + 1)) * ENNReal.ofReal (b ^ (γ + 1)) := by
  let f : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) b).indicator (fun t ↦ ENNReal.ofReal (t ^ γ))
  have hmeas_f : Measurable f :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const γ)).indicator measurableSet_Ioc
  refine le_trans ?_ (lintegral_Ioc_rpow_two_mul_le hb0 hγ)
  calc (∫⁻ y : ℝ, ({y : ℝ | 0 < realRootDist y ∧ realRootDist y ≤ b}).indicator
          (fun y ↦ ENNReal.ofReal (realRootDist y ^ γ)) y ∂(volume.restrict (Ioo 0 1)))
      ≤ ∫⁻ y in Ioo (0 : ℝ) 1, f y + f (1 - y) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        by_cases hmem : 0 < realRootDist y ∧ realRootDist y ≤ b
        · rw [indicator_of_mem hmem]
          have hmin : realRootDist y = min y (1 - y) := by
            simp [realRootDist, abs_of_pos hy.1, abs_of_pos (sub_pos.mpr hy.2)]
          rw [hmin] at hmem ⊢
          rcases le_total y (1 - y) with hle | hle
          · rw [min_eq_left hle] at hmem ⊢; exact le_self_add.trans' (by simp [f, hmem.1, hmem.2])
          · rw [min_eq_right hle] at hmem ⊢; exact le_add_self.trans' (by simp [f, hmem.1, hmem.2])
        · rw [indicator_of_notMem hmem]; exact zero_le
    _ ≤ ∫⁻ y : ℝ, f y + f (1 - y) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = 2 * ∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ γ) := by
        rw [lintegral_add_left hmeas_f _, lintegral_sub_left_eq_self f 1,
          ← two_mul, lintegral_indicator measurableSet_Ioc]

/-- Outer-radius root-distance annulus bound on $(0, 1)$ for `γ + 1 < 0`. -/
theorem real_root_annulus_bound_neg {a γ : ℝ} (ha0 : 0 < a)
    (hγ : γ + 1 < 0) :
    (∫⁻ y : ℝ, ({y : ℝ | a ≤ realRootDist y}).indicator
        (fun y ↦ ENNReal.ofReal (realRootDist y ^ γ)) y ∂(volume.restrict (Ioo 0 1))) ≤
      ENNReal.ofReal (2 / -(γ + 1)) * ENNReal.ofReal (a ^ (γ + 1)) := by
  let f : ℝ → ℝ≥0∞ := (Ici a).indicator (fun t ↦ ENNReal.ofReal (t ^ γ))
  have hmeas_f : Measurable f :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const γ)).indicator measurableSet_Ici
  refine le_trans ?_ (lintegral_Ioi_rpow_two_mul_le ha0 hγ)
  calc (∫⁻ y : ℝ, ({y : ℝ | a ≤ realRootDist y}).indicator
          (fun y ↦ ENNReal.ofReal (realRootDist y ^ γ)) y ∂(volume.restrict (Ioo 0 1)))
      ≤ ∫⁻ y in Ioo (0 : ℝ) 1, f y + f (1 - y) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        by_cases hmem : a ≤ realRootDist y
        · rw [indicator_of_mem hmem]
          have hmin : realRootDist y = min y (1 - y) := by
            simp [realRootDist, abs_of_pos hy.1, abs_of_pos (sub_pos.mpr hy.2)]
          rw [hmin] at hmem ⊢
          rcases le_total y (1 - y) with hle | hle
          · rw [min_eq_left hle] at hmem ⊢; exact le_self_add.trans' (by simp [f, hmem])
          · rw [min_eq_right hle] at hmem ⊢; exact le_add_self.trans' (by simp [f, hmem])
        · rw [indicator_of_notMem hmem]; exact zero_le
    _ ≤ ∫⁻ y : ℝ, f y + f (1 - y) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = 2 * ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ γ) := by
        rw [lintegral_add_left hmeas_f _, lintegral_sub_left_eq_self f 1,
          ← two_mul, lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm]

/-- Small-radius pair-distance annulus bound on $(0, 1)$ for `0 < γ + 1`. -/
theorem real_pair_annulus_bound_pos (z : ℝ) {b γ : ℝ} (hb0 : 0 ≤ b)
    (hγ : 0 < γ + 1) :
    (∫⁻ y : ℝ, ({y : ℝ | 0 < realPairDist y z ∧ realPairDist y z ≤ b}).indicator
        (fun y ↦ ENNReal.ofReal (realPairDist y z ^ γ)) y ∂(volume.restrict (Ioo 0 1))) ≤
      ENNReal.ofReal (2 / (γ + 1)) * ENNReal.ofReal (b ^ (γ + 1)) := by
  let f : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) b).indicator (fun t ↦ ENNReal.ofReal (t ^ γ))
  have hmeas_f : Measurable fun y : ℝ ↦ f (y - z) :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const γ)).indicator measurableSet_Ioc).comp
      (measurable_id.sub_const z)
  refine le_trans ?_ (lintegral_Ioc_rpow_two_mul_le hb0 hγ)
  calc (∫⁻ y : ℝ, ({y : ℝ | 0 < realPairDist y z ∧ realPairDist y z ≤ b}).indicator
          (fun y ↦ ENNReal.ofReal (realPairDist y z ^ γ)) y ∂(volume.restrict (Ioo 0 1)))
      ≤ ∫⁻ y : ℝ, ({y : ℝ | 0 < realPairDist y z ∧ realPairDist y z ≤ b}).indicator
          (fun y ↦ ENNReal.ofReal (realPairDist y z ^ γ)) y :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ ∫⁻ y : ℝ, f (y - z) + f (z - y) := lintegral_mono fun y ↦ by
        by_cases hmem : 0 < realPairDist y z ∧ realPairDist y z ≤ b
        · rw [indicator_of_mem hmem]
          rcases le_total z y with hzy | hyz
          · have hd : realPairDist y z = y - z := by
              simp [realPairDist, abs_of_nonneg (sub_nonneg.mpr hzy)]
            exact le_self_add.trans' (by simp [f, ← hd, hmem.1, hmem.2])
          · have hd : realPairDist y z = z - y := by
              simp [realPairDist, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyz)]
            exact le_add_self.trans' (by simp [f, ← hd, hmem.1, hmem.2])
        · rw [indicator_of_notMem hmem]; exact zero_le
    _ = 2 * ∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ γ) := by
        rw [lintegral_add_left hmeas_f _, lintegral_sub_right_eq_self f z,
          lintegral_sub_left_eq_self f z, ← two_mul, lintegral_indicator measurableSet_Ioc]

/-- Outer-radius pair-distance annulus bound on $(0, 1)$ for `γ + 1 < 0`. -/
theorem real_pair_annulus_bound_neg (z : ℝ) {a γ : ℝ} (ha0 : 0 < a)
    (hγ : γ + 1 < 0) :
    (∫⁻ y : ℝ, ({y : ℝ | a ≤ realPairDist y z}).indicator
        (fun y ↦ ENNReal.ofReal (realPairDist y z ^ γ)) y ∂(volume.restrict (Ioo 0 1))) ≤
      ENNReal.ofReal (2 / -(γ + 1)) * ENNReal.ofReal (a ^ (γ + 1)) := by
  let f : ℝ → ℝ≥0∞ := (Ici a).indicator (fun t ↦ ENNReal.ofReal (t ^ γ))
  have hmeas_f : Measurable fun y : ℝ ↦ f (y - z) :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const γ)).indicator measurableSet_Ici).comp
      (measurable_id.sub_const z)
  refine le_trans ?_ (lintegral_Ioi_rpow_two_mul_le ha0 hγ)
  calc (∫⁻ y : ℝ, ({y : ℝ | a ≤ realPairDist y z}).indicator
          (fun y ↦ ENNReal.ofReal (realPairDist y z ^ γ)) y ∂(volume.restrict (Ioo 0 1)))
      ≤ ∫⁻ y : ℝ, ({y : ℝ | a ≤ realPairDist y z}).indicator
          (fun y ↦ ENNReal.ofReal (realPairDist y z ^ γ)) y :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ ∫⁻ y : ℝ, f (y - z) + f (z - y) := lintegral_mono fun y ↦ by
        by_cases hmem : a ≤ realPairDist y z
        · rw [indicator_of_mem hmem]
          rcases le_total z y with hzy | hyz
          · have hd : realPairDist y z = y - z := by
              simp [realPairDist, abs_of_nonneg (sub_nonneg.mpr hzy)]
            exact le_self_add.trans' (by simp [f, ← hd, hmem])
          · have hd : realPairDist y z = z - y := by
              simp [realPairDist, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyz)]
            exact le_add_self.trans' (by simp [f, ← hd, hmem])
        · rw [indicator_of_notMem hmem]; exact zero_le
    _ = 2 * ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ γ) := by
        rw [lintegral_add_left hmeas_f _, lintegral_sub_right_eq_self f z,
          lintegral_sub_left_eq_self f z, ← two_mul, lintegral_indicator measurableSet_Ici,
          setLIntegral_congr Ioi_ae_eq_Ici.symm]

end Real
