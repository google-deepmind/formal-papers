module

public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalMetric

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Explicit Cone Spherical Metrics and the `(3π, 3π, 3π, 3π)` Moduli Space

Explicit (under standard Lean axioms) constant-curvature `+1` cone spherical metrics on `OnePoint ℂ`
(round sphere,
coaxial two-cone family, $V_4$-density, and the canonical `(3π, 3π, 3π, 3π)` metric), the moduli
space `FourThreePiModuli`, and sharpness under standard Lean axioms witnesses.

## Main declarations

* `roundSphereMetric`, `coaxialConeMetric`, `vFourDensity`, `canonicalFourThreePiMetric`: explicit
  constant-curvature `+1` cone spherical metrics.
* `ConeSphericalMetric.IsFourThreePiConeMetric`, `FourThreePiConeMetric`,
  `canonicalFourThreePiConeMetric`, `fourThreePiSetoid`, `FourThreePiModuli`.
* `not_isFourThreePiConeMetric_roundSphereMetric`, `not_isFourThreePiConeMetric_coaxial`,
  `exists_fourThreePiConeMetric_infty_mem_support`: sharpness under standard Lean axioms
  witnesses.
-/

public noncomputable section

open Complex Filter Function Matrix OnePoint Set Topology
open scoped MatrixGroups

namespace TauCeti.RiemannSurface

/-! ### 4. Explicit (under standard Lean axioms) cone spherical metrics and `FourThreePiModuli` -/

private lemma rpow_neg_four {x : ℝ} (hx : 0 ≤ x) : x ^ (-4 : ℝ) = (x ^ 4)⁻¹ := by
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast]

/-- The standard unit-curvature round spherical metric on `OnePoint ℂ` (divisor `0`). -/
def roundSphereMetric : ConeSphericalMetric where
  density := roundSphereDensity
  divisor := 0
  gt_neg_one p := by simp
  density_eq_zero z hz := by simp at hz
  density_pos z _ := roundSphereDensity_pos z
  smooth_log_density z _ :=
    (contDiff_roundSphereDensity.contDiffAt).log (roundSphereDensity_pos z).ne'
  curvature_one z _ := complexLaplacian_log_roundSphereDensity z
  asymptotic_coe z₀ := ⟨roundSphereDensity z₀, roundSphereDensity_pos z₀, by
    simpa using (contDiff_roundSphereDensity (n := 0)).continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds⟩
  asymptotic_infty := by
    refine ⟨4, by norm_num, ?_⟩
    have ht : Tendsto roundSphereDensity (𝓝[≠] (0 : ℂ)) (𝓝 4) := by
      simpa using ((contDiff_roundSphereDensity (n := 0)).continuous.continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [FunLike.coe_zero, Pi.zero_apply, mul_zero, neg_zero, zero_sub,
      roundSphereDensity_inv hw, rpow_neg_four (norm_nonneg w)]
    rw [inv_mul_cancel_left₀ (pow_ne_zero 4 (norm_ne_zero_iff.mpr hw))]
  smooth_log_invDensity_zero _ := by
    refine ⟨roundSphereDensity,
      (contDiff_roundSphereDensity.contDiffAt).log (roundSphereDensity_pos 0).ne',
      roundSphereDensity_pos 0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [roundSphereDensity_inv hw, rpow_neg_four (norm_nonneg w),
      inv_mul_cancel_left₀ (pow_ne_zero 4 (norm_ne_zero_iff.mpr hw))]

/-- The density of `roundSphereMetric` is `roundSphereDensity`. -/
@[simp] lemma roundSphereMetric_density : roundSphereMetric.density = roundSphereDensity := by rfl

/-- The divisor of `roundSphereMetric` is `0`. -/
@[simp] lemma roundSphereMetric_divisor : roundSphereMetric.divisor = 0 := by rfl

/-- Density of the coaxial cone spherical metric with cone angle `2π α` at `0` and `∞`. -/
@[expose] def coaxialConeDensity (α : ℝ) (z : ℂ) : ℝ :=
  4 * α ^ 2 * ‖z‖ ^ (2 * α - 2) / (1 + ‖z‖ ^ (2 * α)) ^ 2

private lemma coaxialConeDensity_one (z : ℂ) : coaxialConeDensity 1 z = roundSphereDensity z := by
  rw [coaxialConeDensity, roundSphereDensity_def]; simp

private lemma complexLaplacian_log_one_add_norm_rpow (α : ℝ) {z : ℂ} (hz : z ≠ 0) :
    complexLaplacian (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ (2 * α))) z = coaxialConeDensity α z := by
  have hr : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  have hfun : (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ (2 * α))) =
      fun w ↦ Real.log (1 + (‖w‖ ^ 2) ^ α) := by
    funext w; rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]; congr 3
  let g' : ℝ → ℝ := fun r ↦ α * r ^ (α - 1) / (1 + r ^ α)
  have hg' : ∀ᶠ r : ℝ in 𝓝 (‖z‖ ^ 2), HasDerivAt (fun t ↦ Real.log (1 + t ^ α)) (g' r) r := by
    filter_upwards [Ioi_mem_nhds hr] with r hr'
    have hpos_r : 0 < r := hr'
    have hden : 0 < 1 + r ^ α := by positivity
    refine ((((hasDerivAt_id' r).rpow_const (p := α) (Or.inl hpos_r.ne')).const_add 1).log
      hden.ne').congr_deriv ?_
    simp only [g']; ring
  have hg'' : HasDerivAt g'
      ((α * (α - 1) * (‖z‖ ^ 2) ^ (α - 2) * (1 + (‖z‖ ^ 2) ^ α) -
        α ^ 2 * (‖z‖ ^ 2) ^ ((α - 1) * 2)) / (1 + (‖z‖ ^ 2) ^ α) ^ 2) (‖z‖ ^ 2) := by
    have ha : HasDerivAt (fun r : ℝ ↦ α * r ^ (α - 1))
        (α * (α - 1) * (‖z‖ ^ 2) ^ (α - 2)) (‖z‖ ^ 2) := by
      refine (((hasDerivAt_id' (‖z‖ ^ 2)).rpow_const (p := α - 1)
        (Or.inl hr.ne')).const_mul α).congr_deriv ?_
      ring_nf
    have hb : HasDerivAt (fun r : ℝ ↦ 1 + r ^ α) (α * (‖z‖ ^ 2) ^ (α - 1)) (‖z‖ ^ 2) := by
      simpa using ((hasDerivAt_id' (‖z‖ ^ 2)).rpow_const (p := α) (Or.inl hr.ne')).const_add (1 : ℝ)
    have hden : 0 < 1 + (‖z‖ ^ 2) ^ α := by positivity
    refine (ha.div hb hden.ne').congr_deriv ?_
    have hsq : (‖z‖ ^ 2) ^ (α - 1) * (‖z‖ ^ 2) ^ (α - 1) = (‖z‖ ^ 2) ^ ((α - 1) * 2) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    field_simp [hden.ne']; linear_combination -α ^ 2 * hsq
  rw [hfun, complexLaplacian_radial hg' hg'', coaxialConeDensity]
  have hpow (p : ℝ) : (‖z‖ ^ 2) ^ p = ‖z‖ ^ (2 * p) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]; congr 1
  have hr1 : ‖z‖ ^ 2 * (‖z‖ ^ 2) ^ (α - 2) = (‖z‖ ^ 2) ^ (α - 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (‖z‖ ^ 2)]
    rw [← Real.rpow_add hr]; congr 1; ring
  have hr2 : (‖z‖ ^ 2) ^ (α - 1) * (‖z‖ ^ 2) ^ α = (‖z‖ ^ 2) ^ (2 * α - 1) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hr3 : ‖z‖ ^ 2 * (‖z‖ ^ 2) ^ ((α - 1) * 2) = (‖z‖ ^ 2) ^ (2 * α - 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (‖z‖ ^ 2)]
    rw [← Real.rpow_add hr]; congr 1; ring
  have hden : 0 < 1 + (‖z‖ ^ 2) ^ α := by positivity
  simp only [g', ← hpow α, show 2 * α - 2 = 2 * (α - 1) by ring, ← hpow (α - 1)]
  field_simp [hden.ne']
  linear_combination α * (α - 1) * (1 + (‖z‖ ^ 2) ^ α) * hr1 - α ^ 2 * hr3 + α ^ 2 * hr2

private lemma coaxialConeDensity_log_eventuallyEq {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : z ≠ 0) :
    (fun w ↦ Real.log (coaxialConeDensity α w)) =ᶠ[𝓝 z]
      fun w ↦ Real.log (4 * α ^ 2) + (2 * α - 2) * Real.log ‖w‖ +
        (-2 : ℝ) * Real.log (1 + ‖w‖ ^ (2 * α)) := by
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [coaxialConeDensity, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hnw _).ne',
    Real.log_rpow hnw, Real.log_pow]
  ring

/-- Coaxial constant-curvature `+1` cone spherical metric on `OnePoint ℂ` with cone angle `2π α`
at `0` and `∞` (`divisor = (α - 1)[0] + (α - 1)[∞]`). -/
def coaxialConeMetric (α : ℝ) (hα : 0 < α) : ConeSphericalMetric where
  density := coaxialConeDensity α
  divisor := Finsupp.single ((0 : ℂ) : OnePoint ℂ) (α - 1) + Finsupp.single (∞ : OnePoint ℂ) (α - 1)
  gt_neg_one p := by
    classical
    simp only [add_apply, Finsupp.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) (OnePoint.coe_ne_infty 0)
    all_goals linarith
  density_eq_zero z hz := by
    classical
    have h0 : z = 0 := by
      by_contra hne; simp [Finsupp.mem_support_iff, Ne.symm hne] at hz
    subst h0
    have hne1 : α - 1 ≠ 0 := by simpa [Finsupp.mem_support_iff] using hz
    simp [coaxialConeDensity, Real.zero_rpow (fun h ↦ hne1 (by linarith) : 2 * α - 2 ≠ 0)]
  density_pos z hz := by
    rcases eq_or_ne z 0 with rfl | hz0
    · have hα1 : α = 1 := by
        by_contra hne; exact hz (by simp [Finsupp.mem_support_iff, sub_ne_zero.mpr hne])
      subst hα1; rw [coaxialConeDensity_one]; exact roundSphereDensity_pos 0
    · rw [coaxialConeDensity]; have := norm_pos_iff.mpr hz0; positivity
  smooth_log_density z hz := by
    rcases eq_or_ne z 0 with rfl | hz0
    · have hα1 : α = 1 := by
        by_contra hne; exact hz (by simp [Finsupp.mem_support_iff, sub_ne_zero.mpr hne])
      subst hα1
      simpa [coaxialConeDensity_one] using roundSphereMetric.smooth_log_density 0 (by simp)
    · have hlog : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w‖) z :=
        (contDiffAt_id.norm ℝ hz0).log (norm_ne_zero_iff.mpr hz0)
      have hcd1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ (2 * α))) z :=
        (contDiffAt_const.add
          ((contDiffAt_id.norm ℝ hz0).rpow_const_of_ne (norm_ne_zero_iff.mpr hz0))).log
          (by positivity)
      exact ((contDiffAt_const.add (contDiffAt_const.mul hlog)).add
        (contDiffAt_const.mul hcd1)).congr_of_eventuallyEq
        (coaxialConeDensity_log_eventuallyEq hα hz0)
  curvature_one z hz := by
    rcases eq_or_ne z 0 with rfl | hz0
    · have hα1 : α = 1 := by
        by_contra hne; exact hz (by simp [Finsupp.mem_support_iff, sub_ne_zero.mpr hne])
      subst hα1
      simpa [coaxialConeDensity_one] using roundSphereMetric.curvature_one 0 (by simp)
    · have hlog : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w‖) z :=
        (contDiffAt_id.norm ℝ hz0).log (norm_ne_zero_iff.mpr hz0)
      have hcd1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ (2 * α))) z :=
        (contDiffAt_const.add
          ((contDiffAt_id.norm ℝ hz0).rpow_const_of_ne (norm_ne_zero_iff.mpr hz0))).log
          (by positivity)
      rw [complexLaplacian_congr (coaxialConeDensity_log_eventuallyEq hα hz0),
        complexLaplacian_add (contDiffAt_const.add (contDiffAt_const.mul hlog))
          (contDiffAt_const.mul hcd1),
        complexLaplacian_add contDiffAt_const (contDiffAt_const.mul hlog),
        complexLaplacian_const, complexLaplacian_const_mul _ hlog,
        complexLaplacian_log_norm hz0, complexLaplacian_const_mul _ hcd1,
        complexLaplacian_log_one_add_norm_rpow α hz0]
      ring
  asymptotic_coe z₀ := by
    rcases eq_or_ne z₀ 0 with rfl | hz0
    · refine ⟨4 * α ^ 2, by positivity, ?_⟩
      have hcont : ContinuousAt (fun z : ℂ ↦ 4 * α ^ 2 / (1 + ‖z‖ ^ (2 * α)) ^ 2) 0 :=
        continuousAt_const.div ((continuousAt_const.add
          (continuous_norm.continuousAt.rpow_const (Or.inr (by positivity)))).pow 2)
          (by simp [Real.zero_rpow (by positivity : (2 * α) ≠ 0)])
      have ht : Tendsto (fun z : ℂ ↦ 4 * α ^ 2 / (1 + ‖z‖ ^ (2 * α)) ^ 2) (𝓝[≠] 0)
          (𝓝 (4 * α ^ 2)) := by
        simpa [Real.zero_rpow (by positivity : (2 * α) ≠ 0)] using
          hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hdiv0 : (Finsupp.single ((0 : ℂ) : OnePoint ℂ) (α - 1) +
          Finsupp.single (∞ : OnePoint ℂ) (α - 1)) ((0 : ℂ) : OnePoint ℂ) = α - 1 := by simp
      rw [hdiv0, sub_zero, coaxialConeDensity, ← mul_div_assoc,
        show 4 * α ^ 2 * ‖z‖ ^ (2 * α - 2) = ‖z‖ ^ (2 * α - 2) * (4 * α ^ 2) by ring,
        ← mul_assoc, ← Real.rpow_add hnz,
        show -(2 * (α - 1)) + (2 * α - 2) = 0 by ring, Real.rpow_zero, one_mul]
    · refine ⟨coaxialConeDensity α z₀, by
        rw [coaxialConeDensity]; have := norm_pos_iff.mpr hz0; positivity, ?_⟩
      have hdiv0 : (Finsupp.single ((0 : ℂ) : OnePoint ℂ) (α - 1) +
          Finsupp.single (∞ : OnePoint ℂ) (α - 1)) (z₀ : OnePoint ℂ) = 0 := by simp [hz0.symm]
      rw [hdiv0]
      have hcont : ContinuousAt (coaxialConeDensity α) z₀ :=
        (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
          (Or.inl (norm_ne_zero_iff.mpr hz0)))).div
          ((continuousAt_const.add (continuous_norm.continuousAt.rpow_const
            (Or.inl (norm_ne_zero_iff.mpr hz0)))).pow 2) (by positivity)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  asymptotic_infty := by
    refine ⟨4 * α ^ 2, by positivity, ?_⟩
    have hcont : ContinuousAt (fun w : ℂ ↦ 4 * α ^ 2 / (‖w‖ ^ (2 * α) + 1) ^ 2) 0 :=
      continuousAt_const.div (((continuous_norm.continuousAt.rpow_const
        (Or.inr (by positivity))).add continuousAt_const).pow 2)
        (by simp [Real.zero_rpow (by positivity : (2 * α) ≠ 0)])
    have ht : Tendsto (fun w : ℂ ↦ 4 * α ^ 2 / (‖w‖ ^ (2 * α) + 1) ^ 2) (𝓝[≠] 0)
        (𝓝 (4 * α ^ 2)) := by
      simpa [Real.zero_rpow (by positivity : (2 * α) ≠ 0)] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hdiv : (Finsupp.single ((0 : ℂ) : OnePoint ℂ) (α - 1) +
        Finsupp.single (∞ : OnePoint ℂ) (α - 1)) ∞ = α - 1 := by simp
    have h1 : ‖w‖ ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hnw _).ne'
    have hinv_add : 1 + (‖w‖ ^ (2 * α))⁻¹ = (‖w‖ ^ (2 * α) + 1) / ‖w‖ ^ (2 * α) := by
      field_simp [h1]
    have h3 : ‖w‖ ^ (-(2 * (α - 1)) - 4) * (‖w‖ ^ (2 * α - 2))⁻¹ * (‖w‖ ^ (2 * α)) ^ 2 = 1 := by
      rw [← Real.rpow_neg hnw.le, ← Real.rpow_natCast (‖w‖ ^ (2 * α)) 2,
        ← Real.rpow_mul hnw.le, ← Real.rpow_add hnw, ← Real.rpow_add hnw,
        show -(2 * (α - 1)) - 4 + -(2 * α - 2) + 2 * α * (2 : ℕ) = 0 by push_cast; ring,
        Real.rpow_zero]
    rw [hdiv, coaxialConeDensity, norm_inv, Real.inv_rpow hnw.le, Real.inv_rpow hnw.le,
      hinv_add, div_pow, div_div_eq_mul_div, ← mul_div_assoc]
    congr 1; linear_combination -4 * α ^ 2 * h3
  smooth_log_invDensity_zero hinf := by
    have hα1 : α = 1 := by
      by_contra hne; exact hinf (by simp [Finsupp.mem_support_iff, sub_ne_zero.mpr hne])
    subst hα1
    simpa [coaxialConeDensity_one] using roundSphereMetric.smooth_log_invDensity_zero (by simp)

/-- The density of `coaxialConeMetric α hα` is `coaxialConeDensity α`. -/
@[simp] lemma coaxialConeMetric_density (α : ℝ) (hα : 0 < α) :
    (coaxialConeMetric α hα).density = coaxialConeDensity α := by rfl

/-- The divisor of `coaxialConeMetric α hα` is `(α - 1)[0] + (α - 1)[∞]`. -/
@[simp] lemma coaxialConeMetric_divisor (α : ℝ) (hα : 0 < α) :
    (coaxialConeMetric α hα).divisor =
      Finsupp.single ((0 : ℂ) : OnePoint ℂ) (α - 1) +
        Finsupp.single (∞ : OnePoint ℂ) (α - 1) := by rfl

/-- Density of the `V₄`-quotient `(π, π, π)` cone spherical metric on `OnePoint ℂ` with
conical singularities of weight `-1 / 2` at `0`, `1`, and `∞`. -/
@[expose] def vFourDensity (ζ : ℂ) : ℝ :=
  1 / (2 * ‖ζ‖ * ‖1 - ζ‖ * (‖ζ‖ + ‖1 - ζ‖ + 1))

/-- Definitional unfolding of `vFourDensity`. -/
lemma vFourDensity_def (ζ : ℂ) :
    vFourDensity ζ = 1 / (2 * ‖ζ‖ * ‖1 - ζ‖ * (‖ζ‖ + ‖1 - ζ‖ + 1)) :=
  rfl

/-- Pullback identity showing that the `V₄`-covering map `w ↦ -(w² - 1)² / (4 w²)` pulls back
`vFourDensity` to `roundSphereDensity`. -/
theorem vFourDensity_pullback_eq_roundSphereDensity {w : ℂ} (hw0 : w ≠ 0) (hw4 : w ^ 4 ≠ 1) :
    vFourDensity (-(w ^ 2 - 1) ^ 2 / (4 * w ^ 2)) * ‖-(w ^ 4 - 1) / (2 * w ^ 3)‖ ^ 2 =
      roundSphereDensity w := by
  have h1sub : 1 - -(w ^ 2 - 1) ^ 2 / (4 * w ^ 2) = (w ^ 2 + 1) ^ 2 / (4 * w ^ 2) := by
    field_simp [hw0]; ring
  have hpar : ‖w ^ 2 - 1‖ ^ 2 + ‖w ^ 2 + 1‖ ^ 2 = 2 * (‖w‖ ^ 4 + 1) := by
    have h := parallelogram_law_with_norm (𝕜 := ℝ) (w ^ 2) (1 : ℂ)
    simp only [norm_pow, norm_one] at h; linarith [h]
  have hprod : ‖w ^ 2 - 1‖ * ‖w ^ 2 + 1‖ = ‖w ^ 4 - 1‖ := by
    rw [← norm_mul]; congr 1; ring
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hw4n : ‖w ^ 4 - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw4)
  have hm_ne : ‖w ^ 2 - 1‖ ≠ 0 := fun h ↦ hw4n (by rw [← hprod, h, zero_mul])
  have hp_ne : ‖w ^ 2 + 1‖ ≠ 0 := fun h ↦ hw4n (by rw [← hprod, h, mul_zero])
  rw [vFourDensity_def, h1sub, roundSphereDensity_def]
  simp only [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat]
  have hsum : ‖w ^ 2 - 1‖ ^ 2 / (4 * ‖w‖ ^ 2) + ‖w ^ 2 + 1‖ ^ 2 / (4 * ‖w‖ ^ 2) + 1 =
      (1 + ‖w‖ ^ 2) ^ 2 / (2 * ‖w‖ ^ 2) := by field_simp [hwn]; linarith [hpar]
  rw [hsum]
  have hmul : ‖w ^ 2 - 1‖ ^ 2 * ‖w ^ 2 + 1‖ ^ 2 = ‖w ^ 4 - 1‖ ^ 2 := by rw [← mul_pow, hprod]
  field_simp [hwn, hm_ne, hp_ne, (by positivity : (1 + ‖w‖ ^ 2) ^ 2 ≠ 0)]
  rw [← hmul]; ring

private lemma vFourDensity_pos_smooth_curvature {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : ζ ≠ 1) :
    0 < vFourDensity ζ ∧
      ContDiffAt ℝ 2 (fun u ↦ Real.log (vFourDensity u)) ζ ∧
      complexLaplacian (fun u ↦ Real.log (vFourDensity u)) ζ = -2 * vFourDensity ζ := by
  have h1z : 1 - ζ ≠ 0 := sub_ne_zero.mpr h1.symm
  have hpos : 0 < vFourDensity ζ := by
    rw [vFourDensity_def]; have := norm_pos_iff.mpr h0; have := norm_pos_iff.mpr h1z; positivity
  have hcd : ContDiffAt ℝ 2 (fun u ↦ Real.log (vFourDensity u)) ζ := by
    have hn1 : ContDiffAt ℝ 2 (fun u : ℂ ↦ ‖u‖) ζ := contDiffAt_id.norm ℝ h0
    have hn2 : ContDiffAt ℝ 2 (fun u : ℂ ↦ ‖1 - u‖) ζ :=
      (contDiffAt_const.sub contDiffAt_id).norm ℝ h1z
    have hden : ContDiffAt ℝ 2 (fun u : ℂ ↦ 2 * ‖u‖ * ‖1 - u‖ * (‖u‖ + ‖1 - u‖ + 1)) ζ :=
      ((contDiffAt_const.mul hn1).mul hn2).mul ((hn1.add hn2).add contDiffAt_const)
    exact (contDiffAt_const.div hden (by
      have := norm_pos_iff.mpr h0; have := norm_pos_iff.mpr h1z; positivity)).log hpos.ne'
  refine ⟨hpos, hcd, ?_⟩
  let a : ℂ := Complex.exp (Complex.log (1 - ζ) / 2)
  let b : ℂ := Complex.exp (Complex.log ζ / 2)
  have ha : a ^ 2 = 1 - ζ := by
    simp only [a, ← exp_natCast_mul]
    rw [show (2 : ℕ) * (Complex.log (1 - ζ) / 2) = Complex.log (1 - ζ) by push_cast; ring,
      Complex.exp_log h1z]
  have hb : b ^ 2 = ζ := by
    simp only [b, ← exp_natCast_mul]
    rw [show (2 : ℕ) * (Complex.log ζ / 2) = Complex.log ζ by push_cast; ring, Complex.exp_log h0]
  let w : ℂ := a + Complex.I * b
  have hwinv : w * (a - Complex.I * b) = 1 := by
    have : w * (a - Complex.I * b) = a ^ 2 + b ^ 2 := by
      simp only [w]; linear_combination -b ^ 2 * Complex.I_sq
    rw [this, ha, hb]; ring
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hwinv
  let p : ℂ → ℂ := fun u ↦ -(u ^ 2 - 1) ^ 2 / (4 * u ^ 2)
  have hpw : p w = ζ := by
    have hsub : w ^ 2 - 1 = 2 * Complex.I * b * w := by
      have : w * (w - (a - Complex.I * b)) = w ^ 2 - 1 := by linear_combination -hwinv
      rw [← this]; simp only [w]; ring
    simp only [p, hsub]; field_simp [hw0]; rw [Complex.I_sq, hb]; ring
  have hw4 : w ^ 4 ≠ 1 := fun h4 ↦ by
    rcases mul_eq_zero.mp (by linear_combination h4 : (w ^ 2 - 1) * (w ^ 2 + 1) = 0) with hm | hp
    · exact h0 (by rw [← hpw]; simp [p, hm])
    · have h1sub : 1 - p w = (w ^ 2 + 1) ^ 2 / (4 * w ^ 2) := by
        simp only [p]; field_simp [hw0]; ring
      exact h1z (by rw [← hpw, h1sub, hp]; simp)
  have hp_cd : ContDiffAt ℂ ⊤ p w :=
    (((contDiffAt_id.pow 2).sub contDiffAt_const).pow 2).neg.div
      (contDiffAt_const.mul (contDiffAt_id.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw0))
  have hp_hd (u : ℂ) (hu : u ≠ 0) : HasDerivAt p (-(u ^ 4 - 1) / (2 * u ^ 3)) u := by
    have hnum : HasDerivAt (fun t : ℂ ↦ -(t ^ 2 - 1) ^ 2) (-(2 * (u ^ 2 - 1) * (2 * u))) u := by
      have hsq : HasDerivAt (fun t : ℂ ↦ t ^ 2 - 1) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).sub_const (1 : ℂ)
      convert (hsq.pow 2).neg using 1; ring
    have hden : HasDerivAt (fun t : ℂ ↦ 4 * t ^ 2) (8 * u) u := by
      convert (hasDerivAt_pow 2 u).const_mul (4 : ℂ) using 1; ring
    refine (hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu))).congr_deriv ?_
    field_simp [hu]; ring
  have hdp_ne : deriv p w ≠ 0 := by
    rw [(hp_hd w hw0).deriv]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw4))
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hw0))
  have hpos_ev : ∀ᶠ u in 𝓝 (p w), 0 < vFourDensity u := by
    rw [hpw]
    filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1] with u hu0 hu1
    rw [vFourDensity_def]
    have := norm_pos_iff.mpr hu0; have := norm_pos_iff.mpr (sub_ne_zero.mpr hu1.symm); positivity
  have hpb := complexLaplacian_log_pullback hpos_ev (by rwa [hpw]) hp_cd hdp_ne
  have hev_w : (fun u ↦ Real.log (vFourDensity (p u) * ‖deriv p u‖ ^ 2)) =ᶠ[𝓝 w]
      fun u ↦ Real.log (roundSphereDensity u) := by
    have h4_ev : ∀ᶠ u : ℂ in 𝓝 w, u ^ 4 ≠ 1 :=
      (by fun_prop : ContinuousAt (fun u : ℂ ↦ u ^ 4) w).eventually_ne hw4
    filter_upwards [isOpen_ne.mem_nhds hw0, h4_ev] with u hu0 hu4
    rw [(hp_hd u hu0).deriv, vFourDensity_pullback_eq_roundSphereDensity hu0 hu4]
  have hcurv := hpb.2
  rw [complexLaplacian_congr hev_w, complexLaplacian_log_roundSphereDensity w,
    ← vFourDensity_pullback_eq_roundSphereDensity hw0 hw4, ← (hp_hd w hw0).deriv,
    show -(w ^ 2 - 1) ^ 2 / (4 * w ^ 2) = ζ from hpw, hpw] at hcurv
  exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdp_ne)) (by linarith [hcurv])

/-- The four conical points `{1, -1, i / √8, -i / √8}` of `canonicalFourThreePiConeMetric`. -/
@[expose] def canonicalFourThreePiFinset : Finset (OnePoint ℂ) := by
  classical
  exact {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ),
    ((Complex.I / (Real.sqrt 8 : ℂ)) : OnePoint ℂ),
    ((-(Complex.I / (Real.sqrt 8 : ℂ))) : OnePoint ℂ)}

private lemma mem_canonicalFourThreePiFinset_coe_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ canonicalFourThreePiFinset ↔ 1 - z ^ 2 = 0 ∨ 8 * z ^ 2 + 1 = 0 := by
  classical
  have hs : (Real.sqrt 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne'
  have hs2 : ((Real.sqrt 8 : ℂ)) ^ 2 = 8 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
  have h1 : 1 - z ^ 2 = 0 ↔ z = 1 ∨ z = -1 :=
    ⟨fun h ↦ (mul_eq_zero.mp (by linear_combination -h : (z - 1) * (z + 1) = 0)).imp
        sub_eq_zero.mp eq_neg_of_add_eq_zero_left,
      by rintro (rfl | rfl) <;> norm_num⟩
  have h2 : 8 * z ^ 2 + 1 = 0 ↔
      z = Complex.I / (Real.sqrt 8 : ℂ) ∨ z = -(Complex.I / (Real.sqrt 8 : ℂ)) := by
    have hfac : (z - Complex.I / (Real.sqrt 8 : ℂ)) * (z + Complex.I / (Real.sqrt 8 : ℂ)) =
        (8 * z ^ 2 + 1) / 8 := by field_simp [hs]; ring_nf; rw [hs2, Complex.I_sq]; ring
    exact ⟨fun h ↦ (mul_eq_zero.mp (by rw [hfac, h, zero_div])).imp
        sub_eq_zero.mp eq_neg_of_add_eq_zero_left,
      by rintro (rfl | rfl) <;> (field_simp [hs]; rw [hs2, Complex.I_sq]; ring)⟩
  simp only [canonicalFourThreePiFinset, Finset.mem_insert, Finset.mem_singleton,
    OnePoint.coe_eq_coe, h1, h2]
  tauto

/-- `canonicalFourThreePiFinset` has cardinality `4`. -/
lemma card_canonicalFourThreePiFinset : canonicalFourThreePiFinset.card = 4 := by
  classical
  let s : ℂ := Complex.I / (Real.sqrt 8 : ℂ)
  have hs_re : s.re = 0 := by simp [s, Complex.div_ofReal_re]
  have hs_im : s.im ≠ 0 := by
    simp [s, Complex.div_ofReal_im, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne']
  have hne_re (a b : ℂ) (ha : a.re ≠ 0) (hb : b.re = 0) :
      (a : OnePoint ℂ) ≠ (b : OnePoint ℂ) := fun h ↦ ha (by
    rw [congrArg Complex.re (OnePoint.coe_injective h), hb])
  have h34 : (s : OnePoint ℂ) ≠ ((-s : ℂ) : OnePoint ℂ) := fun h ↦ by
    have := congrArg Complex.im (OnePoint.coe_injective h)
    simp only [Complex.neg_im] at this; exact hs_im (by linarith)
  simp [canonicalFourThreePiFinset, s, h34, hne_re 1 s (by norm_num) hs_re,
    hne_re 1 (-s) (by norm_num) (by simp [hs_re]),
    hne_re (-1) s (by norm_num) hs_re, hne_re (-1) (-s) (by norm_num) (by simp [hs_re]),
    (by norm_num : ((1 : ℂ) : OnePoint ℂ) ≠ ((-1 : ℂ) : OnePoint ℂ))]

/-- Density of the explicit `(3π, 3π, 3π, 3π)` cone spherical metric obtained by pulling back
`vFourDensity` along `H(z) = -64 z² (1 - z²)³ / (8 z⁴ + 20 z² - 1)²`. -/
@[expose] def canonicalFourThreePiDensity (z : ℂ) : ℝ :=
  128 * ‖1 - z ^ 2‖ * ‖8 * z ^ 2 + 1‖ /
    (64 * ‖z‖ ^ 2 * ‖1 - z ^ 2‖ ^ 3 + ‖8 * z ^ 2 + 1‖ ^ 3 + ‖8 * z ^ 4 + 20 * z ^ 2 - 1‖ ^ 2)

private lemma canonicalFourThreePiDen_pos (z : ℂ) :
    0 < 64 * ‖z‖ ^ 2 * ‖1 - z ^ 2‖ ^ 3 + ‖8 * z ^ 2 + 1‖ ^ 3 +
      ‖8 * z ^ 4 + 20 * z ^ 2 - 1‖ ^ 2 := by
  by_cases hR : 8 * z ^ 2 + 1 = 0
  · have hQ : 8 * z ^ 4 + 20 * z ^ 2 - 1 ≠ 0 := fun hq ↦ by
      have : (27 : ℂ) = 0 := by linear_combination (8 * z ^ 2 + 19) * hR - 8 * hq
      norm_num at this
    have : 0 < ‖8 * z ^ 4 + 20 * z ^ 2 - 1‖ ^ 2 := pow_pos (norm_pos_iff.mpr hQ) 2; positivity
  · have : 0 < ‖8 * z ^ 2 + 1‖ ^ 3 := pow_pos (norm_pos_iff.mpr hR) 3; positivity

private lemma canonicalFourThreePiDensity_smooth_curvature {z₀ : ℂ}
    (hz₀ : (z₀ : OnePoint ℂ) ∉ canonicalFourThreePiFinset) :
    0 < canonicalFourThreePiDensity z₀ ∧
      ContDiffAt ℝ 2 (fun w ↦ Real.log (canonicalFourThreePiDensity w)) z₀ ∧
      complexLaplacian (fun w ↦ Real.log (canonicalFourThreePiDensity w)) z₀ =
        -2 * canonicalFourThreePiDensity z₀ := by
  have hne : 1 - z₀ ^ 2 ≠ 0 ∧ 8 * z₀ ^ 2 + 1 ≠ 0 := by
    rw [← not_or, ← mem_canonicalFourThreePiFinset_coe_iff]; exact hz₀
  have hpos_at (z : ℂ) (h1 : 1 - z ^ 2 ≠ 0) (h2 : 8 * z ^ 2 + 1 ≠ 0) :
      0 < canonicalFourThreePiDensity z :=
    div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr h1)) (norm_pos_iff.mpr h2))
      (canonicalFourThreePiDen_pos z)
  have hcd_at (z : ℂ) (h1 : 1 - z ^ 2 ≠ 0) (h2 : 8 * z ^ 2 + 1 ≠ 0) :
      ContDiffAt ℝ 2 (fun w ↦ Real.log (canonicalFourThreePiDensity w)) z := by
    have hn1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖1 - w ^ 2‖) z :=
      (contDiffAt_const.sub (contDiffAt_id.pow 2)).norm ℝ h1
    have hn2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖8 * w ^ 2 + 1‖) z :=
      ((contDiffAt_const.mul (contDiffAt_id.pow 2)).add contDiffAt_const).norm ℝ h2
    have hqsq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖8 * w ^ 4 + 20 * w ^ 2 - 1‖ ^ 2) z :=
      (contDiff_norm_sq ℝ).contDiffAt.comp z
        (((contDiffAt_const.mul (contDiffAt_id.pow 4)).add
          (contDiffAt_const.mul (contDiffAt_id.pow 2))).sub contDiffAt_const)
    have hnum := (contDiffAt_const (c := (128 : ℝ)).mul hn1).mul hn2
    have hden :=
      ((contDiffAt_const (c := (64 : ℝ)).mul (contDiff_norm_sq ℝ).contDiffAt).mul
        (hn1.pow 3)).add (hn2.pow 3) |>.add hqsq
    exact (hnum.div hden (canonicalFourThreePiDen_pos z).ne').log (hpos_at z h1 h2).ne'
  refine ⟨hpos_at z₀ hne.1 hne.2, hcd_at z₀ hne.1 hne.2, ?_⟩
  let H : ℂ → ℂ := fun z ↦ -64 * z ^ 2 * (1 - z ^ 2) ^ 3 / (8 * z ^ 4 + 20 * z ^ 2 - 1) ^ 2
  have h1H (z : ℂ) (hQ : 8 * z ^ 4 + 20 * z ^ 2 - 1 ≠ 0) :
      1 - H z = (8 * z ^ 2 + 1) ^ 3 / (8 * z ^ 4 + 20 * z ^ 2 - 1) ^ 2 := by
    simp only [H]; rw [one_sub_div (pow_ne_zero 2 hQ)]; congr 1; ring
  have hQ_hd (z : ℂ) :
      HasDerivAt (fun w : ℂ ↦ 8 * w ^ 4 + 20 * w ^ 2 - 1) (32 * z ^ 3 + 40 * z) z := by
    have h4 : HasDerivAt (fun w : ℂ ↦ 8 * w ^ 4) (32 * z ^ 3) z := by
      convert (hasDerivAt_pow 4 z).const_mul (8 : ℂ) using 1; ring
    have h2 : HasDerivAt (fun w : ℂ ↦ 20 * w ^ 2) (40 * z) z := by
      convert (hasDerivAt_pow 2 z).const_mul (20 : ℂ) using 1; ring
    exact (h4.add h2).sub_const 1
  have hH_hd (z : ℂ) (hQ : 8 * z ^ 4 + 20 * z ^ 2 - 1 ≠ 0) :
      HasDerivAt H (128 * z * (1 - z ^ 2) ^ 2 * (8 * z ^ 2 + 1) ^ 2 /
        (8 * z ^ 4 + 20 * z ^ 2 - 1) ^ 3) z := by
    have hP : HasDerivAt (fun w : ℂ ↦ -64 * w ^ 2 * (1 - w ^ 2) ^ 3)
        (-128 * z * (1 - z ^ 2) ^ 3 + 384 * z ^ 3 * (1 - z ^ 2) ^ 2) z := by
      have ha : HasDerivAt (fun w : ℂ ↦ -64 * w ^ 2) (-128 * z) z := by
        convert (hasDerivAt_pow 2 z).const_mul (-64 : ℂ) using 1; ring
      have hb : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ 3) (-6 * z * (1 - z ^ 2) ^ 2) z := by
        have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
          convert (hasDerivAt_pow 2 z).const_sub (1 : ℂ) using 1; ring
        convert h1.pow 3 using 1; ring
      refine (ha.mul hb).congr_deriv ?_; ring
    have hD : HasDerivAt (fun w : ℂ ↦ (8 * w ^ 4 + 20 * w ^ 2 - 1) ^ 2)
        (2 * (8 * z ^ 4 + 20 * z ^ 2 - 1) * (32 * z ^ 3 + 40 * z)) z := by
      convert (hQ_hd z).pow 2 using 1; ring
    refine (hP.div hD (pow_ne_zero 2 hQ)).congr_deriv ?_; field_simp [hQ]; ring
  have hpull (z : ℂ) (hz : z ≠ 0) (h1 : 1 - z ^ 2 ≠ 0) (h2 : 8 * z ^ 2 + 1 ≠ 0)
      (hQ : 8 * z ^ 4 + 20 * z ^ 2 - 1 ≠ 0) :
      vFourDensity (H z) * ‖deriv H z‖ ^ 2 = canonicalFourThreePiDensity z := by
    rw [(hH_hd z hQ).deriv, vFourDensity_def, h1H z hQ, canonicalFourThreePiDensity]
    simp only [H, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat]
    have hnz := norm_ne_zero_iff.mpr hz
    have hn1 := norm_ne_zero_iff.mpr h1
    have hn2 := norm_ne_zero_iff.mpr h2
    have hnQ := norm_ne_zero_iff.mpr hQ
    have hnQ2 : ‖8 * z ^ 4 + 20 * z ^ 2 - 1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnQ
    rw [← add_div, div_add_one hnQ2]
    field_simp [hnz, hn1, hn2, hnQ, hnQ2, (canonicalFourThreePiDen_pos z).ne']
    rw [mul_assoc, mul_div_cancel_left₀ _ (by convert hnQ using 2; ring)]; ring
  have hcurv_good (z : ℂ) (hz : z ≠ 0) (h1 : 1 - z ^ 2 ≠ 0) (h2 : 8 * z ^ 2 + 1 ≠ 0)
      (hQ : 8 * z ^ 4 + 20 * z ^ 2 - 1 ≠ 0) :
      complexLaplacian (fun w ↦ Real.log (canonicalFourThreePiDensity w)) z =
        -2 * canonicalFourThreePiDensity z := by
    have hHz0 : H z ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz))
      (pow_ne_zero 3 h1)) (pow_ne_zero 2 hQ)
    have hHz1 : H z ≠ 1 := fun heq ↦ by
      have := h1H z hQ; rw [heq, sub_self] at this
      exact div_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 2 hQ) this.symm
    have hdH_ne : deriv H z ≠ 0 := by
      rw [(hH_hd z hQ).deriv]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz) (pow_ne_zero 2 h1))
        (pow_ne_zero 2 h2)) (pow_ne_zero 3 hQ)
    have hH_cd : ContDiffAt ℂ ⊤ H z :=
      ((contDiffAt_const.mul (contDiffAt_id.pow 2)).mul
        ((contDiffAt_const.sub (contDiffAt_id.pow 2)).pow 3)).div
        ((((contDiffAt_const.mul (contDiffAt_id.pow 4)).add
          (contDiffAt_const.mul (contDiffAt_id.pow 2))).sub contDiffAt_const).pow 2)
        (pow_ne_zero 2 hQ)
    obtain ⟨_, hv_cd, hv_curv⟩ := vFourDensity_pos_smooth_curvature hHz0 hHz1
    have hv_pos_ev : ∀ᶠ u in 𝓝 (H z), 0 < vFourDensity u := by
      filter_upwards [isOpen_ne.mem_nhds hHz0, isOpen_ne.mem_nhds hHz1] with u hu0 hu1
      exact (vFourDensity_pos_smooth_curvature hu0 hu1).1
    have hpb := complexLaplacian_log_pullback hv_pos_ev hv_cd hH_cd hdH_ne
    have hev : (fun w ↦ Real.log (canonicalFourThreePiDensity w)) =ᶠ[𝓝 z]
        fun w ↦ Real.log (vFourDensity (H w) * ‖deriv H w‖ ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds hz,
        (by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 - w ^ 2) z).eventually_ne h1,
        (by fun_prop : ContinuousAt (fun w : ℂ ↦ 8 * w ^ 2 + 1) z).eventually_ne h2,
        (by fun_prop : ContinuousAt (fun w : ℂ ↦ 8 * w ^ 4 + 20 * w ^ 2 - 1) z).eventually_ne hQ]
        with w hw hw1 hw2 hwQ
      rw [hpull w hw hw1 hw2 hwQ]
    rw [complexLaplacian_congr hev, hpb.2, hv_curv, ← hpull z hz h1 h2 hQ]; ring
  have hQ_ev : ∀ᶠ z : ℂ in 𝓝[≠] z₀, 8 * z ^ 4 + 20 * z ^ 2 - 1 ≠ 0 := by
    by_cases hQ0 : 8 * z₀ ^ 4 + 20 * z₀ ^ 2 - 1 = 0
    · have hQd_ne : 32 * z₀ ^ 3 + 40 * z₀ ≠ 0 := fun h0 ↦ by
        rcases mul_eq_zero.mp (by linear_combination h0 : 8 * z₀ * (4 * z₀ ^ 2 + 5) = 0) with
          hz | h45
        · have : z₀ = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
          subst this; norm_num at hQ0
        · have : (27 : ℂ) = 0 := by linear_combination (4 * z₀ ^ 2 + 5) * h45 - 2 * hQ0
          norm_num at this
      filter_upwards [(hasDerivAt_iff_tendsto_slope.mp (hQ_hd z₀)).eventually
        (isOpen_ne.mem_nhds hQd_ne), self_mem_nhdsWithin] with z hz _ hQz
      exact hz (by simp [slope_def_field, hQz, hQ0])
    · exact nhdsWithin_le_nhds
        ((by fun_prop : ContinuousAt (fun w : ℂ ↦ 8 * w ^ 4 + 20 * w ^ 2 - 1) z₀).eventually_ne hQ0)
  have hev_curv : ∀ᶠ z : ℂ in 𝓝[≠] z₀,
      complexLaplacian (fun w ↦ Real.log (canonicalFourThreePiDensity w)) z =
        -2 * canonicalFourThreePiDensity z := by
    filter_upwards [eventually_nhdsWithin_avoid_finite (Set.finite_singleton 0) z₀,
      nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 - w ^ 2) z₀).eventually_ne
        hne.1),
      nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun w : ℂ ↦ 8 * w ^ 2 + 1) z₀).eventually_ne
        hne.2), hQ_ev] with z hz h1 h2 hQ
    exact hcurv_good z hz h1 h2 hQ
  have hcont_den : ContinuousAt canonicalFourThreePiDensity z₀ := by
    have hev : canonicalFourThreePiDensity =ᶠ[𝓝 z₀]
        fun w ↦ Real.exp (Real.log (canonicalFourThreePiDensity w)) := by
      filter_upwards [(by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 - w ^ 2) z₀).eventually_ne hne.1,
        (by fun_prop : ContinuousAt (fun w : ℂ ↦ 8 * w ^ 2 + 1) z₀).eventually_ne hne.2]
        with w h1 h2
      exact (Real.exp_log (hpos_at w h1 h2)).symm
    exact (Real.continuous_exp.continuousAt.comp
      (hcd_at z₀ hne.1 hne.2).continuousAt).congr hev.symm
  exact tendsto_nhds_unique
    ((continuousAt_complexLaplacian (hcd_at z₀ hne.1 hne.2)).tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds.mul (hcont_den.tendsto.mono_left nhdsWithin_le_nhds)).congr'
      (hev_curv.mono fun _ h ↦ h.symm))

private def canonicalFourThreePiInvDensity (w : ℂ) : ℝ :=
  128 * ‖w ^ 2 - 1‖ * ‖8 + w ^ 2‖ /
    (64 * ‖w ^ 2 - 1‖ ^ 3 + ‖w‖ ^ 2 * ‖8 + w ^ 2‖ ^ 3 + ‖8 + 20 * w ^ 2 - w ^ 4‖ ^ 2)

private lemma canonicalFourThreePiInvDensity_eq {w : ℂ} (hw : w ≠ 0) :
    canonicalFourThreePiInvDensity w = ‖w‖ ^ (-4 : ℝ) * canonicalFourThreePiDensity w⁻¹ := by
  rw [canonicalFourThreePiInvDensity, canonicalFourThreePiDensity, rpow_neg_four (norm_nonneg w)]
  have h1 : 1 - (w⁻¹) ^ 2 = (w ^ 2 - 1) / w ^ 2 := by field_simp [hw]
  have h2 : 8 * (w⁻¹) ^ 2 + 1 = (8 + w ^ 2) / w ^ 2 := by field_simp [hw]
  have h3 : 8 * (w⁻¹) ^ 4 + 20 * (w⁻¹) ^ 2 - 1 = (8 + 20 * w ^ 2 - w ^ 4) / w ^ 4 := by
    field_simp [hw]
  rw [h1, h2, h3]; simp only [norm_div, norm_inv, norm_pow, div_pow]
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hd : 0 < 64 * ‖w ^ 2 - 1‖ ^ 3 + ‖w‖ ^ 2 * ‖8 + w ^ 2‖ ^ 3 +
      ‖8 + 20 * w ^ 2 - w ^ 4‖ ^ 2 := by
    have hpos := canonicalFourThreePiDen_pos w⁻¹
    rw [h1, h2, h3] at hpos; simp only [norm_div, norm_inv, norm_pow, div_pow] at hpos
    have : (64 * ‖w ^ 2 - 1‖ ^ 3 + ‖w‖ ^ 2 * ‖8 + w ^ 2‖ ^ 3 + ‖8 + 20 * w ^ 2 - w ^ 4‖ ^ 2) /
        ‖w‖ ^ 8 > 0 := by convert hpos using 1; field_simp [hwn]
    exact (div_pos_iff_of_pos_right (pow_pos (norm_pos_iff.mpr hw) 8)).mp this
  field_simp [hwn, hd.ne']

/-- The explicit `(3π, 3π, 3π, 3π)` cone spherical metric on `OnePoint ℂ` with conical support
`canonicalFourThreePiFinset = {1, -1, i / √8, -i / √8}`. -/
def canonicalFourThreePiMetric : ConeSphericalMetric where
  density := canonicalFourThreePiDensity
  divisor := fourThreePiDivisor canonicalFourThreePiFinset
  gt_neg_one p := by
    by_cases hp : p ∈ canonicalFourThreePiFinset
    · rw [fourThreePiDivisor_apply_of_mem hp]; norm_num
    · rw [fourThreePiDivisor_apply_of_notMem hp]; norm_num
  density_eq_zero z hz := by
    rw [support_fourThreePiDivisor, mem_canonicalFourThreePiFinset_coe_iff] at hz
    rcases hz with h | h <;> simp [canonicalFourThreePiDensity, h]
  density_pos z hz := by
    rw [support_fourThreePiDivisor] at hz; exact (canonicalFourThreePiDensity_smooth_curvature hz).1
  smooth_log_density z hz := by
    rw [support_fourThreePiDivisor] at hz
    exact (canonicalFourThreePiDensity_smooth_curvature hz).2.1
  curvature_one z hz := by
    rw [support_fourThreePiDivisor] at hz
    exact (canonicalFourThreePiDensity_smooth_curvature hz).2.2
  asymptotic_coe z₀ := by
    by_cases hz₀ : (z₀ : OnePoint ℂ) ∈ canonicalFourThreePiFinset
    · rw [fourThreePiDivisor_apply_of_mem hz₀]
      have hcont_den : ContinuousAt (fun z : ℂ ↦ 64 * ‖z‖ ^ 2 * ‖1 - z ^ 2‖ ^ 3 +
          ‖8 * z ^ 2 + 1‖ ^ 3 + ‖8 * z ^ 4 + 20 * z ^ 2 - 1‖ ^ 2) z₀ := by fun_prop
      have hasymp {c : ℝ} {f₁ f₂ : ℂ → ℂ} (hc : 0 < c) (hf₁ : ContinuousAt f₁ z₀)
          (hf₂ : ContinuousAt f₂ z₀) (h1 : f₁ z₀ ≠ 0) (h2 : f₂ z₀ ≠ 0)
          (heq : ∀ z : ℂ, 128 * ‖1 - z ^ 2‖ * ‖8 * z ^ 2 + 1‖ =
            c * ‖z - z₀‖ * ‖f₁ z‖ * ‖f₂ z‖) :
          ∃ L > 0, Tendsto (fun z : ℂ ↦ ‖z - z₀‖ ^ (-(2 * (1 / 2 : ℝ))) *
            canonicalFourThreePiDensity z) (𝓝[≠] z₀) (𝓝 L) := by
        let g : ℂ → ℝ := fun z ↦ c * ‖f₁ z‖ * ‖f₂ z‖ /
          (64 * ‖z‖ ^ 2 * ‖1 - z ^ 2‖ ^ 3 + ‖8 * z ^ 2 + 1‖ ^ 3 + ‖8 * z ^ 4 + 20 * z ^ 2 - 1‖ ^ 2)
        refine ⟨g z₀, div_pos (mul_pos (mul_pos hc (norm_pos_iff.mpr h1)) (norm_pos_iff.mpr h2))
          (canonicalFourThreePiDen_pos z₀), ?_⟩
        have hgc : ContinuousAt g z₀ :=
          ((continuousAt_const.mul (continuous_norm.continuousAt.comp hf₁)).mul
            (continuous_norm.continuousAt.comp hf₂)).div hcont_den
            (canonicalFourThreePiDen_pos z₀).ne'
        refine (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hn : ‖z - z₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
        rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
          canonicalFourThreePiDensity, heq z]
        dsimp only [g]; field_simp [hn]
      rcases (mem_canonicalFourThreePiFinset_coe_iff z₀).mp hz₀ with h1 | h2
      · have hnz1 : z₀ + z₀ ≠ 0 := fun h ↦ by
          have : z₀ = 0 := by linear_combination h / 2
          subst this; norm_num at h1
        have hnz2 : 8 * z₀ ^ 2 + 1 ≠ 0 := fun h ↦ by
          have : (9 : ℂ) = 0 := by linear_combination 8 * h1 + h
          norm_num at this
        exact hasymp (c := 128) (f₁ := fun z ↦ z + z₀) (f₂ := fun z ↦ 8 * z ^ 2 + 1)
          (by norm_num) (by fun_prop) (by fun_prop) hnz1 hnz2 fun z ↦ by
          have hfac : 1 - z ^ 2 = -(z - z₀) * (z + z₀) := by linear_combination h1
          rw [hfac, norm_mul, norm_neg]; ring
      · have hnz1 : 1 - z₀ ^ 2 ≠ 0 := fun h ↦ by
          have : (9 : ℂ) = 0 := by linear_combination 8 * h + h2
          norm_num at this
        have hnz2 : z₀ + z₀ ≠ 0 := fun h ↦ by
          have : z₀ = 0 := by linear_combination h / 2
          subst this; norm_num at h2
        exact hasymp (c := 1024) (f₁ := fun z ↦ 1 - z ^ 2) (f₂ := fun z ↦ z + z₀)
          (by norm_num) (by fun_prop) (by fun_prop) hnz1 hnz2 fun z ↦ by
          have hfac : 8 * z ^ 2 + 1 = 8 * (z - z₀) * (z + z₀) := by linear_combination h2
          rw [hfac, norm_mul, norm_mul, Complex.norm_ofNat]; ring
    · rw [fourThreePiDivisor_apply_of_notMem hz₀]
      have hcont : ContinuousAt canonicalFourThreePiDensity z₀ :=
        (((continuousAt_const.mul (continuous_norm.continuousAt.comp (by fun_prop))).mul
          (continuous_norm.continuousAt.comp (by fun_prop))).div
          (by fun_prop) (canonicalFourThreePiDen_pos z₀).ne')
      exact ⟨canonicalFourThreePiDensity z₀, (canonicalFourThreePiDensity_smooth_curvature hz₀).1,
        by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds⟩
  asymptotic_infty := by
    have hinf_notMem : (∞ : OnePoint ℂ) ∉ canonicalFourThreePiFinset := by
      classical simp [canonicalFourThreePiFinset, OnePoint.infty_ne_coe]
    rw [fourThreePiDivisor_apply_of_notMem hinf_notMem]
    have hval0 : canonicalFourThreePiInvDensity 0 = 8 := by
      simp [canonicalFourThreePiInvDensity]; norm_num
    have hcont : ContinuousAt canonicalFourThreePiInvDensity 0 :=
      ((continuousAt_const.mul (continuous_norm.continuousAt.comp (by fun_prop))).mul
        (continuous_norm.continuousAt.comp (by fun_prop))).div (by fun_prop) (by norm_num)
    refine ⟨8, by norm_num, ((hval0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [canonicalFourThreePiInvDensity_eq hw]
  smooth_log_invDensity_zero _ := by
    have hval0 : canonicalFourThreePiInvDensity 0 = 8 := by
      simp [canonicalFourThreePiInvDensity]; norm_num
    have hn1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w ^ 2 - 1‖) 0 :=
      ((contDiffAt_id.pow 2).sub contDiffAt_const).norm ℝ (by norm_num)
    have hn2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖8 + w ^ 2‖) 0 :=
      (contDiffAt_const.add (contDiffAt_id.pow 2)).norm ℝ (by norm_num)
    have hq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖8 + 20 * w ^ 2 - w ^ 4‖ ^ 2) 0 :=
      (contDiff_norm_sq ℝ).contDiffAt.comp 0
        ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))).sub
          (contDiffAt_id.pow 4))
    have hcd : ContDiffAt ℝ 2 (fun w ↦ Real.log (canonicalFourThreePiInvDensity w)) 0 :=
      (((contDiffAt_const.mul hn1).mul hn2).div
        (((contDiffAt_const.mul (hn1.pow 3)).add
          ((contDiff_norm_sq ℝ).contDiffAt.mul (hn2.pow 3))).add hq) (by norm_num)).log
        (by simp; norm_num)
    refine ⟨canonicalFourThreePiInvDensity, hcd, by rw [hval0]; norm_num, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact canonicalFourThreePiInvDensity_eq hw

/-- The divisor of `canonicalFourThreePiMetric` is
`fourThreePiDivisor canonicalFourThreePiFinset`. -/
@[simp] lemma canonicalFourThreePiMetric_divisor :
    canonicalFourThreePiMetric.divisor = fourThreePiDivisor canonicalFourThreePiFinset := by rfl

/-- A cone spherical metric is a `(3π, 3π, 3π, 3π)` metric if its divisor is `fourThreePiDivisor S`
for a four-element subset `S ⊆ OnePoint ℂ`. -/
@[expose] def ConeSphericalMetric.IsFourThreePiConeMetric (g : ConeSphericalMetric) : Prop :=
  ∃ S : Finset (OnePoint ℂ), S.card = 4 ∧ g.divisor = fourThreePiDivisor S

/-- Definitional characterization of `ConeSphericalMetric.IsFourThreePiConeMetric`. -/
lemma isFourThreePiConeMetric_iff {g : ConeSphericalMetric} :
    g.IsFourThreePiConeMetric ↔
      ∃ S : Finset (OnePoint ℂ), S.card = 4 ∧ g.divisor = fourThreePiDivisor S :=
  Iff.rfl

/-- Möbius pullback preserves `(3π, 3π, 3π, 3π)` cone spherical metrics. -/
lemma ConeSphericalMetric.IsFourThreePiConeMetric.pullback {g : ConeSphericalMetric}
    (hg : g.IsFourThreePiConeMetric) (A : GL (Fin 2) ℂ) :
    (g.pullback A).IsFourThreePiConeMetric := by
  rcases hg with ⟨S, hcard, hdiv⟩
  refine ⟨S.map (MulAction.toPerm A).symm.toEmbedding, by simp [hcard], ?_⟩
  rw [ConeSphericalMetric.divisor_pullback, hdiv, pullbackDivisor_fourThreePiDivisor]

/-- The space of `(3π, 3π, 3π, 3π)` cone spherical metrics on `OnePoint ℂ`, equipped with the
subspace topology from `ConeSphericalMetric`. -/
abbrev FourThreePiConeMetric : Type :=
  {g : ConeSphericalMetric // g.IsFourThreePiConeMetric}

/-- Möbius pullback on `FourThreePiConeMetric`. -/
def FourThreePiConeMetric.pullback (g : FourThreePiConeMetric) (A : GL (Fin 2) ℂ) :
    FourThreePiConeMetric :=
  ⟨g.val.pullback A, g.property.pullback A⟩

/-- Underlying cone spherical metric of `g.pullback A`. -/
@[simp] lemma FourThreePiConeMetric.val_pullback (g : FourThreePiConeMetric) (A : GL (Fin 2) ℂ) :
    (g.pullback A).val = g.val.pullback A := by rfl

/-- The explicit `(3π, 3π, 3π, 3π)` cone spherical metric as an element of
`FourThreePiConeMetric`. -/
def canonicalFourThreePiConeMetric : FourThreePiConeMetric :=
  ⟨canonicalFourThreePiMetric, ⟨canonicalFourThreePiFinset, card_canonicalFourThreePiFinset, rfl⟩⟩

/-- The underlying cone spherical metric of `canonicalFourThreePiConeMetric`. -/
@[simp] theorem canonicalFourThreePiConeMetric_val :
    canonicalFourThreePiConeMetric.val = canonicalFourThreePiMetric := by rfl

/-- `FourThreePiConeMetric` is nonempty, witnessed by `canonicalFourThreePiConeMetric`. -/
instance instNonemptyFourThreePiConeMetric : Nonempty FourThreePiConeMetric :=
  ⟨canonicalFourThreePiConeMetric⟩

/-- Setoid of Möbius equivalence on `FourThreePiConeMetric`. -/
@[expose] def fourThreePiSetoid : Setoid FourThreePiConeMetric where
  r g₁ g₂ := IsMobiusEquivConeMetric g₁.val g₂.val
  iseqv :=
    ⟨fun g ↦ IsMobiusEquivConeMetric.refl g.val,
      fun h ↦ IsMobiusEquivConeMetric.symm h,
      fun h₁ h₂ ↦ IsMobiusEquivConeMetric.trans h₁ h₂⟩

/-- Moduli space of `(3π, 3π, 3π, 3π)` cone spherical metrics on `OnePoint ℂ` modulo Möbius
transformations, equipped with the quotient topology. -/
@[expose] def FourThreePiModuli : Type :=
  Quotient fourThreePiSetoid

/-- Quotient topology on `FourThreePiModuli`. -/
instance instTopologicalSpaceFourThreePiModuli : TopologicalSpace FourThreePiModuli :=
  inferInstanceAs (TopologicalSpace (Quotient fourThreePiSetoid))

/-- Canonical quotient projection `FourThreePiConeMetric → FourThreePiModuli`. -/
@[expose] def FourThreePiModuli.mk (g : FourThreePiConeMetric) : FourThreePiModuli :=
  Quotient.mk fourThreePiSetoid g

/-- Two `(3π, 3π, 3π, 3π)` cone metrics define the same point of `FourThreePiModuli` iff they are
Möbius equivalent. -/
theorem FourThreePiModuli.mk_eq_mk {g₁ g₂ : FourThreePiConeMetric} :
    FourThreePiModuli.mk g₁ = FourThreePiModuli.mk g₂ ↔ IsMobiusEquivConeMetric g₁.val g₂.val :=
  Quotient.eq (r := fourThreePiSetoid)

/-- Möbius pullback descends trivially to `FourThreePiModuli`. -/
@[simp] theorem FourThreePiModuli.mk_pullback (g : FourThreePiConeMetric) (A : GL (Fin 2) ℂ) :
    FourThreePiModuli.mk (g.pullback A) = FourThreePiModuli.mk g :=
  (FourThreePiModuli.mk_eq_mk).mpr
    ⟨A⁻¹, by rw [FourThreePiConeMetric.val_pullback, ConeSphericalMetric.pullback_mul,
      mul_inv_cancel, ConeSphericalMetric.pullback_one]⟩

/-- `FourThreePiModuli` is nonempty. -/
instance instNonemptyFourThreePiModuli : Nonempty FourThreePiModuli :=
  ⟨FourThreePiModuli.mk canonicalFourThreePiConeMetric⟩

/-! ### 5. Sharpness witnesses (under standard Lean axioms) -/

/-- The round spherical metric is not a `(3π, 3π, 3π, 3π)` cone spherical metric (its divisor
support is empty rather than having cardinality `4`). -/
theorem not_isFourThreePiConeMetric_roundSphereMetric :
    ¬ roundSphereMetric.IsFourThreePiConeMetric := by
  rintro ⟨S, hcard, hdiv⟩
  have hsupp : S = ∅ := by
    simpa [roundSphereMetric_divisor] using (congrArg Finsupp.support hdiv).symm
  simp [hsupp] at hcard

/-- No coaxial cone spherical metric is a `(3π, 3π, 3π, 3π)` cone spherical metric (its divisor
support has cardinality at most `2`). -/
theorem not_isFourThreePiConeMetric_coaxial (α : ℝ) (hα : 0 < α) :
    ¬ (coaxialConeMetric α hα).IsFourThreePiConeMetric := by
  classical
  rintro ⟨S, hcard, hdiv⟩
  have hsub : (coaxialConeMetric α hα).divisor.support ⊆
      ({((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} : Finset (OnePoint ℂ)) := by
    intro p hp
    simp only [coaxialConeMetric_divisor, Finsupp.mem_support_iff, add_apply,
      Finsupp.single_apply] at hp
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [hnot.1, hnot.2] at hp
  have hle : S.card ≤ 2 := by
    rw [← support_fourThreePiDivisor S, ← hdiv]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-- There exists a `(3π, 3π, 3π, 3π)` cone spherical metric with a conical singularity of weight
`1 / 2` at `∞` (obtained by moving `1 ↦ ∞` in `canonicalFourThreePiConeMetric`). -/
theorem exists_fourThreePiConeMetric_infty_mem_support :
    ∃ g : FourThreePiConeMetric,
      g.val.divisor ∞ = 1 / 2 ∧ (∞ : OnePoint ℂ) ∈ g.val.divisor.support := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => -1
  let A : GL (Fin 2) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M (by simp [Matrix.det_fin_two, M])
  have hAinf : A • (∞ : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [OnePoint.smul_infty_eq_ite]; simp [A, M]
  have h1 : canonicalFourThreePiConeMetric.val.divisor ((1 : ℂ) : OnePoint ℂ) = 1 / 2 :=
    fourThreePiDivisor_apply_of_mem
      ((mem_canonicalFourThreePiFinset_coe_iff 1).mpr (Or.inl (by norm_num)))
  refine ⟨canonicalFourThreePiConeMetric.pullback A, ?_, ?_⟩
  · rw [FourThreePiConeMetric.val_pullback, ConeSphericalMetric.divisor_pullback_apply, hAinf, h1]
  · rw [Finsupp.mem_support_iff, FourThreePiConeMetric.val_pullback,
      ConeSphericalMetric.divisor_pullback_apply, hAinf, h1]
    norm_num

end TauCeti.RiemannSurface
