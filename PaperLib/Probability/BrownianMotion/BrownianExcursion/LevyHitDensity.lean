module

public import PaperLib.Probability.BrownianExcursion.Defs
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Chi.Gaussian

import PaperLib.Probability.BrownianMotion.ExcursionPath
import PaperLib.Probability.BrownianMotion.StrongMarkov
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Heat Kernel, Lévy First-Passage Density, and 1D Reflection Law

This module develops the one-dimensional Gaussian heat kernel (`heatGaussDensity`), the Lévy
first-passage density (`levyHitDensity`), the three-dimensional Bessel transition density
(`bessel3TransitionDensity`), the Lévy convolution identity, the three-dimensional spherical
Gaussian transition integral, and the one-dimensional Brownian joint reflection law on `[0, 1]`,
all under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-- One-dimensional Gaussian heat kernel `t, x ↦ (1 / √(2 π t)) exp (-x² / (2 t))` for `t > 0`,
and `0` for `t ≤ 0`. -/
def heatGaussDensity (t x : ℝ) : ℝ :=
  if 0 < t then (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-x ^ 2 / (2 * t)) else 0

/-- Definitional expansion of `heatGaussDensity`. -/
theorem heatGaussDensity_def (t x : ℝ) : heatGaussDensity t x =
    if 0 < t then (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-x ^ 2 / (2 * t)) else 0 := by
  rfl

/-- Explicit formula for `heatGaussDensity t x` when `0 < t`. -/
@[simp, grind =] theorem heatGaussDensity_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatGaussDensity t x = (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-x ^ 2 / (2 * t)) := by
  rw [heatGaussDensity_def, ite_eq_left_iff]; exact fun h ↦ absurd ht h

/-- `heatGaussDensity t x = 0` when `t ≤ 0`. -/
@[simp, grind =]
theorem heatGaussDensity_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ) : heatGaussDensity t x = 0 := by
  rw [heatGaussDensity_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_lt.mpr ht)

/-- Nonnegativity of `heatGaussDensity`. -/
theorem heatGaussDensity_nonneg (t x : ℝ) : 0 ≤ heatGaussDensity t x := by
  by_cases ht : 0 < t
  · rw [heatGaussDensity_of_pos ht]; positivity
  · rw [heatGaussDensity_of_nonpos (not_lt.mp ht)]

/-- Strict positivity of `heatGaussDensity` when `0 < t`. -/
theorem heatGaussDensity_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < heatGaussDensity t x := by
  rw [heatGaussDensity_of_pos ht]; positivity

/-- Symmetry `heatGaussDensity t (-x) = heatGaussDensity t x`. -/
@[simp]
theorem heatGaussDensity_neg (t x : ℝ) : heatGaussDensity t (-x) = heatGaussDensity t x := by
  simp [heatGaussDensity_def]

/-- Equality `heatGaussDensity t |x| = heatGaussDensity t x`. -/
@[simp] theorem heatGaussDensity_abs (t x : ℝ) : heatGaussDensity t |x| = heatGaussDensity t x := by
  simp [heatGaussDensity_def, sq_abs]

/-- Agreement of `heatGaussDensity` with Mathlib's `gaussianPDFReal` for positive variance. -/
theorem heatGaussDensity_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatGaussDensity t x = gaussianPDFReal 0 (NNReal.mk t ht.le) x := by
  rw [heatGaussDensity_of_pos ht, congr_fun (gaussianPDFReal_def 0 (NNReal.mk t ht.le)) x]
  simp [one_div]

/-- Continuity of `heatGaussDensity t`. -/
@[fun_prop] theorem continuous_heatGaussDensity (t : ℝ) : Continuous (heatGaussDensity t) := by
  by_cases ht : 0 < t
  · rw [show heatGaussDensity t = fun x ↦
      (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-x ^ 2 / (2 * t)) from
      funext (heatGaussDensity_of_pos ht)]; fun_prop
  · rw [show heatGaussDensity t = fun _ ↦ 0 from funext (heatGaussDensity_of_nonpos (not_lt.mp ht))]
    exact continuous_const

/-- Measurability of `heatGaussDensity t`. -/
@[fun_prop] theorem measurable_heatGaussDensity (t : ℝ) : Measurable (heatGaussDensity t) :=
  (continuous_heatGaussDensity t).measurable

/-- Lévy first-passage density `z, t ↦ (z / √(2 π t³)) exp (-z² / (2 t))` for `t > 0`,
and `0` for `t ≤ 0`. -/
def levyHitDensity (z t : ℝ) : ℝ :=
  if 0 < t then (z / Real.sqrt (2 * Real.pi * t ^ 3)) * Real.exp (-z ^ 2 / (2 * t)) else 0

/-- Definitional expansion of `levyHitDensity`. -/
theorem levyHitDensity_def (z t : ℝ) : levyHitDensity z t =
    if 0 < t then (z / Real.sqrt (2 * Real.pi * t ^ 3)) * Real.exp (-z ^ 2 / (2 * t)) else 0 := by
  rfl

/-- Explicit formula for `levyHitDensity z t` when `0 < t`. -/
@[simp, grind =] theorem levyHitDensity_of_pos (z : ℝ) {t : ℝ} (ht : 0 < t) :
    levyHitDensity z t = (z / Real.sqrt (2 * Real.pi * t ^ 3)) * Real.exp (-z ^ 2 / (2 * t)) := by
  rw [levyHitDensity_def, ite_eq_left_iff]; exact fun h ↦ absurd ht h

/-- `levyHitDensity z t = 0` when `t ≤ 0`. -/
@[simp, grind =]
theorem levyHitDensity_of_nonpos (z : ℝ) {t : ℝ} (ht : t ≤ 0) : levyHitDensity z t = 0 := by
  rw [levyHitDensity_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_lt.mpr ht)

/-- Nonnegativity of `levyHitDensity z t` when `0 ≤ z`. -/
theorem levyHitDensity_nonneg {z : ℝ} (hz : 0 ≤ z) (t : ℝ) : 0 ≤ levyHitDensity z t := by
  by_cases ht : 0 < t
  · rw [levyHitDensity_of_pos z ht]; positivity
  · rw [levyHitDensity_of_nonpos z (not_lt.mp ht)]

/-- Strict positivity of `levyHitDensity z t` when `0 < z` and `0 < t`. -/
theorem levyHitDensity_pos {z t : ℝ} (hz : 0 < z) (ht : 0 < t) : 0 < levyHitDensity z t := by
  rw [levyHitDensity_of_pos z ht]; positivity

/-- Measurability of `z ↦ levyHitDensity z t`. -/
@[fun_prop]
theorem measurable_levyHitDensity_left (t : ℝ) : Measurable (fun z ↦ levyHitDensity z t) := by
  by_cases ht : 0 < t
  · rw [show (fun z ↦ levyHitDensity z t) = fun z ↦
      (z / Real.sqrt (2 * Real.pi * t ^ 3)) * Real.exp (-z ^ 2 / (2 * t)) from
      funext fun z ↦ levyHitDensity_of_pos z ht]; fun_prop
  · rw [show (fun z ↦ levyHitDensity z t) = fun _ ↦ 0 from
      funext fun z ↦ levyHitDensity_of_nonpos z (not_lt.mp ht)]; exact measurable_const

/-- Three-dimensional Bessel transition density
`t, a, b ↦ (b / a) * (heatGaussDensity t (b - a) - heatGaussDensity t (b + a))`
on `t > 0, a > 0, b > 0`, and `0` otherwise. -/
def bessel3TransitionDensity (t a b : ℝ) : ℝ :=
  if 0 < t ∧ 0 < a ∧ 0 < b then
    (b / a) * (heatGaussDensity t (b - a) - heatGaussDensity t (b + a))
  else 0

/-- Definitional expansion of `bessel3TransitionDensity`. -/
theorem bessel3TransitionDensity_def (t a b : ℝ) : bessel3TransitionDensity t a b =
    if 0 < t ∧ 0 < a ∧ 0 < b then
      (b / a) * (heatGaussDensity t (b - a) - heatGaussDensity t (b + a)) else 0 := by rfl

/-- Explicit formula for `bessel3TransitionDensity t a b` when `t, a, b > 0`. -/
@[simp, grind =]
theorem bessel3TransitionDensity_of_pos {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    bessel3TransitionDensity t a b =
      (b / a) * (heatGaussDensity t (b - a) - heatGaussDensity t (b + a)) := by
  rw [bessel3TransitionDensity_def, ite_eq_left_iff]; exact fun h ↦ absurd ⟨ht, ha, hb⟩ h

/-- Nonnegativity of `heatGaussDensity t (b - a) - heatGaussDensity t (a + b - 2 * r)` when
`r ≤ a` and `r ≤ b`. -/
theorem heatGaussDensity_sub_nonneg {t a b r : ℝ} (ht : 0 < t) (ha : r ≤ a) (hb : r ≤ b) :
    0 ≤ heatGaussDensity t (b - a) - heatGaussDensity t (a + b - 2 * r) := by
  rw [heatGaussDensity_of_pos ht, heatGaussDensity_of_pos ht, ← mul_sub]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
  have hsq : (b - a) ^ 2 ≤ (a + b - 2 * r) ^ 2 := by
    have : (a + b - 2 * r) ^ 2 - (b - a) ^ 2 = 4 * (a - r) * (b - r) := by ring
    nlinarith [sub_nonneg.mpr ha, sub_nonneg.mpr hb]
  exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)

/-- Nonnegativity of `bessel3TransitionDensity t a b`. -/
theorem bessel3TransitionDensity_nonneg (t a b : ℝ) : 0 ≤ bessel3TransitionDensity t a b := by
  by_cases h : 0 < t ∧ 0 < a ∧ 0 < b
  · rcases h with ⟨ht, ha, hb⟩; rw [bessel3TransitionDensity_of_pos ht ha hb]
    have hsub := heatGaussDensity_sub_nonneg (r := 0) ht ha.le hb.le
    rw [mul_zero, sub_zero, add_comm a b] at hsub; exact mul_nonneg (by positivity) hsub
  · simp [bessel3TransitionDensity_def, h]

/-- Measurability of `b ↦ bessel3TransitionDensity t a b`. -/
@[fun_prop] theorem measurable_bessel3TransitionDensity (t a : ℝ) :
    Measurable (bessel3TransitionDensity t a) := by
  by_cases hta : 0 < t ∧ 0 < a
  · rw [show bessel3TransitionDensity t a = fun b ↦
      if 0 < b then (b / a) * (heatGaussDensity t (b - a) - heatGaussDensity t (b + a))
      else 0 from funext fun b ↦ by simp [bessel3TransitionDensity_def, hta]]
    exact ((measurable_id.div_const a).mul (((measurable_heatGaussDensity t).comp
      (measurable_id.sub_const a)).sub ((measurable_heatGaussDensity t).comp
      (measurable_id.add_const a)))).ite measurableSet_Ioi measurable_const
  · rw [show bessel3TransitionDensity t a = fun _ ↦ 0 from funext fun b ↦ by
      simp [bessel3TransitionDensity_def, show ¬(0 < t ∧ 0 < a ∧
        0 < b) from fun ⟨h1, h2, _⟩ ↦ hta ⟨h1, h2⟩]]
    exact measurable_const

/-- **Fundamental theorem of calculus for the killed heat kernel**: integrating
`r ↦ 2 * levyHitDensity (a + b - 2 * r) t` over `(r₀, min a b)` yields
`heatGaussDensity t (b - a) - heatGaussDensity t (a + b - 2 * r₀)`. -/
theorem integral_two_mul_levyHitDensity_eq_heatGauss_sub {t a b r₀ : ℝ}
    (ht : 0 < t) (_ha : 0 < a) (_hb : 0 < b) (hr₀ : r₀ ≤ min a b) :
    ∫ r in Set.Ioo r₀ (min a b), 2 * levyHitDensity (a + b - 2 * r) t =
      heatGaussDensity t (b - a) - heatGaussDensity t (a + b - 2 * r₀) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr₀]
  have hderiv : ∀ r ∈ Set.uIcc r₀ (min a b),
      HasDerivAt (fun s ↦ heatGaussDensity t (a + b - 2 * s))
        (2 * levyHitDensity (a + b - 2 * r) t) r := by
    intro r _
    rw [show (fun s ↦ heatGaussDensity t (a + b - 2 * s)) = fun s ↦
      (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(a + b - 2 * s) ^ 2 / (2 * t)) from
      funext fun s ↦ heatGaussDensity_of_pos ht _]
    have hlin : HasDerivAt (fun s : ℝ ↦ a + b - 2 * s) (-2) r := by
      simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).const_sub (a + b)
    have harg : HasDerivAt (fun s : ℝ ↦ -(a + b - 2 * s) ^ 2 / (2 * t))
        (2 * (a + b - 2 * r) / t) r := by
      convert ((hlin.pow 2).neg).div_const (2 * t) using 1; field_simp [ht.ne']; ring
    convert (harg.exp).const_mul (1 / Real.sqrt (2 * Real.pi * t)) using 1
    rw [levyHitDensity_of_pos _ ht,
      show Real.sqrt (2 * Real.pi * t ^ 3) = Real.sqrt (2 * Real.pi * t) * t by
        rw [show 2 * Real.pi * t ^ 3 = (2 * Real.pi * t) * t ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]]
    have hsqpos : Real.sqrt (2 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [ht.ne', hsqpos]
  have hcont : Continuous (fun r ↦ 2 * levyHitDensity (a + b - 2 * r) t) := by
    rw [show (fun r ↦ 2 * levyHitDensity (a + b - 2 * r) t) = fun r ↦
      2 * (((a + b - 2 * r) / Real.sqrt (2 * Real.pi * t ^ 3)) *
        Real.exp (-(a + b - 2 * r) ^ 2 / (2 * t))) from
      funext fun r ↦ by rw [levyHitDensity_of_pos _ ht]]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hmin : a + b - 2 * min a b = |b - a| := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]; ring
    · rw [min_eq_right hba, abs_of_nonpos (sub_nonpos.mpr hba)]; ring
  simp only [hmin, heatGaussDensity_abs]

private lemma integral_exp_sub_inv_Ioi {z₁ z₂ t : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (ht : 0 < t) :
    ∫ v in Set.Ioi (0 : ℝ),
        (z₁ + z₂ / v ^ 2) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t)) =
      Real.sqrt (2 * Real.pi * t) := by
  let w : ℝ → ℝ := fun v ↦ z₁ * v - z₂ / v
  have hw_deriv : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt w (z₁ + z₂ / v ^ 2) (Set.Ioi 0) v := by
    intro v hv
    have h1 : HasDerivAt (fun x : ℝ ↦ z₁ * x) z₁ v := by simpa using (hasDerivAt_id v).const_mul z₁
    have h2 : HasDerivAt (fun x : ℝ ↦ z₂ / x) (-z₂ / v ^ 2) v := by
      simpa [div_eq_mul_inv, neg_mul] using ((hasDerivAt_inv (Set.mem_Ioi.mp hv).ne').const_mul z₂)
    exact (by convert h1.sub h2 using 1; ring : HasDerivAt w _ v).hasDerivWithinAt
  have hw_strict : StrictMonoOn w (Set.Ioi 0) := fun x hx y _ hxy ↦ by
    dsimp only [w]; linarith [mul_lt_mul_of_pos_left hxy hz₁, div_lt_div_of_pos_left hz₂ hx hxy]
  have hw_image : w '' Set.Ioi (0 : ℝ) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    let D : ℝ := Real.sqrt (y ^ 2 + 4 * z₁ * z₂)
    have hyD : |y| < D := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg y)
        (by nlinarith [mul_pos hz₁ hz₂])
    have hyDp : 0 < y + D := by linarith [neg_abs_le y]
    refine ⟨(y + D) / (2 * z₁), Set.mem_Ioi.mpr (by positivity), ?_⟩
    dsimp only [w]; field_simp [hz₁.ne', hyDp.ne']; nlinarith [Real.sq_sqrt (by positivity : 0 ≤
      y ^ 2 + 4 * z₁ * z₂)]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hw_deriv hw_strict.injOn (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * t)))
  rw [hw_image, Measure.restrict_univ,
    show (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * t))) = fun y ↦ Real.exp (-(1 / (2 * t)) * y ^ 2)
      from funext fun y ↦ by congr 1; ring,
    integral_gaussian (1 / (2 * t)),
    show Real.pi / (1 / (2 * t)) = 2 * Real.pi * t by field_simp [ht.ne']] at hchg
  rw [hchg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv0 : 0 < v := hv
  simp only [smul_eq_mul, abs_of_nonneg (by positivity : 0 ≤ z₁ + z₂ / v ^ 2), w]

private lemma integral_inv_sq_exp_sub_inv_Ioi {z₁ z₂ t : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    z₁ * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t)) =
      z₂ * ∫ v in Set.Ioi (0 : ℝ),
        (1 / v ^ 2) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t)) := by
  let φ : ℝ → ℝ := fun v ↦ z₂ / (z₁ * v)
  have hφ_deriv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (-(z₂ / z₁) / v ^ 2) (Set.Ioi 0) v := by
    intro v hv
    rw [show φ = fun x : ℝ ↦ (z₂ / z₁) * x⁻¹ from funext fun x ↦ by dsimp only [φ]; field_simp]
    exact (by convert (hasDerivAt_inv (Set.mem_Ioi.mp hv).ne').const_mul (z₂ / z₁) using 1; ring :
      HasDerivAt _ _ v).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    dsimp only [φ] at hxy
    have h1 := congrArg (fun u ↦ z₂ / u) hxy
    have hzx : z₁ * x ≠ 0 := (mul_pos hz₁ hx).ne'
    have hzy : z₁ * y ≠ 0 := (mul_pos hz₁ hy).ne'
    field_simp [hz₂.ne', hzx, hzy] at h1; exact h1
  have hφ_image : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; constructor
    · rintro ⟨v, hv, rfl⟩; exact div_pos hz₂ (mul_pos hz₁ hv)
    · intro hy; refine ⟨z₂ / (z₁ * y), div_pos hz₂ (mul_pos hz₁ hy), ?_⟩
      dsimp only [φ]; field_simp [hz₁.ne', hz₂.ne', (Set.mem_Ioi.mp hy).ne']
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj (fun u : ℝ ↦ Real.exp (-(z₁ * u - z₂ / u) ^ 2 / (2 * t)))
  rw [hφ_image] at hchg
  have hcongr : ∫ v in Set.Ioi (0 : ℝ),
        |-(z₂ / z₁) / v ^ 2| • Real.exp (-(z₁ * φ v - z₂ / φ v) ^ 2 / (2 * t)) =
      (z₂ / z₁) * ∫ v in Set.Ioi (0 : ℝ),
        (1 / v ^ 2) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv
    have habs : |-(z₂ / z₁) / v ^ 2| = (z₂ / z₁) * (1 / v ^ 2) := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]; ring
    have hsym : (z₁ * φ v - z₂ / φ v) ^ 2 = (z₁ * v - z₂ / v) ^ 2 := by
      rw [show z₁ * φ v - z₂ / φ v = -(z₁ * v - z₂ / v) by
        dsimp only [φ]; field_simp [hz₁.ne', hz₂.ne', hv0.ne']; ring, neg_sq]
    rw [smul_eq_mul, habs, hsym, mul_assoc]
  rw [hcongr] at hchg; rw [hchg, ← mul_assoc, mul_div_cancel₀ _ hz₁.ne']

/-- **Lévy first-passage density convolution identity**: for `z₁, z₂, t > 0`,
`∫ s in (0, t), levyHitDensity z₁ s * levyHitDensity z₂ (t - s) = levyHitDensity (z₁ + z₂) t`. -/
theorem integral_levyHitDensity_conv {z₁ z₂ t : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (ht : 0 < t) :
    ∫ s in Set.Ioo 0 t, levyHitDensity z₁ s * levyHitDensity z₂ (t - s) =
      levyHitDensity (z₁ + z₂) t := by
  let ψ : ℝ → ℝ := fun v ↦ t / (1 + v ^ 2)
  have hψ_deriv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt ψ (-2 * t * v / (1 + v ^ 2) ^ 2) (Set.Ioi 0) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * v) v := by
      simpa using ((hasDerivAt_id v).pow 2).const_add (1 : ℝ)
    exact (by convert (hasDerivAt_const v t).div h1 (by positivity : 1 + v ^ 2 ≠ 0) using 1; ring :
      HasDerivAt ψ _ v).hasDerivWithinAt
  have hψ_anti : StrictAntiOn ψ (Set.Ioi 0) := fun x hx y _ hxy ↦
    div_lt_div_of_pos_left ht (by positivity) (by nlinarith [Set.mem_Ioi.mp hx])
  have hψ_image : ψ '' Set.Ioi (0 : ℝ) = Set.Ioo 0 t := by
    ext s; constructor
    · rintro ⟨v, hv, rfl⟩; have hv0 : 0 < v := hv
      exact ⟨div_pos ht (by positivity),
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [sq_pos_of_pos hv0])⟩
    · rintro ⟨hs0, hst⟩
      refine ⟨Real.sqrt (t / s -
        1), Real.sqrt_pos.mpr (by rw [sub_pos, one_lt_div hs0]; exact hst), ?_⟩
      dsimp only [ψ]; rw [Real.sq_sqrt (by rw [sub_nonneg, one_le_div hs0]; exact hst.le),
        add_sub_cancel, div_div_cancel₀ ht.ne']
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hψ_deriv hψ_anti.injOn (fun s : ℝ ↦ levyHitDensity z₁ s * levyHitDensity z₂ (t - s))
  rw [hψ_image] at hchg; rw [hchg]
  have hpoint : ∀ v ∈ Set.Ioi (0 : ℝ),
      |-2 * t * v / (1 + v ^ 2) ^ 2| •
          (levyHitDensity z₁ (ψ v) * levyHitDensity z₂ (t - ψ v)) =
        (z₁ * z₂ / (Real.pi * t ^ 2) * Real.exp (-(z₁ + z₂) ^ 2 / (2 * t))) *
          ((1 + 1 / v ^ 2) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t))) := by
    intro v hv; have hv0 : 0 < v := hv; have hden : 0 < 1 + v ^ 2 := by positivity
    have hrem : t - ψ v = t * v ^ 2 / (1 + v ^ 2) := by dsimp only [ψ]; field_simp [hden.ne']; ring
    rw [smul_eq_mul, levyHitDensity_of_pos z₁ (div_pos ht hden),
      levyHitDensity_of_pos z₂ (by rw [hrem]; positivity),
      show |-2 * t * v / (1 + v ^ 2) ^ 2| = 2 * t * v / (1 + v ^ 2) ^ 2 by
        rw [show -2 * t * v / (1 + v ^ 2) ^ 2 = -(2 * t * v / (1 + v ^ 2) ^ 2) by ring,
          abs_neg, abs_of_pos (by positivity)]]
    have hexp_eq : Real.exp (-z₁ ^ 2 / (2 * ψ v)) * Real.exp (-z₂ ^ 2 / (2 * (t - ψ v))) =
        Real.exp (-(z₁ + z₂) ^ 2 / (2 * t)) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      rw [hrem]; dsimp only [ψ]; field_simp [ht.ne', hv0.ne', hden.ne']; ring
    have hsq_prod : Real.sqrt (2 * Real.pi * ψ v ^ 3) * Real.sqrt (2 * Real.pi * (t - ψ v) ^ 3) =
        2 * Real.pi * t ^ 3 * v ^ 3 / (1 + v ^ 2) ^ 3 := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 * Real.pi * ψ v ^ 3) * (2 * Real.pi * (t - ψ v) ^ 3) =
          (2 * Real.pi * t ^ 3 * v ^ 3 / (1 + v ^ 2) ^ 3) ^ 2 by
          rw [hrem]; dsimp only [ψ]; field_simp [hden.ne'],
        Real.sqrt_sq (by positivity)]
    calc (2 * t * v / (1 + v ^ 2) ^ 2) *
            ((z₁ / Real.sqrt (2 * Real.pi * ψ v ^ 3) * Real.exp (-z₁ ^ 2 / (2 * ψ v))) *
              (z₂ / Real.sqrt (2 * Real.pi * (t - ψ v) ^ 3) * Real.exp (-z₂ ^ 2 / (2 * (t - ψ v)))))
        = (2 * t * v / (1 + v ^ 2) ^ 2) *
            (z₁ * z₂ / (2 * Real.pi * t ^ 3 * v ^ 3 / (1 + v ^ 2) ^ 3)) *
            (Real.exp (-(z₁ +
              z₂) ^ 2 / (2 * t)) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t))) := by
          rw [← hsq_prod, ← hexp_eq]; ring
      _ = _ := by field_simp [ht.ne', hv0.ne', hden.ne', Real.pi_pos.ne']; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint,
    MeasureTheory.integral_const_mul]
  let I₁ := ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t))
  let I₂ := ∫ v in Set.Ioi (0 : ℝ), (1 / v ^ 2) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t))
  have hint_sum : IntegrableOn
      (fun v : ℝ ↦ (z₁ + z₂ / v ^ 2) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t)))
      (Set.Ioi 0) volume := by
    have hval := integral_exp_sub_inv_Ioi hz₁ hz₂ ht
    by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hval
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * t)]
  have hcont_exp : ContinuousOn (fun v : ℝ ↦ Real.exp (-(z₁ * v -
    z₂ / v) ^ 2 / (2 * t))) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn <| (((continuousOn_const.mul continuousOn_id).sub
      (continuousOn_const.div continuousOn_id (fun v hv ↦ (Set.mem_Ioi.mp hv).ne'))).pow
        2).neg.div_const (2 * t)
  have hint₁ : IntegrableOn (fun v : ℝ ↦ Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t)))
      (Set.Ioi 0) volume := by
    refine Integrable.mono' (hint_sum.const_mul z₁⁻¹)
      (hcont_exp.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hmul := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤
      z₂ / v ^ 2) : z₁ ≤ _)
      (Real.exp_pos (-(z₁ * v - z₂ / v) ^ 2 / (2 * t))).le
    calc Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t))
        = z₁⁻¹ * (z₁ * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t))) := by field_simp [hz₁.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
  have hint₂ : IntegrableOn (fun v : ℝ ↦ (1 / v ^ 2) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t)))
      (Set.Ioi 0) volume := by
    refine Integrable.mono' (hint_sum.const_mul z₂⁻¹)
      (((continuousOn_const.div (continuousOn_pow 2)
        (fun v hv ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hv).ne')).mul hcont_exp).aestronglyMeasurable
          measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv; rw [Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hz₁.le : z₂ / v ^ 2 ≤ _)
      (Real.exp_pos (-(z₁ * v - z₂ / v) ^ 2 / (2 * t))).le
    calc (1 / v ^ 2) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t))
        = z₂⁻¹ * ((z₂ / v ^ 2) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t))) := by
          field_simp [hz₂.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
  have hsum_eq : z₁ * I₁ + z₂ * I₂ = Real.sqrt (2 * Real.pi * t) := by
    have hadd := MeasureTheory.integral_add (hint₁.const_mul z₁) (hint₂.const_mul z₂)
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hadd
    rw [← hadd, ← integral_exp_sub_inv_Ioi hz₁ hz₂ ht]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by ring
  have hsym : z₁ * I₁ = z₂ * I₂ := integral_inv_sq_exp_sub_inv_Ioi hz₁ hz₂
  have hI_sum : ∫ v in Set.Ioi (0 : ℝ), (1 +
    1 / v ^ 2) * Real.exp (-(z₁ * v - z₂ / v) ^ 2 / (2 * t)) =
      I₁ + I₂ := by
    rw [← MeasureTheory.integral_add hint₁ hint₂]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by ring
  rw [hI_sum, levyHitDensity_of_pos _ ht]
  have hI12 : z₁ * z₂ * (I₁ + I₂) = (z₁ + z₂) * Real.sqrt (2 * Real.pi * t) / 2 := by
    have h1 : z₁ * I₁ = Real.sqrt (2 * Real.pi * t) / 2 := by linarith
    have h2 : z₂ * I₂ = Real.sqrt (2 * Real.pi * t) / 2 := by linarith
    calc z₁ * z₂ * (I₁ + I₂) = z₂ * (z₁ * I₁) + z₁ * (z₂ * I₂) := by ring
      _ = _ := by rw [h1, h2]; ring
  rw [show Real.sqrt (2 * Real.pi * t ^ 3) = Real.sqrt (2 * Real.pi * t) * t by
    rw [show 2 * Real.pi * t ^ 3 = (2 * Real.pi * t) * t ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]]
  have hsq : Real.sqrt (2 * Real.pi * t) ^ 2 = 2 * Real.pi * t := Real.sq_sqrt (by positivity)
  have hsq_ne : Real.sqrt (2 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc (z₁ * z₂ / (Real.pi * t ^ 2) * Real.exp (-(z₁ + z₂) ^ 2 / (2 * t))) * (I₁ + I₂)
      = ((z₁ + z₂) * Real.sqrt (2 * Real.pi * t) / 2) / (Real.pi * t ^ 2) *
          Real.exp (-(z₁ + z₂) ^ 2 / (2 * t)) := by rw [← hI12]; ring
    _ = _ := by congr 1; field_simp [ht.ne', Real.pi_pos.ne', hsq_ne]; linarith [hsq]

private lemma exists_linearIsometryEquiv_map_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (huv : ‖u‖ = ‖v‖) : ∃ U : E ≃ₗᵢ[ℝ] E, U u = v := by
  by_cases heq : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ E, heq⟩
  · let w : E := u - v
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq))
    let R : E →ₗ[ℝ] E :=
      { toFun := fun z ↦ z - ((2 * inner ℝ w z) / ‖w‖ ^ 2) • w
        map_add' := fun z₁ z₂ ↦ by rw [inner_add_right, mul_add, add_div, add_smul]; abel
        map_smul' := fun c z ↦ by
          simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]; congr 2; ring }
    have hR_norm : ∀ z : E, ‖R z‖ = ‖z‖ := fun z ↦ by
      have hsq : ‖R z‖ ^ 2 = ‖z‖ ^ 2 := by
        dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm z w]; field_simp [hw2]; ring
      nlinarith [norm_nonneg (R z), norm_nonneg z]
    have hR_inv : ∀ z : E, R (R z) = z := fun z ↦ by
      dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
      have hcoeff : 2 * (inner ℝ w z - 2 * inner ℝ w z / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * inner ℝ w z / ‖w‖ ^ 2) := by field_simp [hw]; ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    refine ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap R R (LinearMap.ext hR_inv)
                (LinearMap.ext hR_inv), norm_map' := hR_norm }, ?_⟩
    change R u = v; dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
    have hinner : 2 * inner ℝ w u = ‖w‖ ^ 2 := by
      dsimp only [w]; rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm v u, huv]; ring
    rw [hinner, div_self hw2, one_smul]; dsimp only [w]; abel

private lemma map_toLp_pi_gaussianReal {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (NNReal.mk t ht.le)).map
        (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) =
      (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (fun z ↦ Real.sqrt t • z) := by
  let s : ℝ := Real.sqrt t
  have hs_map : (gaussianReal 0 1).map (fun x : ℝ ↦ s * x) =
      gaussianReal 0 (NNReal.mk t ht.le) := by
    rw [gaussianReal_map_const_mul]; congr 1; · ring
    · ext; simp [s, Real.sq_sqrt ht.le]
  have hpi : (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (NNReal.mk t ht.le)) =
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).map
        (fun (y : Fin 3 → ℝ) (i : Fin 3) ↦ s * y i) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin 3 ↦ gaussianReal 0 1)
      (f := fun (_ : Fin 3) (x : ℝ) ↦ s * x)
      (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)
    rw [h]; exact congrArg Measure.pi (funext fun _ ↦ hs_map.symm)
  have hm_scale : Measurable (fun (y : Fin 3 → ℝ) (i : Fin 3) ↦ s * y i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hm_basis : Measurable (fun x : Fin 3 → ℝ ↦
      ∑ i : Fin 3, x i • EuclideanSpace.basisFun (Fin 3) ℝ i) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul measurable_const
  rw [hpi, Measure.map_map (WithLp.measurable_toLp 2 _) hm_scale,
    stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
    Measure.map_map (measurable_const_smul (Real.sqrt t)) hm_basis]
  congr 1; ext y i
  simp only [Function.comp_apply, PiLp.toLp_apply, EuclideanSpace.basisFun_apply, s]
  rw [PiLp.smul_apply, PiLp.toLp_apply]; simp [Finset.sum_apply, Pi.single_apply]

private lemma lintegral_axis_inner_chi2 {t a : ℝ} (ht : 0 < t) {A : Set ℝ} (hA : MeasurableSet A)
    (y₀ : ℝ) :
    ∫⁻ r, ((fun p : ℝ × ℝ ↦ Real.sqrt ((a + p.1) ^ 2 + p.2)) ⁻¹' A).indicator 1 (y₀, r)
        ∂((chiSquaredMeasure 2).map (fun u : ℝ ↦ t * u)) =
      ∫⁻ b in Set.Ioi |a + y₀|, A.indicator 1 b *
        ENNReal.ofReal ((b / t) * Real.exp (-(b ^ 2 - (a + y₀) ^ 2) / (2 * t))) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt ((a + p.1) ^ 2 + p.2)
  change ∫⁻ r, (F ⁻¹' A).indicator 1 (y₀, r) ∂((chiSquaredMeasure 2).map (fun u : ℝ ↦ t * u)) = _
  have hF_meas : Measurable F := Real.continuous_sqrt.measurable.comp
    (((measurable_const.add measurable_fst).pow_const 2).add measurable_snd)
  have hind_m : Measurable (fun u : ℝ ↦ (F ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ≥0∞) (y₀, t * u)) :=
    (measurable_one.indicator (hF_meas hA)).comp (measurable_const.prodMk (measurable_const_mul t))
  rw [lintegral_map (f := fun r ↦ (F ⁻¹' A).indicator 1 (y₀, r)) (g := fun u : ℝ ↦ t * u)
        ((measurable_one.indicator (hF_meas hA)).comp (measurable_const.prodMk measurable_id))
        (measurable_const_mul t),
    chiSquaredMeasure_eq_withDensity (by norm_num : (0 : ℝ) < 2),
    lintegral_withDensity_eq_lintegral_mul volume (measurable_chiSquaredPDF 2) hind_m]
  have hIoi_eq :
      ∫⁻ u, chiSquaredPDF 2 u * (F ⁻¹' A).indicator 1 (y₀, t * u) =
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-u / 2)) *
          (F ⁻¹' A).indicator 1 (y₀, t * u) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    filter_upwards [show ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume by simp [mem_ae_iff]] with u hu
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hu) with hneg | hpos
    · simp [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hneg.le), chiSquaredPDF_of_neg hneg]
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos), chiSquaredPDF_of_nonneg hpos.le]
      have hgam : (2 : ℝ) / 2 = 1 := by norm_num
      simp only [hgam, sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one,
        mul_one, div_eq_inv_mul]
  simp_rw [Pi.mul_apply]
  rw [hIoi_eq]
  let φ : ℝ → ℝ := fun b ↦ (b ^ 2 - (a + y₀) ^ 2) / t
  have hφ_deriv : ∀ b ∈ Set.Ioi |a + y₀|, HasDerivWithinAt φ (2 * b / t) (Set.Ioi |a + y₀|) b :=
    fun b _ ↦ (by simpa [φ] using
      (((hasDerivAt_id b).pow 2).sub_const ((a + y₀) ^ 2)).div_const t :
        HasDerivAt φ _ b).hasDerivWithinAt
  have hφ_strict : StrictMonoOn φ (Set.Ioi |a + y₀|) := fun x hx y _ hxy ↦
    div_lt_div_of_pos_right (by nlinarith [lt_of_le_of_lt (abs_nonneg (a + y₀)) hx]) ht
  have hφ_image : φ '' Set.Ioi |a + y₀| = Set.Ioi (0 : ℝ) := by
    ext u; constructor
    · rintro ⟨b, hb, rfl⟩
      have hb' : |a + y₀| < b := Set.mem_Ioi.mp hb
      have hsq : (a + y₀) ^ 2 < b ^ 2 := by
        rw [← sq_abs (a + y₀)]; exact sq_lt_sq' (by linarith [abs_nonneg (a + y₀)]) hb'
      exact div_pos (sub_pos.mpr hsq) ht
    · intro hu; refine ⟨Real.sqrt ((a + y₀) ^ 2 + t * u), ?_, ?_⟩
      · rw [Set.mem_Ioi, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos ht (Set.mem_Ioi.mp hu)])
      · have hu' : 0 < u := Set.mem_Ioi.mp hu
        dsimp only [φ]
        rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, mul_div_cancel_left₀ _ ht.ne']
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    hφ_deriv hφ_strict.injOn
    (fun u ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-u / 2)) * (F ⁻¹' A).indicator 1 (y₀, t * u))
  rw [hφ_image] at hchg; rw [hchg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun b hb ↦ ?_
  have hb_pos : 0 < b := lt_of_le_of_lt (abs_nonneg _) hb
  have hF_eq : F (y₀, t * φ b) = b := by
    dsimp only [F, φ]; rw [mul_div_cancel₀ _ ht.ne', add_sub_cancel, Real.sqrt_sq hb_pos.le]
  have hind_eq : (F ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ≥0∞) (y₀, t * φ b) = A.indicator 1 b := by
    by_cases hmem : b ∈ A <;> simp [Set.indicator, hmem, hF_eq]
  rw [hind_eq, abs_of_pos (by positivity : 0 < 2 * b / t), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal _)]
  congr 2; dsimp only [φ]
  rw [show -((b ^ 2 - (a + y₀) ^ 2) / t) / 2 =
    -(b ^ 2 - (a + y₀) ^ 2) / (2 * t) by field_simp [ht.ne']]
  ring

private lemma lintegral_axis_exp_slice {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ y₀ in Set.Ioo (-a - b) (b - a),
        ENNReal.ofReal ((b / (t * Real.sqrt (2 * Real.pi * t))) *
          Real.exp ((a ^ 2 - b ^ 2) / (2 * t)) * Real.exp (a * y₀ / t)) =
      ENNReal.ofReal (bessel3TransitionDensity t a b) := by
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ by positivity),
    MeasureTheory.integral_const_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a - b ≤ b - a)]
  have hftc : ∫ y₀ in (-a - b)..(b - a), Real.exp (a * y₀ / t) =
      (t / a) * (Real.exp (a * (b - a) / t) - Real.exp (a * (-a - b) / t)) := by
    have hd : ∀ y₀ ∈ Set.uIcc (-a - b) (b - a),
        HasDerivAt (fun x ↦ (t / a) * Real.exp (a * x / t)) (Real.exp (a * y₀ / t)) y₀ := by
      intro y₀ _
      have h1 : HasDerivAt (fun x ↦ a * x / t) (a / t) y₀ := by
        simpa using ((hasDerivAt_id y₀).const_mul a).div_const t
      convert (h1.exp).const_mul (t / a) using 1; field_simp [ha.ne', ht.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const t)).intervalIntegrable _ _)]
    ring
  rw [hftc, bessel3TransitionDensity_of_pos ht ha hb, heatGaussDensity_of_pos ht,
    heatGaussDensity_of_pos ht]
  congr 1
  have he1 : Real.exp ((a ^ 2 - b ^ 2) / (2 * t)) * Real.exp (a * (b - a) / t) =
      Real.exp (-(b - a) ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring
  have he2 : Real.exp ((a ^ 2 - b ^ 2) / (2 * t)) * Real.exp (a * (-a - b) / t) =
      Real.exp (-(b + a) ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring
  have h1 : b / (t * Real.sqrt (2 * Real.pi * t)) * Real.exp ((a ^ 2 - b ^ 2) / (2 * t)) *
      (t / a * (Real.exp (a * (b - a) / t) - Real.exp (a * (-a - b) / t))) =
      (b / a) * (1 / Real.sqrt (2 * Real.pi * t)) *
        (Real.exp ((a ^ 2 - b ^ 2) / (2 * t)) * Real.exp (a * (b - a) / t) -
          Real.exp ((a ^ 2 - b ^ 2) / (2 * t)) * Real.exp (a * (-a - b) / t)) := by
    field_simp [ht.ne', ha.ne']
  rw [h1, he1, he2]; ring

private lemma map_norm_add_axis_pi_gaussianReal_fin3 {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (NNReal.mk t ht.le)).map
        (fun y : Fin 3 → ℝ ↦ Real.sqrt ((a + y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2)) =
      volume.withDensity (fun b ↦ ENNReal.ofReal (bessel3TransitionDensity t a b)) := by
  let v : ℝ≥0 := NNReal.mk t ht.le
  have hv : v ≠ 0 := fun h ↦ ht.ne' (congrArg NNReal.toReal h)
  refine Measure.ext fun A hA ↦ ?_
  have hrad_meas : Measurable (fun y : Fin 3 → ℝ ↦
      Real.sqrt ((a + y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      ((((measurable_const.add (measurable_pi_apply 0)).pow_const 2).add
        ((measurable_pi_apply 1).pow_const 2)).add ((measurable_pi_apply 2).pow_const 2))
  rw [Measure.map_apply hrad_meas hA, withDensity_apply _ hA]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt ((a + p.1) ^ 2 + p.2)
  have hF_meas : Measurable F := Real.continuous_sqrt.measurable.comp
    (((measurable_const.add measurable_fst).pow_const 2).add measurable_snd)
  let g : ℝ × (Fin 2 → ℝ) → ℝ × ℝ := fun p ↦ (p.1, ∑ i : Fin 2, p.2 i ^ 2)
  have hg_meas : Measurable g := measurable_fst.prodMk (Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp measurable_snd).pow_const 2)
  have hcomp : (fun y : Fin 3 → ℝ ↦ Real.sqrt ((a + y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2)) =
      F ∘ g ∘ e := by
    ext y; simp only [Function.comp_apply, F, g, e, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.sum_univ_two, add_assoc]; rfl
  rw [hcomp, ← Measure.map_apply (hF_meas.comp (hg_meas.comp e.measurable)) hA,
    ← Measure.map_map hF_meas (hg_meas.comp e.measurable),
    ← Measure.map_map hg_meas e.measurable,
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ gaussianReal 0 v) 0).map_eq]
  have hg_map : ((gaussianReal 0 v).prod (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v)).map g =
      (gaussianReal 0 v).prod ((chiSquaredMeasure 2).map (fun u : ℝ ↦ t * u)) := by
    have hsum_m : Measurable (fun z : Fin 2 → ℝ ↦ ∑ i : Fin 2, z i ^ 2) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2
    have hpm := Measure.map_prod_map (gaussianReal 0 v)
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v)
      measurable_id hsum_m
    rw [Measure.map_id] at hpm
    have hsum := map_sum_sq_pi_gaussianReal (ι := Fin 2) v
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hsum
    change ((gaussianReal 0 v).prod (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v)).map
      (Prod.map id (fun z : Fin 2 → ℝ ↦ ∑ i : Fin 2, z i ^ 2)) = _
    rw [← hpm, hsum]; rfl
  have _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
    isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2)
  have _ : IsProbabilityMeasure ((chiSquaredMeasure 2).map (fun u : ℝ ↦ t * u)) :=
    ⟨by rw [Measure.map_apply (measurable_const_mul t) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  rw [hg_map, Measure.map_apply hF_meas hA, ← MeasureTheory.lintegral_indicator_one (hF_meas hA),
    MeasureTheory.lintegral_prod _ (measurable_one.indicator (hF_meas hA)).aemeasurable]
  refine (lintegral_congr fun y₀ ↦ lintegral_axis_inner_chi2 ht hA y₀).trans ?_
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |a + p.1| < p.2}
  have hS : MeasurableSet S :=
    measurableSet_lt (continuous_abs.measurable.comp (measurable_const.add measurable_fst))
      measurable_snd
  let K : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ A.indicator 1 p.2 *
    ENNReal.ofReal ((p.2 / t) * Real.exp (-(p.2 ^ 2 - (a + p.1) ^ 2) / (2 * t)))
  have hmK : Measurable K := ((measurable_one.indicator hA).comp measurable_snd |>.mul
    (ENNReal.measurable_ofReal.comp ((measurable_snd.div_const t).mul
      (Real.continuous_exp.measurable.comp ((((measurable_snd.pow_const 2).sub
        ((measurable_const.add measurable_fst).pow_const 2)).neg).div_const
          (2 * t)))))).indicator hS
  have hm_int : Measurable (fun y₀ : ℝ ↦ ∫⁻ b in Set.Ioi |a + y₀|, A.indicator 1 b *
      ENNReal.ofReal ((b / t) * Real.exp (-(b ^ 2 - (a + y₀) ^ 2) / (2 * t)))) := by
    have heq : (fun y₀ : ℝ ↦ ∫⁻ b in Set.Ioi |a + y₀|, A.indicator 1 b *
        ENNReal.ofReal ((b / t) * Real.exp (-(b ^ 2 - (a + y₀) ^ 2) / (2 * t)))) =
        fun y₀ : ℝ ↦ ∫⁻ b, K (y₀, b) := by
      ext y₀; rw [← lintegral_indicator measurableSet_Ioi]
      exact lintegral_congr fun b ↦ by by_cases hb : |a + y₀| < b <;> simp [K, S, hb]
    rw [heq]; exact hmK.lintegral_prod_right'
  rw [gaussianReal_of_var_ne_zero 0 hv,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 v) hm_int]
  let G : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ A.indicator 1 p.2 *
    ENNReal.ofReal (heatGaussDensity t p.1 *
      ((p.2 / t) * Real.exp (-(p.2 ^ 2 - (a + p.1) ^ 2) / (2 * t))))
  have hG_meas : Measurable G := ((measurable_one.indicator hA).comp measurable_snd |>.mul
    (ENNReal.measurable_ofReal.comp (((measurable_heatGaussDensity t).comp measurable_fst).mul
      ((measurable_snd.div_const t).mul (Real.continuous_exp.measurable.comp
        ((((measurable_snd.pow_const 2).sub
          ((measurable_const.add measurable_fst).pow_const 2)).neg).div_const
            (2 * t))))))).indicator hS
  have hrewrite :
      ∫⁻ y₀, (gaussianPDF 0 v * fun y₀ ↦ ∫⁻ b in Set.Ioi |a + y₀|, A.indicator 1 b *
            ENNReal.ofReal ((b / t) * Real.exp (-(b ^ 2 - (a + y₀) ^ 2) / (2 * t)))) y₀ =
        ∫⁻ y₀, ∫⁻ b, G (y₀, b) := by
    refine lintegral_congr fun y₀ ↦ ?_
    rw [Pi.mul_apply, ← lintegral_const_mul' _ _ gaussianPDF_lt_top.ne,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun b ↦ ?_
    by_cases hb : |a + y₀| < b
    · simp only [G, Set.indicator_of_mem (Set.mem_Ioi.mpr hb),
        Set.indicator_of_mem (show (y₀, b) ∈ S from hb)]
      rw [congr_fun (gaussianPDF_def 0 v) y₀, ← heatGaussDensity_eq_gaussianPDFReal ht y₀,
        mul_left_comm, ← ENNReal.ofReal_mul (heatGaussDensity_nonneg t y₀)]
    · simp [G, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hb)),
        Set.indicator_of_notMem (show (y₀, b) ∉ S from hb)]
  rw [hrewrite, lintegral_lintegral_swap (f := fun y₀ b ↦ G (y₀, b)) hG_meas.aemeasurable,
    ← lintegral_indicator hA]
  refine lintegral_congr fun b ↦ ?_
  by_cases hmem : b ∈ A
  · rw [Set.indicator_of_mem hmem]
    by_cases hb : 0 < b
    · rw [← lintegral_axis_exp_slice ht ha hb, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun y₀ ↦ ?_
      have hiff : |a + y₀| < b ↔ y₀ ∈ Set.Ioo (-a - b) (b - a) := by
        rw [abs_lt, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
      by_cases hy : y₀ ∈ Set.Ioo (-a - b) (b - a)
      · simp only [G, Set.indicator_of_mem (show (y₀, b) ∈ S from hiff.mpr hy),
          Set.indicator_of_mem hy, Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
        congr 1; rw [heatGaussDensity_of_pos ht y₀]
        have hexp : Real.exp (-y₀ ^ 2 / (2 * t)) * Real.exp (-(b ^ 2 - (a + y₀) ^ 2) / (2 * t)) =
            Real.exp ((a ^ 2 - b ^ 2) / (2 * t)) * Real.exp (a * y₀ / t) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [ht.ne']; ring
        rw [show (1 / Real.sqrt (2 * Real.pi * t) * Real.exp (-y₀ ^ 2 / (2 * t))) *
            (b / t * Real.exp (-(b ^ 2 - (a + y₀) ^ 2) / (2 * t))) =
            (b / (t * Real.sqrt (2 * Real.pi * t))) *
              (Real.exp (-y₀ ^ 2 / (2 * t)) * Real.exp (-(b ^ 2 - (a + y₀) ^ 2) / (2 * t))) by ring,
          hexp]; ring
      · simp [G, Set.indicator_of_notMem (show (y₀, b) ∉ S from fun h ↦ hy (hiff.mp h)),
          Set.indicator_of_notMem hy]
    · have hzero : bessel3TransitionDensity t a b = 0 := by simp [bessel3TransitionDensity_def, hb]
      rw [hzero, ENNReal.ofReal_zero]
      refine (lintegral_eq_zero_iff (hG_meas.comp (measurable_id.prodMk measurable_const))).mpr
        (Eventually.of_forall fun y₀ ↦ ?_)
      simp [G, Set.indicator_of_notMem (show (y₀, b) ∉ S from
        not_lt.mpr (le_trans (not_lt.mp hb) (abs_nonneg _)))]
  · rw [Set.indicator_of_notMem hmem]
    refine (lintegral_eq_zero_iff (hG_meas.comp (measurable_id.prodMk measurable_const))).mpr
      (Eventually.of_forall fun y₀ ↦ ?_)
    by_cases h : (y₀, b) ∈ S <;> simp [G, h, hmem]

/-- **Three-dimensional Bessel transition density from spherical Gaussian**: for `t > 0` and
`x : EuclideanSpace ℝ (Fin 3)` with `0 < ‖x‖`, pushing forward the isotropic Gaussian
`N(0, t I₃)` under `y ↦ ‖x + WithLp.toLp 2 y‖` yields the measure with Lebesgue density
`bessel3TransitionDensity t ‖x‖`. -/
theorem map_norm_add_pi_gaussianReal_fin3 {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < ‖x‖) :
    (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (NNReal.mk t ht.le)).map
        (fun y : Fin 3 → ℝ ↦ ‖x + WithLp.toLp 2 y‖) =
      volume.withDensity (fun b ↦ ENNReal.ofReal (bessel3TransitionDensity t ‖x‖ b)) := by
  let a : ℝ := ‖x‖
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then a else 0)
  have he₀_norm : ‖e₀‖ = a := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three,
      show ‖e₀ 0‖ ^ 2 + ‖e₀ 1‖ ^ 2 + ‖e₀ 2‖ ^ 2 = a ^ 2 by simp [e₀, Real.norm_eq_abs],
      Real.sqrt_sq hx.le]
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_eq he₀_norm.symm
  have hmn : ∀ c : EuclideanSpace ℝ (Fin 3), Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖c +
    z‖) :=
    fun _ ↦ (continuous_const.add continuous_id).norm.measurable
  have hm_smul : Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt t • z) :=
    measurable_const_smul (Real.sqrt t)
  have hmap_rot :
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (NNReal.mk t ht.le)).map
          (fun y : Fin 3 → ℝ ↦ ‖x + WithLp.toLp 2 y‖) =
        (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (NNReal.mk t ht.le)).map
          (fun y : Fin 3 → ℝ ↦ ‖e₀ + WithLp.toLp 2 y‖) := by
    rw [show (fun y : Fin 3 →
      ℝ ↦ ‖x + WithLp.toLp 2 y‖) = (fun z ↦ ‖x + z‖) ∘ WithLp.toLp 2 from rfl,
      show (fun y : Fin 3 →
        ℝ ↦ ‖e₀ + WithLp.toLp 2 y‖) = (fun z ↦ ‖e₀ + z‖) ∘ WithLp.toLp 2 from rfl,
      ← Measure.map_map (hmn x) (WithLp.measurable_toLp 2 _),
      ← Measure.map_map (hmn e₀) (WithLp.measurable_toLp 2 _), map_toLp_pi_gaussianReal ht,
      Measure.map_map (hmn x) hm_smul, Measure.map_map (hmn e₀) hm_smul]
    conv_rhs => rw [(stdGaussian_map U).symm]
    rw [Measure.map_map ((hmn e₀).comp hm_smul) U.continuous.measurable]
    congr 1; ext z; simp only [Function.comp_apply]
    rw [← U.norm_map (x + Real.sqrt t • z), map_add, map_smul, hU]
  rw [hmap_rot, ← map_norm_add_axis_pi_gaussianReal_fin3 ht hx]
  congr 1; ext y; rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.add_apply, e₀, a, Real.norm_eq_abs, sq_abs, add_assoc]; norm_num

/-- **Lebesgue integral form of the three-dimensional Bessel transition density**: for any
measurable `f : ℝ → ℝ≥0∞`, `t > 0`, and `x : EuclideanSpace ℝ (Fin 3)` with `0 < ‖x‖`,
integrating `f ‖x + toLp 2 y‖` against `N(0, t I₃)` equals integrating
`f b * ENNReal.ofReal (bessel3TransitionDensity t ‖x‖ b)` against Lebesgue measure. -/
theorem lintegral_norm_add_pi_gaussianReal_fin3 {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < ‖x‖) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y : Fin 3 → ℝ, f ‖x + WithLp.toLp 2 y‖
        ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (NNReal.mk t ht.le)) =
      ∫⁻ b : ℝ, f b * ENNReal.ofReal (bessel3TransitionDensity t ‖x‖ b) := by
  have hmeas : Measurable (fun y : Fin 3 → ℝ ↦ ‖x + WithLp.toLp 2 y‖) :=
    ((continuous_const.add continuous_id).norm.measurable).comp (WithLp.measurable_toLp 2 _)
  rw [← lintegral_map hf hmeas, map_norm_add_pi_gaussianReal_fin3 ht hx,
    lintegral_withDensity_eq_lintegral_mul volume
      (f := fun b ↦ ENNReal.ofReal (bessel3TransitionDensity t ‖x‖ b))
      (ENNReal.measurable_ofReal.comp (measurable_bessel3TransitionDensity t ‖x‖)) hf]
  exact lintegral_congr fun b ↦ mul_comm _ _

/-- Time-rescaled continuous path `u ↦ W (t * u) ω` on the unit interval. -/
def scalePath {Ω : Type*} (t : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous (W · ω))
    (ω : Ω) : C(unitInterval, ℝ) :=
  ⟨fun u ↦ W (NNReal.mk ((u : ℝ) * (t : ℝ)) (mul_nonneg u.property.1 t.coe_nonneg)) ω,
    (hcont ω).comp (Nonneg.isInducing_val.continuous_iff.mpr
      (continuous_subtypeVal.mul continuous_const))⟩

/-- Pointwise evaluation of `scalePath`. -/
@[simp]
theorem scalePath_apply {Ω : Type*} (t : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous (W · ω)) (ω : Ω) (u : unitInterval) :
    scalePath t W hcont ω u =
      W (NNReal.mk ((u : ℝ) * (t : ℝ)) (mul_nonneg u.property.1 t.coe_nonneg)) ω := by rfl

/-- Pushforward of `stdWienerMeasure` onto the time-scaled path `u ↦ √t · γ u`. -/
def scaledWienerPathLaw (t : ℝ≥0) : Measure C(unitInterval, ℝ) :=
  (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ Real.sqrt (t : ℝ) • γ)

/-- `scaledWienerPathLaw t` is a probability measure. -/
theorem isProbabilityMeasure_wienerPathLaw (t : ℝ≥0) :
    IsProbabilityMeasure (scaledWienerPathLaw t) :=
  ⟨by rw [scaledWienerPathLaw, Measure.map_apply (measurable_const_smul _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Measurability of `ω ↦ scalePath t W hcont ω`. -/
theorem measurable_scalePath {Ω : Type*} [MeasurableSpace Ω] (t : ℝ≥0)
    {W : ℝ≥0 → Ω → ℝ} (hmeas : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω)) :
    Measurable (scalePath t W hcont) := by
  have hborel : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
      ⨆ u : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (fun f ↦ f u) :=
    ContinuousMap.borel_eq_iSup_comap_eval
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (scalePath t W hcont) inferInstance ≤ _
  rw [hborel, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro u; rw [MeasurableSpace.comap_comp]
  exact (hmeas (NNReal.mk ((u : ℝ) * (t : ℝ)) (mul_nonneg u.property.1 t.coe_nonneg))).comap_le

/-- A continuous pre-Brownian motion scaled to `[0, t]` has law `scaledWienerPathLaw t`. -/
theorem map_scalePath_eq_wienerPathLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hmeas : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω)) {t : ℝ≥0} (ht : 0 < t) :
    P.map (scalePath t W hcont) = scaledWienerPathLaw t := by
  have _ := (hW.hasLaw_eval 0).isProbabilityMeasure
  let s : ℝ := Real.sqrt (t : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht)
  let Z : ℝ≥0 → Ω → ℝ := fun r ω ↦ s⁻¹ * W (t * r) ω
  have hZ_cont : ∀ ω, Continuous (Z · ω) := fun ω ↦
    continuous_const.mul ((hcont ω).comp (continuous_const.mul continuous_id))
  have hZ_meas : ∀ r, Measurable (Z r) := fun r ↦ (measurable_const_mul s⁻¹).comp (hmeas (t * r))
  have hZ_indep : HasIndepIncrements Z P := by
    rw [hasIndepIncrements_iff_nat]; intro τ hτ
    have hind := (hasIndepIncrements_iff_nat.mp hW.hasIndepIncrements)
      (fun n ↦ t * τ n) (fun m n hmn ↦ mul_le_mul_of_nonneg_left (hτ hmn) zero_le)
    convert hind.comp (fun _ x ↦ s⁻¹ * x) (fun _ ↦ measurable_const_mul s⁻¹) using 1
    ext n ω; simp only [Function.comp_apply, Z]; ring
  have hZ_law : ∀ r : ℝ≥0, HasLaw (Z r) (gaussianReal 0 r) P := fun r ↦ by
    refine ⟨(hZ_meas r).aemeasurable, ?_⟩
    rw [show Z r = (fun x : ℝ ↦ s⁻¹ * x) ∘ W (t * r) from rfl,
      ← Measure.map_map (measurable_const_mul s⁻¹) (hmeas (t * r)),
      (hW.hasLaw_eval (t * r)).map_eq, gaussianReal_map_const_mul]
    congr 1; · ring
    · ext; simp only [NNReal.coe_mul, NNReal.coe_mk, s, inv_pow, Real.sq_sqrt t.coe_nonneg]
      field_simp [(NNReal.coe_pos.mpr ht).ne']
  have hZ_pre : IsPreBrownianReal Z P := hZ_indep.isPreBrownianReal_of_hasLaw hZ_law
  rw [scaledWienerPathLaw, ← (hasLaw_unitIntervalRestrict_stdWienerMeasure hZ_pre hZ_cont).map_eq,
    Measure.map_map (measurable_const_smul s) (measurable_unitIntervalRestrict hZ_cont hZ_meas)]
  congr 1; ext ω u
  simp only [scalePath, ContinuousMap.coe_mk, Function.comp_apply, smul_apply,
    smul_eq_mul, unitIntervalRestrict_apply, Z]
  rw [mul_inv_cancel_left₀ hs_pos.ne']
  congr 1; ext; simp only [NNReal.coe_mk]; exact mul_comm _ _

private lemma map_scalePath_eq_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hmeas : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω)) {t : ℝ≥0} (ht : 0 < t) :
    P.map (scalePath t W hcont) = P.map (fun ω ↦ -scalePath t W hcont ω) := by
  have hneg : (fun ω ↦ -scalePath t W hcont ω) = scalePath t (-W) (fun ω ↦ (hcont ω).neg) := by
    ext ω u; rfl
  rw [hneg, map_scalePath_eq_wienerPathLaw hW hmeas hcont ht,
    map_scalePath_eq_wienerPathLaw hW.neg (fun s ↦ (hmeas s).neg) (fun ω ↦ (hcont ω).neg) ht]

/-- Almost every path under `scaledWienerPathLaw t` starts at `0`. -/
theorem ae_eval_zero_wienerPathLaw (t : ℝ≥0) :
    ∀ᵐ γ ∂scaledWienerPathLaw t, γ 0 = 0 := by
  have hm : Measurable (fun γ : C(unitInterval, ℝ) ↦ Real.sqrt (t : ℝ) • γ) :=
    measurable_const_smul _
  have hS : MeasurableSet {γ : C(unitInterval, ℝ) | γ 0 = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage (ContinuousMap.measurable_eval 0)
  rw [scaledWienerPathLaw, ae_map_iff hm.aemeasurable hS]
  filter_upwards [ae_eval_zero_wienerMeasure 1] with γ hγ
  simp [hγ]

/-- The endpoint marginal of `scaledWienerPathLaw t` is `gaussianReal 0 t`. -/
theorem map_eval_one_wienerPathLaw {t : ℝ≥0} (ht : 0 < t) :
    (scaledWienerPathLaw t).map (fun γ : C(unitInterval, ℝ) ↦ γ 1) = gaussianReal 0 t := by
  rw [← map_scalePath_eq_wienerPathLaw isBrownianReal_gluedWienerProcess
      measurable_gluedWienerProcess continuous_gluedWienerProcess ht,
    Measure.map_map (ContinuousMap.measurable_eval 1)
      (measurable_scalePath t measurable_gluedWienerProcess continuous_gluedWienerProcess)]
  have heq : (fun γ : C(unitInterval, ℝ) ↦ γ 1) ∘
      scalePath t gluedWienerProcess continuous_gluedWienerProcess = gluedWienerProcess t := by
    ext ω; simp [scalePath]
  rw [heq, (isBrownianReal_gluedWienerProcess.hasLaw_eval t).map_eq]

/-- **One-dimensional Brownian motion joint reflection law**: for a filtered Brownian motion `W`
with continuous paths starting at `0`, `t > 0`, `r < a`, and any measurable `A ⊆ (r, ∞)`,
`P {ω | (∀ s ∈ [0, t], r < a + W s ω) ∧ a + W t ω ∈ A}` equals
`∫⁻ b in A, ENNReal.ofReal (heatGaussDensity t (b - a) - heatGaussDensity t (a + b - 2 * r))`. -/
theorem IsFilteredPreBrownianReal.measure_forall_Icc_gt_and_eval_mem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {t : ℝ≥0} (ht : 0 < t) {a r : ℝ} (har : r < a)
    {A : Set ℝ} (hA : MeasurableSet A) (hAr : A ⊆ Set.Ioi r) :
    P {ω | (∀ s ∈ Set.Icc 0 t, r < a + W s ω) ∧ a + W t ω ∈ A} =
      ∫⁻ b in A, ENNReal.ofReal
        (heatGaussDensity (t : ℝ) (b - a) - heatGaussDensity (t : ℝ) (a + b - 2 * r)) := by
  have _ := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  let B : ℝ≥0 → Ω → ℝ := fun s ω ↦ -W s ω
  have hB_cont : ∀ ω, Continuous (B · ω) := fun ω ↦ (hcont ω).neg
  have hB0 : ∀ ω, B 0 ω = 0 := fun ω ↦ by simp [B, h0 ω]
  have hB_filt : IsFilteredPreBrownianReal ℱ B P := by
    refine Adapted.isFilteredPreBrownianReal (fun s ↦ (hW.adapted s).neg)
      (fun t ↦ by
        rw [show B t = -W t by ext ω; simp [B]]
        simpa only [neg_zero] using gaussianReal_neg (hW.hasLaw_eval t))
      (fun u v huv ↦ ?_)
    rw [show B v - B u = (-·) ∘ (W v - W u) by ext ω; simp [B]; ring,
      ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hW.indep_sub huv)
      (MeasurableSpace.comap_mono measurable_neg.comap_le)
  have hB_meas : ∀ s, Measurable (B s) := fun s ↦ (hB_filt.adapted s).mono (ℱ.le s) le_rfl
  let m : ℝ := a - r
  have hm : 0 < m := sub_pos.mpr har
  let τ : Ω → WithTop ℝ≥0 := levelPassageTime B m
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_levelPassageTime hB_filt.adapted hB_cont m
  have hτ_meas : Measurable τ := measurable_levelPassageTime hB_meas hB_cont m
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    have hlt : ∀ᵐ ω ∂P, τ ω < ⊤ :=
      (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr <| by
        simpa [τ, driftedBrownian_zero_one] using
          hB_filt.prob_levelPassageTime_driftedBrownian_lt_top hB_cont hB0 (le_rfl : (0 : ℝ) ≤ 0) hm
    exact hlt.mono fun _ h ↦ h.ne
  let W' : ℝ≥0 → Ω → ℝ := shiftedBrownian B τ
  have hW'_bm : IsBrownianReal W' P :=
    hB_filt.isBrownianReal_shiftedBrownian (Eventually.of_forall hB_cont) hτ hτ_fin
  have hW'_meas : ∀ s, Measurable (W' s) := fun s ↦ measurable_shiftedBrownian hB_meas hB_cont hτ s
  have hW'_cont : ∀ ω, Continuous (W' · ω) := fun ω ↦
    ((hB_cont ω).comp (continuous_id.add continuous_const)).sub continuous_const
  let Φ : Ω → C(unitInterval, ℝ) := scalePath t W' hW'_cont
  have hΦ_meas : Measurable Φ := measurable_scalePath t hW'_meas hW'_cont
  have hind_Φ : IndepFun τ Φ P := by
    have hind := hB_filt.indep_shiftedBrownian_stoppedMeasurableSpace hB_cont hτ hτ_fin
    rw [IndepFun_iff_Indep]
    refine (indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hind hτ.measurable.comap_le) ?_).symm
    have hborel : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
        ⨆ u : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (fun f ↦ f u) :=
      ContinuousMap.borel_eq_iSup_comap_eval
    change MeasurableSpace.comap Φ inferInstance ≤ _
    rw [hborel, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro u; rw [MeasurableSpace.comap_comp]
    have heq : ((fun f : C(unitInterval, ℝ) ↦ f u) ∘ Φ) =
        (fun g : ℝ≥0 →
            ℝ ↦ g (NNReal.mk ((u : ℝ) * (t : ℝ)) (mul_nonneg u.property.1 t.coe_nonneg))) ∘
          (fun ω s ↦ W' s ω) := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  have hneg_meas : Measurable (fun ω ↦ -Φ ω) := measurable_neg.comp hΦ_meas
  have hjoint_eq : P.map (fun ω ↦ (τ ω, Φ ω)) = P.map (fun ω ↦ (τ ω, -Φ ω)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hτ_meas.aemeasurable hΦ_meas.aemeasurable).mp hind_Φ,
      (indepFun_iff_map_prod_eq_prod_map_map hτ_meas.aemeasurable hneg_meas.aemeasurable).mp
        (hind_Φ.comp measurable_id measurable_neg),
      map_scalePath_eq_neg hW'_bm hW'_meas hW'_cont ht]
  let S : Set ℝ := {x : ℝ | a - x ∈ A}
  have hS : MeasurableSet S := hA.preimage (measurable_const.sub measurable_id)
  let remU : WithTop ℝ≥0 → unitInterval := fun u ↦
    Set.projIcc (0 : ℝ) 1 zero_le_one (((t - u.untopD 0 : ℝ≥0) : ℝ) / (t : ℝ))
  have hremU_meas : Measurable remU := by
    have huntop : Measurable (fun u : WithTop ℝ≥0 ↦ u.untopD (0 : ℝ≥0)) :=
      measurable_of_Iic fun r ↦ by
      rw [show (fun u : WithTop ℝ≥0 ↦ u.untopD (0 : ℝ≥0)) ⁻¹' Set.Iic r =
        {(⊤ : WithTop ℝ≥0)} ∪ Set.Iic (r : WithTop ℝ≥0) by
          ext u; cases u with
          | top => simp
          | coe x =>
            simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff,
              WithTop.untopD_coe, WithTop.coe_ne_top, false_or, WithTop.coe_le_coe]]
      exact (measurableSet_singleton _).union measurableSet_Iic
    exact continuous_projIcc.measurable.comp
      ((NNReal.continuous_coe.measurable.comp (measurable_const.sub huntop)).div_const _)
  let E : Set (WithTop ℝ≥0 × C(unitInterval, ℝ)) :=
    {p | p.1 ≤ (t : WithTop ℝ≥0) ∧ m + p.2 (remU p.1) ∈ S}
  have hE : MeasurableSet E := (measurableSet_le measurable_fst measurable_const).inter
    (hS.preimage (measurable_const.add
      (continuous_eval.measurable.comp (measurable_snd.prodMk (hremU_meas.comp measurable_fst)))))
  have hE_eq : P ((fun ω ↦ (τ ω, Φ ω)) ⁻¹' E) = P ((fun ω ↦ (τ ω, -Φ ω)) ⁻¹' E) := by
    have h1 := congrArg (fun μ : Measure _ ↦ μ E) hjoint_eq
    rwa [Measure.map_apply (hτ_meas.prodMk hΦ_meas) hE,
      Measure.map_apply (hτ_meas.prodMk hneg_meas) hE] at h1
  have hval_of_le : ∀ {ω : Ω}, τ ω ≤ (t : WithTop ℝ≥0) →
      m + Φ ω (remU (τ ω)) = B t ω ∧ m + -(Φ ω (remU (τ ω))) = 2 * m - B t ω := fun {ω} hle ↦ by
    have hfin : τ ω < ⊤ := lt_of_le_of_lt hle (WithTop.coe_lt_top t)
    have hspec := (levelPassageTime_spec_of_lt_top (hB_cont ω)
      (by rw [hB0 ω]; exact hm.le) hfin).1
    have hle_nn : (τ ω).untopD 0 ≤ t := by
      cases h : τ ω with
      | top => exact absurd h hfin.ne
      | coe r =>
        have hle' : (r : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by simpa [h] using hle
        exact WithTop.coe_le_coe.mp hle'
    have hfrac : (((t - (τ ω).untopD 0 : ℝ≥0) : ℝ) / (t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (NNReal.coe_nonneg _) ht_pos.le,
        (div_le_one ht_pos).mpr (NNReal.coe_le_coe.mpr tsub_le_self)⟩
    have hΦ_eq : Φ ω (remU (τ ω)) = B t ω - m := by
      simp only [Φ, scalePath, ContinuousMap.coe_mk, remU,
        Set.projIcc_of_mem zero_le_one hfrac, W']
      rw [shiftedBrownian_apply,
        show NNReal.mk (((t - (τ ω).untopD 0 : ℝ≥0) : ℝ) / (t : ℝ) * (t : ℝ))
          (mul_nonneg (Set.mem_Icc.mp hfrac).1 t.coe_nonneg) + (τ ω).untopD 0 = t by
          ext; simp [div_mul_cancel₀ _ ht_pos.ne', NNReal.coe_sub hle_nn], hspec]
    constructor <;> linarith
  have hpre1 : (fun ω ↦ (τ ω, Φ ω)) ⁻¹' E = {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ B t ω ∈ S} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (hval_of_le h1).1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1,
      (hval_of_le h1).1.symm ▸ h2⟩⟩
  have hpre2 : (fun ω ↦ (τ ω, -Φ ω)) ⁻¹' E = {ω | 2 * m - B t ω ∈ S} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, neg_apply]
    refine ⟨fun ⟨h1, h2⟩ ↦ (hval_of_le h1).2 ▸ h2, fun hmem ↦ ?_⟩
    have hgt : m < B t ω := by
      have := hAr (show a - (2 * m -
        B t ω) ∈ A from hmem); simp only [Set.mem_Ioi, m] at this ⊢; linarith
    have hle : τ ω ≤ (t : WithTop ℝ≥0) := by
      rw [levelPassageTime_le_iff_le_processRunningMax (hB_cont ω) t m]
      exact hgt.le.trans (le_processRunningMax_of_mem_Icc (hB_cont ω) ⟨zero_le, le_rfl⟩)
    exact ⟨hle, (hval_of_le hle).2.symm ▸ hmem⟩
  rw [hpre1, hpre2] at hE_eq
  have hsurv_eq : {ω | (∀ s ∈ Set.Icc 0 t, r < a + W s ω) ∧ a + W t ω ∈ A} =
      {ω | B t ω ∈ S} \ {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ B t ω ∈ S} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, S, B, sub_neg_eq_add]
    have hiff : (∀ s ∈ Set.Icc 0 t, r < a + W s ω) ↔ ¬ (τ ω ≤ (t : WithTop ℝ≥0)) := by
      rw [levelPassageTime_le_iff_le_processRunningMax (hB_cont ω) t m, not_le]
      refine ⟨fun h ↦ ?_, fun h s hs ↦ ?_⟩
      · obtain ⟨s₀, hs₀, hmax⟩ := exists_mem_Icc_eq_processRunningMax (hB_cont ω) t
        rw [← hmax]; dsimp only [B, m]; linarith [h s₀ hs₀]
      · have := le_processRunningMax_of_mem_Icc (hB_cont ω) hs; dsimp only [B,
        m] at this h; linarith
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun ⟨hle, _⟩ ↦ hiff.mp h1 hle⟩,
      fun ⟨h2, hn⟩ ↦ ⟨hiff.mpr fun hle ↦ hn ⟨hle, h2⟩, h2⟩⟩
  have hsub_ev : {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ B t ω ∈ S} ⊆ {ω | B t ω ∈ S} := fun _ h ↦ h.2
  rw [hsurv_eq, measure_sdiff hsub_ev
    ((measurableSet_le hτ_meas measurable_const).inter (hS.preimage (hB_meas t))).nullMeasurableSet
    (measure_ne_top P _), hE_eq]
  have hWt_meas : Measurable (W t) := (hW.adapted t).mono (ℱ.le t) le_rfl
  have hm_add : Measurable (fun ω ↦ a + W t ω) := (measurable_const_add a).comp hWt_meas
  have hm_ref : Measurable (fun ω ↦ 2 * r - (a + W t ω)) :=
    (measurable_const.sub (measurable_const_add a)).comp hWt_meas
  have hm1 : P {ω | B t ω ∈ S} = ∫⁻ b in A, ENNReal.ofReal (heatGaussDensity (t : ℝ) (b - a)) := by
    have hlaw : P.map (fun ω ↦ a + W t ω) = gaussianReal a t := by
      rw [show (fun ω ↦ a + W t ω) = (fun x : ℝ ↦ a + x) ∘ W t from rfl,
        ← Measure.map_map (measurable_const_add a) hWt_meas, (hW.hasLaw_eval t).map_eq,
        gaussianReal_map_const_add]; simp
    rw [show {ω | B t ω ∈ S} = (fun ω ↦ a + W t ω) ⁻¹' A by ext ω; simp [S, B],
      ← Measure.map_apply hm_add hA, hlaw, gaussianReal_apply a ht.ne' A]
    refine setLIntegral_congr_fun hA fun b _ ↦ ?_
    rw [congr_fun (gaussianPDF_def a t) b, congr_fun (gaussianPDFReal_def a t) b,
      heatGaussDensity_of_pos ht_pos]; simp [one_div]
  have hm2 : P {ω | 2 * m - B t ω ∈ S} =
      ∫⁻ b in A, ENNReal.ofReal (heatGaussDensity (t : ℝ) (a + b - 2 * r)) := by
    have hlaw : P.map (fun ω ↦ 2 * r - (a + W t ω)) = gaussianReal (2 * r - a) t := by
      rw [show (fun ω ↦ 2 * r - (a + W t ω)) =
          ((fun x : ℝ ↦ (2 * r - a) + x) ∘ (fun x : ℝ ↦ (-1 : ℝ) * x)) ∘ W t by
          ext ω; simp only [Function.comp_apply]; ring,
        ← Measure.map_map ((measurable_const_add _).comp (measurable_const_mul _)) hWt_meas,
        (hW.hasLaw_eval t).map_eq,
        ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
        gaussianReal_map_const_mul, gaussianReal_map_const_add]
      congr 1 <;> [ring; (ext; simp)]
    rw [show {ω | 2 * m - B t ω ∈ S} = (fun ω ↦ 2 * r - (a + W t ω)) ⁻¹' A by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, B, m]; ring_nf,
      ← Measure.map_apply hm_ref hA, hlaw, gaussianReal_apply (2 * r - a) ht.ne' A]
    refine setLIntegral_congr_fun hA fun b _ ↦ ?_
    rw [congr_fun (gaussianPDF_def (2 * r - a) t) b,
      congr_fun (gaussianPDFReal_def (2 * r - a) t) b, heatGaussDensity_of_pos ht_pos,
      show (b - (2 * r - a)) ^ 2 = (a + b - 2 * r) ^ 2 by ring]; simp [one_div]
  rw [hm1, hm2, ← lintegral_sub]
  · exact setLIntegral_congr_fun hA fun b _ ↦
      (ENNReal.ofReal_sub _ (heatGaussDensity_nonneg _ _)).symm
  · exact ENNReal.measurable_ofReal.comp
      ((measurable_heatGaussDensity (t : ℝ)).comp
        ((measurable_const.add measurable_id).sub_const (2 * r)))
  · exact hm2 ▸ measure_ne_top P _
  · filter_upwards [ae_restrict_mem hA] with b hb
    exact ENNReal.ofReal_le_ofReal
      (by linarith [heatGaussDensity_sub_nonneg ht_pos har.le (hAr hb).le])

/-- Continuity of the unit-interval path minimum `g ↦ sInf (g '' [0, 1])`. -/
theorem continuous_pathMin :
    Continuous (fun g : C(unitInterval, ℝ) ↦ sInf (g '' Set.Icc (0 : unitInterval) 1)) := by
  have h1 : Continuous (fun g : C(unitInterval, ℝ) ↦
      (g, ((0 : unitInterval), (1 : unitInterval)))) :=
    continuous_id.prodMk continuous_const
  exact sInf_Icc_continuousOn.comp_continuous h1 fun _ ↦ zero_le_one

/-- A continuous path stays strictly above `r` iff `r` is less than its minimum. -/
theorem forall_gt_iff_lt_pathMin (g : C(unitInterval, ℝ)) (r : ℝ) :
    (∀ u : unitInterval, r < g u) ↔ r < sInf (g '' Set.Icc (0 : unitInterval) 1) := by
  have hIcc : Set.Icc (0 : unitInterval) 1 = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ ⟨u.property.1, u.property.2⟩
  rw [hIcc, Set.image_univ]
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
  have hinf : sInf (Set.range g) = g u₀ :=
    le_antisymm (csInf_le ⟨g u₀, by rintro _ ⟨u, rfl⟩; exact hu₀ (Set.mem_univ u)⟩ ⟨u₀, rfl⟩)
      (le_csInf (Set.range_nonempty g) (by rintro _ ⟨u, rfl⟩; exact hu₀ (Set.mem_univ u)))
  rw [hinf]
  exact ⟨fun h ↦ h u₀, fun h u ↦ lt_of_lt_of_le h (hu₀ (Set.mem_univ u))⟩

/-- A continuous path stays at least `r` iff `r` is at most its minimum. -/
theorem forall_le_iff_le_pathMin (g : C(unitInterval, ℝ)) (r : ℝ) :
    (∀ u : unitInterval, r ≤ g u) ↔ r ≤ sInf (g '' Set.Icc (0 : unitInterval) 1) := by
  have hIcc : Set.Icc (0 : unitInterval) 1 = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ ⟨u.property.1, u.property.2⟩
  rw [hIcc, Set.image_univ]
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
  have hinf : sInf (Set.range g) = g u₀ :=
    le_antisymm (csInf_le ⟨g u₀, by rintro _ ⟨u, rfl⟩; exact hu₀ (Set.mem_univ u)⟩ ⟨u₀, rfl⟩)
      (le_csInf (Set.range_nonempty g) (by rintro _ ⟨u, rfl⟩; exact hu₀ (Set.mem_univ u)))
  rw [hinf]
  exact ⟨fun h ↦ h u₀, fun h u ↦ le_trans h (hu₀ (Set.mem_univ u))⟩

/-- Openness of `{γ | ∀ u, r < a + γ u}` in `C(unitInterval, ℝ)`. -/
theorem isOpen_forall_gt_add (a r : ℝ) :
    IsOpen {γ : C(unitInterval, ℝ) | ∀ u : unitInterval, r < a + γ u} := by
  let c : C(unitInterval, ℝ) := ⟨fun _ ↦ a, continuous_const⟩
  have hcont : Continuous (fun γ : C(unitInterval, ℝ) ↦
      sInf (⇑(c + γ) '' Set.Icc (0 : unitInterval) 1)) :=
    continuous_pathMin.comp (continuous_const.add continuous_id)
  have heq : {γ : C(unitInterval, ℝ) | ∀ u : unitInterval, r < a + γ u} =
      {γ | r < sInf (⇑(c + γ) '' Set.Icc (0 : unitInterval) 1)} := by
    ext γ; exact forall_gt_iff_lt_pathMin (c + γ) r
  rw [heq]; exact isOpen_lt continuous_const hcont

/-- Closedness of `{γ | ∀ u, r ≤ a + γ u}` in `C(unitInterval, ℝ)`. -/
theorem isClosed_forall_le_add (a r : ℝ) :
    IsClosed {γ : C(unitInterval, ℝ) | ∀ u : unitInterval, r ≤ a + γ u} := by
  let c : C(unitInterval, ℝ) := ⟨fun _ ↦ a, continuous_const⟩
  have hcont : Continuous (fun γ : C(unitInterval, ℝ) ↦
      sInf (⇑(c + γ) '' Set.Icc (0 : unitInterval) 1)) :=
    continuous_pathMin.comp (continuous_const.add continuous_id)
  have heq : {γ : C(unitInterval, ℝ) | ∀ u : unitInterval, r ≤ a + γ u} =
      {γ | r ≤ sInf (⇑(c + γ) '' Set.Icc (0 : unitInterval) 1)} := by
    ext γ; exact forall_le_iff_le_pathMin (c + γ) r
  rw [heq]; exact isClosed_le continuous_const hcont

private lemma wienerPathLaw_forall_gt_and_eval_one {t : ℝ≥0} (ht : 0 < t) {a r : ℝ} (har : r < a)
    {A : Set ℝ} (hA : MeasurableSet A) (hAr : A ⊆ Set.Ioi r) :
    (scaledWienerPathLaw t) {γ | (∀ u : unitInterval, r < a + γ u) ∧ a + γ 1 ∈ A} =
      ∫⁻ b in A, ENNReal.ofReal
        (heatGaussDensity (t : ℝ) (b - a) - heatGaussDensity (t : ℝ) (a + b - 2 * r)) := by
  let hmeas : ∀ s, StronglyMeasurable (gluedWienerProcess s) :=
    fun s ↦ (measurable_gluedWienerProcess s).stronglyMeasurable
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  rw [← map_scalePath_eq_wienerPathLaw isBrownianReal_gluedWienerProcess
      measurable_gluedWienerProcess continuous_gluedWienerProcess ht]
  have hEv : MeasurableSet {γ : C(unitInterval, ℝ) | (∀ u, r < a + γ u) ∧ a + γ 1 ∈ A} :=
    (isOpen_forall_gt_add a r).measurableSet.inter
      (hA.preimage ((measurable_const_add a).comp (ContinuousMap.measurable_eval 1)))
  rw [Measure.map_apply (measurable_scalePath t measurable_gluedWienerProcess
    continuous_gluedWienerProcess) hEv]
  have hpre : scalePath t gluedWienerProcess continuous_gluedWienerProcess ⁻¹'
      {γ | (∀ u : unitInterval, r < a + γ u) ∧ a + γ 1 ∈ A} =
      {ω | (∀ s ∈ Set.Icc 0 t, r < a + gluedWienerProcess s ω) ∧
        a + gluedWienerProcess t ω ∈ A} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, scalePath, ContinuousMap.coe_mk,
      Set.Icc.coe_one, one_mul, NNReal.mk_coe]
    refine and_congr ⟨fun h s hs ↦ ?_, fun h u ↦ h _ ⟨zero_le, ?_⟩⟩ Iff.rfl
    · have hmem : (s : ℝ) / (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg s.coe_nonneg (NNReal.coe_pos.mpr ht).le,
          (div_le_one (NNReal.coe_pos.mpr ht)).mpr (NNReal.coe_le_coe.mpr hs.2)⟩
      simpa [div_mul_cancel₀ _ (NNReal.coe_pos.mpr ht).ne'] using h ⟨(s : ℝ) / (t : ℝ), hmem⟩
    · exact NNReal.coe_le_coe.mp (by simpa using mul_le_of_le_one_left t.coe_nonneg u.property.2)
  rw [hpre]
  exact IsFilteredPreBrownianReal.measure_forall_Icc_gt_and_eval_mem hfilt
    continuous_gluedWienerProcess gluedWienerProcess_zero ht har hA hAr

/-- Endpoint law of `scaledWienerPathLaw t` restricted to paths staying strictly above `r - a`. -/
theorem map_eval_one_restrict_gt_wienerPathLaw {t : ℝ≥0} (ht : 0 < t) {a r : ℝ} (har : r < a) :
    ((scaledWienerPathLaw t).restrict {γ | ∀ u : unitInterval, r < a + γ u}).map (fun γ ↦ a + γ 1) =
      volume.withDensity (fun b ↦ (Set.Ioi r).indicator
        (fun b ↦ ENNReal.ofReal
          (heatGaussDensity (t : ℝ) (b - a) - heatGaussDensity (t : ℝ) (a + b - 2 * r))) b) := by
  refine Measure.ext fun A hA ↦ ?_
  have hm : Measurable (fun γ : C(unitInterval, ℝ) ↦ a + γ 1) :=
    (measurable_const_add a).comp (ContinuousMap.measurable_eval 1)
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), withDensity_apply _ hA]
  have hsplit : ((fun γ : C(unitInterval, ℝ) ↦ a + γ 1) ⁻¹' A) ∩ {γ | ∀ u, r < a + γ u} =
      {γ | (∀ u, r < a + γ u) ∧ a + γ 1 ∈ A ∩ Set.Ioi r} := by
    ext γ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2 1⟩, fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩⟩
  rw [hsplit, wienerPathLaw_forall_gt_and_eval_one ht har (hA.inter measurableSet_Ioi)
    Set.inter_subset_right, ← lintegral_indicator hA,
    ← lintegral_indicator (hA.inter measurableSet_Ioi)]
  refine lintegral_congr fun b ↦ ?_
  by_cases h1 : b ∈ A <;> by_cases h2 : b ∈ Set.Ioi r <;> simp [h1, h2]

/-- Continuous concatenation of two unit-interval paths at split time `p ∈ (0, 1)`. -/
def concatUnitPath {p : ℝ} (hp0 : 0 < p) (_hp1 : p < 1)
    (γ₁ γ₂ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun u ↦ if (u : ℝ) ≤ p then γ₁ (Set.projIcc (0 : ℝ) 1 zero_le_one ((u : ℝ) / p))
      else γ₁ 1 + (γ₂ (Set.projIcc (0 : ℝ) 1 zero_le_one (((u : ℝ) - p) / (1 - p))) - γ₂ 0),
    Continuous.if_le
      (γ₁.continuous.comp (continuous_projIcc.comp (continuous_subtypeVal.div_const p)))
      (continuous_const.add ((γ₂.continuous.comp (continuous_projIcc.comp
        ((continuous_subtypeVal.sub continuous_const).div_const (1 - p)))).sub continuous_const))
      continuous_subtypeVal continuous_const fun u hu ↦ by simp [hu, div_self hp0.ne']⟩

/-- Pointwise evaluation of `concatUnitPath`. -/
@[simp]
theorem concatUnitPath_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (γ₁ γ₂ : C(unitInterval, ℝ)) (u : unitInterval) :
    concatUnitPath hp0 hp1 γ₁ γ₂ u =
      if (u : ℝ) ≤ p then γ₁ (Set.projIcc (0 : ℝ) 1 zero_le_one ((u : ℝ) / p))
      else γ₁ 1 + (γ₂ (Set.projIcc (0 : ℝ) 1 zero_le_one (((u : ℝ) - p) / (1 - p))) - γ₂ 0) := by
  rfl

/-- Joint continuity of `concatUnitPath hp0 hp1`. -/
theorem continuous_concatPath {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Continuous (fun q : C(unitInterval, ℝ) × C(unitInterval, ℝ) ↦
      concatUnitPath hp0 hp1 q.1 q.2) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hproj : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have he1 : Continuous (fun z : (C(unitInterval, ℝ) × C(unitInterval, ℝ)) × unitInterval ↦
      z.1.1 (Set.projIcc (0 : ℝ) 1 zero_le_one ((z.2 : ℝ) / p))) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (hproj.comp ((continuous_subtypeVal.comp continuous_snd).div_const p)))
  have he2 : Continuous (fun z : (C(unitInterval, ℝ) × C(unitInterval, ℝ)) × unitInterval ↦
      z.1.1 1 + (z.1.2 (Set.projIcc (0 : ℝ) 1 zero_le_one (((z.2 : ℝ) - p) / (1 - p))) -
        z.1.2 0)) :=
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)).add
      ((continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        (hproj.comp (((continuous_subtypeVal.comp continuous_snd).sub
          continuous_const).div_const (1 - p))))).sub
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const)))
  exact Continuous.if_le he1 he2 (continuous_subtypeVal.comp continuous_snd) continuous_const
    fun z hz ↦ by simp [hz, div_self hp0.ne']

/-- Measurability of coordinatewise three-dimensional path concatenation. -/
theorem measurable_concatPath3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Measurable (fun q : (Fin 3 → C(unitInterval, ℝ)) × (Fin 3 → C(unitInterval, ℝ)) ↦
      fun i : Fin 3 ↦ concatUnitPath hp0 hp1 (q.1 i) (q.2 i)) :=
  (continuous_pi fun i ↦ (continuous_concatPath hp0 hp1).comp
    (((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd))).measurable

/-- Evaluation of `concatUnitPath` on the left half `[0, 1/2]` when `p = 1/2`. -/
theorem concatPath_half_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p = 1 / 2)
    (γ₁ γ₂ : C(unitInterval, ℝ)) (u : unitInterval) :
    concatUnitPath hp0 hp1 γ₁ γ₂
      ⟨(u : ℝ) / 2, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩ = γ₁ u := by
  simp only [concatUnitPath, ContinuousMap.coe_mk, hp]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [u.property.2]) h),
    show (u : ℝ) / 2 / (1 / 2) = (u : ℝ) by ring, Set.projIcc_of_mem zero_le_one u.property]

/-- Evaluation of `concatUnitPath` on the right half `(1/2, 1]` when `p = 1/2`. -/
theorem concatPath_half_right {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p = 1 / 2)
    (γ₁ γ₂ : C(unitInterval, ℝ)) (h0 : γ₂ 0 = 0) {u : unitInterval} (hu : 0 < (u : ℝ)) :
    concatUnitPath hp0 hp1 γ₁ γ₂ ⟨(1 +
        (u : ℝ)) / 2, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩ =
      γ₁ 1 + γ₂ u := by
  simp only [concatUnitPath, ContinuousMap.coe_mk, hp, h0, sub_zero]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
    show ((1 + (u : ℝ)) / 2 - 1 / 2) / (1 - 1 / 2) = (u : ℝ) by ring,
    Set.projIcc_of_mem zero_le_one u.property]

/-- Concatenating independent `scaledWienerPathLaw t₁` and `scaledWienerPathLaw t₂` gives
`scaledWienerPathLaw (t₁ + t₂)`. -/
theorem map_concatPath_wienerPathLaw {t₁ t₂ : ℝ≥0} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    have hp0 : 0 < (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) :=
      div_pos (NNReal.coe_pos.mpr ht₁) (add_pos (NNReal.coe_pos.mpr ht₁) (NNReal.coe_pos.mpr ht₂))
    have hp1 : (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) < 1 :=
      (div_lt_one (add_pos (NNReal.coe_pos.mpr ht₁) (NNReal.coe_pos.mpr ht₂))).mpr
        (lt_add_of_pos_right _ (NNReal.coe_pos.mpr ht₂))
    ((scaledWienerPathLaw t₁).prod (scaledWienerPathLaw t₂)).map
      (fun q ↦ concatUnitPath hp0 hp1 q.1 q.2) =
      scaledWienerPathLaw (t₁ + t₂) := by
  intro hp0 hp1
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  let hmeas : ∀ s, StronglyMeasurable (W s) :=
    fun s ↦ (measurable_gluedWienerProcess s).stronglyMeasurable
  let ℱ := Filtration.natural W hmeas
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hτ : IsStoppingTime ℱ (fun _ ↦ (t₁ : WithTop ℝ≥0)) := isStoppingTime_const ℱ t₁
  have hτ_fin : ∀ᵐ ω ∂P, (t₁ : WithTop ℝ≥0) ≠ ⊤ := Eventually.of_forall fun _ ↦ WithTop.coe_ne_top
  let W₂ := shiftedBrownian W (fun _ ↦ (t₁ : WithTop ℝ≥0))
  have hW₂_bm : IsBrownianReal W₂ P :=
    hW.isBrownianReal_shiftedBrownian (Eventually.of_forall continuous_gluedWienerProcess) hτ hτ_fin
  have hW₂_cont : ∀ ω, Continuous (W₂ · ω) := fun ω ↦
    ((continuous_gluedWienerProcess ω).comp
      (continuous_id.add continuous_const)).sub continuous_const
  have hW₂_meas : ∀ s, Measurable (W₂ s) :=
    fun s ↦ measurable_shiftedBrownian
      measurable_gluedWienerProcess continuous_gluedWienerProcess hτ s
  let Φ₁ := scalePath t₁ W continuous_gluedWienerProcess
  let Φ₂ := scalePath t₂ W₂ hW₂_cont
  have hΦ₁_m : Measurable Φ₁ := measurable_scalePath t₁ measurable_gluedWienerProcess
    continuous_gluedWienerProcess
  have hΦ₂_m : Measurable Φ₂ := measurable_scalePath t₂ hW₂_meas hW₂_cont
  have hind : IndepFun Φ₁ Φ₂ P := by
    have hst := hW.indep_shiftedBrownian_stoppedMeasurableSpace
      continuous_gluedWienerProcess hτ hτ_fin
    have hborel : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
        ⨆ u : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (fun f ↦ f u) :=
      ContinuousMap.borel_eq_iSup_comap_eval
    rw [IndepFun_iff_Indep]
    refine (indep_of_indep_of_le_left (indep_of_indep_of_le_right hst ?_) ?_).symm
    · change MeasurableSpace.comap Φ₁ inferInstance ≤ _
      rw [hborel, MeasurableSpace.comap_iSup, iSup_le_iff]
      intro u; rw [MeasurableSpace.comap_comp, IsStoppingTime.measurableSpace_const ℱ t₁]
      have hle : NNReal.mk ((u : ℝ) * (t₁ : ℝ)) (mul_nonneg u.property.1 t₁.coe_nonneg) ≤ t₁ :=
        NNReal.coe_le_coe.mp (by simpa using mul_le_of_le_one_left t₁.coe_nonneg u.property.2)
      exact ((hW.adapted _).mono (ℱ.mono hle) le_rfl).comap_le
    · change MeasurableSpace.comap Φ₂ inferInstance ≤ _
      rw [hborel, MeasurableSpace.comap_iSup, iSup_le_iff]
      intro u
      have heq : ((fun f : C(unitInterval, ℝ) ↦ f u) ∘ Φ₂) =
          (fun g : ℝ≥0 → ℝ ↦ g (NNReal.mk ((u : ℝ) * (t₂ : ℝ))
            (mul_nonneg u.property.1 t₂.coe_nonneg))) ∘ (fun ω s ↦ W₂ s ω) := rfl
      rw [MeasurableSpace.comap_comp, heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  rw [← map_scalePath_eq_wienerPathLaw isBrownianReal_gluedWienerProcess
      measurable_gluedWienerProcess continuous_gluedWienerProcess ht₁,
    ← map_scalePath_eq_wienerPathLaw hW₂_bm hW₂_meas hW₂_cont ht₂,
    ← (indepFun_iff_map_prod_eq_prod_map_map hΦ₁_m.aemeasurable hΦ₂_m.aemeasurable).mp hind,
    Measure.map_map (continuous_concatPath hp0 hp1).measurable (hΦ₁_m.prodMk hΦ₂_m),
    ← map_scalePath_eq_wienerPathLaw isBrownianReal_gluedWienerProcess
      measurable_gluedWienerProcess continuous_gluedWienerProcess (add_pos ht₁ ht₂)]
  congr 1; ext ω u
  simp only [Function.comp_apply, concatUnitPath, ContinuousMap.coe_mk, Φ₁, Φ₂, scalePath, W₂,
    shiftedBrownian_const]
  have ht12 : (0 : ℝ) < (t₁ : ℝ) + (t₂ : ℝ) :=
    add_pos (NNReal.coe_pos.mpr ht₁) (NNReal.coe_pos.mpr ht₂)
  split_ifs with hle
  · have hmem : (u : ℝ) / ((t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg u.property.1 hp0.le, (div_le_one hp0).mpr hle⟩
    rw [Set.projIcc_of_mem zero_le_one hmem]; congr 1; ext
    simp only [NNReal.coe_mk, NNReal.coe_add]; field_simp [(NNReal.coe_pos.mpr ht₁).ne', ht12.ne']
  · have hrem : 1 - (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) = (t₂ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ)) := by
      field_simp [ht12.ne']; ring
    have hmem : ((u : ℝ) - (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) /
        (1 - (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr (not_le.mp hle).le) (sub_pos.mpr hp1).le,
        (div_le_one (sub_pos.mpr hp1)).mpr (by linarith [u.property.2])⟩
    rw [Set.projIcc_of_mem zero_le_one hmem]
    have h0' : NNReal.mk ((0 : unitInterval) * (t₂ : ℝ)) (mul_nonneg le_rfl t₂.coe_nonneg) + t₁ =
      t₁ := by
      ext; simp
    have h1' : NNReal.mk ((1 : unitInterval) * (t₁ : ℝ)) (mul_nonneg zero_le_one t₁.coe_nonneg) =
      t₁ := by
      ext; simp
    have ha' : NNReal.mk (((u : ℝ) - (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) /
        (1 - (t₁ : ℝ) / ((t₁ : ℝ) + (t₂ : ℝ))) * (t₂ : ℝ))
        (mul_nonneg (Set.mem_Icc.mp hmem).1 t₂.coe_nonneg) + t₁ =
        NNReal.mk ((u : ℝ) * ((t₁ + t₂ : ℝ≥0) : ℝ)) (mul_nonneg u.property.1 (t₁ +
            t₂).coe_nonneg) := by
      ext; simp only [NNReal.coe_add, NNReal.coe_mk, hrem]
      field_simp [(NNReal.coe_pos.mpr ht₂).ne', ht12.ne']; ring
    rw [h0', h1', ha']; ring

/-- `scaledWienerPathLaw 1` coincides with `stdWienerMeasure`. -/
theorem wienerPathLaw_one :
    scaledWienerPathLaw 1 = (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  simp [scaledWienerPathLaw]

/-- `gaussianReal 0 t` has Lebesgue density `heatGaussDensity t`. -/
theorem gaussianReal_eq_withDensity_heatGauss {t : ℝ≥0} (ht : 0 < t) :
    gaussianReal 0 t =
      volume.withDensity (fun x ↦ ENNReal.ofReal (heatGaussDensity (t : ℝ) x)) := by
  rw [gaussianReal_of_var_ne_zero 0 ht.ne']
  congr 1; ext x
  have hmk : NNReal.mk (t : ℝ) (NNReal.coe_pos.mpr ht).le = t := NNReal.mk_coe t _
  rw [gaussianPDF, ← hmk, ← heatGaussDensity_eq_gaussianPDFReal (NNReal.coe_pos.mpr ht)]
  rfl

/-- Relation `chiPDFReal 3 √t a = 2 * a * levyHitDensity a t` for `t, a > 0`. -/
theorem chiPDFReal_three_sqrt {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    chiPDFReal 3 (Real.sqrt t) a = 2 * a * levyHitDensity a t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [chiPDFReal_of_pos (by norm_num) hs ha, levyHitDensity_of_pos a ht]
  have hGamma : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have h2pow : (2 : ℝ) ^ (1 - (3 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show (1 - (3 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
      ← Real.sqrt_eq_rpow]
  have hcube : Real.sqrt (2 * Real.pi * t ^ 3) =
      Real.sqrt 2 * Real.sqrt Real.pi * (Real.sqrt t) ^ 3 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
      show t ^ 3 = t * t * t by ring, Real.sqrt_mul (mul_nonneg ht.le ht.le),
      Real.sqrt_mul ht.le]; ring
  rw [hGamma, h2pow, hcube, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast,
    div_pow, Real.sq_sqrt ht.le, show -(a ^ 2 / t) / 2 = -a ^ 2 / (2 * t) by ring]
  field_simp [hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  exact Real.sq_sqrt ht.le

/-- Measurability of the closed-interval minimum `e ↦ sInf (e '' Icc s₁ s₂)`. -/
theorem measurable_intervalMin (s₁ s₂ : unitInterval) :
    Measurable (fun e : C(unitInterval, ℝ) ↦ sInf (e '' Set.Icc s₁ s₂)) := by
  by_cases hle : s₁ ≤ s₂
  · have hle' : (s₁ : ℝ) ≤ (s₂ : ℝ) := hle
    let r : C(unitInterval, ℝ) → C(unitInterval, ℝ) := fun e ↦
      ⟨fun u ↦ e ⟨(s₁ : ℝ) + (u : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ)),
        ⟨by nlinarith [s₁.property.1, u.property.1, hle'], by nlinarith [s₂.property.2,
            u.property.2, hle']⟩⟩,
        e.continuous.comp (Continuous.subtype_mk
          (continuous_const.add (continuous_subtypeVal.mul continuous_const)) _)⟩
    have hr_cont : Continuous r :=
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        continuous_eval.comp (continuous_fst.prodMk (Continuous.subtype_mk
          (continuous_const.add
            ((continuous_subtypeVal.comp continuous_snd).mul continuous_const)) _))
    have heq : (fun e : C(unitInterval, ℝ) ↦ sInf (e '' Set.Icc s₁ s₂)) =
        (fun g : C(unitInterval, ℝ) ↦ sInf (g '' Set.Icc (0 : unitInterval) 1)) ∘ r := by
      ext e; simp only [Function.comp_apply]; congr 1; ext y; constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        have ht1' : (s₁ : ℝ) ≤ (t : ℝ) := ht1
        have ht2' : (t : ℝ) ≤ (s₂ : ℝ) := ht2
        by_cases hEq : (s₁ : ℝ) = (s₂ : ℝ)
        · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          change e ⟨(s₁ : ℝ) + (0 : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ)), _⟩ = e t
          congr 1; ext; change (s₁ : ℝ) + (0 : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ)) = (t : ℝ); linarith
        · have hlt : (s₁ : ℝ) < (s₂ : ℝ) := lt_of_le_of_ne hle' hEq
          have hmem : ((t : ℝ) - (s₁ : ℝ)) / ((s₂ : ℝ) - (s₁ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (sub_nonneg.mpr ht1') (sub_pos.mpr hlt).le,
             (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht2' _)⟩
          refine ⟨⟨_, hmem⟩, ⟨hmem.1, hmem.2⟩, ?_⟩
          change e ⟨(s₁ : ℝ) +
            (((t : ℝ) - (s₁ : ℝ)) / ((s₂ : ℝ) - (s₁ : ℝ))) * ((s₂ : ℝ) - (s₁ : ℝ)), _⟩ = e t
          congr 1; ext
          change (s₁ : ℝ) + (((t : ℝ) - (s₁ : ℝ)) / ((s₂ : ℝ) - (s₁ : ℝ))) * ((s₂ : ℝ) - (s₁ : ℝ)) =
            (t : ℝ)
          rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']; ring
      · rintro ⟨u, _, rfl⟩
        refine ⟨⟨(s₁ : ℝ) + (u : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ)),
          ⟨by nlinarith [s₁.property.1, u.property.1, hle'], by nlinarith [s₂.property.2,
              u.property.2, hle']⟩⟩, ⟨?_, ?_⟩, rfl⟩
        · change (s₁ : ℝ) ≤ (s₁ : ℝ) + (u : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ))
          nlinarith [u.property.1, hle']
        · change (s₁ : ℝ) + (u : ℝ) * ((s₂ : ℝ) - (s₁ : ℝ)) ≤ (s₂ : ℝ)
          nlinarith [u.property.2, hle']
    rw [heq]; exact (continuous_pathMin.comp hr_cont).measurable
  · have hemp : Set.Icc s₁ s₂ = ∅ := Set.Icc_eq_empty hle
    simp only [hemp, Set.image_empty]; exact measurable_const

/-- A continuous path stays strictly above `r` on `[s₁, s₂]` iff `r < sInf (e '' Icc s₁ s₂)`. -/
theorem sInf_image_Icc_gt_iff {e : C(unitInterval, ℝ)} {s₁ s₂ : unitInterval} (hle : s₁ ≤ s₂)
    (r : ℝ) :
    r < sInf (e '' Set.Icc s₁ s₂) ↔ ∀ s ∈ Set.Icc s₁ s₂, r < e s := by
  have hne : (Set.Icc s₁ s₂).Nonempty := ⟨s₁, le_rfl, hle⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne e.continuous.continuousOn
  have hinf : sInf (e '' Set.Icc s₁ s₂) = e t₀ :=
    le_antisymm (csInf_le (isCompact_Icc.image e.continuous).bddBelow ⟨t₀, ht₀, rfl⟩)
      (le_csInf (hne.image e) fun _ ⟨t, ht, h⟩ ↦ h ▸ hmin ht)
  rw [hinf]
  exact ⟨fun h s hs ↦ lt_of_lt_of_le h (hmin hs), fun h ↦ h t₀ ht₀⟩

end PaperLib.ProbabilityTheory
