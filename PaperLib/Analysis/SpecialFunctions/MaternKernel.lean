module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# The Matérn Correlation Profile, Gaussian Scale Mixture, and Nonstationary Convolution Kernel

This module develops the real-analytic theory of the Matérn correlation profile
`Real.maternProfile`, its exact inverse-gamma Gaussian scale mixture representation, and the
nonstationary convolutional (Paciorek–Schervish) Matérn kernel `Real.maternConvKernel`.

## Main declarations

* `Real.maternProfile`, `Real.maternProfile_def`, `Real.maternProfile_zero`,
  `Real.maternProfile_of_ne_zero`, `Real.maternProfile_neg`, `Real.maternProfile_abs`:
  unit-scale Matérn correlation profile `M_ν(r)` continuous at `r = 0`.
* `Real.maternMixingDensity`, `Real.maternMixingDensity_def`, `Real.maternMixingDensity_of_pos`,
  `Real.maternMixingDensity_of_nonpos`, `Real.maternMixingDensity_eq_inverseGammaPDFReal`,
  `Real.maternMixingDensity_nonneg`, `Real.maternMixingDensity_pos`,
  `Real.integrableOn_maternMixingDensity_Ioi`, `Real.integral_maternMixingDensity_Ioi`,
  `Real.integrableOn_rpow_mul_maternMixingDensity_Ioi`,
  `Real.integral_rpow_mul_maternMixingDensity_Ioi`,
  `Real.integrableOn_exp_neg_mul_maternMixingDensity_Ioi`,
  `Real.maternProfile_eq_integral_exp_mul_maternMixingDensity`:
  inverse-gamma mixing density `μ_ν` on `(0, ∞)`, probability normalization, real-power moments
  for `s < ν`, and the exact Gaussian scale mixture representation
  `M_ν(r) = ∫ a in Ioi 0, exp (-a * r ^ 2) * maternMixingDensity ν a`.
* `Real.maternProfile_pos`, `Real.maternProfile_nonneg`, `Real.maternProfile_le_one`,
  `Real.continuous_maternProfile`, `Real.hasDerivAt_maternProfile`,
  `Real.abs_mul_deriv_maternProfile_le`:
  positivity, unit upper bound, continuity on `ℝ`, and derivative and logarithmic-derivative bounds
  for `ν > 1`.
* `Real.maternGaussianFeature`, `Real.maternGaussianFeature_def`,
  `Real.maternGaussianKernel`, `Real.maternGaussianKernel_def`,
  `Real.maternConvDetFactor`, `Real.maternConvDetFactor_def`,
  `Real.maternConvKernel`, `Real.maternConvKernel_def`,
  `Real.integral_maternGaussianFeature_mul`,
  `Real.maternConvKernel_eq_integral_maternGaussianKernel`:
  isotropic Gaussian convolution features on finite-dimensional real inner product spaces `V`
  (including `EuclideanSpace ℝ (Fin n)`), their exact `L²` inner-product factorization into the
  nonstationary Gaussian kernel, and the resulting Gaussian mixture representation of
  `Real.maternConvKernel`.
* `Real.maternConvKernel_comm`, `Real.maternConvKernel_self`,
  `Real.maternConvKernel_pos`, `Real.maternConvKernel_nonneg`, `Real.maternConvKernel_le_one`,
  `Real.continuousOn_maternConvKernel`, `Real.abs_maternConvKernel_sub_le`:
  symmetry, unit diagonal, positivity, boundedness by `1`, joint continuity on
  `(0, ∞) × (0, ∞) × V × V`, and the uniform log-scale Lipschitz bound with explicit constant
  `(Module.finrank ℝ V : ℝ) / 4 + exp (-1)` for `ν > 1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real InnerProductSpace

namespace Real

/-! ### The Matérn correlation profile and inverse-gamma mixing density -/

/-- Unit-scale Matérn correlation profile of smoothness `ν`:
`M_ν(r) = (2 ^ (1 - ν) / Γ(ν)) * (√(2 * ν) * |r|) ^ ν * K_ν(√(2 * ν) * |r|)` for `r ≠ 0`,
extended continuously by `1` at `r = 0`. -/
@[pp_nodot]
def maternProfile (ν r : ℝ) : ℝ :=
  if r = 0 then 1
  else 2 ^ (1 - ν) / Gamma ν * (√(2 * ν) * |r|) ^ ν * besselK ν (√(2 * ν) * |r|)

/-- Unfolds `Real.maternProfile` to its piecewise definition. -/
theorem maternProfile_def (ν r : ℝ) :
    maternProfile ν r =
      if r = 0 then 1
      else 2 ^ (1 - ν) / Gamma ν * (√(2 * ν) * |r|) ^ ν * besselK ν (√(2 * ν) * |r|) := by rfl

@[simp, grind =]
theorem maternProfile_zero (ν : ℝ) : maternProfile ν 0 = 1 :=
  ite_eq_left rfl

theorem maternProfile_of_ne_zero (ν : ℝ) {r : ℝ} (hr : r ≠ 0) :
    maternProfile ν r =
      2 ^ (1 - ν) / Gamma ν * (√(2 * ν) * |r|) ^ ν * besselK ν (√(2 * ν) * |r|) :=
  ite_eq_right hr

@[simp, grind =]
theorem maternProfile_neg (ν r : ℝ) : maternProfile ν (-r) = maternProfile ν r := by
  simp only [maternProfile_def, neg_eq_zero, abs_neg]

@[simp, grind =]
theorem maternProfile_abs (ν r : ℝ) : maternProfile ν |r| = maternProfile ν r := by
  simp only [maternProfile_def, abs_eq_zero, abs_abs]

/-- Inverse-gamma mixing density `μ_ν(a) = (ν / 2)^ν / Γ(ν) * a^(-ν - 1) * exp (-ν / (2 * a))`
on `(0, ∞)`, vanishing for `a ≤ 0` or `ν ≤ 0`. It is the real-valued density of
`TauCeti.Probability.inverseGammaMeasure ν (ν / 2)`. -/
@[pp_nodot]
def maternMixingDensity (ν a : ℝ) : ℝ :=
  if 0 < ν ∧ 0 < a then
    (ν / 2) ^ ν / Gamma ν * a ^ (-ν - 1) * exp (-(ν / 2) / a)
  else 0

/-- Unfolds `Real.maternMixingDensity` to its piecewise formula. -/
theorem maternMixingDensity_def (ν a : ℝ) :
    maternMixingDensity ν a =
      if 0 < ν ∧ 0 < a then
        (ν / 2) ^ ν / Gamma ν * a ^ (-ν - 1) * exp (-(ν / 2) / a)
      else 0 := by rfl

@[simp, grind =]
theorem maternMixingDensity_of_pos {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    maternMixingDensity ν a =
      (ν / 2) ^ ν / Gamma ν * a ^ (-ν - 1) * exp (-(ν / 2) / a) :=
  ite_eq_left ⟨hν, ha⟩

@[simp, grind =]
theorem maternMixingDensity_of_nonpos {ν a : ℝ} (ha : a ≤ 0) :
    maternMixingDensity ν a = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr ha) h.2

@[simp, grind =]
theorem maternMixingDensity_of_nonpos_left {ν a : ℝ} (hν : ν ≤ 0) :
    maternMixingDensity ν a = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr hν) h.1

/-- `Real.maternMixingDensity ν` is identically the inverse-gamma density with shape `ν` and scale
`ν / 2`. -/
theorem maternMixingDensity_eq_inverseGammaPDFReal (ν a : ℝ) :
    maternMixingDensity ν a = TauCeti.Probability.inverseGammaPDFReal ν (ν / 2) a := by
  by_cases h : 0 < ν ∧ 0 < a
  · rw [maternMixingDensity_of_pos h.1 h.2,
      TauCeti.Probability.inverseGammaPDFReal_of_pos h.1 (half_pos h.1) h.2]
  · rw [maternMixingDensity_def, ite_eq_right h]
    by_cases hν : 0 < ν
    · have ha : a ≤ 0 := not_lt.mp fun ha ↦ h ⟨hν, ha⟩
      rw [TauCeti.Probability.inverseGammaPDFReal_of_nonpos ha]
    · rw [TauCeti.Probability.inverseGammaPDFReal_of_not_pos (fun h' ↦ hν h'.1)]

/-- `Real.maternMixingDensity ν a` is nonnegative everywhere. -/
theorem maternMixingDensity_nonneg (ν a : ℝ) : 0 ≤ maternMixingDensity ν a := by
  rw [maternMixingDensity_eq_inverseGammaPDFReal]
  exact TauCeti.Probability.inverseGammaPDFReal_nonneg ν (ν / 2) a

/-- `Real.maternMixingDensity ν a` is strictly positive for `0 < ν` and `0 < a`. -/
theorem maternMixingDensity_pos {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    0 < maternMixingDensity ν a := by
  rw [maternMixingDensity_of_pos hν ha]
  have hγ : 0 < Gamma ν := Gamma_pos_of_pos hν
  positivity

@[fun_prop]
theorem measurable_maternMixingDensity (ν : ℝ) : Measurable (maternMixingDensity ν) := by
  have heq : maternMixingDensity ν = TauCeti.Probability.inverseGammaPDFReal ν (ν / 2) :=
    funext (maternMixingDensity_eq_inverseGammaPDFReal ν)
  rw [heq]
  exact TauCeti.Probability.measurable_inverseGammaPDFReal ν (ν / 2)

private lemma integral_inverseGammaMeasure_eq_setIntegral {α β : ℝ} {f : ℝ → ℝ} :
    ∫ a, f a ∂TauCeti.Probability.inverseGammaMeasure α β =
      ∫ a in Ioi (0 : ℝ), f a * TauCeti.Probability.inverseGammaPDFReal α β a := by
  rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
  have heq : TauCeti.Probability.inverseGammaPDF α β =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal α β x) :=
    funext (TauCeti.Probability.inverseGammaPDF_eq_ofReal α β)
  rw [heq, TauCeti.MeasureTheory.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_inverseGammaPDFReal α β).aemeasurable
      (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg α β)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun x hx ↦ by
      simp [TauCeti.Probability.inverseGammaPDFReal_of_nonpos (not_lt.mp hx)])]
  exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by rw [smul_eq_mul, mul_comm]

private lemma integrable_inverseGammaMeasure_iff_integrableOn {α β : ℝ} {f : ℝ → ℝ} :
    Integrable f (TauCeti.Probability.inverseGammaMeasure α β) ↔
      IntegrableOn (fun a : ℝ ↦ f a * TauCeti.Probability.inverseGammaPDFReal α β a) (Ioi 0) := by
  rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
  have heq : TauCeti.Probability.inverseGammaPDF α β =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal α β x) :=
    funext (TauCeti.Probability.inverseGammaPDF_eq_ofReal α β)
  rw [heq, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (TauCeti.Probability.measurable_inverseGammaPDFReal α β).aemeasurable
      (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg α β))]
  constructor
  · intro h
    exact h.integrableOn.congr_fun
      (fun a _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]) measurableSet_Ioi
  · intro h
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine (integrableOn_zero.congr_fun (fun a ha ↦ ?_) measurableSet_Iic).union
      (h.congr_fun (fun a _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]) measurableSet_Ioi)
    simp [TauCeti.Probability.inverseGammaPDFReal_of_nonpos ha]

/-- The Matérn mixing density is integrable on `(0, ∞)` for every `ν : ℝ`. -/
theorem integrableOn_maternMixingDensity_Ioi (ν : ℝ) :
    IntegrableOn (maternMixingDensity ν) (Ioi 0) := by
  by_cases hν : 0 < ν
  · have hprob := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hν (half_pos hν)
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ))
        (TauCeti.Probability.inverseGammaMeasure ν (ν / 2)) := integrable_const 1
    rw [integrable_inverseGammaMeasure_iff_integrableOn] at h1
    exact h1.congr_fun (fun a _ ↦ by
      dsimp only
      rw [one_mul, maternMixingDensity_eq_inverseGammaPDFReal]) measurableSet_Ioi
  · exact integrableOn_zero.congr_fun (fun a _ ↦
      (maternMixingDensity_of_nonpos_left (not_lt.mp hν)).symm) measurableSet_Ioi

/-- The Matérn mixing density is a probability density on `(0, ∞)` for `0 < ν`. -/
theorem integral_maternMixingDensity_Ioi {ν : ℝ} (hν : 0 < ν) :
    ∫ a in Ioi (0 : ℝ), maternMixingDensity ν a = 1 := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hν (half_pos hν)
  have h := integral_inverseGammaMeasure_eq_setIntegral (α := ν) (β := ν / 2) (f := fun _ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, one_smul, one_mul] at h
  rw [setIntegral_congr_fun measurableSet_Ioi fun a _ ↦
    maternMixingDensity_eq_inverseGammaPDFReal ν a, ← h]

/-- Real-power integrability under the Matérn mixing density: `a ↦ a ^ s * maternMixingDensity ν a`
is integrable on `(0, ∞)` for `0 < ν` and `s < ν`. -/
theorem integrableOn_rpow_mul_maternMixingDensity_Ioi {ν s : ℝ} (hν : 0 < ν) (hs : s < ν) :
    IntegrableOn (fun a : ℝ ↦ a ^ s * maternMixingDensity ν a) (Ioi 0) := by
  have hi := (TauCeti.Probability.integrable_rpow_inverseGammaMeasure_iff hν (half_pos hν) s).mpr hs
  rw [integrable_inverseGammaMeasure_iff_integrableOn] at hi
  exact hi.congr_fun (fun a _ ↦ by
    dsimp only
    rw [maternMixingDensity_eq_inverseGammaPDFReal]) measurableSet_Ioi

/-- **Real-power moments of the Matérn mixing density**: for `0 < ν` and `s < ν`,
`∫ a in Ioi 0, a ^ s * maternMixingDensity ν a = (ν / 2) ^ s * Γ(ν - s) / Γ(ν)`. -/
theorem integral_rpow_mul_maternMixingDensity_Ioi {ν s : ℝ} (hν : 0 < ν) (hs : s < ν) :
    ∫ a in Ioi (0 : ℝ), a ^ s * maternMixingDensity ν a =
      (ν / 2) ^ s * Gamma (ν - s) / Gamma ν := by
  have h := integral_inverseGammaMeasure_eq_setIntegral (α := ν) (β := ν / 2) (f := fun a ↦ a ^ s)
  rw [TauCeti.Probability.integral_rpow_inverseGammaMeasure hν (half_pos hν) hs] at h
  rw [setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by
    rw [maternMixingDensity_eq_inverseGammaPDFReal], ← h]

/-- For every `ν : ℝ` and `r : ℝ`, `a ↦ exp (-a * r ^ 2) * maternMixingDensity ν a` is integrable
on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_maternMixingDensity_Ioi (ν r : ℝ) :
    IntegrableOn (fun a : ℝ ↦ exp (-a * r ^ 2) * maternMixingDensity ν a) (Ioi 0) := by
  refine (integrableOn_maternMixingDensity_Ioi ν).mono'
    ((Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
  rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (maternMixingDensity_nonneg ν a)]
  have hexp : exp (-a * r ^ 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  exact mul_le_of_le_one_left (maternMixingDensity_nonneg ν a) hexp

/-- **Gaussian scale mixture representation of the Matérn correlation profile**:
for `0 < ν` and every `r : ℝ`,
`M_ν(r) = ∫ a in Ioi 0, exp (-a * r ^ 2) * maternMixingDensity ν a`. -/
theorem maternProfile_eq_integral_exp_mul_maternMixingDensity {ν : ℝ} (hν : 0 < ν) (r : ℝ) :
    maternProfile ν r = ∫ a in Ioi (0 : ℝ), exp (-a * r ^ 2) * maternMixingDensity ν a := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [sq, mul_zero, exp_zero, one_mul, maternProfile_zero,
      integral_maternMixingDensity_Ioi hν]
  · rw [maternProfile_of_ne_zero ν hr]
    have hr2 : 0 < 2 * r ^ 2 := by positivity
    have hgig := ProbabilityTheory.integral_gigKernel_Ioi (-ν) hr2 hν
    have hcongr : ∫ a in Ioi (0 : ℝ), exp (-a * r ^ 2) * maternMixingDensity ν a =
        (ν / 2) ^ ν / Gamma ν *
          ∫ a in Ioi (0 : ℝ), ProbabilityTheory.gigKernel (-ν) (2 * r ^ 2) ν a := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
      rw [maternMixingDensity_of_pos hν ha,
        ProbabilityTheory.gigKernel_of_pos (-ν) (2 * r ^ 2) ν ha]
      have hexp : exp (-a * r ^ 2) * exp (-(ν / 2) / a) =
          exp (-(2 * r ^ 2 * a + ν / a) / 2) := by
        rw [← exp_add]; congr 1; field_simp [ha.ne']; ring
      calc exp (-a * r ^ 2) * ((ν / 2) ^ ν / Gamma ν * a ^ (-ν - 1) * exp (-(ν / 2) / a))
          = (ν / 2) ^ ν / Gamma ν * (a ^ (-ν - 1) * (exp (-a * r ^ 2) * exp (-(ν / 2) / a))) := by
            ring
        _ = (ν / 2) ^ ν / Gamma ν * (a ^ (-ν - 1) * exp (-(2 * r ^ 2 * a + ν / a) / 2)) := by
            rw [hexp]
    rw [hcongr, hgig, ProbabilityTheory.gigNormConst_def, besselK_neg_left]
    have hsqrt : √(2 * r ^ 2 * ν) = √(2 * ν) * |r| := by
      rw [show 2 * r ^ 2 * ν = (2 * ν) * r ^ 2 by ring,
        sqrt_mul (by positivity : 0 ≤ 2 * ν), sqrt_sq_eq_abs]
    have hpow : (ν / 2) ^ ν * (ν / (2 * r ^ 2)) ^ (-ν / 2) =
        2 ^ (-ν) * (√(2 * ν) * |r|) ^ ν := by
      have h1 : (ν / (2 * r ^ 2)) ^ (-ν / 2) = (2 * r ^ 2 / ν) ^ (ν / 2) := by
        rw [show -ν / 2 = -(ν / 2) by ring, rpow_neg (by positivity),
          ← inv_rpow (by positivity), inv_div]
      have h2 : (ν / 2) ^ ν = (ν ^ 2 / 4) ^ (ν / 2) := by
        rw [show ν ^ 2 / 4 = (ν / 2) ^ 2 by ring, ← rpow_natCast (ν / 2) 2,
          ← rpow_mul (by positivity)]
        congr 1; norm_num; ring
      have h3 : (ν ^ 2 / 4) ^ (ν / 2) * (2 * r ^ 2 / ν) ^ (ν / 2) =
          (ν * r ^ 2 / 2) ^ (ν / 2) := by
        rw [← mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [hν.ne']; norm_num
      have h4 : (√(2 * ν) * |r|) ^ ν = (2 * ν * r ^ 2) ^ (ν / 2) := by
        rw [← hsqrt, sqrt_eq_rpow, ← rpow_mul (by positivity),
          show (1 / 2 : ℝ) * ν = ν / 2 by ring]
        congr 1; ring
      have h5 : (2 : ℝ) ^ (-ν) * (2 * ν * r ^ 2) ^ (ν / 2) = (ν * r ^ 2 / 2) ^ (ν / 2) := by
        have h2neg : (2 : ℝ) ^ (-ν) = (1 / 4 : ℝ) ^ (ν / 2) := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
            ← rpow_mul zero_le_two]
          congr 1; ring
        rw [h2neg, ← mul_rpow (by positivity) (by positivity)]
        congr 1; ring
      rw [h1, h2, h3, h4, h5]
    have h2pow : (2 : ℝ) ^ (1 - ν) = 2 * (2 : ℝ) ^ (-ν) := by
      rw [show (1 - ν : ℝ) = 1 + (-ν) by ring, rpow_add two_pos, rpow_one]
    rw [hsqrt, h2pow]
    have hgamma_ne : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν).ne'
    calc 2 * 2 ^ (-ν) / Gamma ν * (√(2 * ν) * |r|) ^ ν * besselK ν (√(2 * ν) * |r|)
        = (2 * (2 ^ (-ν) * (√(2 * ν) * |r|) ^ ν)) / Gamma ν * besselK ν (√(2 * ν) * |r|) := by
          ring
      _ = (2 * ((ν / 2) ^ ν * (ν / (2 * r ^ 2)) ^ (-ν / 2))) / Gamma ν *
            besselK ν (√(2 * ν) * |r|) := by rw [← hpow]
      _ = (ν / 2) ^ ν / Gamma ν *
            (2 * (ν / (2 * r ^ 2)) ^ (-ν / 2) * besselK ν (√(2 * ν) * |r|)) := by
          field_simp [hgamma_ne]

/-! ### Positivity, boundedness, continuity, and derivatives of `Real.maternProfile` -/

/-- Strict positivity `0 < Real.maternProfile ν r` for `0 < ν` and all `r : ℝ`. -/
theorem maternProfile_pos {ν : ℝ} (hν : 0 < ν) (r : ℝ) : 0 < maternProfile ν r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [maternProfile_of_ne_zero ν hr]
    have hγ : 0 < Gamma ν := Gamma_pos_of_pos hν
    have hx : 0 < √(2 * ν) * |r| := mul_pos (sqrt_pos.mpr (by positivity)) (abs_pos.mpr hr)
    have hK : 0 < besselK ν (√(2 * ν) * |r|) := besselK_pos ν hx
    positivity

/-- Nonnegativity `0 ≤ Real.maternProfile ν r` for `0 < ν` and all `r : ℝ`. -/
theorem maternProfile_nonneg {ν : ℝ} (hν : 0 < ν) (r : ℝ) : 0 ≤ maternProfile ν r :=
  (maternProfile_pos hν r).le

/-- Unit upper bound `Real.maternProfile ν r ≤ 1` for `0 < ν` and all `r : ℝ`. -/
theorem maternProfile_le_one {ν : ℝ} (hν : 0 < ν) (r : ℝ) : maternProfile ν r ≤ 1 := by
  rw [maternProfile_eq_integral_exp_mul_maternMixingDensity hν r,
    ← integral_maternMixingDensity_Ioi hν]
  refine setIntegral_mono_on (integrableOn_exp_neg_mul_maternMixingDensity_Ioi ν r)
    (integrableOn_maternMixingDensity_Ioi ν) measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
  have hexp : exp (-a * r ^ 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  exact mul_le_of_le_one_left (maternMixingDensity_nonneg ν a) hexp

/-- `Real.maternProfile ν` is continuous on `ℝ` for every `0 < ν`. -/
@[fun_prop]
theorem continuous_maternProfile {ν : ℝ} (hν : 0 < ν) : Continuous (maternProfile ν) := by
  have heq : maternProfile ν =
      fun r ↦ ∫ a in Ioi (0 : ℝ), exp (-a * r ^ 2) * maternMixingDensity ν a :=
    funext (maternProfile_eq_integral_exp_mul_maternMixingDensity hν)
  rw [heq]
  refine continuous_of_dominated (bound := maternMixingDensity ν) ?_ ?_
    (integrableOn_maternMixingDensity_Ioi ν) ?_
  · intro r
    exact (Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable
  · intro r
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _),
      abs_of_nonneg (maternMixingDensity_nonneg ν a)]
    exact mul_le_of_le_one_left (maternMixingDensity_nonneg ν a)
      (exp_le_one_iff.mpr (by nlinarith [sq_nonneg r]))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a _
    fun_prop

/-- For `1 < ν` and every `r : ℝ`, `Real.maternProfile ν` is differentiable at `r` with derivative
`-2 * r * ∫ a in Ioi 0, a * exp (-a * r ^ 2) * maternMixingDensity ν a`. -/
theorem hasDerivAt_maternProfile {ν : ℝ} (hν : 1 < ν) (r : ℝ) :
    HasDerivAt (maternProfile ν)
      (-2 * r * ∫ a in Ioi (0 : ℝ), a * exp (-a * r ^ 2) * maternMixingDensity ν a) r := by
  have hν0 : 0 < ν := by linarith
  have heq : maternProfile ν =
      fun s ↦ ∫ a in Ioi (0 : ℝ), exp (-a * s ^ 2) * maternMixingDensity ν a :=
    funext (maternProfile_eq_integral_exp_mul_maternMixingDensity hν0)
  rw [heq]
  set R : ℝ := |r| + 1
  have hR : 0 < R := by positivity
  let F : ℝ → ℝ → ℝ := fun s a ↦ exp (-a * s ^ 2) * maternMixingDensity ν a
  let F' : ℝ → ℝ → ℝ := fun s a ↦ -2 * s * a * exp (-a * s ^ 2) * maternMixingDensity ν a
  let bound : ℝ → ℝ := fun a ↦ 2 * R * (a ^ (1 : ℝ) * maternMixingDensity ν a)
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 hν).const_mul (2 * R)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Metric.ball r 1) (F := F) (F' := F')
    (bound := bound) (Metric.ball_mem_nhds r zero_lt_one)
    (Eventually.of_forall fun s ↦
      (Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable)
    (integrableOn_exp_neg_mul_maternMixingDensity_Ioi ν r)
    ((Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable)
    ?_ hb_int ?_).2
  · refine hd.congr_deriv ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by dsimp only [F']; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a) s hs
    have hs_abs : |s| ≤ R := by
      have hdist : |s - r| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
      have htri : |s| ≤ |s - r| + |r| := by
        simpa [sub_add_cancel] using abs_add_le (s - r) r
      dsimp only [R]; linarith
    dsimp only [F', bound]
    rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_two,
      abs_of_pos ha, abs_of_pos (exp_pos _), abs_of_nonneg (maternMixingDensity_nonneg ν a),
      rpow_one]
    have hexp : exp (-a * s ^ 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    have h1 : 2 * |s| * a * exp (-a * s ^ 2) ≤ 2 * R * a := by
      have hle : 2 * |s| * a ≤ 2 * R * a := by nlinarith
      calc 2 * |s| * a * exp (-a * s ^ 2)
          ≤ 2 * |s| * a * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 2 * |s| * a := mul_one _
        _ ≤ 2 * R * a := hle
    calc 2 * |s| * a * exp (-a * s ^ 2) * maternMixingDensity ν a
        ≤ (2 * R * a) * maternMixingDensity ν a :=
          mul_le_mul_of_nonneg_right h1 (maternMixingDensity_nonneg ν a)
      _ = 2 * R * (a * maternMixingDensity ν a) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a _ s _
    dsimp only [F, F']
    have h1 : HasDerivAt (fun u : ℝ ↦ -a * u ^ 2) (-2 * s * a) s := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
      exact (hp.const_mul (-a)).congr_deriv (by ring)
    exact ((h1.exp).mul_const (maternMixingDensity ν a)).congr_deriv (by ring)

private lemma mul_exp_neg_le_exp_neg_one_aux (x : ℝ) : x * exp (-x) ≤ exp (-1) := by
  have h1 : x ≤ exp (x - 1) := by linarith [add_one_le_exp (x - 1)]
  calc x * exp (-x)
      ≤ exp (x - 1) * exp (-x) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (-1) := by rw [← exp_add]; congr 1; ring

/-- **Logarithmic-derivative bound for `Real.maternProfile`**: for `1 < ν` and every `r : ℝ`,
`|r * deriv (maternProfile ν) r| ≤ 2 * exp (-1)`, uniformly in `ν` and `r`. -/
theorem abs_mul_deriv_maternProfile_le {ν : ℝ} (hν : 1 < ν) (r : ℝ) :
    |r * deriv (maternProfile ν) r| ≤ 2 * exp (-1) := by
  have hν0 : 0 < ν := by linarith
  rw [(hasDerivAt_maternProfile hν r).deriv]
  have hint :
      IntegrableOn (fun a : ℝ ↦ a * exp (-a * r ^ 2) * maternMixingDensity ν a) (Ioi 0) := by
    refine (integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 hν).mono'
      ((Measurable.mul (by fun_prop) (measurable_maternMixingDensity ν)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a)
    rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (exp_pos _),
      abs_of_nonneg (maternMixingDensity_nonneg ν a), rpow_one]
    have hexp : exp (-a * r ^ 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
    have h1 : a * exp (-a * r ^ 2) ≤ a := mul_le_of_le_one_right ha.le hexp
    exact mul_le_mul_of_nonneg_right h1 (maternMixingDensity_nonneg ν a)
  have hnonneg : 0 ≤ ∫ a in Ioi (0 : ℝ), a * exp (-a * r ^ 2) * maternMixingDensity ν a :=
    setIntegral_nonneg measurableSet_Ioi fun a ha ↦
      mul_nonneg (mul_nonneg (le_of_lt ha) (exp_pos _).le) (maternMixingDensity_nonneg ν a)
  have habs : |r * (-2 * r * ∫ a in Ioi (0 : ℝ), a * exp (-a * r ^ 2) * maternMixingDensity ν a)| =
      2 * ∫ a in Ioi (0 : ℝ), (a * r ^ 2) * exp (-(a * r ^ 2)) * maternMixingDensity ν a := by
    rw [show r * (-2 * r * ∫ a in Ioi (0 : ℝ), a * exp (-a * r ^ 2) * maternMixingDensity ν a) =
        -(2 * (r ^ 2 * ∫ a in Ioi (0 : ℝ), a * exp (-a * r ^ 2) * maternMixingDensity ν a)) by ring,
      abs_neg, abs_of_nonneg (by positivity), ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
    rw [neg_mul]; ring
  rw [habs]
  have hint2 : IntegrableOn
      (fun a : ℝ ↦ (a * r ^ 2) * exp (-(a * r ^ 2)) * maternMixingDensity ν a) (Ioi 0) :=
    IntegrableOn.congr_fun (hint.const_mul (r ^ 2)) (fun a _ ↦ by
      rw [neg_mul]; ring) measurableSet_Ioi
  have hle : ∫ a in Ioi (0 : ℝ), (a * r ^ 2) * exp (-(a * r ^ 2)) * maternMixingDensity ν a ≤
      ∫ a in Ioi (0 : ℝ), exp (-1) * maternMixingDensity ν a := by
    refine setIntegral_mono_on hint2 ((integrableOn_maternMixingDensity_Ioi ν).const_mul (exp (-1)))
      measurableSet_Ioi fun a _ ↦
        mul_le_mul_of_nonneg_right
          (mul_exp_neg_le_exp_neg_one_aux (a * r ^ 2))
          (maternMixingDensity_nonneg ν a)
  rw [integral_const_mul, integral_maternMixingDensity_Ioi hν0, mul_one] at hle
  linarith

/-! ### Nonstationary convolutional (Paciorek–Schervish) Matérn kernel -/

/-- Dimension-dependent determinant prefactor
`(2 ^ (d / 2) * l₁ ^ (d / 4) * l₂ ^ (d / 4)) / (l₁ + l₂) ^ (d / 2)`
of the nonstationary convolutional kernel on a `d`-dimensional inner product space (`l₁, l₂ > 0`
denoting squared local correlation lengths). -/
@[pp_nodot]
def maternConvDetFactor (d : ℕ) (l₁ l₂ : ℝ) : ℝ :=
  (2 * √(l₁ * l₂) / (l₁ + l₂)) ^ ((d : ℝ) / 2)

/-- Unfolds `Real.maternConvDetFactor`. -/
theorem maternConvDetFactor_def (d : ℕ) (l₁ l₂ : ℝ) :
    maternConvDetFactor d l₁ l₂ = (2 * √(l₁ * l₂) / (l₁ + l₂)) ^ ((d : ℝ) / 2) := by rfl

/-- Equivalent product form `2^(d/2) * l₁^(d/4) * l₂^(d/4) / (l₁ + l₂)^(d/2)` of
`Real.maternConvDetFactor` for positive squared correlation lengths `l₁, l₂`. -/
theorem maternConvDetFactor_eq_div (d : ℕ) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    maternConvDetFactor d l₁ l₂ =
      2 ^ ((d : ℝ) / 2) * l₁ ^ ((d : ℝ) / 4) * l₂ ^ ((d : ℝ) / 4) / (l₁ + l₂) ^ ((d : ℝ) / 2) := by
  rw [maternConvDetFactor_def, div_rpow (by positivity) (by positivity),
    mul_rpow zero_le_two (sqrt_nonneg _), sqrt_mul hl₁.le,
    mul_rpow (sqrt_nonneg _) (sqrt_nonneg _), sqrt_eq_rpow, sqrt_eq_rpow,
    ← rpow_mul hl₁.le, ← rpow_mul hl₂.le, show (1 / 2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) / 4 by ring,
    mul_assoc]

@[grind =]
theorem maternConvDetFactor_comm (d : ℕ) (l₁ l₂ : ℝ) :
    maternConvDetFactor d l₁ l₂ = maternConvDetFactor d l₂ l₁ := by
  simp only [maternConvDetFactor_def, mul_comm l₁ l₂, add_comm l₁ l₂]

@[simp, grind =]
theorem maternConvDetFactor_self (d : ℕ) {l : ℝ} (hl : 0 < l) :
    maternConvDetFactor d l l = 1 := by
  rw [maternConvDetFactor_def, ← sq, sqrt_sq hl.le, show l + l = 2 * l by ring,
    div_self (by positivity), one_rpow]

/-- Positivity of `Real.maternConvDetFactor d l₁ l₂` for `0 < l₁` and `0 < l₂`. -/
theorem maternConvDetFactor_pos (d : ℕ) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    0 < maternConvDetFactor d l₁ l₂ := by
  rw [maternConvDetFactor_def]
  exact rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _

/-- AM–GM upper bound `Real.maternConvDetFactor d l₁ l₂ ≤ 1` for `0 < l₁` and `0 < l₂`. -/
theorem maternConvDetFactor_le_one (d : ℕ) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    maternConvDetFactor d l₁ l₂ ≤ 1 := by
  rw [maternConvDetFactor_def]
  have hamgm : 2 * √(l₁ * l₂) ≤ l₁ + l₂ := by
    have hsq : 0 ≤ (√l₁ - √l₂) ^ 2 := sq_nonneg _
    rw [sqrt_mul hl₁.le]
    nlinarith [sq_sqrt hl₁.le, sq_sqrt hl₂.le]
  exact rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr hamgm) (by positivity)

section ConvolutionalKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Completing the square for two weighted squared Euclidean distances on a real inner product
space. -/
private lemma completing_the_square_norm_sq {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (x y z : V) :
    ‖z - x‖ ^ 2 / l₁ + ‖z - y‖ ^ 2 / l₂ =
      ‖x - y‖ ^ 2 / (l₁ + l₂) +
        (l₁ + l₂) / (l₁ * l₂) * ‖z - ((l₂ / (l₁ + l₂)) • x + (l₁ / (l₁ + l₂)) • y)‖ ^ 2 := by
  set s : ℝ := l₁ + l₂
  have hs : 0 < s := by positivity
  set m : V := (l₂ / s) • x + (l₁ / s) • y
  set u : V := z - m
  set v : V := y - x
  have h1 : z - x = u + (l₁ / s) • v := by
    have hcoeff : l₂ / s + l₁ / s = 1 := by field_simp [hs.ne']; ring
    calc z - x = u + (m - x) := by dsimp only [u]; abel
      _ = u + ((l₂ / s) • x + (l₁ / s) • y - (1 : ℝ) • x) := by simp [m]
      _ = u + ((l₂ / s) • x + (l₁ / s) • y - (l₂ / s + l₁ / s) • x) := by rw [hcoeff]
      _ = u + (l₁ / s) • v := by dsimp only [v]; rw [add_smul, smul_sub]; abel
  have h2 : z - y = u - (l₂ / s) • v := by
    have hcoeff : l₂ / s + l₁ / s = 1 := by field_simp [hs.ne']; ring
    calc z - y = u + (m - y) := by dsimp only [u]; abel
      _ = u + ((l₂ / s) • x + (l₁ / s) • y - (1 : ℝ) • y) := by simp [m]
      _ = u + ((l₂ / s) • x + (l₁ / s) • y - (l₂ / s + l₁ / s) • y) := by rw [hcoeff]
      _ = u - (l₂ / s) • v := by dsimp only [v]; rw [add_smul, smul_sub]; abel
  have hnorm1 : ‖z - x‖ ^ 2 = ‖u‖ ^ 2 + 2 * (l₁ / s) * ⟪u, v⟫_ℝ + (l₁ / s) ^ 2 * ‖v‖ ^ 2 := by
    rw [h1, norm_add_sq_real, norm_smul, inner_smul_right, norm_eq_abs,
      abs_of_pos (div_pos hl₁ hs)]
    ring
  have hnorm2 : ‖z - y‖ ^ 2 = ‖u‖ ^ 2 - 2 * (l₂ / s) * ⟪u, v⟫_ℝ + (l₂ / s) ^ 2 * ‖v‖ ^ 2 := by
    rw [h2, norm_sub_sq_real, norm_smul, inner_smul_right, norm_eq_abs,
      abs_of_pos (div_pos hl₂ hs)]
    ring
  have hnv : ‖v‖ = ‖x - y‖ := norm_sub_rev y x
  rw [hnorm1, hnorm2, hnv]
  field_simp [hl₁.ne', hl₂.ne', hs.ne']
  ring

/-- Isotropic Gaussian feature map on a finite-dimensional real inner product space `V` at mixing
precision `a > 0` and squared local correlation length `l > 0`:
`Φ_a(l, x, z) = (4 * a / (π * l)) ^ (dim V / 4) * exp (-2 * a * ‖z - x‖ ^ 2 / l)`. -/
@[pp_nodot, nolint unusedArguments]
def maternGaussianFeature [FiniteDimensional ℝ V] (a l : ℝ) (x z : V) : ℝ :=
  (4 * a / (π * l)) ^ ((Module.finrank ℝ V : ℝ) / 4) * exp (-2 * a * ‖z - x‖ ^ 2 / l)

/-- Unfolds `Real.maternGaussianFeature`. -/
theorem maternGaussianFeature_def [FiniteDimensional ℝ V] (a l : ℝ) (x z : V) :
    maternGaussianFeature a l x z =
      (4 * a / (π * l)) ^ ((Module.finrank ℝ V : ℝ) / 4) * exp (-2 * a * ‖z - x‖ ^ 2 / l) := by rfl

/-- Nonstationary convolutional Gaussian kernel on a finite-dimensional real inner product space `V`
at mixing precision `a > 0` and squared local correlation lengths `l₁, l₂ > 0`:
`k_a(l₁, l₂, x, y) = maternConvDetFactor (dim V) l₁ l₂ * exp (-2 * a * ‖x - y‖ ^ 2 / (l₁ + l₂))`. -/
@[pp_nodot, nolint unusedArguments]
def maternGaussianKernel [FiniteDimensional ℝ V] (a l₁ l₂ : ℝ) (x y : V) : ℝ :=
  maternConvDetFactor (Module.finrank ℝ V) l₁ l₂ * exp (-2 * a * ‖x - y‖ ^ 2 / (l₁ + l₂))

/-- Unfolds `Real.maternGaussianKernel`. -/
theorem maternGaussianKernel_def [FiniteDimensional ℝ V] (a l₁ l₂ : ℝ) (x y : V) :
    maternGaussianKernel a l₁ l₂ x y =
      maternConvDetFactor (Module.finrank ℝ V) l₁ l₂ *
        exp (-2 * a * ‖x - y‖ ^ 2 / (l₁ + l₂)) := by rfl

/-- Nonstationary convolutional (Paciorek–Schervish) Matérn kernel of smoothness `ν` on a
finite-dimensional real inner product space `V`, parameterized by squared local correlation lengths
`l₁, l₂ > 0`:
`k_ν(l₁, l₂, x, y) = maternConvDetFactor (dim V) l₁ l₂ * M_ν(‖x - y‖ / √((l₁ + l₂) / 2))`. -/
@[pp_nodot, nolint unusedArguments]
def maternConvKernel [FiniteDimensional ℝ V] (ν l₁ l₂ : ℝ) (x y : V) : ℝ :=
  maternConvDetFactor (Module.finrank ℝ V) l₁ l₂ *
    maternProfile ν (‖x - y‖ / √((l₁ + l₂) / 2))

/-- Unfolds `Real.maternConvKernel`. -/
theorem maternConvKernel_def [FiniteDimensional ℝ V] (ν l₁ l₂ : ℝ) (x y : V) :
    maternConvKernel ν l₁ l₂ x y =
      maternConvDetFactor (Module.finrank ℝ V) l₁ l₂ *
        maternProfile ν (‖x - y‖ / √((l₁ + l₂) / 2)) := by rfl

variable [FiniteDimensional ℝ V]

/-- Symmetry of the nonstationary convolutional Matérn kernel under simultaneous exchange of
points and squared local correlation lengths. -/
theorem maternConvKernel_comm (ν l₁ l₂ : ℝ) (x y : V) :
    maternConvKernel ν l₁ l₂ x y = maternConvKernel ν l₂ l₁ y x := by
  simp only [maternConvKernel_def, maternConvDetFactor_comm, norm_sub_rev, add_comm l₁ l₂]

/-- On the diagonal `(l, x) = (l, x)` with `0 < l`, the convolutional Matérn kernel equals `1`. -/
@[simp, grind =]
theorem maternConvKernel_self (ν : ℝ) {l : ℝ} (hl : 0 < l) (x : V) :
    maternConvKernel ν l l x x = 1 := by
  simp [maternConvKernel_def, maternConvDetFactor_self, hl]

/-- Strict positivity `0 < Real.maternConvKernel ν l₁ l₂ x y` for `0 < ν, l₁, l₂`. -/
theorem maternConvKernel_pos {ν l₁ l₂ : ℝ} (hν : 0 < ν) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (x y : V) :
    0 < maternConvKernel ν l₁ l₂ x y :=
  mul_pos (maternConvDetFactor_pos _ hl₁ hl₂) (maternProfile_pos hν _)

/-- Nonnegativity `0 ≤ Real.maternConvKernel ν l₁ l₂ x y` for `0 < ν, l₁, l₂`. -/
theorem maternConvKernel_nonneg {ν l₁ l₂ : ℝ} (hν : 0 < ν) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (x y : V) : 0 ≤ maternConvKernel ν l₁ l₂ x y :=
  (maternConvKernel_pos hν hl₁ hl₂ x y).le

/-- Unit upper bound `Real.maternConvKernel ν l₁ l₂ x y ≤ 1` for `0 < ν, l₁, l₂`. -/
theorem maternConvKernel_le_one {ν l₁ l₂ : ℝ} (hν : 0 < ν) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (x y : V) : maternConvKernel ν l₁ l₂ x y ≤ 1 := by
  rw [maternConvKernel_def]
  calc maternConvDetFactor (Module.finrank ℝ V) l₁ l₂ *
        maternProfile ν (‖x - y‖ / √((l₁ + l₂) / 2))
      ≤ 1 * 1 := mul_le_mul (maternConvDetFactor_le_one _ hl₁ hl₂) (maternProfile_le_one hν _)
        (maternProfile_nonneg hν _) zero_le_one
    _ = 1 := one_mul 1

/-- Joint continuity of `(l₁, l₂, x, y) ↦ maternConvKernel ν l₁ l₂ x y` on
`(0, ∞) × (0, ∞) × V × V` for `0 < ν`. -/
theorem continuousOn_maternConvKernel {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun p : (ℝ × ℝ) × (V × V) ↦ maternConvKernel ν p.1.1 p.1.2 p.2.1 p.2.2)
      ((Ioi 0 ×ˢ Ioi 0) ×ˢ (univ ×ˢ univ)) := by
  have hdet : ContinuousOn
      (fun p : (ℝ × ℝ) × (V × V) ↦ maternConvDetFactor (Module.finrank ℝ V) p.1.1 p.1.2)
      ((Ioi 0 ×ˢ Ioi 0) ×ˢ (univ ×ˢ univ)) := by
    intro p hp
    have hl₁ : 0 < p.1.1 := hp.1.1
    have hl₂ : 0 < p.1.2 := hp.1.2
    have hpos : 0 < 2 * √(p.1.1 * p.1.2) / (p.1.1 + p.1.2) := by positivity
    have hbase : ContinuousAt
        (fun q : (ℝ × ℝ) × (V × V) ↦ 2 * √(q.1.1 * q.1.2) / (q.1.1 + q.1.2)) p :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    exact (hbase.rpow_const (Or.inl hpos.ne')).continuousWithinAt
  have hprof : ContinuousOn
      (fun p : (ℝ × ℝ) × (V × V) ↦ maternProfile ν (‖p.2.1 - p.2.2‖ / √((p.1.1 + p.1.2) / 2)))
      ((Ioi 0 ×ˢ Ioi 0) ×ˢ (univ ×ˢ univ)) := by
    intro p hp
    have hl₁ : 0 < p.1.1 := hp.1.1
    have hl₂ : 0 < p.1.2 := hp.1.2
    have harg : ContinuousAt
        (fun q : (ℝ × ℝ) × (V × V) ↦ ‖q.2.1 - q.2.2‖ / √((q.1.1 + q.1.2) / 2)) p :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (sqrt_pos.mpr (by positivity)).ne'
    exact ((continuous_maternProfile hν).continuousAt.comp harg).continuousWithinAt
  intro p hp
  have hmul : ContinuousWithinAt
      (fun q : (ℝ × ℝ) × (V × V) ↦ maternConvDetFactor (Module.finrank ℝ V) q.1.1 q.1.2 *
        maternProfile ν (‖q.2.1 - q.2.2‖ / √((q.1.1 + q.1.2) / 2)))
      ((Ioi 0 ×ˢ Ioi 0) ×ˢ (univ ×ˢ univ)) p := (hdet p hp).mul (hprof p hp)
  simpa only [maternConvKernel_def] using hmul

/-- **Gaussian scale mixture representation of the nonstationary convolutional Matérn kernel**:
for `0 < ν, l₁, l₂` and `x, y : V`, `maternConvKernel ν l₁ l₂ x y` equals
`∫ a in Ioi 0, maternGaussianKernel a l₁ l₂ x y * maternMixingDensity ν a`. -/
theorem maternConvKernel_eq_integral_maternGaussianKernel {ν l₁ l₂ : ℝ}
    (hν : 0 < ν) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (x y : V) :
    maternConvKernel ν l₁ l₂ x y =
      ∫ a in Ioi (0 : ℝ), maternGaussianKernel a l₁ l₂ x y * maternMixingDensity ν a := by
  rw [maternConvKernel_def, maternProfile_eq_integral_exp_mul_maternMixingDensity hν,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  rw [maternGaussianKernel_def]
  have hsq : (‖x - y‖ / √((l₁ + l₂) / 2)) ^ 2 = 2 * ‖x - y‖ ^ 2 / (l₁ + l₂) := by
    rw [div_pow, sq_sqrt (by positivity)]; field_simp [(add_pos hl₁ hl₂).ne']
  rw [hsq, show -a * (2 * ‖x - y‖ ^ 2 / (l₁ + l₂)) = -2 * a * ‖x - y‖ ^ 2 / (l₁ + l₂) by ring]
  ring

section ConvolutionIntegral

variable [MeasurableSpace V] [BorelSpace V]

/-- **Exact Gaussian convolution factorization** (Paciorek–Schervish): for `0 < a, l₁, l₂`, the
product of two isotropic Gaussian features integrates over `V` to
`maternGaussianKernel a l₁ l₂ x y`. -/
theorem integral_maternGaussianFeature_mul {a l₁ l₂ : ℝ}
    (ha : 0 < a) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (x y : V) :
    ∫ z : V, maternGaussianFeature a l₁ x z * maternGaussianFeature a l₂ y z =
      maternGaussianKernel a l₁ l₂ x y := by
  set d : ℕ := Module.finrank ℝ V
  set s : ℝ := l₁ + l₂
  have hs : 0 < s := by positivity
  set b : ℝ := 2 * a * s / (l₁ * l₂)
  have hb : 0 < b := by positivity
  set m : V := (l₂ / s) • x + (l₁ / s) • y
  have hpoint : ∀ z : V,
      maternGaussianFeature a l₁ x z * maternGaussianFeature a l₂ y z =
        ((4 * a / (π * l₁)) ^ ((d : ℝ) / 4) * (4 * a / (π * l₂)) ^ ((d : ℝ) / 4) *
          exp (-2 * a * ‖x - y‖ ^ 2 / s)) * exp (-b * ‖z - m‖ ^ 2) := by
    intro z
    rw [maternGaussianFeature_def, maternGaussianFeature_def]
    have hexp : exp (-2 * a * ‖z - x‖ ^ 2 / l₁) * exp (-2 * a * ‖z - y‖ ^ 2 / l₂) =
        exp (-2 * a * ‖x - y‖ ^ 2 / s) * exp (-b * ‖z - m‖ ^ 2) := by
      rw [← exp_add, ← exp_add]
      congr 1
      have hcs := completing_the_square_norm_sq hl₁ hl₂ x y z
      change ‖z - x‖ ^ 2 / l₁ + ‖z - y‖ ^ 2 / l₂ =
          ‖x - y‖ ^ 2 / s + s / (l₁ * l₂) * ‖z - m‖ ^ 2 at hcs
      dsimp only [b]
      linear_combination -2 * a * hcs
    calc (4 * a / (π * l₁)) ^ ((d : ℝ) / 4) * exp (-2 * a * ‖z - x‖ ^ 2 / l₁) *
            ((4 * a / (π * l₂)) ^ ((d : ℝ) / 4) * exp (-2 * a * ‖z - y‖ ^ 2 / l₂))
        = (4 * a / (π * l₁)) ^ ((d : ℝ) / 4) * (4 * a / (π * l₂)) ^ ((d : ℝ) / 4) *
            (exp (-2 * a * ‖z - x‖ ^ 2 / l₁) * exp (-2 * a * ‖z - y‖ ^ 2 / l₂)) := by ring
      _ = ((4 * a / (π * l₁)) ^ ((d : ℝ) / 4) * (4 * a / (π * l₂)) ^ ((d : ℝ) / 4) *
            exp (-2 * a * ‖x - y‖ ^ 2 / s)) * exp (-b * ‖z - m‖ ^ 2) := by rw [hexp]; ring
  simp_rw [hpoint, integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun z : V ↦ exp (-b * ‖z‖ ^ 2)) m,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  rw [maternGaussianKernel_def, maternConvDetFactor_def]
  have hconst : (4 * a / (π * l₁)) ^ ((d : ℝ) / 4) * (4 * a / (π * l₂)) ^ ((d : ℝ) / 4) *
      (π / b) ^ ((d : ℝ) / 2) = (2 * √(l₁ * l₂) / s) ^ ((d : ℝ) / 2) := by
    have h1 : (4 * a / (π * l₁)) ^ ((d : ℝ) / 4) * (4 * a / (π * l₂)) ^ ((d : ℝ) / 4) =
        (4 * a / (π * √(l₁ * l₂))) ^ ((d : ℝ) / 2) := by
      rw [← mul_rpow (by positivity) (by positivity),
        show (d : ℝ) / 4 = (1 / 2 : ℝ) * ((d : ℝ) / 2) by ring,
        rpow_mul (by positivity), ← sqrt_eq_rpow]
      congr 1
      have hsq : 4 * a / (π * l₁) * (4 * a / (π * l₂)) = (4 * a / (π * √(l₁ * l₂))) ^ 2 := by
        have hpi : π ≠ 0 := pi_ne_zero
        have hsl : √(l₁ * l₂) ^ 2 = l₁ * l₂ := sq_sqrt (by positivity)
        field_simp [hl₁.ne', hl₂.ne', hpi, (sqrt_pos.mpr (mul_pos hl₁ hl₂)).ne']
        rw [hsl]
      rw [hsq, sqrt_sq (by positivity)]
    rw [h1, ← mul_rpow (by positivity) (by positivity)]
    congr 1
    dsimp only [b]
    have hpi : π ≠ 0 := pi_ne_zero
    have hsl : √(l₁ * l₂) ^ 2 = l₁ * l₂ := sq_sqrt (by positivity)
    field_simp [hl₁.ne', hl₂.ne', ha.ne', hs.ne', hpi, (sqrt_pos.mpr (mul_pos hl₁ hl₂)).ne']
    nlinarith [hsl]
  change ((4 * a / (π * l₁)) ^ ((d : ℝ) / 4) * (4 * a / (π * l₂)) ^ ((d : ℝ) / 4) *
      exp (-2 * a * ‖x - y‖ ^ 2 / s)) * (π / b) ^ ((d : ℝ) / 2) =
    (2 * √(l₁ * l₂) / s) ^ ((d : ℝ) / 2) * exp (-2 * a * ‖x - y‖ ^ 2 / s)
  linear_combination exp (-2 * a * ‖x - y‖ ^ 2 / s) * hconst

end ConvolutionIntegral

/-! ### Uniform log-scale Lipschitz estimate for `Real.maternConvKernel` -/

private lemma hasDerivAt_maternConvKernel_exp_left {ν b : ℝ} (hν : 1 < ν) (hb : 0 < b)
    (x y : V) (u : ℝ) :
    let d : ℕ := Module.finrank ℝ V
    let a : ℝ := exp u
    let θ : ℝ := a / (a + b)
    let R : ℝ := ‖x - y‖ / √((a + b) / 2)
    let P : ℝ := maternConvDetFactor d a b
    HasDerivAt (fun t : ℝ ↦ maternConvKernel ν (exp t) b x y)
      (P * (((d : ℝ) / 4) * (1 - 2 * θ) * maternProfile ν R -
        (θ / 2) * (R * deriv (maternProfile ν) R))) u := by
  intro d a θ R P
  have ha : 0 < a := exp_pos u
  have hab : 0 < a + b := add_pos ha hb
  have hP : HasDerivAt (fun t : ℝ ↦ maternConvDetFactor d (exp t) b)
      (((d : ℝ) / 4) * (1 - 2 * θ) * P) u := by
    have hlog_fn : (fun t : ℝ ↦ maternConvDetFactor d (exp t) b) =
        fun t : ℝ ↦ exp (((d : ℝ) / 2) * (log 2 + t / 2 + log b / 2 - log (exp t + b))) := by
      ext t
      have het : 0 < exp t := exp_pos t
      rw [maternConvDetFactor_def,
        rpow_def_of_pos (by positivity : 0 < 2 * √(exp t * b) / (exp t + b)),
        mul_comm, log_div (by positivity) (by positivity), log_mul two_ne_zero (by positivity),
        log_sqrt (by positivity), log_mul het.ne' hb.ne', log_exp]
      congr 1; ring
    rw [hlog_fn]
    have hd_inner : HasDerivAt (fun t : ℝ ↦ log 2 + t / 2 + log b / 2 - log (exp t + b))
        (1 / 2 - a / (a + b)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ log 2 + t / 2 + log b / 2) (1 / 2) u := by
        simpa [one_div] using
          (((hasDerivAt_id u).div_const 2).const_add (log 2)).add_const (log b / 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ log (exp t + b)) (a / (a + b)) u := by
        have he : HasDerivAt (fun t : ℝ ↦ exp t + b) a u := (hasDerivAt_exp u).add_const b
        exact he.log hab.ne'
      exact h1.sub h2
    have hmul := hd_inner.const_mul ((d : ℝ) / 2)
    have hexp_val : exp (((d : ℝ) / 2) * (log 2 + u / 2 + log b / 2 - log (a + b))) = P :=
      (congrFun hlog_fn u).symm
    refine (hmul.exp).congr_deriv ?_
    rw [hexp_val]; dsimp only [θ]; ring
  have hR : HasDerivAt (fun t : ℝ ↦ ‖x - y‖ / √((exp t + b) / 2)) (-(θ / 2) * R) u := by
    have hfun : (fun t : ℝ ↦ ‖x - y‖ / √((exp t + b) / 2)) =
        fun t : ℝ ↦ ‖x - y‖ * exp (-(1 / 2 : ℝ) * log ((exp t + b) / 2)) := by
      ext t
      have ht : 0 < (exp t + b) / 2 := half_pos (add_pos (exp_pos t) hb)
      rw [div_eq_mul_inv, sqrt_eq_rpow, ← rpow_neg ht.le, rpow_def_of_pos ht,
        mul_comm (log _)]
    rw [hfun]
    have hs : HasDerivAt (fun t : ℝ ↦ (exp t + b) / 2) (a / 2) u :=
      ((hasDerivAt_exp u).add_const b).div_const 2
    have hlog : HasDerivAt (fun t : ℝ ↦ log ((exp t + b) / 2)) ((a / 2) / ((a + b) / 2)) u :=
      hs.log (half_pos hab).ne'
    have hexp : HasDerivAt (fun t : ℝ ↦ exp (-(1 / 2 : ℝ) * log ((exp t + b) / 2)))
        (exp (-(1 / 2 : ℝ) * log ((a + b) / 2)) * (-(1 / 2 : ℝ) * ((a / 2) / ((a + b) / 2)))) u :=
      (hlog.const_mul (-(1 / 2 : ℝ))).exp
    refine (hexp.const_mul ‖x - y‖).congr_deriv ?_
    have hexp_val : exp (-(1 / 2 : ℝ) * log ((a + b) / 2)) = (√((a + b) / 2))⁻¹ := by
      have ht : 0 < (a + b) / 2 := half_pos hab
      rw [mul_comm, ← rpow_def_of_pos ht, rpow_neg ht.le, ← sqrt_eq_rpow]
    rw [hexp_val]
    dsimp only [θ, R]
    field_simp [hab.ne', (sqrt_pos.mpr (half_pos hab)).ne']
  have hprof : HasDerivAt (fun t : ℝ ↦ maternProfile ν (‖x - y‖ / √((exp t + b) / 2)))
      (deriv (maternProfile ν) R * (-(θ / 2) * R)) u := by
    have hdm := hasDerivAt_maternProfile hν R
    rw [← hdm.deriv] at hdm
    exact hdm.comp u hR
  have hprod := hP.mul hprof
  refine hprod.congr_deriv ?_
  dsimp only [P, R]
  ring

private lemma abs_maternConvKernel_sub_left_le {ν a₁ a₂ b : ℝ}
    (hν : 1 < ν) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb : 0 < b) (x y : V) :
    |maternConvKernel ν a₁ b x y - maternConvKernel ν a₂ b x y| ≤
      ((Module.finrank ℝ V : ℝ) / 4 + exp (-1)) * |log a₁ - log a₂| := by
  have hν0 : 0 < ν := by linarith
  set C : ℝ := (Module.finrank ℝ V : ℝ) / 4 + exp (-1)
  let h : ℝ → ℝ := fun t ↦ maternConvKernel ν (exp t) b x y
  have hderiv_bound : ∀ t : ℝ, ‖deriv h t‖ ≤ C := by
    intro t
    have hd := hasDerivAt_maternConvKernel_exp_left hν hb x y t
    rw [hd.deriv, norm_eq_abs]
    set d : ℕ := Module.finrank ℝ V
    set a : ℝ := exp t
    set θ : ℝ := a / (a + b)
    set R : ℝ := ‖x - y‖ / √((a + b) / 2)
    set P : ℝ := maternConvDetFactor d a b
    have ha : 0 < a := exp_pos t
    have hP0 : 0 ≤ P := (maternConvDetFactor_pos d ha hb).le
    have hP1 : P ≤ 1 := maternConvDetFactor_le_one d ha hb
    have hθ0 : 0 ≤ θ := div_nonneg ha.le (add_pos ha hb).le
    have hθ1 : θ ≤ 1 := (div_le_one (add_pos ha hb)).mpr (by linarith)
    have h12θ : |1 - 2 * θ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hm1 : |maternProfile ν R| ≤ 1 := by
      rw [abs_of_nonneg (maternProfile_nonneg hν0 R)]
      exact maternProfile_le_one hν0 R
    have hmd : |R * deriv (maternProfile ν) R| ≤ 2 * exp (-1) :=
      abs_mul_deriv_maternProfile_le hν R
    rw [abs_mul, abs_of_nonneg hP0]
    have hinner : |((d : ℝ) / 4) * (1 - 2 * θ) * maternProfile ν R -
        (θ / 2) * (R * deriv (maternProfile ν) R)| ≤ C := by
      have htri := abs_sub (((d : ℝ) / 4) * (1 - 2 * θ) * maternProfile ν R)
        ((θ / 2) * (R * deriv (maternProfile ν) R))
      have hterm1 : |((d : ℝ) / 4) * (1 - 2 * θ) * maternProfile ν R| ≤ (d : ℝ) / 4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / 4)]
        have h12 : |1 - 2 * θ| * |maternProfile ν R| ≤ 1 :=
          (mul_le_mul h12θ hm1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        nlinarith [show 0 ≤ (d : ℝ) / 4 by positivity]
      have hterm2 : |(θ / 2) * (R * deriv (maternProfile ν) R)| ≤ exp (-1) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ / 2)]
        have hθ2 : θ / 2 ≤ 1 / 2 := by linarith
        calc (θ / 2) * |R * deriv (maternProfile ν) R|
            ≤ (1 / 2) * (2 * exp (-1)) :=
              mul_le_mul hθ2 hmd (abs_nonneg _) (by positivity)
          _ = exp (-1) := by ring
      dsimp only [C]
      linarith
    calc P * |((d : ℝ) / 4) * (1 - 2 * θ) * maternProfile ν R -
          (θ / 2) * (R * deriv (maternProfile ν) R)|
        ≤ 1 * C := mul_le_mul hP1 hinner (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hdiff : Differentiable ℝ h := fun t ↦
    (hasDerivAt_maternConvKernel_exp_left hν hb x y t).differentiableAt
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hdiff t)
    (fun t _ ↦ hderiv_bound t) convex_univ (mem_univ (log a₂)) (mem_univ (log a₁))
  simpa only [h, exp_log ha₁, exp_log ha₂, norm_eq_abs] using hlip

/-- **Uniform log-scale Lipschitz estimate for `Real.maternConvKernel`**:
for `1 < ν`, `0 < a₁, a₂, b₁, b₂`, and all `x, y : V`,
`|maternConvKernel ν a₁ b₁ x y - maternConvKernel ν a₂ b₂ x y|` is bounded by
`((dim V) / 4 + exp (-1)) * (|log a₁ - log a₂| + |log b₁ - log b₂|)`.
The Lipschitz constant is uniform in `ν > 1`, the scales, and the spatial points. -/
theorem abs_maternConvKernel_sub_le {ν a₁ a₂ b₁ b₂ : ℝ}
    (hν : 1 < ν) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (x y : V) :
    |maternConvKernel ν a₁ b₁ x y - maternConvKernel ν a₂ b₂ x y| ≤
      ((Module.finrank ℝ V : ℝ) / 4 + exp (-1)) * (|log a₁ - log a₂| + |log b₁ - log b₂|) := by
  have h1 := abs_maternConvKernel_sub_left_le hν ha₁ ha₂ hb₁ x y
  have h2 : |maternConvKernel ν a₂ b₁ x y - maternConvKernel ν a₂ b₂ x y| ≤
      ((Module.finrank ℝ V : ℝ) / 4 + exp (-1)) * |log b₁ - log b₂| := by
    rw [maternConvKernel_comm ν a₂ b₁ x y, maternConvKernel_comm ν a₂ b₂ x y]
    exact abs_maternConvKernel_sub_left_le hν hb₁ hb₂ ha₂ y x
  have htri : |maternConvKernel ν a₁ b₁ x y - maternConvKernel ν a₂ b₂ x y| ≤
      |maternConvKernel ν a₁ b₁ x y - maternConvKernel ν a₂ b₁ x y| +
        |maternConvKernel ν a₂ b₁ x y - maternConvKernel ν a₂ b₂ x y| :=
    abs_sub_le _ _ _
  linarith

end ConvolutionalKernel

end Real

end
