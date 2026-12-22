module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Probability.Distributions.GeneralizedGammaConv
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import Mathlib.Probability.Density
import TauCeti.Probability.Moments.Basic

/-!
# Convolved-Gamma Distributions over ℝ

This module defines the convolved-Gamma probability density function and measure `CΓ(α, β, λ, δ)`
for shape parameters `α > 0`, `λ > 0`, base rate `β > 0`, and rate offset `δ < β` under standard
Lean axioms, and proves that `CΓ(α, β, λ, δ)` is the exact additive convolution of
`gammaMeasure α β` and `gammaMeasure λ (β - δ)`.

On `(0, ∞)`, the density is expressed in closed form via Kummer's confluent hypergeometric
function `Complex.kummerM`:
`f(x) = β^α * (β - δ)^λ / Γ(α + λ) * x^(α + λ - 1) * exp(-β x) * ₁F₁(λ; α + λ; δ x)`.

## Main definitions

* `ProbabilityTheory.convolvedGammaPDFReal`: real-valued convolved-Gamma density.
* `ProbabilityTheory.convolvedGammaPDF`: `ℝ≥0∞`-valued convolved-Gamma density.
* `ProbabilityTheory.convolvedGammaMeasure`: Borel convolved-Gamma measure on `ℝ`.

## Main results

* `ProbabilityTheory.convolvedGammaPDFReal_pos`,
  `ProbabilityTheory.convolvedGammaPDFReal_nonneg`: positivity on `(0, ∞)` and global
  nonnegativity via Euler's integral representation of `Complex.kummerM`.
* `ProbabilityTheory.convolvedGammaPDFReal_eq_integral_gammaPDFReal`: exact convolution integral
  `∫ v in Ioo 0 x, gammaPDFReal α β (x - v) * gammaPDFReal lam (β - δ) v =`
  `convolvedGammaPDFReal α β lam δ x`.
* `ProbabilityTheory.convolvedGammaMeasure_eq_conv_gammaMeasure`: measure-level convolution
  `convolvedGammaMeasure α β lam δ = gammaMeasure α β ∗ gammaMeasure lam (β - δ)`.
* `ProbabilityTheory.isProbabilityMeasure_convolvedGammaMeasure`,
  `ProbabilityTheory.lintegral_convolvedGammaPDF_eq_one`,
  `ProbabilityTheory.hasPDF_of_hasLaw_convolvedGammaMeasure`,
  `ProbabilityTheory.pdf_eq_convolvedGammaPDF_of_hasLaw`: probability measure normalization and
  `HasPDF` / `pdf` bridges.
* `ProbabilityTheory.convolvedGammaMeasure_delta_zero`,
  `ProbabilityTheory.mgf_id_convolvedGammaMeasure`,
  `ProbabilityTheory.hasLaw_add_eq_convolvedGammaMeasure`: specialization at `δ = 0`, moment
  generating function on `t < min β (β - δ)`, and sum of independent Gamma random variables.

## References

* Zachary M. Pisano, *Conjugate Bayesian analysis of compound-symmetric Gaussian models*,
  arXiv:2212.13612 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section Definitions

/-- Real-valued probability density function of the convolved-Gamma distribution
`CΓ(α, β, lam, δ)` for `0 < α`, `0 < β`, `0 < lam`, and `δ < β`, vanishing outside `(0, ∞)`. -/
def convolvedGammaPDFReal (α β lam δ x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β ∧ 0 < x then
    β ^ α * (β - δ) ^ lam / Real.Gamma (α + lam) * x ^ (α + lam - 1) *
      Real.exp (-β * x) * (Complex.kummerM lam (α + lam) (δ * x)).re
  else 0

/-- Definitional unfolding of `ProbabilityTheory.convolvedGammaPDFReal`. -/
theorem convolvedGammaPDFReal_def (α β lam δ x : ℝ) :
    convolvedGammaPDFReal α β lam δ x =
      if 0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β ∧ 0 < x then
        β ^ α * (β - δ) ^ lam / Real.Gamma (α + lam) * x ^ (α + lam - 1) *
          Real.exp (-β * x) * (Complex.kummerM lam (α + lam) (δ * x)).re
      else 0 := by rfl

/-- `ℝ≥0∞`-valued probability density function of the convolved-Gamma distribution. -/
def convolvedGammaPDF (α β lam δ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (convolvedGammaPDFReal α β lam δ x)

/-- Definitional unfolding of `ProbabilityTheory.convolvedGammaPDF`. -/
theorem convolvedGammaPDF_def (α β lam δ x : ℝ) :
    convolvedGammaPDF α β lam δ x = ENNReal.ofReal (convolvedGammaPDFReal α β lam δ x) := by rfl

/-- Borel measure on `ℝ` of the convolved-Gamma distribution `CΓ(α, β, lam, δ)` when
`0 < α`, `0 < β`, `0 < lam`, and `δ < β`, and `0` otherwise. -/
def convolvedGammaMeasure (α β lam δ : ℝ) : Measure ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β then volume.withDensity (convolvedGammaPDF α β lam δ)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.convolvedGammaMeasure`. -/
theorem convolvedGammaMeasure_def (α β lam δ : ℝ) :
    convolvedGammaMeasure α β lam δ =
      if 0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β then
        volume.withDensity (convolvedGammaPDF α β lam δ)
      else 0 := by rfl

end Definitions

section BasicAPI

/-- Formula for `convolvedGammaPDFReal` on the valid parameter and positive support locus. -/
@[simp, grind =]
theorem convolvedGammaPDFReal_of_pos {α β lam δ x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 < lam) (hδ : δ < β) (hx : 0 < x) :
    convolvedGammaPDFReal α β lam δ x =
      β ^ α * (β - δ) ^ lam / Real.Gamma (α + lam) * x ^ (α + lam - 1) *
        Real.exp (-β * x) * (Complex.kummerM lam (α + lam) (δ * x)).re := by
  rw [convolvedGammaPDFReal_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα, hβ, hlam, hδ, hx⟩ h

/-- Vanishing of `convolvedGammaPDFReal` for nonpositive `x ≤ 0`. -/
@[simp, grind =]
theorem convolvedGammaPDFReal_of_nonpos {α β lam δ x : ℝ} (hx : x ≤ 0) :
    convolvedGammaPDFReal α β lam δ x = 0 := by
  rw [convolvedGammaPDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.2 hx.not_gt

/-- Vanishing of `convolvedGammaPDFReal` outside the valid parameter locus. -/
@[simp, grind =]
theorem convolvedGammaPDFReal_of_not_valid {α β lam δ x : ℝ}
    (h : ¬ (0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β)) :
    convolvedGammaPDFReal α β lam δ x = 0 := by
  rw [convolvedGammaPDFReal_def]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩ h

/-- Formula for `convolvedGammaPDF` on the valid parameter and positive support locus. -/
@[simp, grind =]
theorem convolvedGammaPDF_of_pos {α β lam δ x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 < lam) (hδ : δ < β) (hx : 0 < x) :
    convolvedGammaPDF α β lam δ x =
      ENNReal.ofReal (β ^ α * (β - δ) ^ lam / Real.Gamma (α + lam) * x ^ (α + lam - 1) *
        Real.exp (-β * x) * (Complex.kummerM lam (α + lam) (δ * x)).re) := by
  rw [convolvedGammaPDF_def, convolvedGammaPDFReal_of_pos hα hβ hlam hδ hx]

/-- Vanishing of `convolvedGammaPDF` for nonpositive `x ≤ 0`. -/
@[simp, grind =]
theorem convolvedGammaPDF_of_nonpos {α β lam δ x : ℝ} (hx : x ≤ 0) :
    convolvedGammaPDF α β lam δ x = 0 := by
  rw [convolvedGammaPDF_def, convolvedGammaPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- Vanishing of `convolvedGammaPDF` outside the valid parameter locus. -/
@[simp, grind =]
theorem convolvedGammaPDF_of_not_valid {α β lam δ x : ℝ}
    (h : ¬ (0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β)) :
    convolvedGammaPDF α β lam δ x = 0 := by
  rw [convolvedGammaPDF_def, convolvedGammaPDFReal_of_not_valid h, ENNReal.ofReal_zero]

/-- Presentation of `convolvedGammaMeasure` as `withDensity` on the valid parameter locus. -/
@[simp, grind =]
theorem convolvedGammaMeasure_of_pos {α β lam δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 < lam) (hδ : δ < β) :
    convolvedGammaMeasure α β lam δ = volume.withDensity (convolvedGammaPDF α β lam δ) := by
  rw [convolvedGammaMeasure_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα, hβ, hlam, hδ⟩ h

/-- Vanishing of `convolvedGammaMeasure` outside the valid parameter locus. -/
@[simp, grind =]
theorem convolvedGammaMeasure_of_not_valid {α β lam δ : ℝ}
    (h : ¬ (0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β)) :
    convolvedGammaMeasure α β lam δ = 0 := by
  rw [convolvedGammaMeasure_def]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- Unconditional `withDensity` presentation of `convolvedGammaMeasure`. -/
theorem convolvedGammaMeasure_eq_withDensity (α β lam δ : ℝ) :
    convolvedGammaMeasure α β lam δ = volume.withDensity (convolvedGammaPDF α β lam δ) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β
  · exact convolvedGammaMeasure_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2
  · rw [convolvedGammaMeasure_of_not_valid h,
      show convolvedGammaPDF α β lam δ = 0 from funext fun x ↦ convolvedGammaPDF_of_not_valid h,
      withDensity_zero]

private lemma kummerM_continuous_real_arg {α lam δ : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Continuous fun x : ℝ ↦ (Complex.kummerM lam (α + lam) (δ * x)).re := by
  have hb : ∀ n : ℕ, ((α : ℂ) + (lam : ℂ)) + (n : ℂ) ≠ 0 := fun n h ↦ by
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have han : AnalyticOnNhd ℂ (Complex.kummerM (lam : ℂ) ((α : ℂ) + (lam : ℂ))) Set.univ :=
    Complex.analyticOnNhd_kummerM (lam : ℂ) hb
  have hcont : Continuous (Complex.kummerM (lam : ℂ) ((α : ℂ) + (lam : ℂ))) :=
    continuousOn_univ.mp han.continuousOn
  have harg : Continuous fun x : ℝ ↦ ((δ : ℂ) * (x : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  exact Complex.continuous_re.comp (hcont.comp harg)

/-- The real convolved-Gamma density is Borel measurable for all parameters. -/
@[fun_prop]
theorem measurable_convolvedGammaPDFReal (α β lam δ : ℝ) :
    Measurable (convolvedGammaPDFReal α β lam δ) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β
  · have hfn : convolvedGammaPDFReal α β lam δ =
        Set.indicator (Set.Ioi (0 : ℝ)) fun x ↦
          β ^ α * (β - δ) ^ lam / Real.Gamma (α + lam) * x ^ (α + lam - 1) *
            Real.exp (-β * x) * (Complex.kummerM lam (α + lam) (δ * x)).re := by
      ext x
      by_cases hx : 0 < x
      · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
          convolvedGammaPDFReal_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2 hx]
      · simp [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hx),
          convolvedGammaPDFReal_of_nonpos (not_lt.mp hx)]
    rw [hfn]
    refine Measurable.indicator ?_ measurableSet_Ioi
    exact ((((measurable_id.pow_const _).const_mul _).mul
      ((measurable_id.const_mul _).exp)).mul
      (kummerM_continuous_real_arg h.1 h.2.2.1).measurable)
  · rw [show convolvedGammaPDFReal α β lam δ = 0 from
      funext fun x ↦ convolvedGammaPDFReal_of_not_valid h]
    exact measurable_const

/-- The real convolved-Gamma density is strongly measurable for all parameters. -/
@[fun_prop]
theorem stronglyMeasurable_convolvedGammaPDFReal (α β lam δ : ℝ) :
    StronglyMeasurable (convolvedGammaPDFReal α β lam δ) :=
  (measurable_convolvedGammaPDFReal α β lam δ).stronglyMeasurable

/-- The `ℝ≥0∞`-valued convolved-Gamma density is Borel measurable for all parameters. -/
@[fun_prop]
theorem measurable_convolvedGammaPDF (α β lam δ : ℝ) :
    Measurable (convolvedGammaPDF α β lam δ) := by
  rw [show convolvedGammaPDF α β lam δ =
      fun x ↦ ENNReal.ofReal (convolvedGammaPDFReal α β lam δ x)
    from funext (convolvedGammaPDF_def α β lam δ)]
  exact (measurable_convolvedGammaPDFReal α β lam δ).ennreal_ofReal

/-- The real convolved-Gamma density is continuous on `(0, ∞)` for all parameters. -/
@[fun_prop]
theorem continuousOn_convolvedGammaPDFReal (α β lam δ : ℝ) :
    ContinuousOn (convolvedGammaPDFReal α β lam δ) (Set.Ioi 0) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β
  · refine ContinuousOn.congr ?_ fun x (hx : 0 < x) ↦
      convolvedGammaPDFReal_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2 hx
    have hpow : ContinuousOn (fun x : ℝ ↦ x ^ (α + lam - 1)) (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne'
    exact (((continuousOn_const.mul hpow).mul (by fun_prop)).mul
      (kummerM_continuous_real_arg h.1 h.2.2.1).continuousOn)
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ ?_
    exact convolvedGammaPDFReal_of_not_valid h

end BasicAPI

section EulerAndConvolution

/-- Real-part Euler Beta integral representation of `Complex.kummerM lam (α + lam) r` for
`0 < α`, `0 < lam`, and `r : ℝ`. -/
private lemma kummerM_re_eq_euler_integral {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (r : ℝ) :
    (Complex.kummerM lam (α + lam) (r : ℂ)).re =
      Real.Gamma (α + lam) / (Real.Gamma lam * Real.Gamma α) *
        ∫ t in (0 : ℝ)..1, Real.exp (r * t) * t ^ (lam - 1) * (1 - t) ^ (α - 1) := by
  have hk := Complex.kummerM_eq_euler_integral hlam (lt_add_of_pos_left lam hα) (r : ℂ)
  have hcast : ((α + lam : ℝ) : ℂ) = (α : ℂ) + (lam : ℂ) := by push_cast; rfl
  rw [hcast] at hk
  have hcongr : ∫ t in (0 : ℝ)..1,
      Complex.exp ((r : ℂ) * (t : ℂ)) * (t : ℂ) ^ ((lam : ℂ) - 1) *
        (1 - (t : ℂ)) ^ (((α + lam - lam : ℝ) : ℂ) - 1) =
      ∫ t in (0 : ℝ)..1,
        ((Real.exp (r * t) * t ^ (lam - 1) * (1 - t) ^ (α - 1) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ⟨ht0, ht1⟩ ↦ ?_
    simp only [add_sub_cancel_right, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    rw [← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_cpow (sub_pos.mpr ht1).le]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rw [hcongr, intervalIntegral.integral_ofReal, add_sub_cancel_right] at hk
  rw [hk]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma intervalIntegrable_euler_kernel {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (r : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.exp (r * t) * t ^ (lam - 1) * (1 - t) ^ (α - 1))
      volume 0 1 := by
  have hbeta := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hlam hα (u := 0) (v := 1)
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (r * t)) (Set.uIcc 0 1) := by fun_prop
  simpa only [mul_assoc] using hbeta.continuousOn_mul hcont

private lemma kummerM_re_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (r : ℝ) :
    0 < (Complex.kummerM lam (α + lam) (r : ℂ)).re := by
  rw [kummerM_re_eq_euler_integral hα hlam r]
  have hΓ : 0 < Real.Gamma (α + lam) / (Real.Gamma lam * Real.Gamma α) :=
    div_pos (Real.Gamma_pos_of_pos (add_pos hα hlam))
      (mul_pos (Real.Gamma_pos_of_pos hlam) (Real.Gamma_pos_of_pos hα))
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1,
      Real.exp (r * t) * t ^ (lam - 1) * (1 - t) ^ (α - 1) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_euler_kernel hα hlam r) (fun t ⟨ht0, ht1⟩ ↦ ?_) zero_lt_one
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    positivity
  exact mul_pos hΓ hint_pos

/-- Strict positivity of `convolvedGammaPDFReal` on the valid parameter and positive `x` locus. -/
theorem convolvedGammaPDFReal_pos {α β lam δ x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 < lam) (hδ : δ < β) (hx : 0 < x) :
    0 < convolvedGammaPDFReal α β lam δ x := by
  rw [convolvedGammaPDFReal_of_pos hα hβ hlam hδ hx]
  have hβδ : 0 < β - δ := sub_pos.mpr hδ
  have hΓ : 0 < Real.Gamma (α + lam) := Real.Gamma_pos_of_pos (add_pos hα hlam)
  have hk : 0 < (Complex.kummerM lam (α + lam) (δ * x)).re := by
    simpa only [Complex.ofReal_mul] using kummerM_re_pos hα hlam (δ * x)
  positivity

/-- Global nonnegativity of `convolvedGammaPDFReal` for all parameters and points. -/
theorem convolvedGammaPDFReal_nonneg (α β lam δ x : ℝ) :
    0 ≤ convolvedGammaPDFReal α β lam δ x := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < lam ∧ δ < β ∧ 0 < x
  · exact (convolvedGammaPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).le
  · rw [convolvedGammaPDFReal_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- **Exact convolution density theorem**: for `0 < α`, `0 < β`, `0 < lam`, `δ < β`, and
`0 < x`, integrating `gammaPDFReal α β (x - v) * gammaPDFReal lam (β - δ) v` over `(0, x)`
equals `convolvedGammaPDFReal α β lam δ x`. -/
theorem convolvedGammaPDFReal_eq_integral_gammaPDFReal {α β lam δ x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hδ : δ < β) (hx : 0 < x) :
    ∫ v in Set.Ioo 0 x, gammaPDFReal α β (x - v) * gammaPDFReal lam (β - δ) v =
      convolvedGammaPDFReal α β lam δ x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
  let C : ℝ := β ^ α * (β - δ) ^ lam / (Real.Gamma α * Real.Gamma lam) * Real.exp (-β * x)
  have hstep1 : ∫ v in (0 : ℝ)..x, gammaPDFReal α β (x - v) * gammaPDFReal lam (β - δ) v =
      C * ∫ v in (0 : ℝ)..x, Real.exp (δ * v) * v ^ (lam - 1) * (x - v) ^ (α - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hx.le fun v ⟨hv0, hvx⟩ ↦ ?_
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (sub_pos.mpr hvx).le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hv0.le]
    have hexp : Real.exp (-(β * (x - v))) * Real.exp (-((β - δ) * v)) =
        Real.exp (-β * x) * Real.exp (δ * v) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc β ^ α / Real.Gamma α * (x - v) ^ (α - 1) * Real.exp (-(β * (x - v))) *
          ((β - δ) ^ lam / Real.Gamma lam * v ^ (lam - 1) * Real.exp (-((β - δ) * v)))
        = (β ^ α * (β - δ) ^ lam / (Real.Gamma α * Real.Gamma lam)) *
            (Real.exp (-(β * (x - v))) * Real.exp (-((β - δ) * v))) *
            (v ^ (lam - 1) * (x - v) ^ (α - 1)) := by ring
      _ = C * (Real.exp (δ * v) * v ^ (lam - 1) * (x - v) ^ (α - 1)) := by
          rw [hexp]; dsimp only [C]; ring
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (fun v ↦ Real.exp (δ * v) * v ^ (lam - 1) * (x - v) ^ (α - 1)) x (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have hstep2 : x * ∫ t in (0 : ℝ)..1,
      Real.exp (δ * (x * t)) * (x * t) ^ (lam - 1) * (x - x * t) ^ (α - 1) =
      x ^ (α + lam - 1) *
        ∫ t in (0 : ℝ)..1, Real.exp ((δ * x) * t) * t ^ (lam - 1) * (1 - t) ^ (α - 1) := by
    have hcongr : ∫ t in (0 : ℝ)..1,
        Real.exp (δ * (x * t)) * (x * t) ^ (lam - 1) * (x - x * t) ^ (α - 1) =
        ∫ t in (0 : ℝ)..1, (x ^ (lam - 1) * x ^ (α - 1)) *
          (Real.exp ((δ * x) * t) * t ^ (lam - 1) * (1 - t) ^ (α - 1)) := by
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ⟨ht0, ht1⟩ ↦ ?_
      rw [show x - x * t = x * (1 - t) by ring,
        Real.mul_rpow hx.le ht0.le, Real.mul_rpow hx.le (sub_pos.mpr ht1).le]
      ring_nf
    rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc,
      show x * (x ^ (lam - 1) * x ^ (α - 1)) = x ^ (α + lam - 1) by
        calc x * (x ^ (lam - 1) * x ^ (α - 1))
            = x ^ (1 : ℝ) * x ^ (lam - 1) * x ^ (α - 1) := by rw [Real.rpow_one]; ring
          _ = x ^ (1 + (lam - 1) + (α - 1)) := by
              rw [← Real.rpow_add hx, ← Real.rpow_add hx]
          _ = x ^ (α + lam - 1) := by ring_nf]
  rw [hstep1, ← hsub, hstep2, convolvedGammaPDFReal_of_pos hα hβ hlam hδ hx]
  have hk := kummerM_re_eq_euler_integral hα hlam (δ * x)
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hΓlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
  have hΓsum : Real.Gamma (α + lam) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hlam)).ne'
  have hint_eq : ∫ t in (0 : ℝ)..1, Real.exp ((δ * x) * t) * t ^ (lam - 1) * (1 - t) ^ (α - 1) =
      (Real.Gamma lam * Real.Gamma α / Real.Gamma (α + lam)) *
        (Complex.kummerM lam (α + lam) (δ * x)).re := by
    rw [show (Complex.kummerM (lam : ℂ) ((α : ℂ) + (lam : ℂ)) ((δ : ℂ) * (x : ℂ))).re =
        (Complex.kummerM lam (α + lam) ((δ * x : ℝ) : ℂ)).re by push_cast; rfl, hk]
    field_simp [hΓα, hΓlam, hΓsum]
  rw [hint_eq]
  dsimp only [C]
  field_simp [hΓα, hΓlam, hΓsum]

/-- **Measure-level convolution theorem**: for `0 < α`, `0 < β`, `0 < lam`, and `δ < β`,
`convolvedGammaMeasure α β lam δ = gammaMeasure α β ∗ gammaMeasure lam (β - δ)`. -/
theorem convolvedGammaMeasure_eq_conv_gammaMeasure {α β lam δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hδ : δ < β) :
    convolvedGammaMeasure α β lam δ = gammaMeasure α β ∗ gammaMeasure lam (β - δ) := by
  have hβδ : 0 < β - δ := sub_pos.mpr hδ
  let f₁ : ℝ → ℝ := fun x ↦ if 0 < x then gammaPDFReal α β x else 0
  let f₂ : ℝ → ℝ := fun x ↦ if 0 < x then gammaPDFReal lam (β - δ) x else 0
  have hf₁_meas : Measurable f₁ :=
    Measurable.ite measurableSet_Ioi (measurable_gammaPDFReal α β) measurable_const
  have hf₂_meas : Measurable f₂ :=
    Measurable.ite measurableSet_Ioi (measurable_gammaPDFReal lam (β - δ)) measurable_const
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ by
    dsimp only [f₁]; split_ifs
    · exact gammaPDFReal_nonneg hα hβ x
    · exact le_rfl
  have hf₂_nn : ∀ x, 0 ≤ f₂ x := fun x ↦ by
    dsimp only [f₂]; split_ifs
    · exact gammaPDFReal_nonneg hlam hβδ x
    · exact le_rfl
  have hf₁_zero : ∀ x ≤ 0, f₁ x = 0 := fun x hx ↦ by dsimp only [f₁]; simp [not_lt.mpr hx]
  have hf₂_zero : ∀ x ≤ 0, f₂ x = 0 := fun x hx ↦ by dsimp only [f₂]; simp [not_lt.mpr hx]
  have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
  have hf₁_ae : (fun x ↦ ENNReal.ofReal (f₁ x)) =ᵐ[volume] gammaPDF α β := by
    filter_upwards [hae_ne] with x hx
    dsimp only [f₁]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [ite_eq_right hlt.not_gt, ENNReal.ofReal_zero, gammaPDF_of_neg hlt]
    · rw [ite_eq_left hgt, gammaPDF_eq, gammaPDFReal]
  have hf₂_ae : (fun x ↦ ENNReal.ofReal (f₂ x)) =ᵐ[volume] gammaPDF lam (β - δ) := by
    filter_upwards [hae_ne] with x hx
    dsimp only [f₂]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [ite_eq_right hlt.not_gt, ENNReal.ofReal_zero, gammaPDF_of_neg hlt]
    · rw [ite_eq_left hgt, gammaPDF_eq, gammaPDFReal]
  have hf₁_int : ∫⁻ x, ENNReal.ofReal (f₁ x) < ⊤ := by
    rw [lintegral_congr_ae hf₁_ae, lintegral_gammaPDF_eq_one hα hβ]; exact ENNReal.one_lt_top
  have hf₂_int : ∫⁻ x, ENNReal.ofReal (f₂ x) < ⊤ := by
    rw [lintegral_congr_ae hf₂_ae, lintegral_gammaPDF_eq_one hlam hβδ]; exact ENNReal.one_lt_top
  have hconv := withDensity_conv_withDensity_Ioi hf₁_meas hf₂_meas hf₁_nn hf₂_nn hf₁_zero hf₂_zero
    hf₁_int hf₂_int
  have hγ₁ : gammaMeasure α β = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) := by
    rw [gammaMeasure]; exact withDensity_congr_ae hf₁_ae.symm
  have hγ₂ : gammaMeasure lam (β - δ) = volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) := by
    rw [gammaMeasure]; exact withDensity_congr_ae hf₂_ae.symm
  rw [hγ₁, hγ₂, hconv, convolvedGammaMeasure_of_pos hα hβ hlam hδ]
  congr 1
  ext t
  rw [convolvedGammaPDF_def]
  congr 1
  by_cases ht : 0 < t
  · rw [ite_eq_left ht, ← convolvedGammaPDFReal_eq_integral_gammaPDFReal hα hβ hlam hδ ht]
    refine setIntegral_congr_fun measurableSet_Ioo fun v ⟨hv0, hvt⟩ ↦ ?_
    dsimp only [f₁, f₂]
    rw [ite_eq_left (sub_pos.mpr hvt), ite_eq_left hv0]
  · rw [ite_eq_right ht, convolvedGammaPDFReal_of_nonpos (not_lt.mp ht)]

end EulerAndConvolution

section ProbabilityProperties

/-- For `0 < α`, `0 < β`, `0 < lam`, and `δ < β`, `convolvedGammaMeasure α β lam δ` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_convolvedGammaMeasure {α β lam δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hδ : δ < β) :
    IsProbabilityMeasure (convolvedGammaMeasure α β lam δ) := by
  rw [convolvedGammaMeasure_eq_conv_gammaMeasure hα hβ hlam hδ]
  have := isProbabilityMeasure_gammaMeasure hα hβ
  have := isProbabilityMeasure_gammaMeasure hlam (sub_pos.mpr hδ)
  infer_instance

/-- The `ℝ≥0∞`-valued convolved-Gamma density integrates to `1` over `ℝ`. -/
@[simp]
theorem lintegral_convolvedGammaPDF_eq_one {α β lam δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hδ : δ < β) :
    ∫⁻ x, convolvedGammaPDF α β lam δ x = 1 := by
  have hprob := isProbabilityMeasure_convolvedGammaMeasure hα hβ hlam hδ
  have huniv := hprob.measure_univ
  rwa [convolvedGammaMeasure_of_pos hα hβ hlam hδ, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at huniv

/-- The real convolved-Gamma density is Lebesgue integrable over `ℝ`. -/
theorem integrable_convolvedGammaPDFReal {α β lam δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hδ : δ < β) :
    Integrable (convolvedGammaPDFReal α β lam δ) := by
  refine ⟨(stronglyMeasurable_convolvedGammaPDFReal α β lam δ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (convolvedGammaPDFReal_nonneg α β lam δ))]
  change ∫⁻ x, convolvedGammaPDF α β lam δ x < ⊤
  rw [lintegral_convolvedGammaPDF_eq_one hα hβ hlam hδ]
  exact ENNReal.one_lt_top

/-- The convolved-Gamma measure assigns zero mass to `(-∞, 0]`. -/
theorem convolvedGammaMeasure_Iic_zero (α β lam δ : ℝ) :
    convolvedGammaMeasure α β lam δ (Set.Iic 0) = 0 := by
  rw [convolvedGammaMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iic,
    setLIntegral_eq_zero_iff measurableSet_Iic (measurable_convolvedGammaPDF α β lam δ)]
  exact Eventually.of_forall fun x hx ↦ convolvedGammaPDF_of_nonpos hx

/-- A random variable distributed as `convolvedGammaMeasure α β lam δ` admits a Lebesgue PDF. -/
theorem hasPDF_of_hasLaw_convolvedGammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β lam δ : ℝ} (hX : HasLaw X (convolvedGammaMeasure α β lam δ) P) :
    HasPDF X P :=
  HasLaw.hasPDF
    (by simpa only [convolvedGammaMeasure_eq_withDensity] using hX)
    (measurable_convolvedGammaPDF α β lam δ).aemeasurable

/-- The Lebesgue PDF of a random variable with law `convolvedGammaMeasure α β lam δ` agrees
almost everywhere with `convolvedGammaPDF α β lam δ`. -/
theorem pdf_eq_convolvedGammaPDF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β lam δ : ℝ} (hX : HasLaw X (convolvedGammaMeasure α β lam δ) P) :
    pdf X P =ᵐ[volume] convolvedGammaPDF α β lam δ :=
  HasLaw.pdf_eq
    (by simpa only [convolvedGammaMeasure_eq_withDensity] using hX)
    (measurable_convolvedGammaPDF α β lam δ).aemeasurable

/-- Every convolved-Gamma law belongs to Thorin's class `IsGGC` of generalized Gamma
convolutions. -/
theorem isGGC_convolvedGammaMeasure {α β lam δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hδ : δ < β) :
    IsGGC (convolvedGammaMeasure α β lam δ) := by
  rw [convolvedGammaMeasure_eq_conv_gammaMeasure hα hβ hlam hδ]
  exact (isGGC_gammaMeasure hα hβ).conv (isGGC_gammaMeasure hlam (sub_pos.mpr hδ))

/-- Setting `δ = 0` reduces `convolvedGammaMeasure α β lam 0` to `gammaMeasure (α + lam) β`. -/
theorem convolvedGammaMeasure_delta_zero {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) :
    convolvedGammaMeasure α β lam 0 = gammaMeasure (α + lam) β := by
  rw [convolvedGammaMeasure_eq_conv_gammaMeasure hα hβ hlam hβ, sub_zero,
    TauCeti.Probability.gammaMeasure_conv_gammaMeasure hα hlam hβ]

/-- Setting `δ = 0` reduces `convolvedGammaPDFReal α β lam 0 x` to `gammaPDFReal (α + lam) β x`
for `0 < x`. -/
theorem convolvedGammaPDFReal_delta_zero {α β lam x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    convolvedGammaPDFReal α β lam 0 x = gammaPDFReal (α + lam) β x := by
  rw [convolvedGammaPDFReal_of_pos hα hβ hlam hβ hx,
    TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    sub_zero, Complex.ofReal_zero, zero_mul, Complex.kummerM_zero_right, Complex.one_re, mul_one,
    Real.rpow_add hβ, neg_mul]

/-- Moment-generating function of `convolvedGammaMeasure α β lam δ` on `t < min β (β - δ)`. -/
theorem mgf_id_convolvedGammaMeasure {α β lam δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hδ : δ < β) {t : ℝ}
    (ht : t < min β (β - δ)) :
    mgf id (convolvedGammaMeasure α β lam δ) t =
      (1 - t / β) ^ (-α) * (1 - t / (β - δ)) ^ (-lam) := by
  rw [convolvedGammaMeasure_eq_conv_gammaMeasure hα hβ hlam hδ, TauCeti.mgf_id_conv]
  simp only [Pi.mul_apply]
  rw [TauCeti.Probability.mgf_id_gammaMeasure hα hβ (lt_of_lt_of_le ht (min_le_left _ _)),
    TauCeti.Probability.mgf_id_gammaMeasure hlam (sub_pos.mpr hδ)
      (lt_of_lt_of_le ht (min_le_right _ _))]

/-- The sum of two independent Gamma random variables with laws `gammaMeasure α β` and
`gammaMeasure lam (β - δ)` has law `convolvedGammaMeasure α β lam δ`. -/
theorem hasLaw_add_eq_convolvedGammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} {α β lam δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hδ : δ < β)
    (hUV : U ⟂ᵢ[P] V) (hU : HasLaw U (gammaMeasure α β) P)
    (hV : HasLaw V (gammaMeasure lam (β - δ)) P) :
    HasLaw (U + V) (convolvedGammaMeasure α β lam δ) P := by
  rw [convolvedGammaMeasure_eq_conv_gammaMeasure hα hβ hlam hδ]
  exact hUV.hasLaw_add hU hV

end ProbabilityProperties

section Witnesses

/-- Concrete nontrivial witness: `convolvedGammaMeasure 1 2 1 1` is a probability measure. -/
theorem isProbabilityMeasure_convolvedGammaMeasure_one_two_one_one :
    IsProbabilityMeasure (convolvedGammaMeasure 1 2 1 1) :=
  isProbabilityMeasure_convolvedGammaMeasure zero_lt_one zero_lt_two zero_lt_one (by norm_num)

/-- Concrete density witness: the convolution of `Exp(2)` and `Exp(1)` (`CΓ(1, 2, 1, 1)`) has
explicit density `2 * (exp (-x) - exp (-(2 * x)))` on `(0, ∞)`. -/
theorem convolvedGammaPDFReal_one_two_one_one {x : ℝ} (hx : 0 < x) :
    convolvedGammaPDFReal 1 2 1 1 x = 2 * (Real.exp (-x) - Real.exp (-(2 * x))) := by
  rw [← convolvedGammaPDFReal_eq_integral_gammaPDFReal zero_lt_one zero_lt_two zero_lt_one
    (by norm_num) hx, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
  have hcongr : ∫ v in (0 : ℝ)..x, gammaPDFReal 1 2 (x - v) * gammaPDFReal 1 (2 - 1) v =
      ∫ v in (0 : ℝ)..x, (2 * Real.exp (-(2 * x))) * Real.exp v := by
    refine intervalIntegral.integral_congr_Ioo_of_le hx.le fun v ⟨hv0, hvx⟩ ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num,
      TauCeti.Probability.gammaPDFReal_of_nonneg (sub_pos.mpr hvx).le,
      TauCeti.Probability.gammaPDFReal_of_nonneg hv0.le]
    simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, mul_one, Real.rpow_one, one_mul]
    rw [show (2 : ℝ) * Real.exp (-(2 * (x - v))) * Real.exp (-v) =
        2 * Real.exp (-(2 * x)) * Real.exp v by
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; ring]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
  rw [show 2 * Real.exp (-(2 * x)) * (Real.exp x - 1) =
      2 * (Real.exp (-(2 * x)) * Real.exp x - Real.exp (-(2 * x))) by ring,
    ← Real.exp_add, show -(2 * x) + x = -x by ring]

/-- Concrete MGF witness at `(α, β, lam, δ) = (1, 2, 1, 1)` for `t < 1`. -/
theorem mgf_id_convolvedGammaMeasure_one_two_one_one {t : ℝ} (ht : t < 1) :
    mgf id (convolvedGammaMeasure 1 2 1 1) t = (1 - t / 2)⁻¹ * (1 - t)⁻¹ := by
  rw [mgf_id_convolvedGammaMeasure zero_lt_one zero_lt_two zero_lt_one (by norm_num)
    (by norm_num; exact ht)]
  norm_num
  rw [Real.rpow_neg_one, Real.rpow_neg_one]

end Witnesses

end ProbabilityTheory

end
