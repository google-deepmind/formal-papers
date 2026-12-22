module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Affine

/-!
# Kummer-Beta Distributions over ℝ

Defines the standard Kummer-Beta probability distribution on $(0, 1)$ (Ng & Kotz 1995;
Nagar & Gupta 2002) and its four-parameter affine location-scale family on $(b, a + b)$:

1. **Normalizing constant, density, and measure**: `ProbabilityTheory.kummerBetaNorm`,
   `ProbabilityTheory.kummerBetaPDFReal`, `ProbabilityTheory.kummerBetaPDF`, and
   `ProbabilityTheory.kummerBetaMeasure`, together with measurability, positivity, and
   unfolding APIs.
2. **Euler integral bridge and normalization**: evaluation of the normalizing integral
   $\int_0^1 x^{\alpha - 1} (1 - x)^{\beta - 1} e^{-\lambda x}\,dx =
   B(\alpha, \beta)\,{}_1F_1(\alpha; \alpha + \beta; -\lambda)$ via
   `Complex.kummerM_eq_euler_integral`, strict positivity of the normalizing constant,
   total mass $1$, `IsProbabilityMeasure`, `HasPDF`, and almost-everywhere support on $(0, 1)$.
3. **Special cases and Kummer reflection**: reduction to `ProbabilityTheory.betaMeasure` at
   $\lambda = 0$ and reflection invariance under $x \mapsto 1 - x$ with parameter map
   $(\alpha, \beta, \lambda) \mapsto (\beta, \alpha, -\lambda)$ via
   `Complex.kummerM_kummer_transform`.
4. **Affine Kummer-Beta family**: `ProbabilityTheory.kummerBetaAffinePDFReal`,
   `ProbabilityTheory.kummerBetaAffinePDF`, and `ProbabilityTheory.kummerBetaAffineMeasure` for
   $Y = b + a X$ ($a > 0$), identified with `volume.withDensity` via
   `TauCeti.Probability.map_affine_withDensity_volume`, together with normalization and
   non-vacuity witnesses.

## Main declarations

* `ProbabilityTheory.kummerBetaNorm`, `ProbabilityTheory.kummerBetaPDFReal`,
  `ProbabilityTheory.kummerBetaPDF`, `ProbabilityTheory.kummerBetaMeasure`.
* `ProbabilityTheory.integral_Ioo_rpow_mul_one_sub_rpow_mul_exp`,
  `ProbabilityTheory.kummerBetaNorm_pos`, `ProbabilityTheory.lintegral_kummerBetaPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_kummerBetaMeasure`.
* `ProbabilityTheory.kummerBetaMeasure_zero_eq_betaMeasure`,
  `ProbabilityTheory.kummerBetaNorm_swap`, `ProbabilityTheory.kummerBetaMeasure_map_one_sub`.
* `ProbabilityTheory.kummerBetaAffinePDFReal`, `ProbabilityTheory.kummerBetaAffinePDF`,
  `ProbabilityTheory.kummerBetaAffineMeasure`,
  `ProbabilityTheory.kummerBetaAffineMeasure_eq_withDensity`,
  `ProbabilityTheory.isProbabilityMeasure_kummerBetaAffineMeasure`.

## References

* Zachary M. Pisano, *Conjugate Bayesian analysis of compound-symmetric Gaussian models*,
  arXiv:2212.13612 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal Interval
open MeasureTheory Real Set Filter

namespace ProbabilityTheory

section StandardDefinitions

/-- Normalizing constant
$B(\alpha, \beta) \, {}_1F_1(\alpha; \alpha + \beta; -\lambda)$ of the standard Kummer-Beta
distribution on $(0, 1)$. -/
@[expose] noncomputable def kummerBetaNorm (α β lam : ℝ) : ℝ :=
  ProbabilityTheory.beta α β * (Complex.kummerM α (α + β) (-lam)).re

/-- Definitional unfolding of `ProbabilityTheory.kummerBetaNorm`. -/
theorem kummerBetaNorm_def (α β lam : ℝ) :
    kummerBetaNorm α β lam =
      ProbabilityTheory.beta α β * (Complex.kummerM α (α + β) (-lam)).re :=
  rfl

/-- Real-valued probability density function of the standard Kummer-Beta distribution on
$(0, 1)$ with shape parameters $\alpha, \beta > 0$ and tilt parameter $\lambda \in \mathbb{R}$. -/
@[expose] noncomputable def kummerBetaPDFReal (α β lam x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < x ∧ x < 1 then
    x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x) / kummerBetaNorm α β lam
  else 0

/-- Definitional unfolding of `ProbabilityTheory.kummerBetaPDFReal`. -/
theorem kummerBetaPDFReal_def (α β lam x : ℝ) :
    kummerBetaPDFReal α β lam x =
      if 0 < α ∧ 0 < β ∧ 0 < x ∧ x < 1 then
        x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x) / kummerBetaNorm α β lam
      else 0 :=
  rfl

/-- `ℝ≥0∞`-valued probability density function of the standard Kummer-Beta distribution. -/
@[expose] noncomputable def kummerBetaPDF (α β lam x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (kummerBetaPDFReal α β lam x)

/-- Definitional unfolding of `ProbabilityTheory.kummerBetaPDF`. -/
theorem kummerBetaPDF_def (α β lam x : ℝ) :
    kummerBetaPDF α β lam x = ENNReal.ofReal (kummerBetaPDFReal α β lam x) :=
  rfl

/-- Standard Kummer-Beta probability measure on `ℝ` supported on `(0, 1)`. -/
@[expose] noncomputable def kummerBetaMeasure (α β lam : ℝ) : Measure ℝ :=
  if 0 < α ∧ 0 < β then volume.withDensity (kummerBetaPDF α β lam) else 0

/-- Definitional unfolding of `ProbabilityTheory.kummerBetaMeasure`. -/
theorem kummerBetaMeasure_def (α β lam : ℝ) :
    kummerBetaMeasure α β lam =
      if 0 < α ∧ 0 < β then volume.withDensity (kummerBetaPDF α β lam) else 0 :=
  rfl

end StandardDefinitions

section StandardBasicAPI

/-- Evaluation of `kummerBetaPDFReal` on `(0, 1)` for positive shape parameters. -/
@[simp, grind =]
theorem kummerBetaPDFReal_of_mem_Ioo {α β lam x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    kummerBetaPDFReal α β lam x =
      x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-(lam * x)) / kummerBetaNorm α β lam := by
  rw [kummerBetaPDFReal_def,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hα, hβ, hx.1, hx.2⟩)), neg_mul]

/-- `kummerBetaPDFReal` vanishes when `α ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaPDFReal_of_not_pos_left {α β lam x : ℝ} (hα : α ≤ 0) :
    kummerBetaPDFReal α β lam x = 0 := by
  rw [kummerBetaPDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hα h.1)

/-- `kummerBetaPDFReal` vanishes when `β ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaPDFReal_of_not_pos_right {α β lam x : ℝ} (hβ : β ≤ 0) :
    kummerBetaPDFReal α β lam x = 0 := by
  rw [kummerBetaPDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hβ h.2.1)

/-- `kummerBetaPDFReal` vanishes for `x ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaPDFReal_of_nonpos {α β lam x : ℝ} (hx : x ≤ 0) :
    kummerBetaPDFReal α β lam x = 0 := by
  rw [kummerBetaPDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hx h.2.2.1)

/-- `kummerBetaPDFReal` vanishes for `1 ≤ x`. -/
@[simp, grind =]
theorem kummerBetaPDFReal_of_one_le {α β lam x : ℝ} (hx : 1 ≤ x) :
    kummerBetaPDFReal α β lam x = 0 := by
  rw [kummerBetaPDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hx h.2.2.2)

/-- `kummerBetaPDF` vanishes when `α ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaPDF_of_not_pos_left {α β lam x : ℝ} (hα : α ≤ 0) :
    kummerBetaPDF α β lam x = 0 := by
  simp [kummerBetaPDF_def, kummerBetaPDFReal_of_not_pos_left hα]

/-- `kummerBetaPDF` vanishes when `β ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaPDF_of_not_pos_right {α β lam x : ℝ} (hβ : β ≤ 0) :
    kummerBetaPDF α β lam x = 0 := by
  simp [kummerBetaPDF_def, kummerBetaPDFReal_of_not_pos_right hβ]

/-- `kummerBetaPDF` vanishes for `x ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaPDF_of_nonpos {α β lam x : ℝ} (hx : x ≤ 0) :
    kummerBetaPDF α β lam x = 0 := by
  simp [kummerBetaPDF_def, kummerBetaPDFReal_of_nonpos hx]

/-- `kummerBetaPDF` vanishes for `1 ≤ x`. -/
@[simp, grind =]
theorem kummerBetaPDF_of_one_le {α β lam x : ℝ} (hx : 1 ≤ x) :
    kummerBetaPDF α β lam x = 0 := by
  simp [kummerBetaPDF_def, kummerBetaPDFReal_of_one_le hx]

/-- Unfolding of `kummerBetaMeasure` for positive shape parameters. -/
@[simp, grind =]
theorem kummerBetaMeasure_of_pos {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    kummerBetaMeasure α β lam = volume.withDensity (kummerBetaPDF α β lam) := by
  rw [kummerBetaMeasure_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hα, hβ⟩)

/-- `kummerBetaMeasure` vanishes when `α ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaMeasure_of_not_pos_left {α β lam : ℝ} (hα : α ≤ 0) :
    kummerBetaMeasure α β lam = 0 := by
  rw [kummerBetaMeasure_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hα h.1)

/-- `kummerBetaMeasure` vanishes when `β ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaMeasure_of_not_pos_right {α β lam : ℝ} (hβ : β ≤ 0) :
    kummerBetaMeasure α β lam = 0 := by
  rw [kummerBetaMeasure_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hβ h.2)

/-- Measurability of `kummerBetaPDFReal α β lam`. -/
@[fun_prop]
theorem measurable_kummerBetaPDFReal (α β lam : ℝ) : Measurable (kummerBetaPDFReal α β lam) := by
  have hfun : kummerBetaPDFReal α β lam = fun x ↦
      if 0 < α ∧ 0 < β ∧ 0 < x ∧ x < 1 then
        x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x) / kummerBetaNorm α β lam
      else 0 :=
    funext (kummerBetaPDFReal_def α β lam)
  rw [hfun]
  have hset : MeasurableSet {x : ℝ | 0 < α ∧ 0 < β ∧ 0 < x ∧ x < 1} := by measurability
  refine Measurable.ite hset ?_ measurable_const
  fun_prop

/-- Strong measurability of `kummerBetaPDFReal α β lam`. -/
@[fun_prop]
theorem stronglyMeasurable_kummerBetaPDFReal (α β lam : ℝ) :
    StronglyMeasurable (kummerBetaPDFReal α β lam) :=
  (measurable_kummerBetaPDFReal α β lam).stronglyMeasurable

/-- Measurability of `kummerBetaPDF α β lam`. -/
@[fun_prop]
theorem measurable_kummerBetaPDF (α β lam : ℝ) : Measurable (kummerBetaPDF α β lam) := by
  have hfun : kummerBetaPDF α β lam = fun x ↦ ENNReal.ofReal (kummerBetaPDFReal α β lam x) :=
    funext (kummerBetaPDF_def α β lam)
  rw [hfun]
  exact (measurable_kummerBetaPDFReal α β lam).ennreal_ofReal

end StandardBasicAPI

section Normalization

private lemma integrableOn_kummerBetaKernel_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℝ) :
    IntegrableOn (fun x ↦ x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x))
      (Ioo (0 : ℝ) 1) := by
  have hbeta : IntegrableOn (fun x ↦ x ^ (α - 1) * (1 - x) ^ (β - 1)) (Ioo (0 : ℝ) 1) :=
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hα hβ).1.mono_set Ioo_subset_Ioc_self
  have hexp_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-lam * x))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  have hprod : IntegrableOn (fun x ↦ Real.exp (-lam * x) * (x ^ (α - 1) * (1 - x) ^ (β - 1)))
      (Ioo (0 : ℝ) 1) := by
    refine hbeta.bdd_mul (c := Real.exp |lam|) hexp_meas
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : -lam * x ≤ |lam| := by
      have h1 : -lam * x ≤ |-lam * x| := le_abs_self _
      have h2 : |-lam * x| = |lam| * |x| := by rw [abs_mul, abs_neg]
      have h3 : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
      calc -lam * x ≤ |-lam * x| := h1
        _ = |lam| * |x| := h2
        _ ≤ |lam| * 1 := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = |lam| := mul_one _
    exact Real.exp_le_exp.mpr hle
  exact IntegrableOn.congr_fun hprod (fun x _ ↦ by ring) measurableSet_Ioo

/-- **Euler integral identity for the Kummer-Beta kernel**:
$\int_0^1 x^{\alpha - 1} (1 - x)^{\beta - 1} e^{-\lambda x}\,dx =
B(\alpha, \beta)\,{}_1F_1(\alpha; \alpha + \beta; -\lambda)$ for $\alpha, \beta > 0$. -/
theorem integral_Ioo_rpow_mul_one_sub_rpow_mul_exp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (lam : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x) =
      kummerBetaNorm α β lam := by
  have hab : α < α + β := lt_add_of_pos_right α hβ
  have heuler := Complex.kummerM_eq_euler_integral hα hab (-lam)
  have hsub : α + β - α = β := add_sub_cancel_left α β
  have hint_congr : EqOn
      (fun t : ℝ ↦ Complex.exp (-((lam : ℂ)) * (t : ℂ)) * (t : ℂ) ^ ((α : ℂ) - 1) *
        (1 - (t : ℂ)) ^ (((α + β - α : ℝ) : ℂ) - 1))
      (fun t : ℝ ↦ ((t ^ (α - 1) * (1 - t) ^ (β - 1) * Real.exp (-lam * t) : ℝ) : ℂ))
      (Ioo (0 : ℝ) 1) := by
    intro t ht
    have hcpow1 : (t : ℂ) ^ ((α : ℂ) - 1) = ((t ^ (α - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht.1.le]
    have hcpow2 : (1 - (t : ℂ)) ^ (((α + β - α : ℝ) : ℂ) - 1) =
        (((1 - t) ^ (β - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.ofReal_cpow (sub_pos.mpr ht.2).le, hsub]
    have hexp : Complex.exp (-((lam : ℂ)) * (t : ℂ)) = ((Real.exp (-lam * t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    dsimp only
    rw [hexp, hcpow1, hcpow2, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    ring
  have hint_c : (∫ t in (0 : ℝ)..1,
      Complex.exp (-((lam : ℂ)) * (t : ℂ)) * (t : ℂ) ^ ((α : ℂ) - 1) *
        (1 - (t : ℂ)) ^ (((α + β - α : ℝ) : ℂ) - 1)) =
      ∫ x in Ioo (0 : ℝ) 1,
        ((x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hint_congr]
  have hGamma : ((Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma (α + β - α)) : ℝ) : ℂ) =
      (Real.Gamma (α + β) : ℂ) / ((Real.Gamma α : ℂ) * (Real.Gamma (α + β - α) : ℂ)) := by
    push_cast
    rfl
  have hre : (Complex.kummerM (α : ℂ) ((α + β : ℝ) : ℂ) (-((lam : ℂ)))).re =
      (ProbabilityTheory.beta α β)⁻¹ *
        ∫ x in Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x) := by
    have hre_int : (∫ x in Ioo (0 : ℝ) 1,
        ((x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x) : ℝ) : ℂ)).re =
        ∫ x in Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x) := by
      have h := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioo (0 : ℝ) 1))
        (f := fun x : ℝ ↦ x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x))
      exact (congr_arg Complex.re h).trans (Complex.ofReal_re _)
    rw [heuler, ← hGamma, hint_c, Complex.re_ofReal_mul, hre_int]
    simp [hsub, ProbabilityTheory.beta, inv_div]
  rw [kummerBetaNorm_def, ← Complex.ofReal_add, hre,
    mul_inv_cancel_left₀ (beta_pos hα hβ).ne']

/-- Positivity of the Kummer-Beta normalizing constant for `0 < α` and `0 < β`. -/
theorem kummerBetaNorm_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℝ) :
    0 < kummerBetaNorm α β lam := by
  rw [← integral_Ioo_rpow_mul_one_sub_rpow_mul_exp hα hβ lam]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      have h1 : 0 < 1 - x := sub_pos.mpr hx.2
      have h2 := hx.1
      positivity)
    (integrableOn_kummerBetaKernel_Ioo hα hβ lam)]
  have hsub : Ioo (0 : ℝ) 1 ⊆
      Function.support (fun x ↦ x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x)) ∩
        Ioo (0 : ℝ) 1 := by
    intro x hx
    refine ⟨?_, hx⟩
    rw [Function.mem_support]
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h2 := hx.1
    exact (by positivity : 0 < x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  simp

/-- Nonvanishing of `kummerBetaNorm` for `0 < α` and `0 < β`. -/
theorem kummerBetaNorm_ne_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℝ) :
    kummerBetaNorm α β lam ≠ 0 :=
  (kummerBetaNorm_pos hα hβ lam).ne'

/-- Nonnegativity of `kummerBetaPDFReal` everywhere for `0 < α` and `0 < β`. -/
theorem kummerBetaPDFReal_nonneg {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ kummerBetaPDFReal α β lam x := by
  rw [kummerBetaPDFReal_def]
  split_ifs with hx
  · have hnorm := kummerBetaNorm_pos hα hβ lam
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2.2.2
    have h2 := hx.2.2.1
    positivity
  · exact le_rfl

/-- Strict positivity of `kummerBetaPDFReal` on `(0, 1)` for `0 < α` and `0 < β`. -/
theorem kummerBetaPDFReal_pos {α β lam x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < kummerBetaPDFReal α β lam x := by
  rw [kummerBetaPDFReal_of_mem_Ioo hα hβ hx]
  have hnorm := kummerBetaNorm_pos hα hβ lam
  have h1 : 0 < 1 - x := sub_pos.mpr hx.2
  have h2 := hx.1
  positivity

private lemma integrableOn_kummerBetaPDFReal_Ioo {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (kummerBetaPDFReal α β lam) (Ioo (0 : ℝ) 1) :=
  IntegrableOn.congr_fun
    ((integrableOn_kummerBetaKernel_Ioo hα hβ lam).div_const (kummerBetaNorm α β lam))
    (fun _ hx ↦ by rw [kummerBetaPDFReal_of_mem_Ioo hα hβ hx, neg_mul]) measurableSet_Ioo

/-- The standard Kummer-Beta density integrates to `1` over `ℝ` when `0 < α` and `0 < β`. -/
@[simp]
theorem lintegral_kummerBetaPDF_eq_one {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ x, kummerBetaPDF α β lam x = 1 := by
  have hcompl : ∫⁻ x in (Ioo (0 : ℝ) 1)ᶜ, kummerBetaPDF α β lam x = 0 := by
    rw [setLIntegral_eq_zero_iff measurableSet_Ioo.compl (measurable_kummerBetaPDF α β lam)]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hle | hge
    · exact kummerBetaPDF_of_nonpos hle
    · exact kummerBetaPDF_of_one_le hge
  rw [← lintegral_add_compl _ measurableSet_Ioo, hcompl, add_zero]
  have hnonneg : ∀ x, 0 ≤ kummerBetaPDFReal α β lam x := kummerBetaPDFReal_nonneg hα hβ
  have heq : ∫⁻ x in Ioo (0 : ℝ) 1, kummerBetaPDF α β lam x =
      ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, kummerBetaPDFReal α β lam x) := by
    change ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (kummerBetaPDFReal α β lam x) =
      ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, kummerBetaPDFReal α β lam x)
    exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_kummerBetaPDFReal_Ioo hα hβ)
      (Filter.Eventually.of_forall hnonneg)).symm
  rw [heq]
  have hint : ∫ x in Ioo (0 : ℝ) 1, kummerBetaPDFReal α β lam x = 1 := by
    have hcongr : EqOn (kummerBetaPDFReal α β lam)
        (fun x ↦ (x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-(lam * x))) /
          kummerBetaNorm α β lam)
        (Ioo (0 : ℝ) 1) := fun _ hx ↦ kummerBetaPDFReal_of_mem_Ioo hα hβ hx
    have hneg_eq : (fun x : ℝ ↦ x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-(lam * x))) =
        fun x ↦ x ^ (α - 1) * (1 - x) ^ (β - 1) * Real.exp (-lam * x) := by
      ext x
      rw [neg_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_div, hneg_eq,
      integral_Ioo_rpow_mul_one_sub_rpow_mul_exp hα hβ lam,
      div_self (kummerBetaNorm_ne_zero hα hβ lam)]
  rw [hint, ENNReal.ofReal_one]

/-- For `0 < α` and `0 < β`, `kummerBetaMeasure α β lam` is a probability measure. -/
theorem isProbabilityMeasure_kummerBetaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (kummerBetaMeasure α β lam) where
  measure_univ := by
    rw [kummerBetaMeasure_of_pos hα hβ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_kummerBetaPDF_eq_one hα hβ

/-- Any random variable with law `kummerBetaMeasure α β lam` (`0 < α`, `0 < β`) has a Lebesgue
density. -/
theorem hasPDF_of_hasLaw_kummerBetaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : HasLaw X (kummerBetaMeasure α β lam) P) :
    HasPDF X P volume := by
  rw [kummerBetaMeasure_of_pos hα hβ] at hX
  exact hX.hasPDF (measurable_kummerBetaPDF α β lam).aemeasurable

/-- The canonical Lebesgue density of a random variable with law `kummerBetaMeasure α β lam`
equals `kummerBetaPDF α β lam` almost everywhere. -/
theorem pdf_eq_kummerBetaPDF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hX : HasLaw X (kummerBetaMeasure α β lam) P) :
    pdf X P volume =ᵐ[volume] kummerBetaPDF α β lam := by
  rw [kummerBetaMeasure_of_pos hα hβ] at hX
  exact hX.pdf_eq (measurable_kummerBetaPDF α β lam).aemeasurable

/-- `kummerBetaMeasure` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem kummerBetaMeasure_Iic_zero (α β lam : ℝ) :
    kummerBetaMeasure α β lam (Iic 0) = 0 := by
  rw [kummerBetaMeasure_def]
  split_ifs with h
  · rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic (measurable_kummerBetaPDF α β lam)]
    exact Filter.Eventually.of_forall fun _ hx ↦ kummerBetaPDF_of_nonpos hx
  · simp

/-- `kummerBetaMeasure` assigns zero mass to `[1, ∞)`. -/
@[simp]
theorem kummerBetaMeasure_Ici_one (α β lam : ℝ) :
    kummerBetaMeasure α β lam (Ici 1) = 0 := by
  rw [kummerBetaMeasure_def]
  split_ifs with h
  · rw [withDensity_apply _ measurableSet_Ici,
      setLIntegral_eq_zero_iff measurableSet_Ici (measurable_kummerBetaPDF α β lam)]
    exact Filter.Eventually.of_forall fun _ hx ↦ kummerBetaPDF_of_one_le hx
  · simp

/-- Almost every point under `kummerBetaMeasure α β lam` lies in `(0, 1)`. -/
theorem ae_mem_Ioo_kummerBetaMeasure (α β lam : ℝ) :
    ∀ᵐ x ∂(kummerBetaMeasure α β lam), x ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  have hcompl : {x : ℝ | ¬ x ∈ Ioo (0 : ℝ) 1} = Iic 0 ∪ Ici 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioo, not_and_or, not_lt, mem_union, mem_Iic, mem_Ici]
  rw [hcompl, measure_union_null (kummerBetaMeasure_Iic_zero α β lam)
    (kummerBetaMeasure_Ici_one α β lam)]

end Normalization

section SpecialCasesAndKummerTransform

/-- At `λ = 0`, the Kummer-Beta normalizing constant reduces to `ProbabilityTheory.beta α β`. -/
@[simp]
theorem kummerBetaNorm_zero (α β : ℝ) :
    kummerBetaNorm α β 0 = ProbabilityTheory.beta α β := by
  simp [kummerBetaNorm_def]

/-- At `λ = 0`, `kummerBetaPDFReal` agrees with `betaPDFReal` for `0 < α` and `0 < β`. -/
theorem kummerBetaPDFReal_zero_eq_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    kummerBetaPDFReal α β 0 x = betaPDFReal α β x := by
  rw [kummerBetaPDFReal_def, betaPDFReal]
  split_ifs with h1 h2 h2
  · rw [kummerBetaNorm_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, one_div, div_eq_inv_mul]
    ring
  · exfalso; exact h2 ⟨h1.2.2.1, h1.2.2.2⟩
  · exfalso; exact h1 ⟨hα, hβ, h2.1, h2.2⟩
  · rfl

/-- At `λ = 0`, `kummerBetaMeasure α β 0` equals `ProbabilityTheory.betaMeasure α β` for `0 < α`
and `0 < β`. -/
theorem kummerBetaMeasure_zero_eq_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    kummerBetaMeasure α β 0 = betaMeasure α β := by
  rw [kummerBetaMeasure_of_pos hα hβ, betaMeasure]
  congr 1
  ext x
  rw [kummerBetaPDF_def, betaPDF, kummerBetaPDFReal_zero_eq_betaPDFReal hα hβ x]

/-- **Kummer reflection symmetry of the normalizing constant**:
$B(\alpha, \beta)\,{}_1F_1(\alpha; \alpha + \beta; -\lambda) =
e^{-\lambda} B(\beta, \alpha)\,{}_1F_1(\beta; \beta + \alpha; \lambda)$ for $\alpha, \beta > 0$. -/
theorem kummerBetaNorm_swap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℝ) :
    kummerBetaNorm α β lam = Real.exp (-lam) * kummerBetaNorm β α (-lam) := by
  have hb : ∀ n : ℕ, ((α + β : ℝ) : ℂ) + n ≠ 0 := by
    intro n h
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have htr := Complex.kummerM_kummer_transform (α : ℂ) hb (-((lam : ℂ)))
  have hsub : ((α + β : ℝ) : ℂ) - (α : ℂ) = (β : ℂ) := by
    rw [Complex.ofReal_add]
    ring
  have hadd : ((α + β : ℝ) : ℂ) = ((β + α : ℝ) : ℂ) := by
    rw [add_comm α β]
  have hneg : -(-((lam : ℂ))) = (lam : ℂ) := neg_neg _
  have hexp : Complex.exp (-((lam : ℂ))) = ((Real.exp (-lam) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  rw [hsub, hadd, hneg, hexp] at htr
  have hre : (Complex.kummerM (α : ℂ) ((β + α : ℝ) : ℂ) (-((lam : ℂ)))).re =
      Real.exp (-lam) * (Complex.kummerM (β : ℂ) ((β + α : ℝ) : ℂ) (lam : ℂ)).re := by
    rw [htr, Complex.re_ofReal_mul]
  rw [kummerBetaNorm_def, kummerBetaNorm_def, add_comm (α : ℂ) (β : ℂ)]
  simp only [Complex.ofReal_add, Complex.ofReal_neg, neg_neg] at hre ⊢
  rw [hre, ProbabilityTheory.beta_comm α β]
  ring

private lemma kummerBetaPDFReal_one_sub {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam y : ℝ) :
    kummerBetaPDFReal α β lam (1 - y) = kummerBetaPDFReal β α (-lam) y := by
  rw [kummerBetaPDFReal_def, kummerBetaPDFReal_def]
  have hiff : (0 < α ∧ 0 < β ∧ 0 < 1 - y ∧ 1 - y < 1) ↔
      (0 < β ∧ 0 < α ∧ 0 < y ∧ y < 1) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, by linarith, by linarith⟩
  split_ifs with h1 h2 h2
  · rw [kummerBetaNorm_swap hα hβ lam]
    have hsub : 1 - (1 - y) = y := by ring
    have hexp : Real.exp (-lam * (1 - y)) = Real.exp (-lam) * Real.exp (-(-lam) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsub, hexp]
    have hexp_ne : Real.exp (-lam) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp_ne]
  · exfalso; exact h2 (hiff.mp h1)
  · exfalso; exact h1 (hiff.mpr h2)
  · rfl

/-- **Reflection invariance under $X \mapsto 1 - X$**:
if $X \sim \mathrm{KB}(\alpha, \beta, \lambda)$, then
$1 - X \sim \mathrm{KB}(\beta, \alpha, -\lambda)$. -/
theorem kummerBetaMeasure_map_one_sub {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℝ) :
    (kummerBetaMeasure α β lam).map (fun x ↦ 1 - x) = kummerBetaMeasure β α (-lam) := by
  have hmap : (fun x : ℝ ↦ 1 - x) = fun x ↦ 1 + (-1) * x := by
    ext x
    ring
  rw [kummerBetaMeasure_of_pos hα hβ, kummerBetaMeasure_of_pos hβ hα, hmap,
    TauCeti.Probability.map_affine_withDensity_volume (kummerBetaPDF α β lam) (by norm_num)]
  congr 1
  ext y
  rw [TauCeti.Probability.affineDensity_apply]
  have habs : |(-1 : ℝ)|⁻¹ = 1 := by norm_num
  have harg : (y - 1) / (-1) = 1 - y := by ring
  rw [habs, harg, ENNReal.ofReal_one, one_mul, kummerBetaPDF_def, kummerBetaPDF_def,
    kummerBetaPDFReal_one_sub hα hβ lam y]

end SpecialCasesAndKummerTransform

section AffineKummerBeta

/-- Real-valued probability density function of the four-parameter affine Kummer-Beta
distribution on $(b, a + b)$ with shape parameters $\alpha, \beta > 0$, tilt
$\lambda \in \mathbb{R}$, scale $a > 0$, and location $b \in \mathbb{R}$. -/
noncomputable def kummerBetaAffinePDFReal (α β lam a b y : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < a ∧ b < y ∧ y < a + b then
    Real.exp (lam * b / a) / (a ^ (α + β - 1) * kummerBetaNorm α β lam) *
      (y - b) ^ (α - 1) * (a + b - y) ^ (β - 1) * Real.exp (-(lam / a) * y)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.kummerBetaAffinePDFReal`. -/
theorem kummerBetaAffinePDFReal_def (α β lam a b y : ℝ) :
    kummerBetaAffinePDFReal α β lam a b y =
      if 0 < α ∧ 0 < β ∧ 0 < a ∧ b < y ∧ y < a + b then
        Real.exp (lam * b / a) / (a ^ (α + β - 1) * kummerBetaNorm α β lam) *
          (y - b) ^ (α - 1) * (a + b - y) ^ (β - 1) * Real.exp (-(lam / a) * y)
      else 0 := by
  rfl

/-- `ℝ≥0∞`-valued probability density function of the affine Kummer-Beta distribution. -/
noncomputable def kummerBetaAffinePDF (α β lam a b y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (kummerBetaAffinePDFReal α β lam a b y)

/-- Definitional unfolding of `ProbabilityTheory.kummerBetaAffinePDF`. -/
theorem kummerBetaAffinePDF_def (α β lam a b y : ℝ) :
    kummerBetaAffinePDF α β lam a b y =
      ENNReal.ofReal (kummerBetaAffinePDFReal α β lam a b y) := by
  rfl

/-- Four-parameter affine Kummer-Beta probability measure on `ℝ` supported on `(b, a + b)`,
defined as the pushforward of `kummerBetaMeasure α β lam` under `x ↦ b + a * x` for `a > 0`. -/
noncomputable def kummerBetaAffineMeasure (α β lam a b : ℝ) : Measure ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < a then
    (kummerBetaMeasure α β lam).map (fun x ↦ b + a * x)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.kummerBetaAffineMeasure`. -/
theorem kummerBetaAffineMeasure_def (α β lam a b : ℝ) :
    kummerBetaAffineMeasure α β lam a b =
      if 0 < α ∧ 0 < β ∧ 0 < a then
        (kummerBetaMeasure α β lam).map (fun x ↦ b + a * x)
      else 0 := by
  rfl

/-- Evaluation of `kummerBetaAffinePDFReal` on `(b, a + b)` for `0 < α`, `0 < β`, `0 < a`. -/
@[simp, grind =]
theorem kummerBetaAffinePDFReal_of_mem_Ioo {α β lam a b y : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (hy : y ∈ Ioo b (a + b)) :
    kummerBetaAffinePDFReal α β lam a b y =
      Real.exp (lam * b / a) / (a ^ (α + β - 1) * kummerBetaNorm α β lam) *
        (y - b) ^ (α - 1) * (a + b - y) ^ (β - 1) * Real.exp (-(lam / a * y)) := by
  rw [kummerBetaAffinePDFReal_def,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hα, hβ, ha, hy.1, hy.2⟩)), neg_mul]

/-- `kummerBetaAffinePDFReal` vanishes when `α ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaAffinePDFReal_of_not_pos_left {α β lam a b y : ℝ} (hα : α ≤ 0) :
    kummerBetaAffinePDFReal α β lam a b y = 0 := by
  rw [kummerBetaAffinePDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hα h.1)

/-- `kummerBetaAffinePDFReal` vanishes when `β ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaAffinePDFReal_of_not_pos_right {α β lam a b y : ℝ} (hβ : β ≤ 0) :
    kummerBetaAffinePDFReal α β lam a b y = 0 := by
  rw [kummerBetaAffinePDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hβ h.2.1)

/-- `kummerBetaAffinePDFReal` vanishes when `a ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaAffinePDFReal_of_not_pos_scale {α β lam a b y : ℝ} (ha : a ≤ 0) :
    kummerBetaAffinePDFReal α β lam a b y = 0 := by
  rw [kummerBetaAffinePDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ha h.2.2.1)

/-- `kummerBetaAffinePDFReal` vanishes for `y ≤ b`. -/
@[simp, grind =]
theorem kummerBetaAffinePDFReal_of_le_left {α β lam a b y : ℝ} (hy : y ≤ b) :
    kummerBetaAffinePDFReal α β lam a b y = 0 := by
  rw [kummerBetaAffinePDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hy h.2.2.2.1)

/-- `kummerBetaAffinePDFReal` vanishes for `a + b ≤ y`. -/
@[simp, grind =]
theorem kummerBetaAffinePDFReal_of_right_le {α β lam a b y : ℝ} (hy : a + b ≤ y) :
    kummerBetaAffinePDFReal α β lam a b y = 0 := by
  rw [kummerBetaAffinePDFReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hy h.2.2.2.2)

/-- `kummerBetaAffinePDF` vanishes when `α ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaAffinePDF_of_not_pos_left {α β lam a b y : ℝ} (hα : α ≤ 0) :
    kummerBetaAffinePDF α β lam a b y = 0 := by
  simp [kummerBetaAffinePDF_def, kummerBetaAffinePDFReal_of_not_pos_left hα]

/-- `kummerBetaAffinePDF` vanishes when `β ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaAffinePDF_of_not_pos_right {α β lam a b y : ℝ} (hβ : β ≤ 0) :
    kummerBetaAffinePDF α β lam a b y = 0 := by
  simp [kummerBetaAffinePDF_def, kummerBetaAffinePDFReal_of_not_pos_right hβ]

/-- `kummerBetaAffinePDF` vanishes when `a ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaAffinePDF_of_not_pos_scale {α β lam a b y : ℝ} (ha : a ≤ 0) :
    kummerBetaAffinePDF α β lam a b y = 0 := by
  simp [kummerBetaAffinePDF_def, kummerBetaAffinePDFReal_of_not_pos_scale ha]

/-- `kummerBetaAffinePDF` vanishes for `y ≤ b`. -/
@[simp, grind =]
theorem kummerBetaAffinePDF_of_le_left {α β lam a b y : ℝ} (hy : y ≤ b) :
    kummerBetaAffinePDF α β lam a b y = 0 := by
  simp [kummerBetaAffinePDF_def, kummerBetaAffinePDFReal_of_le_left hy]

/-- `kummerBetaAffinePDF` vanishes for `a + b ≤ y`. -/
@[simp, grind =]
theorem kummerBetaAffinePDF_of_right_le {α β lam a b y : ℝ} (hy : a + b ≤ y) :
    kummerBetaAffinePDF α β lam a b y = 0 := by
  simp [kummerBetaAffinePDF_def, kummerBetaAffinePDFReal_of_right_le hy]

/-- Unfolding of `kummerBetaAffineMeasure` for `0 < α`, `0 < β`, `0 < a`. -/
@[simp, grind =]
theorem kummerBetaAffineMeasure_of_pos {α β lam a b : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) :
    kummerBetaAffineMeasure α β lam a b =
      (kummerBetaMeasure α β lam).map (fun x ↦ b + a * x) := by
  rw [kummerBetaAffineMeasure_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hα, hβ, ha⟩)

/-- `kummerBetaAffineMeasure` vanishes when `α ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaAffineMeasure_of_not_pos_left {α β lam a b : ℝ} (hα : α ≤ 0) :
    kummerBetaAffineMeasure α β lam a b = 0 := by
  rw [kummerBetaAffineMeasure_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hα h.1)

/-- `kummerBetaAffineMeasure` vanishes when `β ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaAffineMeasure_of_not_pos_right {α β lam a b : ℝ} (hβ : β ≤ 0) :
    kummerBetaAffineMeasure α β lam a b = 0 := by
  rw [kummerBetaAffineMeasure_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hβ h.2.1)

/-- `kummerBetaAffineMeasure` vanishes when `a ≤ 0`. -/
@[simp, grind =]
theorem kummerBetaAffineMeasure_of_not_pos_scale {α β lam a b : ℝ} (ha : a ≤ 0) :
    kummerBetaAffineMeasure α β lam a b = 0 := by
  rw [kummerBetaAffineMeasure_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ha h.2.2)

/-- Measurability of `kummerBetaAffinePDFReal α β lam a b`. -/
@[fun_prop]
theorem measurable_kummerBetaAffinePDFReal (α β lam a b : ℝ) :
    Measurable (kummerBetaAffinePDFReal α β lam a b) := by
  have hfun : kummerBetaAffinePDFReal α β lam a b = fun y ↦
      if 0 < α ∧ 0 < β ∧ 0 < a ∧ b < y ∧ y < a + b then
        Real.exp (lam * b / a) / (a ^ (α + β - 1) * kummerBetaNorm α β lam) *
          (y - b) ^ (α - 1) * (a + b - y) ^ (β - 1) * Real.exp (-(lam / a) * y)
      else 0 :=
    funext (kummerBetaAffinePDFReal_def α β lam a b)
  rw [hfun]
  have hset : MeasurableSet {y : ℝ | 0 < α ∧ 0 < β ∧ 0 < a ∧ b < y ∧ y < a + b} := by measurability
  refine Measurable.ite hset ?_ measurable_const
  fun_prop

/-- Strong measurability of `kummerBetaAffinePDFReal α β lam a b`. -/
@[fun_prop]
theorem stronglyMeasurable_kummerBetaAffinePDFReal (α β lam a b : ℝ) :
    StronglyMeasurable (kummerBetaAffinePDFReal α β lam a b) :=
  (measurable_kummerBetaAffinePDFReal α β lam a b).stronglyMeasurable

/-- Measurability of `kummerBetaAffinePDF α β lam a b`. -/
@[fun_prop]
theorem measurable_kummerBetaAffinePDF (α β lam a b : ℝ) :
    Measurable (kummerBetaAffinePDF α β lam a b) := by
  have hfun : kummerBetaAffinePDF α β lam a b = fun y ↦
      ENNReal.ofReal (kummerBetaAffinePDFReal α β lam a b y) :=
    funext (kummerBetaAffinePDF_def α β lam a b)
  rw [hfun]
  exact (measurable_kummerBetaAffinePDFReal α β lam a b).ennreal_ofReal

private lemma kummerBetaAffinePDFReal_eq_inv_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (lam : ℝ) {a : ℝ} (ha : 0 < a) (b y : ℝ) :
    kummerBetaAffinePDFReal α β lam a b y =
      a⁻¹ * kummerBetaPDFReal α β lam ((y - b) / a) := by
  rw [kummerBetaAffinePDFReal_def, kummerBetaPDFReal_def]
  have hiff : (0 < α ∧ 0 < β ∧ 0 < a ∧ b < y ∧ y < a + b) ↔
      (0 < α ∧ 0 < β ∧ 0 < (y - b) / a ∧ (y - b) / a < 1) := by
    rw [lt_div_iff₀ ha, div_lt_one ha]
    constructor
    · rintro ⟨h1, h2, _, h4, h5⟩; exact ⟨h1, h2, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, ha, by linarith, by linarith⟩
  split_ifs with h1 h2 h2
  · obtain ⟨_, _, _, hby, hyab⟩ := h1
    have hyb_nn : 0 ≤ y - b := sub_nonneg.mpr hby.le
    have haby_nn : 0 ≤ a + b - y := sub_nonneg.mpr hyab.le
    have h1sub : 1 - (y - b) / a = (a + b - y) / a := by
      field_simp [ha.ne']
      ring
    have hpow1 : ((y - b) / a) ^ (α - 1) = (y - b) ^ (α - 1) / a ^ (α - 1) :=
      Real.div_rpow hyb_nn ha.le _
    have hpow2 : (1 - (y - b) / a) ^ (β - 1) = (a + b - y) ^ (β - 1) / a ^ (β - 1) := by
      rw [h1sub]
      exact Real.div_rpow haby_nn ha.le _
    have hapow : a * a ^ (α - 1) * a ^ (β - 1) = a ^ (α + β - 1) := by
      calc a * a ^ (α - 1) * a ^ (β - 1)
          = a ^ (1 : ℝ) * a ^ (α - 1) * a ^ (β - 1) := by rw [Real.rpow_one]
        _ = a ^ (1 + (α - 1)) * a ^ (β - 1) := by rw [← Real.rpow_add ha]
        _ = a ^ (1 + (α - 1) + (β - 1)) := by rw [← Real.rpow_add ha]
        _ = a ^ (α + β - 1) := by congr 1; ring
    have hexp : Real.exp (-lam * ((y - b) / a)) =
        Real.exp (lam * b / a) * Real.exp (-(lam / a) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hpow1, hpow2, hexp]
    have ha_ne : a ≠ 0 := ha.ne'
    have hap1_ne : a ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hap2_ne : a ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hnorm_ne : kummerBetaNorm α β lam ≠ 0 := kummerBetaNorm_ne_zero hα hβ lam
    calc Real.exp (lam * b / a) / (a ^ (α + β - 1) * kummerBetaNorm α β lam) *
          (y - b) ^ (α - 1) * (a + b - y) ^ (β - 1) * Real.exp (-(lam / a) * y)
        = (Real.exp (lam * b / a) * Real.exp (-(lam / a) * y) *
            (y - b) ^ (α - 1) * (a + b - y) ^ (β - 1)) /
            ((a * a ^ (α - 1) * a ^ (β - 1)) * kummerBetaNorm α β lam) := by
          rw [hapow]; ring
      _ = a⁻¹ * ((y - b) ^ (α - 1) / a ^ (α - 1) * ((a + b - y) ^ (β - 1) / a ^ (β - 1)) *
            (Real.exp (lam * b / a) * Real.exp (-(lam / a) * y)) / kummerBetaNorm α β lam) := by
          field_simp [ha_ne, hap1_ne, hap2_ne, hnorm_ne]
  · exfalso; exact h2 (hiff.mp h1)
  · exfalso; exact h1 (hiff.mpr h2)
  · simp

/-- **Affine Kummer-Beta density presentation**: for `0 < α`, `0 < β`, `0 < a`, the affine
pushforward measure `kummerBetaAffineMeasure α β lam a b` equals
`volume.withDensity (kummerBetaAffinePDF α β lam a b)`. -/
theorem kummerBetaAffineMeasure_eq_withDensity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (lam : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    kummerBetaAffineMeasure α β lam a b =
      volume.withDensity (kummerBetaAffinePDF α β lam a b) := by
  rw [kummerBetaAffineMeasure_of_pos hα hβ ha, kummerBetaMeasure_of_pos hα hβ,
    TauCeti.Probability.map_affine_withDensity_volume (kummerBetaPDF α β lam) ha.ne']
  congr 1
  ext y
  rw [TauCeti.Probability.affineDensity_apply, abs_of_pos ha, kummerBetaPDF_def,
    kummerBetaAffinePDF_def, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
    kummerBetaAffinePDFReal_eq_inv_mul hα hβ lam ha b y]

/-- Nonnegativity of `kummerBetaAffinePDFReal` everywhere for `0 < α`, `0 < β`, `0 < a`. -/
theorem kummerBetaAffinePDFReal_nonneg {α β lam a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (b y : ℝ) :
    0 ≤ kummerBetaAffinePDFReal α β lam a b y := by
  rw [kummerBetaAffinePDFReal_eq_inv_mul hα hβ lam ha b y]
  exact mul_nonneg (inv_nonneg.mpr ha.le) (kummerBetaPDFReal_nonneg hα hβ _)

/-- Strict positivity of `kummerBetaAffinePDFReal` on `(b, a + b)` for `0 < α`, `0 < β`,
`0 < a`. -/
theorem kummerBetaAffinePDFReal_pos {α β lam a b y : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hy : y ∈ Ioo b (a + b)) :
    0 < kummerBetaAffinePDFReal α β lam a b y := by
  rw [kummerBetaAffinePDFReal_eq_inv_mul hα hβ lam ha b y]
  refine mul_pos (inv_pos.mpr ha) (kummerBetaPDFReal_pos hα hβ ?_)
  rw [mem_Ioo, lt_div_iff₀ ha, div_lt_one ha]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- For `0 < α`, `0 < β`, `0 < a`, `kummerBetaAffineMeasure α β lam a b` is a probability
measure. -/
theorem isProbabilityMeasure_kummerBetaAffineMeasure {α β lam a : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (b : ℝ) :
    IsProbabilityMeasure (kummerBetaAffineMeasure α β lam a b) := by
  rw [kummerBetaAffineMeasure_of_pos hα hβ ha]
  have : IsProbabilityMeasure (kummerBetaMeasure α β lam) :=
    isProbabilityMeasure_kummerBetaMeasure hα hβ
  refine ⟨?_⟩
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]

/-- The affine Kummer-Beta density integrates to `1` over `ℝ` when `0 < α`, `0 < β`, `0 < a`. -/
@[simp]
theorem lintegral_kummerBetaAffinePDF_eq_one {α β lam a : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 < a) (b : ℝ) :
    ∫⁻ y, kummerBetaAffinePDF α β lam a b y = 1 := by
  have hprob := isProbabilityMeasure_kummerBetaAffineMeasure hα hβ ha b (lam := lam)
  have huniv : kummerBetaAffineMeasure α β lam a b univ = 1 := hprob.measure_univ
  rwa [kummerBetaAffineMeasure_eq_withDensity hα hβ lam ha b,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv

/-- Any random variable with law `kummerBetaAffineMeasure α β lam a b` (`0 < α`, `0 < β`,
`0 < a`) has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_kummerBetaAffineMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {α β lam a b : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hY : HasLaw Y (kummerBetaAffineMeasure α β lam a b) P) :
    HasPDF Y P volume := by
  rw [kummerBetaAffineMeasure_eq_withDensity hα hβ lam ha b] at hY
  exact hY.hasPDF (measurable_kummerBetaAffinePDF α β lam a b).aemeasurable

/-- The canonical Lebesgue density of a random variable with law
`kummerBetaAffineMeasure α β lam a b` equals `kummerBetaAffinePDF α β lam a b` a.e. -/
theorem pdf_eq_kummerBetaAffinePDF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {α β lam a b : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hY : HasLaw Y (kummerBetaAffineMeasure α β lam a b) P) :
    pdf Y P volume =ᵐ[volume] kummerBetaAffinePDF α β lam a b := by
  rw [kummerBetaAffineMeasure_eq_withDensity hα hβ lam ha b] at hY
  exact hY.pdf_eq (measurable_kummerBetaAffinePDF α β lam a b).aemeasurable

/-- Unit scale and zero shift recover the standard Kummer-Beta measure. -/
theorem kummerBetaAffineMeasure_one_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℝ) :
    kummerBetaAffineMeasure α β lam 1 0 = kummerBetaMeasure α β lam := by
  rw [kummerBetaAffineMeasure_of_pos hα hβ zero_lt_one]
  have hid : (fun x : ℝ ↦ (0 : ℝ) + 1 * x) = id := by
    ext x
    simp
  rw [hid, Measure.map_id]

/-- Concrete non-vacuity witness: `kummerBetaAffineMeasure 1 1 1 2 (-1)` is a probability
measure on `(-1, 1)` with strictly positive density at `0`. -/
theorem isProbabilityMeasure_kummerBetaAffineMeasure_witness :
    IsProbabilityMeasure (kummerBetaAffineMeasure 1 1 1 2 (-1)) ∧
      0 < kummerBetaAffinePDFReal 1 1 1 2 (-1) 0 := by
  refine ⟨isProbabilityMeasure_kummerBetaAffineMeasure zero_lt_one zero_lt_one two_pos (-1), ?_⟩
  exact kummerBetaAffinePDFReal_pos zero_lt_one zero_lt_one two_pos ⟨by norm_num, by norm_num⟩

end AffineKummerBeta

end ProbabilityTheory
