module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Entropy.Duality
import TauCeti.MeasureTheory.Integral.Entropy.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Two-Level Exponential Concentration for Product Laplace Measures

This module establishes the modified logarithmic Sobolev inequality and Ledoux's two-level
exponential concentration inequality for finite product measures of
`TauCeti.Probability.laplaceMeasure 0 1`:

1. **One-dimensional Laplace integration by parts** (`integral_sub_eval_zero_laplaceMeasure`).
2. **One-dimensional modified logarithmic Sobolev inequality**
   (`entropy_exp_le_four_integral_deriv_sq_exp_laplaceMeasure`).
3. **Product tensorization on `Measure.pi`** (`entropy_exp_pi_laplaceMeasure_le`).
4. **Ledoux's two-level exponential concentration theorem**: exponential integrability
   (`integrable_exp_mul_pi_laplaceMeasure`), MGF bound (`integral_exp_mul_pi_laplaceMeasure_le`),
   and tail concentration (`measureReal_ge_pi_laplaceMeasure_le`,
   `measureReal_abs_ge_pi_laplaceMeasure_le`).
5. **Non-vacuity witness** (`exists_laplace_two_level_witness`).

## Main declarations

* `ProbabilityTheory.integral_sub_eval_zero_laplaceMeasure`
* `ProbabilityTheory.entropy_exp_le_four_integral_deriv_sq_exp_laplaceMeasure`
* `ProbabilityTheory.entropy_exp_pi_laplaceMeasure_le`
* `ProbabilityTheory.integrable_exp_mul_pi_laplaceMeasure`
* `ProbabilityTheory.integral_exp_mul_pi_laplaceMeasure_le`
* `ProbabilityTheory.measureReal_ge_pi_laplaceMeasure_le`
* `ProbabilityTheory.measureReal_abs_ge_pi_laplaceMeasure_le`
* `ProbabilityTheory.exists_laplace_two_level_witness`

## References

* Alexander Barvinok, *Computing Gaussian and exponential integrals in ${\Bbb R}^n$*,
  arXiv:2606.23556 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ContDiff Convolution ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. One-dimensional Laplace integration by parts -/

section OneDimIBP

private abbrev stdLaplace : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1

private lemma isProbabilityMeasure_stdLaplace : IsProbabilityMeasure stdLaplace :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0

private lemma measurable_real_sign : Measurable Real.sign :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

private lemma sq_real_sign_le_one (x : ℝ) : Real.sign x ^ 2 ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

private lemma integrable_of_continuous_abs_le {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

/-- **One-dimensional integration by parts for the standard symmetric Laplace law**: for any
bounded $C^1$ function `φ : ℝ → ℝ` with bounded derivative,
`∫ x, φ x ∂laplaceMeasure 0 1 - φ 0 = ∫ x, Real.sign x * deriv φ x ∂laplaceMeasure 0 1`. -/
theorem integral_sub_eval_zero_laplaceMeasure {φ : ℝ → ℝ} {M M₁ : ℝ}
    (hφ : ContDiff ℝ 1 φ) (hM : ∀ x, |φ x| ≤ M) (hM₁ : ∀ x, |deriv φ x| ≤ M₁) :
    ∫ x, φ x ∂TauCeti.Probability.laplaceMeasure 0 1 - φ 0 =
      ∫ x, Real.sign x * deriv φ x ∂TauCeti.Probability.laplaceMeasure 0 1 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x :=
    fun x ↦ (hφ.differentiable one_ne_zero x).hasDerivAt
  let ρ : ℝ → ℝ := TauCeti.Probability.laplacePDFReal 0 1
  have hρ_int : Integrable ρ := TauCeti.Probability.integrable_laplacePDFReal 0
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := TauCeti.Probability.laplacePDFReal_nonneg 0 1
  have hρ_eq : ∀ x, ρ x = (1 / 2 : ℝ) * Real.exp (-|x|) := fun x ↦ by
    simp only [ρ, TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one]
    norm_num
  have hint1 : Integrable (fun x ↦ ρ x * φ x) :=
    (hρ_int.const_mul M).mono' ((TauCeti.Probability.measurable_laplacePDFReal 0 1).mul
      hφ_cont.measurable).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg x), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM x) (hρ_nonneg x))
  have hint2 : Integrable (fun x ↦ ρ x * (Real.sign x * deriv φ x)) :=
    (hρ_int.const_mul M₁).mono' ((TauCeti.Probability.measurable_laplacePDFReal 0 1).mul
      (measurable_real_sign.mul hφ'_cont.measurable)).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg x), mul_comm M₁, abs_mul]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul (abs_real_sign_le_one x) (hM₁ x)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul M₁)) (hρ_nonneg x))
  let uR : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (-x)
  let uR' : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * Real.exp (-x)
  have huR : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt uR (uR' x) x := fun x _ ↦
    ((hasDerivAt_neg x).exp.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have huR'_eq : ∀ x ∈ Ioi (0 : ℝ), uR' x * φ x = -(ρ x * φ x) := fun x (hx : 0 < x) ↦ by
    rw [hρ_eq x, abs_of_pos hx]; dsimp [uR']; ring
  have huR_eq : ∀ x ∈ Ioi (0 : ℝ), uR x * deriv φ x = ρ x * (Real.sign x * deriv φ x) :=
    fun x (hx : 0 < x) ↦ by rw [hρ_eq x, abs_of_pos hx, Real.sign_of_pos hx]; dsimp [uR]; ring
  have hIoi_zero : Tendsto (uR * φ) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * φ 0)) := by
    have ht : Tendsto (uR * φ) (𝓝[>] 0) (𝓝 ((uR * φ) 0)) :=
      ((continuous_const.mul continuous_neg.rexp).mul hφ_cont).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa [uR] using ht
  have hIoi_infty : Tendsto (uR * φ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun x ↦ ?_)
      (by simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul ((1 / 2 : ℝ) * M))
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]; dsimp [uR]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left (hM x)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.exp_pos (-x)).le)]
  have hibp_Ioi := integral_Ioi_mul_deriv_eq_deriv_mul huR (fun x _ ↦ hφ_deriv x)
    (hint2.integrableOn.congr_fun (fun x hx ↦ (huR_eq x hx).symm) measurableSet_Ioi)
    (hint1.neg.integrableOn.congr_fun (fun x hx ↦ (huR'_eq x hx).symm) measurableSet_Ioi)
    hIoi_zero hIoi_infty
  rw [setIntegral_congr_fun measurableSet_Ioi huR_eq,
    setIntegral_congr_fun measurableSet_Ioi huR'_eq, integral_neg] at hibp_Ioi
  have hIoi_sub : (∫ x in Ioi (0 : ℝ), ρ x * φ x) - (1 / 2 : ℝ) * φ 0 =
      ∫ x in Ioi (0 : ℝ), ρ x * (Real.sign x * deriv φ x) := by
    rw [hibp_Ioi, sub_neg_eq_add, zero_sub, sub_eq_add_neg, add_comm]
  let uL : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp x
  have huL : ∀ x ∈ Iio (0 : ℝ), HasDerivAt uL (uL x) x := fun x _ ↦
    (hasDerivAt_exp x).const_mul (1 / 2 : ℝ)
  have huL_eq : ∀ x ∈ Iic (0 : ℝ), uL x * φ x = ρ x * φ x := fun x (hx : x ≤ 0) ↦ by
    rw [hρ_eq x, abs_of_nonpos hx, neg_neg]
  have huL'_eq : ∀ x ∈ Iio (0 : ℝ),
      ρ x * (Real.sign x * deriv φ x) = -(uL x * deriv φ x) := fun x (hx : x < 0) ↦ by
    rw [hρ_eq x, abs_of_neg hx, neg_neg, Real.sign_of_neg hx]; dsimp [uL]; ring
  have hIic_uv' : IntegrableOn (uL * deriv φ) (Iic 0) :=
    (hρ_int.const_mul M₁).integrableOn.mono'
      ((continuous_const.mul continuous_exp).mul hφ'_cont).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iic fun x (hx : x ≤ 0) ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]; dsimp [uL]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _),
          hρ_eq x, abs_of_nonpos hx, neg_neg, mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hM₁ x) (by positivity))
  have hIic_zero : Tendsto (uL * φ) (𝓝[<] 0) (𝓝 ((1 / 2 : ℝ) * φ 0)) := by
    have ht : Tendsto (uL * φ) (𝓝[<] 0) (𝓝 ((uL * φ) 0)) :=
      ((continuous_const.mul continuous_exp).mul hφ_cont).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa [uL] using ht
  have hIic_infty : Tendsto (uL * φ) atBot (𝓝 0) := by
    refine squeeze_zero_norm (fun x ↦ ?_)
      (by simpa using Real.tendsto_exp_atBot.const_mul ((1 / 2 : ℝ) * M))
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]; dsimp [uL]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left (hM x)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.exp_pos x).le)]
  have hibp_Iic := integral_Iic_mul_deriv_eq_deriv_mul huL (fun x _ ↦ hφ_deriv x)
    hIic_uv' (hint1.integrableOn.congr_fun (fun x hx ↦ (huL_eq x hx).symm) measurableSet_Iic)
    hIic_zero hIic_infty
  rw [setIntegral_congr_fun measurableSet_Iic huL_eq] at hibp_Iic
  have hIic_lhs : ∫ x in Iic (0 : ℝ), ρ x * (Real.sign x * deriv φ x) =
      -∫ x in Iic (0 : ℝ), uL x * deriv φ x := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic, ← setIntegral_congr_set Iio_ae_eq_Iic,
      setIntegral_congr_fun measurableSet_Iio huL'_eq, integral_neg]
  have hIic_sub : (∫ x in Iic (0 : ℝ), ρ x * φ x) - (1 / 2 : ℝ) * φ 0 =
      ∫ x in Iic (0 : ℝ), ρ x * (Real.sign x * deriv φ x) := by
    rw [hIic_lhs, hibp_Iic, sub_zero, neg_sub, sub_eq_add_neg]
  rw [TauCeti.Probability.integral_laplaceMeasure_eq,
    TauCeti.Probability.integral_laplaceMeasure_eq]
  simp_rw [smul_eq_mul]
  have hadd1 := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) hint1
  have hadd2 := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) hint2
  rw [compl_Iic] at hadd1 hadd2
  change (∫ x, ρ x * φ x) - φ 0 = ∫ x, ρ x * (Real.sign x * deriv φ x)
  linarith [hIoi_sub, hIic_sub, hadd1, hadd2]

end OneDimIBP

/-! ### 2. One-dimensional modified logarithmic Sobolev inequality -/

section OneDimMLSI

/-- **One-dimensional modified logarithmic Sobolev inequality** for the standard symmetric
Laplace measure: for any bounded $C^1$ function `h : ℝ → ℝ` with `|deriv h x| ≤ 1 / 2`
everywhere,
`(laplaceMeasure 0 1).entropy (fun x ↦ exp (h x)) ≤`
`4 * ∫ x, deriv h x ^ 2 * exp (h x) ∂laplaceMeasure 0 1`. -/
theorem entropy_exp_le_four_integral_deriv_sq_exp_laplaceMeasure {h : ℝ → ℝ} {M M₁ : ℝ}
    (hh : ContDiff ℝ 1 h) (hM : ∀ x, |h x| ≤ M) (hM₁ : ∀ x, |deriv h x| ≤ M₁)
    (hgrad : ∀ x, |deriv h x| ≤ 1 / 2) :
    (TauCeti.Probability.laplaceMeasure 0 1).entropy (fun x ↦ Real.exp (h x)) ≤
      4 * ∫ x, deriv h x ^ 2 * Real.exp (h x) ∂TauCeti.Probability.laplaceMeasure 0 1 := by
  have hprob : IsProbabilityMeasure stdLaplace := isProbabilityMeasure_stdLaplace
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hh_cont : Continuous h := hh.continuous
  have hh'_cont : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (deriv h x) x :=
    fun x ↦ (hh.differentiable one_ne_zero x).hasDerivAt
  have hdiff_bdd : ∀ x, |h x - h 0| ≤ 2 * M := fun x ↦
    (abs_sub (h x) (h 0)).trans (by linarith [hM x, hM 0])
  have hexp_bdd : ∀ x, |Real.exp (h x)| ≤ Real.exp M := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hM x))
  have hg_int : Integrable (fun x ↦ Real.exp (h x)) stdLaplace :=
    integrable_of_continuous_abs_le hh_cont.rexp (Real.exp M) hexp_bdd
  have hglog_int : Integrable (fun x ↦ Real.exp (h x) * Real.log (Real.exp (h x))) stdLaplace := by
    simp_rw [Real.log_exp]
    exact integrable_of_continuous_abs_le (hh_cont.rexp.mul hh_cont) (Real.exp M * M) fun x ↦ by
      rw [abs_mul]; exact mul_le_mul (hexp_bdd x) (hM x) (abs_nonneg _) (Real.exp_pos _).le
  have hg0 : 0 ≤ᵐ[stdLaplace] fun x ↦ Real.exp (h x) := ae_of_all _ fun x ↦ (Real.exp_pos _).le
  let I : ℝ := ∫ x, Real.sign x * deriv h x * (h x - h 0) * Real.exp (h x) ∂stdLaplace
  have hI_int : Integrable
      (fun x ↦ Real.sign x * deriv h x * (h x - h 0) * Real.exp (h x)) stdLaplace :=
    Integrable.of_bound (((measurable_real_sign.mul hh'_cont.measurable).mul
      (hh_cont.sub continuous_const).measurable).mul hh_cont.rexp.measurable).aestronglyMeasurable
      (1 * M₁ * (2 * M) * Real.exp M) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (mul_le_mul (abs_real_sign_le_one x) (hM₁ x)
          (abs_nonneg _) zero_le_one) (hdiff_bdd x) (abs_nonneg _) (by positivity))
          (hexp_bdd x) (abs_nonneg _) (by positivity))
  let Φ : ℝ → ℝ := fun x ↦
    Real.exp (h x) * (Real.log (Real.exp (h x)) - Real.log (Real.exp (h 0))) -
      (Real.exp (h x) - Real.exp (h 0))
  have hΦ_eq : Φ = fun x ↦ Real.exp (h x) * (h x - h 0) - Real.exp (h x) + Real.exp (h 0) := by
    ext x; simp only [Φ, Real.log_exp]; ring
  have hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ (deriv h x * (h x - h 0) * Real.exp (h x)) x := fun x ↦ by
    rw [hΦ_eq]
    exact ((((hh_deriv x).exp.mul ((hh_deriv x).sub_const (h 0))).sub
      (hh_deriv x).exp).add_const (Real.exp (h 0))).congr_deriv (by ring)
  have hΦ_bdd : ∀ x, |Φ x| ≤ Real.exp M * (2 * M) + Real.exp M + Real.exp M := fun x ↦ by
    rw [hΦ_eq]
    have h1 : |Real.exp (h x)| * |h x - h 0| ≤ Real.exp M * (2 * M) :=
      mul_le_mul (hexp_bdd x) (hdiff_bdd x) (abs_nonneg _) (Real.exp_pos _).le
    have h2 : |Real.exp (h x) * (h x - h 0) - Real.exp (h x)| ≤
        |Real.exp (h x)| * |h x - h 0| + |Real.exp (h x)| := by
      rw [← abs_mul]; exact abs_sub _ _
    have h3 : |Real.exp (h x) * (h x - h 0) - Real.exp (h x) + Real.exp (h 0)| ≤
        |Real.exp (h x) * (h x - h 0) - Real.exp (h x)| + |Real.exp (h 0)| := abs_add_le _ _
    linarith [hexp_bdd x, hexp_bdd 0]
  have hΦ'_bdd : ∀ x, |deriv Φ x| ≤ M₁ * (2 * M) * Real.exp M := fun x ↦ by
    rw [(hΦ_deriv x).deriv, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hM₁ x) (hdiff_bdd x) (abs_nonneg _) hM₁0)
      (hexp_bdd x) (abs_nonneg _) (by positivity)
  have hibp_Φ := integral_sub_eval_zero_laplaceMeasure
    (by rw [hΦ_eq]; exact ((hh.exp.mul (hh.sub contDiff_const)).sub hh.exp).add contDiff_const)
    hΦ_bdd hΦ'_bdd
  have hent_le_I : stdLaplace.entropy (fun x ↦ Real.exp (h x)) ≤ I := by
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    calc stdLaplace.entropy (fun x ↦ Real.exp (h x))
        ≤ ∫ x, Φ x ∂stdLaplace :=
          Measure.entropy_le_integral_mul_log_sub stdLaplace (integral_nonneg_of_ae hg0)
            hg_int hglog_int (Real.exp_pos (h 0))
      _ = ∫ x, Real.sign x * deriv Φ x ∂stdLaplace := by rw [← hibp_Φ, hΦ0, sub_zero]
      _ = I := integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [(hΦ_deriv x).deriv]; ring)
  have hI_nonneg : 0 ≤ I :=
    (Measure.entropy_nonneg stdLaplace hg0 hg_int hglog_int).trans hent_le_I
  let J : ℝ := ∫ x, (h x - h 0) ^ 2 * Real.exp (h x) ∂stdLaplace
  have hJ_int : Integrable (fun x ↦ (h x - h 0) ^ 2 * Real.exp (h x)) stdLaplace :=
    integrable_of_continuous_abs_le (((hh_cont.sub continuous_const).pow 2).mul hh_cont.rexp)
      ((2 * M) ^ 2 * Real.exp M) fun x ↦ by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hdiff_bdd x) 2)
          (hexp_bdd x) (abs_nonneg _) (by positivity)
  let ψ : ℝ → ℝ := fun x ↦ (h x - h 0) ^ 2 * Real.exp (h x)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (2 * deriv h x * (h x - h 0) * Real.exp (h x) +
      deriv h x * (h x - h 0) ^ 2 * Real.exp (h x)) x := fun x ↦
    (((hh_deriv x).sub_const (h 0)).pow 2 |>.mul (hh_deriv x).exp).congr_deriv (by simp; ring)
  have hψ_bdd : ∀ x, |ψ x| ≤ (2 * M) ^ 2 * Real.exp M := fun x ↦ by
    dsimp [ψ]; rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hdiff_bdd x) 2)
      (hexp_bdd x) (abs_nonneg _) (by positivity)
  have hψ'_bdd : ∀ x, |deriv ψ x| ≤
      2 * M₁ * (2 * M) * Real.exp M + M₁ * (2 * M) ^ 2 * Real.exp M := fun x ↦ by
    rw [(hψ_deriv x).deriv]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hM₁ x) zero_le_two)
        (hdiff_bdd x) (abs_nonneg _) (by positivity)) (hexp_bdd x) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_mul (mul_le_mul (hM₁ x) (pow_le_pow_left₀ (abs_nonneg _) (hdiff_bdd x) 2)
        (sq_nonneg _) hM₁0) (hexp_bdd x) (abs_nonneg _) (by positivity)
  have hibp_ψ := integral_sub_eval_zero_laplaceMeasure
    (((hh.sub contDiff_const).pow 2).mul hh.exp) hψ_bdd hψ'_bdd
  have hrem_int : Integrable
      (fun x ↦ Real.sign x * deriv h x * (h x - h 0) ^ 2 * Real.exp (h x)) stdLaplace :=
    Integrable.of_bound (((measurable_real_sign.mul hh'_cont.measurable).mul
      ((hh_cont.sub continuous_const).pow 2).measurable).mul
      hh_cont.rexp.measurable).aestronglyMeasurable
      ((1 / 2 : ℝ) * (2 * M) ^ 2 * Real.exp M) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
        have hsg : |Real.sign x| * |deriv h x| ≤ 1 / 2 :=
          (mul_le_mul (abs_real_sign_le_one x) (hgrad x) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        exact mul_le_mul (mul_le_mul hsg (pow_le_pow_left₀ (abs_nonneg _) (hdiff_bdd x) 2)
          (sq_nonneg _) (by positivity)) (hexp_bdd x) (abs_nonneg _) (by positivity))
  have hJ_eq : J = 2 * I +
      ∫ x, Real.sign x * deriv h x * (h x - h 0) ^ 2 * Real.exp (h x) ∂stdLaplace := by
    have hsplit : (fun x ↦ Real.sign x * deriv ψ x) =
        fun x ↦ 2 * (Real.sign x * deriv h x * (h x - h 0) * Real.exp (h x)) +
          Real.sign x * deriv h x * (h x - h 0) ^ 2 * Real.exp (h x) := by
      ext x; rw [(hψ_deriv x).deriv]; ring
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    calc J = ∫ x, Real.sign x * deriv ψ x ∂stdLaplace := by simpa [J, ψ, hψ0] using hibp_ψ
      _ = ∫ x, (2 * (Real.sign x * deriv h x * (h x - h 0) * Real.exp (h x)) +
            Real.sign x * deriv h x * (h x - h 0) ^ 2 * Real.exp (h x)) ∂stdLaplace := by
          rw [hsplit]
      _ = 2 * I +
            ∫ x, Real.sign x * deriv h x * (h x - h 0) ^ 2 * Real.exp (h x) ∂stdLaplace := by
          rw [integral_add (hI_int.const_mul 2) hrem_int, integral_const_mul]
  have hrem_le : ∫ x, Real.sign x * deriv h x * (h x - h 0) ^ 2 * Real.exp (h x) ∂stdLaplace ≤
      (1 / 2 : ℝ) * J := by
    rw [← integral_const_mul]
    refine integral_mono hrem_int (hJ_int.const_mul (1 / 2)) fun x ↦ ?_
    have hsg : Real.sign x * deriv h x ≤ 1 / 2 := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact (mul_le_mul (abs_real_sign_le_one x) (hgrad x) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    calc Real.sign x * deriv h x * (h x - h 0) ^ 2 * Real.exp (h x)
        = (Real.sign x * deriv h x) * ((h x - h 0) ^ 2 * Real.exp (h x)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((h x - h 0) ^ 2 * Real.exp (h x)) :=
          mul_le_mul_of_nonneg_right hsg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hJ_le : J ≤ 4 * I := by linarith
  let E : ℝ := ∫ x, deriv h x ^ 2 * Real.exp (h x) ∂stdLaplace
  have hE_nonneg : 0 ≤ E := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  let A : ℝ → ℝ := fun x ↦ deriv h x * Real.exp (h x / 2)
  let B : ℝ → ℝ := fun x ↦ Real.sign x * (h x - h 0) * Real.exp (h x / 2)
  have hexp_half_bdd : ∀ x, |Real.exp (h x / 2)| ≤ Real.exp (M / 2) := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right ((le_abs_self _).trans (hM x)) zero_le_two)
  have hA_memLp : MemLp A 2 stdLaplace :=
    MemLp.of_bound (hh'_cont.mul (hh_cont.div_const 2).rexp).aestronglyMeasurable
      (M₁ * Real.exp (M / 2)) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM₁ x) (hexp_half_bdd x) (abs_nonneg _) hM₁0)
  have hB_memLp : MemLp B 2 stdLaplace :=
    MemLp.of_bound ((measurable_real_sign.mul (hh_cont.sub continuous_const).measurable).mul
      (hh_cont.div_const 2).rexp.measurable).aestronglyMeasurable
      (1 * (2 * M) * Real.exp (M / 2)) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (abs_real_sign_le_one x) (hdiff_bdd x)
          (abs_nonneg _) zero_le_one) (hexp_half_bdd x) (abs_nonneg _) (by positivity))
  have hAB_eq : ∫ x, A x * B x ∂stdLaplace = I := integral_congr_ae (.of_forall fun x ↦ by
    dsimp [A, B]
    have hmul : (deriv h x * Real.exp (h x / 2)) *
        (Real.sign x * (h x - h 0) * Real.exp (h x / 2)) =
        Real.sign x * deriv h x * (h x - h 0) *
          (Real.exp (h x / 2) * Real.exp (h x / 2)) := by ring
    rw [hmul, Real.exp_half_mul_exp_half])
  have hA2_eq : ∫ x, A x ^ 2 ∂stdLaplace = E := integral_congr_ae (.of_forall fun x ↦ by
    dsimp [A]
    have hsq : (deriv h x * Real.exp (h x / 2)) ^ 2 =
        deriv h x ^ 2 * (Real.exp (h x / 2) * Real.exp (h x / 2)) := by ring
    rw [hsq, Real.exp_half_mul_exp_half])
  have hB2_le : ∫ x, B x ^ 2 ∂stdLaplace ≤ J := by
    refine integral_mono hB_memLp.integrable_sq hJ_int fun x ↦ ?_
    dsimp [B]
    have hsq : (Real.sign x * (h x - h 0) * Real.exp (h x / 2)) ^ 2 =
        Real.sign x ^ 2 * (h x - h 0) ^ 2 * (Real.exp (h x / 2) * Real.exp (h x / 2)) := by
      ring
    rw [hsq, Real.exp_half_mul_exp_half]
    calc Real.sign x ^ 2 * (h x - h 0) ^ 2 * Real.exp (h x)
        ≤ 1 * (h x - h 0) ^ 2 * Real.exp (h x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sq_real_sign_le_one x) (sq_nonneg _))
            (Real.exp_pos _).le
      _ = (h x - h 0) ^ 2 * Real.exp (h x) := by rw [one_mul]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA_memLp hB_memLp
  rw [hAB_eq, hA2_eq] at hcs
  have hI_sq : I ^ 2 ≤ 4 * E * I :=
    hcs.trans ((mul_le_mul_of_nonneg_left (hB2_le.trans hJ_le) hE_nonneg).trans_eq (by ring))
  have hI_le : I ≤ 4 * E := by
    rcases hI_nonneg.eq_or_lt with hI0 | hIpos
    · rw [← hI0]; positivity
    · exact le_of_mul_le_mul_right (by linarith [sq I] : I * I ≤ (4 * E) * I) hIpos
  exact hent_le_I.trans (by linarith)

end OneDimMLSI

/-! ### 3. Tensorized modified logarithmic Sobolev inequality on product Laplace space -/

section TensorMLSI

private lemma hasDerivAt_update_single {ι : Type*} [Finite ι] [DecidableEq ι]
    (x : ι → ℝ) (j : ι) (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Function.update x j y) (Pi.single j (1 : ℝ)) u := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  have hfun : (fun y : ℝ ↦ Function.update x j y) =
      fun y : ℝ ↦ Function.update x j 0 + y • Pi.single j (1 : ℝ) := by
    ext y k
    rcases eq_or_ne k j with hkj | hkj
    · rw [hkj]; simp
    · simp [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]
  rw [hfun]
  simpa using ((hasDerivAt_id u).smul_const (Pi.single j (1 : ℝ))).const_add
    (Function.update x j 0)

private lemma differentiable_update_slice {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F) (x : ι → ℝ) (j : ι) :
    Differentiable ℝ (fun y ↦ F (Function.update x j y)) := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  exact fun u ↦ (hF _).comp u (hasDerivAt_update_single x j u).differentiableAt

private lemma partialDeriv_update_eq {ι : Type*} [DecidableEq ι]
    (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (j : ι) (y : ℝ) :
    deriv (fun z ↦ F (Function.update x j z)) y =
      deriv (fun z ↦ F (Function.update (Function.update x j y) j z))
        ((Function.update x j y) j) := by
  have hidem : (fun z ↦ F (Function.update (Function.update x j y) j z)) =
      fun z ↦ F (Function.update x j z) := funext fun z ↦ by rw [Function.update_idem]
  rw [Function.update_self, hidem]

private lemma partialDeriv_eq_fderiv_single {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {x : ι → ℝ} (hF : DifferentiableAt ℝ F x) (j : ι) :
    deriv (fun y ↦ F (Function.update x j y)) (x j) = fderiv ℝ F x (Pi.single j (1 : ℝ)) := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  have hfx : HasFDerivAt F (fderiv ℝ F x) (Function.update x j (x j)) := by
    simpa using hF.hasFDerivAt
  exact (hfx.comp_hasDerivAt (x j) (hasDerivAt_update_single x j (x j))).deriv

private lemma contDiff_update_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (x : ι → ℝ) (j : ι) :
    ContDiff ℝ 1 (fun y ↦ F (Function.update x j y)) := by
  have hfun : (fun y : ℝ ↦ Function.update x j y) =
      fun y : ℝ ↦ Function.update x j 0 + y • Pi.single j (1 : ℝ) := by
    ext y k
    rcases eq_or_ne k j with hkj | hkj
    · rw [hkj]; simp
    · simp [Function.update_of_ne hkj, Pi.single_eq_of_ne hkj]
  change ContDiff ℝ 1 (F ∘ fun y : ℝ ↦ Function.update x j y)
  rw [hfun]
  exact hF.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).of_le
    (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))

private lemma continuous_partialDeriv_of_contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (j : ι) :
    Continuous (fun x ↦ deriv (fun y ↦ F (Function.update x j y)) (x j)) := by
  rw [show (fun x ↦ deriv (fun y ↦ F (Function.update x j y)) (x j)) =
    fun x ↦ fderiv ℝ F x (Pi.single j (1 : ℝ)) from
    funext fun x ↦ partialDeriv_eq_fderiv_single (hF.differentiable one_ne_zero x) j]
  exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **Tensorized modified logarithmic Sobolev inequality on product Laplace space**: for any
bounded $C^1$ function `F : (ι → ℝ) → ℝ` with coordinatewise partial derivatives bounded by `1 / 2`
in `ℓ^∞` and by `K` in squared `ℓ^2` norm,
`(Measure.pi fun _ ↦ laplaceMeasure 0 1).entropy (exp ∘ F) ≤ 4 * K * ∫ x, exp (F x) ∂μ_ι`. -/
theorem entropy_exp_pi_laplaceMeasure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {M M₁ K : ℝ}
    (hF : ContDiff ℝ 1 F) (hM : ∀ x, |F x| ≤ M)
    (hM₁ : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ M₁)
    (hgrad : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1 / 2)
    (hl2 : ∀ x, ∑ j : ι, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ K) :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1).entropy
        (fun x ↦ Real.exp (F x)) ≤
      4 * K * ∫ x, Real.exp (F x)
        ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) := by
  have hprob₁ : IsProbabilityMeasure stdLaplace := isProbabilityMeasure_stdLaplace
  let μι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ stdLaplace
  have hprobι : IsProbabilityMeasure μι := inferInstance
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hF_cont : Continuous F := hF.continuous
  have hexp_bdd : ∀ x, |Real.exp (F x)| ≤ Real.exp M := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hM x))
  have hg_int : Integrable (fun x ↦ Real.exp (F x)) μι :=
    integrable_of_continuous_abs_le hF_cont.rexp (Real.exp M) hexp_bdd
  have hglog_int : Integrable (fun x ↦ Real.exp (F x) * Real.log (Real.exp (F x))) μι := by
    simp_rw [Real.log_exp]
    exact integrable_of_continuous_abs_le (hF_cont.rexp.mul hF_cont) (Real.exp M * M) fun x ↦ by
      rw [abs_mul]; exact mul_le_mul (hexp_bdd x) (hM x) (abs_nonneg _) (Real.exp_pos _).le
  have hent_pi := TauCeti.entropy_pi_le_sum_integral (fun _ : ι ↦ stdLaplace)
    (ae_of_all _ fun x ↦ (Real.exp_pos (F x)).le) hg_int.aestronglyMeasurable hglog_int
  simp_rw [TauCeti.entropyAlong_def] at hent_pi
  let D : ι → (ι → ℝ) → ℝ := fun j x ↦ deriv (fun y ↦ F (Function.update x j y)) (x j)
  have hslice_le : ∀ (j : ι) (x : ι → ℝ),
      stdLaplace.entropy (fun y ↦ Real.exp (F (Function.update x j y))) ≤
        4 * ∫ y, D j (Function.update x j y) ^ 2 *
          Real.exp (F (Function.update x j y)) ∂stdLaplace := fun j x ↦ by
    have h1d := entropy_exp_le_four_integral_deriv_sq_exp_laplaceMeasure
      (contDiff_update_slice hF x j) (fun y ↦ hM (Function.update x j y))
      (fun y ↦ by rw [partialDeriv_update_eq]; exact hM₁ (Function.update x j y) j)
      (fun y ↦ by rw [partialDeriv_update_eq]; exact hgrad (Function.update x j y) j)
    refine h1d.trans_eq ?_
    congr 1
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [partialDeriv_update_eq])
  have hH_int : ∀ j : ι, Integrable (fun w ↦ D j w ^ 2 * Real.exp (F w)) μι := fun j ↦
    integrable_of_continuous_abs_le
      (((continuous_partialDeriv_of_contDiff hF j).pow 2).mul hF_cont.rexp)
      (M₁ ^ 2 * Real.exp M) fun w ↦ by
        dsimp only [D]; rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hM₁ w j) 2)
          (hexp_bdd w) (abs_nonneg _) (sq_nonneg _)
  have hcoord_int : ∀ j : ι,
      ∫ x, stdLaplace.entropy (fun y ↦ Real.exp (F (Function.update x j y))) ∂μι ≤
        4 * ∫ x, D j x ^ 2 * Real.exp (F x) ∂μι := fun j ↦ by
    have hL_int := (TauCeti.integrable_entropyAlong (fun _ : ι ↦ stdLaplace)
      hg_int.aestronglyMeasurable hglog_int j).congr
      (.of_forall fun x ↦ TauCeti.entropyAlong_def (fun _ : ι ↦ stdLaplace)
        (fun z ↦ Real.exp (F z)) j x)
    have hR_int : Integrable (fun x ↦ 4 * ∫ y, D j (Function.update x j y) ^ 2 *
        Real.exp (F (Function.update x j y)) ∂stdLaplace) μι :=
      ((TauCeti.measurePreserving_update_prod_pi
        (fun _ : ι ↦ stdLaplace) j).integrable_comp_of_integrable
        (hH_int j)).integral_prod_left.const_mul 4
    have hmono := integral_mono hL_int hR_int (hslice_le j)
    rw [integral_const_mul,
      TauCeti.integral_integral_update_pi (fun _ : ι ↦ stdLaplace) j (hH_int j)] at hmono
    exact hmono
  calc μι.entropy (fun x ↦ Real.exp (F x))
      ≤ ∑ j : ι, ∫ x, stdLaplace.entropy (fun y ↦ Real.exp (F (Function.update x j y))) ∂μι :=
        hent_pi
    _ ≤ ∑ j : ι, 4 * ∫ x, D j x ^ 2 * Real.exp (F x) ∂μι :=
        Finset.sum_le_sum fun j _ ↦ hcoord_int j
    _ = 4 * ∑ j : ι, ∫ x, D j x ^ 2 * Real.exp (F x) ∂μι := by rw [← Finset.mul_sum]
    _ = 4 * ∫ x, (∑ j : ι, D j x ^ 2) * Real.exp (F x) ∂μι := by
        congr 1
        rw [← integral_finsetSum _ fun j _ ↦ hH_int j]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Finset.sum_mul])
    _ ≤ 4 * ∫ x, K * Real.exp (F x) ∂μι := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine integral_mono
          ((integrable_finsetSum _ fun j _ ↦ hH_int j).congr
            (.of_forall fun x ↦ by dsimp only; rw [Finset.sum_mul]))
          (hg_int.const_mul K) fun x ↦ ?_
        exact mul_le_mul_of_nonneg_right (hl2 x) (Real.exp_pos _).le
    _ = 4 * K * ∫ x, Real.exp (F x) ∂μι := by rw [integral_const_mul, mul_assoc]

end TensorMLSI

/-! ### 4. Ledoux's two-level exponential concentration theorem -/

section TwoLevelConcentration

private def satBump (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private lemma contDiff_satBump : ContDiff ℝ (⊤ : ℕ∞) satBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma satBump_nonneg (u : ℝ) : 0 ≤ satBump u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBump_le_one (u : ℝ) : satBump u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private def smoothSat (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, satBump u

private lemma hasDerivAt_smoothSat (t : ℝ) : HasDerivAt smoothSat (satBump t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_satBump.continuous.intervalIntegrable 0 t)
    (contDiff_satBump.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBump.continuous.continuousAt

private lemma contDiff_smoothSat : ContDiff ℝ (⊤ : ℕ∞) smoothSat :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSat t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSat t).deriv] using contDiff_satBump⟩

private lemma smoothSat_odd (t : ℝ) : smoothSat (-t) = -smoothSat t := by
  simp only [smoothSat]
  have heven : ∀ u, satBump (-u) = satBump u := fun u ↦ by
    simp only [satBump, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
  have hcomp := intervalIntegral.integral_comp_neg (f := satBump) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, heven] at hcomp
  rw [hcomp, intervalIntegral.integral_symm]

private lemma smoothSat_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ smoothSat t :=
  intervalIntegral.integral_nonneg ht fun u _ ↦ satBump_nonneg u

private lemma smoothSat_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : smoothSat t ≤ t := by
  calc smoothSat t = ∫ u in (0 : ℝ)..t, satBump u := rfl
    _ ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) := intervalIntegral.integral_mono_on ht
        (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 0 t)
        intervalIntegrable_const fun u _ ↦ satBump_le_one u
    _ = t := by simp

private lemma abs_smoothSat_le_abs (t : ℝ) : |smoothSat t| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (smoothSat_nonneg_of_nonneg ht), abs_of_nonneg ht]
    exact smoothSat_le_self_of_nonneg ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [show smoothSat t = -smoothSat (-t) by rw [smoothSat_odd, neg_neg], abs_neg,
      abs_of_nonneg (smoothSat_nonneg_of_nonneg hnt), abs_of_nonpos ht]
    exact smoothSat_le_self_of_nonneg hnt

private lemma abs_smoothSat_le_two (t : ℝ) : |smoothSat t| ≤ 2 := by
  have hpos : ∀ s : ℝ, 0 ≤ s → smoothSat s ≤ 2 := fun s hs ↦ by
    rcases le_or_gt s 2 with hs2 | hs2
    · exact (smoothSat_le_self_of_nonneg hs).trans hs2
    · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 0 2)
        (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 2 s)).symm
      have hzero : ∫ u in (2 : ℝ)..s, satBump u = 0 := by
        rw [intervalIntegral.integral_of_le hs2.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          simp [satBump, Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
      calc smoothSat s = (∫ u in (0 : ℝ)..2, satBump u) + ∫ u in (2 : ℝ)..s, satBump u := hsplit
        _ = smoothSat 2 := by rw [hzero, add_zero]; rfl
        _ ≤ 2 := smoothSat_le_self_of_nonneg zero_le_two
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (smoothSat_nonneg_of_nonneg ht)]; exact hpos t ht
  · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    rw [show smoothSat t = -smoothSat (-t) by rw [smoothSat_odd, neg_neg], abs_neg,
      abs_of_nonneg (smoothSat_nonneg_of_nonneg hnt)]
    exact hpos (-t) hnt

private lemma smoothSat_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : smoothSat t = t := by
  have hpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : |s| ≤ 1) : smoothSat s = s := by
    rw [smoothSat, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro u hu
      rw [uIcc_of_le hs0] at hu
      have hu1 : u ≤ 1 := hu.2.trans (abs_le.mp hs1).2
      simp [satBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - u),
        Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 2 + u)]
  rcases le_total 0 t with ht0 | ht0
  · exact hpos ht0 ht
  · linarith [smoothSat_odd t, hpos (neg_nonneg.mpr ht0) (by simpa using ht)]

private def truncSat {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) : ℝ :=
  ((n : ℝ) + 1) * smoothSat (h x / ((n : ℝ) + 1))

private lemma contDiff_truncSat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hh : ContDiff ℝ 1 h) (n : ℕ) : ContDiff ℝ 1 (truncSat h n) :=
  contDiff_const.mul ((contDiff_smoothSat.of_le
    (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp (hh.div_const ((n : ℝ) + 1)))

private lemma abs_truncSat_le_mul {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) :
    |truncSat h n x| ≤ 2 * ((n : ℝ) + 1) := by
  dsimp [truncSat]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos hn_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_smoothSat_le_two _) hn_pos.le

private lemma abs_truncSat_le_abs {E : Type*} (h : E → ℝ) (n : ℕ) (x : E) :
    |truncSat h n x| ≤ |h x| := by
  dsimp [truncSat]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos hn_pos]
  calc ((n : ℝ) + 1) * |smoothSat (h x / ((n : ℝ) + 1))|
      ≤ ((n : ℝ) + 1) * |h x / ((n : ℝ) + 1)| :=
        mul_le_mul_of_nonneg_left (abs_smoothSat_le_abs _) hn_pos.le
    _ = |h x| := by rw [abs_div, abs_of_pos hn_pos, mul_div_cancel₀ _ hn_pos.ne']

private lemma tendsto_truncSat {E : Type*} (h : E → ℝ) (x : E) :
    Tendsto (fun n ↦ truncSat h n x) atTop (𝓝 (h x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|h x|⌉₊] with n hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have habs : |h x / ((n : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
    linarith [(Nat.le_ceil |h x|).trans (Nat.cast_le.mpr hn_ge)]
  dsimp [truncSat]
  rw [smoothSat_eq_self_of_abs_le_one habs, mul_div_cancel₀ _ hn_pos.ne']

private lemma hasDerivAt_truncSat_slice {ι : Type*} [Finite ι] [DecidableEq ι]
    {h : (ι → ℝ) → ℝ} (hh : Differentiable ℝ h) (n : ℕ) (x : ι → ℝ) (j : ι) :
    HasDerivAt (fun y ↦ truncSat h n (Function.update x j y))
      (satBump (h x / ((n : ℝ) + 1)) * deriv (fun y ↦ h (Function.update x j y)) (x j)) (x j) := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hu_deriv : HasDerivAt (fun y ↦ h (Function.update x j y))
      (deriv (fun y ↦ h (Function.update x j y)) (x j)) (x j) :=
    ((differentiable_update_slice hh x j) (x j)).hasDerivAt
  have hsat : HasDerivAt smoothSat (satBump (h x / ((n : ℝ) + 1)))
      (h (Function.update x j (x j)) / ((n : ℝ) + 1)) := by
    rw [Function.update_eq_self]; exact hasDerivAt_smoothSat _
  refine ((hsat.scomp (x j) (hu_deriv.div_const ((n : ℝ) + 1))).const_mul
    ((n : ℝ) + 1)).congr_deriv ?_
  simp only [smul_eq_mul]
  field_simp [hn_pos.ne']

private lemma measurable_partialDeriv_of_differentiable {ι : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F) (j : ι) :
    Measurable (fun x ↦ deriv (fun y ↦ F (Function.update x j y)) (x j)) := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  let approx : ℕ → (ι → ℝ) → ℝ := fun n x ↦
    ((n : ℝ) + 1) * (F (Function.update x j (x j + ((n : ℝ) + 1)⁻¹)) - F x)
  have happrox_meas : ∀ n : ℕ, Measurable (approx n) := fun n ↦
    (continuous_const.mul ((hF.continuous.comp (continuous_pi fun k ↦ by
      rcases eq_or_ne k j with hkj | hkj
      · have hc : Continuous (fun x : ι → ℝ ↦ x j + ((n : ℝ) + 1)⁻¹) :=
          (continuous_apply j).add continuous_const
        simpa [hkj] using hc
      · simpa [Function.update_of_ne hkj] using continuous_apply k)).sub hF.continuous)).measurable
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto (fun n : ℕ ↦ x j + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (x j)) := by
    simpa using tendsto_const_nhds.add h0
  have hslope := (hasDerivAt_iff_tendsto_slope.mp
    (differentiable_update_slice hF x j (x j)).hasDerivAt).comp <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (.of_forall fun n ↦ ne_of_gt (lt_add_of_pos_right (x j)
        (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))))
  refine hslope.congr fun n ↦ ?_
  simp only [Function.comp_def, slope_def_field, add_sub_cancel_left, approx]
  rw [Function.update_eq_self, div_eq_mul_inv, inv_inv, mul_comm]

private lemma abs_sub_le_sum_abs_of_differentiable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    (x z : ι → ℝ) :
    |F x - F z| ≤ ∑ j : ι, |x j - z j| := by
  have hcoord : ∀ (w : ι → ℝ) (j : ι) (u v : ℝ),
      |F (Function.update w j u) - F (Function.update w j v)| ≤ |u - v| := fun w j u v ↦ by
    have hg_deriv : ∀ y ∈ (Set.univ : Set ℝ),
        ‖deriv (fun s ↦ F (Function.update w j s)) y‖ ≤ (1 : ℝ) := fun y _ ↦ by
      rw [Real.norm_eq_abs, partialDeriv_update_eq]
      exact hinf (Function.update w j y) j
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ differentiable_update_slice hF w j y) hg_deriv
      convex_univ (mem_univ v) (mem_univ u)
  let mix : Finset ι → (ι → ℝ) := fun s k ↦ if k ∈ s then x k else z k
  have hmix : ∀ s : Finset ι, |F (mix s) - F z| ≤ ∑ j ∈ s, |x j - z j| := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have h0 : mix ∅ = z := by ext k; simp [mix]
        simp [h0]
    | @insert j s hj ih =>
        have h1 : mix (insert j s) = Function.update (mix s) j (x j) := by
          ext k; rcases eq_or_ne k j with hkj | hkj <;> simp [mix, hkj]
        have h2 : mix s = Function.update (mix s) j (z j) := by
          ext k; rcases eq_or_ne k j with hkj | hkj <;> simp [mix, hj, hkj]
        have hstep : |F (mix (insert j s)) - F (mix s)| ≤ |x j - z j| := by
          rw [h1, h2]
          simpa only [Function.update_idem] using
            hcoord (Function.update (mix s) j (z j)) j (x j) (z j)
        rw [Finset.sum_insert hj]
        calc |F (mix (insert j s)) - F z|
            = |(F (mix (insert j s)) - F (mix s)) + (F (mix s) - F z)| := by ring_nf
          _ ≤ |F (mix (insert j s)) - F (mix s)| + |F (mix s) - F z| := abs_add_le _ _
          _ ≤ |x j - z j| + ∑ i ∈ s, |x i - z i| := add_le_add hstep ih
  have huniv : mix Finset.univ = x := by ext k; simp [mix]
  simpa [huniv] using hmix Finset.univ

private lemma abs_sub_le_card_mul_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    (x z : ι → ℝ) :
    |F x - F z| ≤ (Fintype.card ι : ℝ) * ‖x - z‖ := by
  calc |F x - F z|
      ≤ ∑ j : ι, |x j - z j| := abs_sub_le_sum_abs_of_differentiable hF hinf x z
    _ ≤ ∑ _j : ι, ‖x - z‖ := Finset.sum_le_sum fun j _ ↦ by
        simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - z) j
    _ = (Fintype.card ι : ℝ) * ‖x - z‖ := by simp

private lemma integrable_of_differentiable_partialDeriv_bdd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1) :
    Integrable F (Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) := by
  have hprob₁ : IsProbabilityMeasure stdLaplace := isProbabilityMeasure_stdLaplace
  let μι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ stdLaplace
  have habs₁ : Integrable (fun y : ℝ ↦ |y|) stdLaplace := by
    simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 1
  have hdom : Integrable (fun x : ι → ℝ ↦ |F 0| + ∑ j : ι, |x j|) μι :=
    (integrable_const |F 0|).add (integrable_finsetSum _ fun j _ ↦
      (measurePreserving_eval (fun _ : ι ↦ stdLaplace) j).integrable_comp_of_integrable habs₁)
  refine hdom.mono' hF.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h0 := abs_sub_le_sum_abs_of_differentiable hF hinf x 0
  simp only [Pi.zero_apply, sub_zero] at h0
  calc |F x| = |(F x - F 0) + F 0| := by ring_nf
    _ ≤ |F x - F 0| + |F 0| := abs_add_le _ _
    _ ≤ |F 0| + ∑ j : ι, |x j| := by linarith

private def mollifyBump {E : Type*} [NormedAddCommGroup E]
    (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : E) :=
  ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩

private def mollifyFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) (F : E → ℝ) (δ : ℝ) (hδ : 0 < δ) : E → ℝ :=
  (mollifyBump δ hδ).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F

private lemma contDiff_mollifyFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {F : E → ℝ} (hF : Continuous F) (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ 1 (mollifyFn μ F δ hδ) := by
  have hcs : ContDiff ℝ (⊤ : ℕ∞) (mollifyFn μ F δ hδ) :=
    (mollifyBump δ hδ).hasCompactSupport_normed.contDiff_convolution_left _
      ((mollifyBump δ hδ).contDiff_normed (n := (⊤ : ℕ∞))) hF.locallyIntegrable
  exact hcs.of_le (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))

private lemma dist_mollifyFn_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {F : E → ℝ} {L : ℝ} (hF : Continuous F)
    (hLip : ∀ x y, |F x - F y| ≤ L * ‖x - y‖) (hL : 0 ≤ L) (δ : ℝ) (hδ : 0 < δ) (x : E) :
    |mollifyFn μ F δ hδ x - F x| ≤ L * δ := by
  dsimp [mollifyFn]
  rw [← Real.dist_eq]
  refine (mollifyBump δ hδ).dist_normed_convolution_le (μ := μ)
    hF.aestronglyMeasurable fun y hy ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [Real.dist_eq]
  exact (hLip y x).trans (mul_le_mul_of_nonneg_left hy.le hL)

private lemma partialDeriv_mollifyFn_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → ℝ)) [μ.IsAddHaarMeasure]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (x : ι → ℝ) (j : ι) :
    Integrable (fun y ↦ (mollifyBump δ hδ).normed μ y *
        deriv (fun z ↦ F (Function.update (x - y) j z)) ((x - y) j)) μ ∧
      deriv (fun u ↦ mollifyFn μ F δ hδ (Function.update x j u)) (x j) =
        ∫ y, (mollifyBump δ hδ).normed μ y *
          deriv (fun z ↦ F (Function.update (x - y) j z)) ((x - y) j) ∂μ := by
  let φ : (ι → ℝ) → ℝ := (mollifyBump δ hδ).normed μ
  have hφ_nonneg : ∀ y, 0 ≤ φ y := (mollifyBump δ hδ).nonneg_normed
  have hφ_int : Integrable φ μ := (mollifyBump δ hδ).integrable_normed
  have hφ_cont : Continuous φ := (mollifyBump δ hδ).continuous_normed
  let D : (ι → ℝ) → ℝ := fun w ↦ deriv (fun z ↦ F (Function.update w j z)) (w j)
  have hD_meas : Measurable D := measurable_partialDeriv_of_differentiable hF j
  let G : ℝ → (ι → ℝ) → ℝ := fun u y ↦ φ y * F (Function.update x j u - y)
  let G' : ℝ → (ι → ℝ) → ℝ := fun u y ↦ φ y * D (Function.update x j u - y)
  have hG_meas : ∀ᶠ u in 𝓝 (x j), AEStronglyMeasurable (G u) μ := .of_forall fun u ↦
    (hφ_cont.mul (hF.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hG_int : Integrable (G (x j)) μ :=
    (hφ_cont.mul (hF.continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (mollifyBump δ hδ).hasCompactSupport_normed.mul_right
  have hG'_meas : AEStronglyMeasurable (G' (x j)) μ :=
    (hφ_cont.measurable.mul
      (hD_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂μ, ∀ u ∈ (Set.univ : Set ℝ), ‖G' u y‖ ≤ φ y :=
    .of_forall fun y u _ ↦ by
      change ‖φ y * D (Function.update x j u - y)‖ ≤ φ y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg y)]
      exact mul_le_of_le_one_right (hφ_nonneg y) (hinf (Function.update x j u - y) j)
  have h_diff : ∀ᵐ y ∂μ, ∀ u ∈ (Set.univ : Set ℝ), HasDerivAt (G · y) (G' u y) u := by
    refine .of_forall fun y u _ ↦ ?_
    let w : ι → ℝ := Function.update x j u - y
    have hγ_deriv : HasDerivAt (fun r : ℝ ↦ Function.update x j r - y) (Pi.single j (1 : ℝ)) u :=
      (hasDerivAt_update_single x j u).sub_const y
    have hF_deriv : HasDerivAt (fun r ↦ F (Function.update x j r - y)) (D w) u := by
      have hfw : HasFDerivAt F (fderiv ℝ F w) (Function.update x j u - y) := (hF w).hasFDerivAt
      have hcomp := hfw.comp_hasDerivAt u hγ_deriv
      rwa [← partialDeriv_eq_fderiv_single (hF w) j] at hcomp
    exact hF_deriv.const_mul (φ y)
  obtain ⟨hInt, hDeriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    univ_mem hG_meas hG_int hG'_meas h_bound hφ_int h_diff
  have hInt' : Integrable (fun y ↦ φ y * D (x - y)) μ := by
    simpa [G', Function.update_self] using hInt
  have hconv : (fun u ↦ mollifyFn μ F δ hδ (Function.update x j u)) = fun u ↦ ∫ y, G u y ∂μ := by
    ext u; simp only [mollifyFn, φ, G]; rfl
  refine ⟨hInt', ?_⟩
  rw [hconv, hDeriv.deriv]
  change ∫ y, φ y * D (Function.update x j (x j) - y) ∂μ = ∫ y, φ y * D (x - y) ∂μ
  rw [Function.update_eq_self]

private lemma abs_partialDeriv_mollifyFn_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → ℝ)) [μ.IsAddHaarMeasure]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (x : ι → ℝ) (j : ι) :
    |deriv (fun u ↦ mollifyFn μ F δ hδ (Function.update x j u)) (x j)| ≤ 1 := by
  obtain ⟨hInt, hEq⟩ := partialDeriv_mollifyFn_eq μ hF hinf δ hδ x j
  rw [hEq, ← Real.norm_eq_abs]
  let φ : (ι → ℝ) → ℝ := (mollifyBump δ hδ).normed μ
  calc ‖∫ y, φ y * deriv (fun z ↦ F (Function.update (x - y) j z)) ((x - y) j) ∂μ‖
      ≤ ∫ y, ‖φ y * deriv (fun z ↦ F (Function.update (x - y) j z)) ((x - y) j)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, φ y ∂μ := by
        refine integral_mono hInt.norm (mollifyBump δ hδ).integrable_normed fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((mollifyBump δ hδ).nonneg_normed y)]
        exact mul_le_of_le_one_right ((mollifyBump δ hδ).nonneg_normed y) (hinf _ j)
    _ = 1 := (mollifyBump δ hδ).integral_normed

private lemma sum_sq_partialDeriv_mollifyFn_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → ℝ)) [μ.IsAddHaarMeasure]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    {a : ℝ} (hl2 : ∀ x, ∑ j : ι, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2)
    (δ : ℝ) (hδ : 0 < δ) (x : ι → ℝ) :
    ∑ j : ι, deriv (fun u ↦ mollifyFn μ F δ hδ (Function.update x j u)) (x j) ^ 2 ≤ a ^ 2 := by
  let φ : (ι → ℝ) → ℝ := (mollifyBump δ hδ).normed μ
  have hφ_nonneg : ∀ y, 0 ≤ φ y := (mollifyBump δ hδ).nonneg_normed
  have hφ_int : Integrable φ μ := (mollifyBump δ hδ).integrable_normed
  have hφ_cont : Continuous φ := (mollifyBump δ hδ).continuous_normed
  let D : ι → (ι → ℝ) → ℝ := fun j w ↦ deriv (fun z ↦ F (Function.update w j z)) (w j)
  have hD_meas : ∀ j : ι, Measurable (D j) := fun j ↦
    measurable_partialDeriv_of_differentiable hF j
  have hsq_int : ∀ j : ι, Integrable (fun y ↦ φ y * D j (x - y) ^ 2) μ := fun j ↦ by
    refine hφ_int.mono' (hφ_cont.measurable.mul
      (((hD_meas j).comp (measurable_const.sub measurable_id)).pow_const 2)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg y), abs_pow]
    exact mul_le_of_le_one_right (hφ_nonneg y) (pow_le_one₀ (abs_nonneg _) (hinf (x - y) j))
  have hcoord_sq : ∀ j : ι,
      deriv (fun u ↦ mollifyFn μ F δ hδ (Function.update x j u)) (x j) ^ 2 ≤
        ∫ y, φ y * D j (x - y) ^ 2 ∂μ := fun j ↦ by
    rw [(partialDeriv_mollifyFn_eq μ hF hinf δ hδ x j).2]
    let f : (ι → ℝ) → ℝ := fun y ↦ Real.sqrt (φ y)
    let g : (ι → ℝ) → ℝ := fun y ↦ Real.sqrt (φ y) * D j (x - y)
    have hf_memLp : MemLp f 2 μ :=
      (memLp_two_iff_integrable_sq hφ_cont.sqrt.aestronglyMeasurable).mpr <| by
        simpa [f, Real.sq_sqrt (hφ_nonneg _)] using hφ_int
    have hg_memLp : MemLp g 2 μ :=
      (memLp_two_iff_integrable_sq (hφ_cont.sqrt.measurable.mul
        ((hD_meas j).comp (measurable_const.sub measurable_id))).aestronglyMeasurable).mpr <| by
        simpa [g, mul_pow, Real.sq_sqrt (hφ_nonneg _)] using hsq_int j
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_memLp hg_memLp
    have hfg : (fun y ↦ f y * g y) = fun y ↦ φ y * D j (x - y) := by
      ext y; dsimp [f, g]; rw [← mul_assoc, Real.mul_self_sqrt (hφ_nonneg y)]
    have hf2 : ∫ y, f y ^ 2 ∂μ = 1 := by
      simp_rw [f, Real.sq_sqrt (hφ_nonneg _)]; exact (mollifyBump δ hδ).integral_normed
    have hg2 : (fun y ↦ g y ^ 2) = fun y ↦ φ y * D j (x - y) ^ 2 := by
      ext y; dsimp [g]; rw [mul_pow, Real.sq_sqrt (hφ_nonneg y)]
    rw [hfg, hf2, one_mul, hg2] at hcs
    exact hcs
  calc ∑ j : ι, deriv (fun u ↦ mollifyFn μ F δ hδ (Function.update x j u)) (x j) ^ 2
      ≤ ∑ j : ι, ∫ y, φ y * D j (x - y) ^ 2 ∂μ := Finset.sum_le_sum fun j _ ↦ hcoord_sq j
    _ = ∫ y, ∑ j : ι, φ y * D j (x - y) ^ 2 ∂μ :=
        (integral_finsetSum _ fun j _ ↦ hsq_int j).symm
    _ = ∫ y, φ y * ∑ j : ι, D j (x - y) ^ 2 ∂μ :=
        integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [Finset.mul_sum])
    _ ≤ ∫ y, φ y * a ^ 2 ∂μ :=
        integral_mono
          ((integrable_finsetSum _ fun j _ ↦ hsq_int j).congr
            (.of_forall fun y ↦ by dsimp only; rw [Finset.mul_sum]))
          (hφ_int.mul_const (a ^ 2)) fun y ↦
          mul_le_mul_of_nonneg_left (hl2 (x - y)) (hφ_nonneg y)
    _ = a ^ 2 := by rw [integral_mul_const, (mollifyBump δ hδ).integral_normed, one_mul]

private lemma herbst_bounded_pi_laplace_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : (ι → ℝ) → ℝ} {M M₁ : ℝ} {a : ℝ≥0}
    (hG : ContDiff ℝ 1 G) (hM : ∀ x, |G x| ≤ M)
    (hM₁ : ∀ x j, |deriv (fun y ↦ G (Function.update x j y)) (x j)| ≤ M₁)
    (hinf : ∀ x j, |deriv (fun y ↦ G (Function.update x j y)) (x j)| ≤ 1)
    (hl2 : ∀ x, ∑ j : ι, deriv (fun y ↦ G (Function.update x j y)) (x j) ^ 2 ≤ (a : ℝ) ^ 2)
    {t : ℝ} (ht_pos : 0 < t) (ht_hi : t ≤ 1 / 2) :
    ∫ x, Real.exp (t * G x)
        ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) ≤
      Real.exp (t * (∫ x, G x
          ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1)) +
        4 * (a : ℝ) ^ 2 * t ^ 2) := by
  have hprob₁ : IsProbabilityMeasure stdLaplace := isProbabilityMeasure_stdLaplace
  let μι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ stdLaplace
  have hprobι : IsProbabilityMeasure μι := inferInstance
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hGm : Measurable G := hG.continuous.measurable
  let Z : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (s * G x) ∂μι
  have hZ_int : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * G x)) μι := fun s ↦
    integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hGm.aemeasurable
      (.of_forall fun x ↦ abs_le.mp (hM x))
  have hZ_pos : ∀ s : ℝ, 0 < Z s := fun s ↦ integral_exp_pos (hZ_int s)
  have hlogZ_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.log (Z u))
      ((∫ x, G x * Real.exp (s * G x) ∂μι) / Z s) s :=
    fun s ↦ (hasDerivAt_mgf (by simp [integrableExpSet, hZ_int])).log (hZ_pos s).ne'
  let H : ℝ → ℝ := fun s ↦ Real.log (Z s) / s
  have hH_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt H
      (((∫ x, G x * Real.exp (s * G x) ∂μι) / Z s * s - Real.log (Z s) * 1) / s ^ 2) s :=
    fun hs ↦ (hlogZ_deriv _).div (hasDerivAt_id _) hs.ne'
  have hH_deriv_le : ∀ {s : ℝ}, 0 < s → s ≤ 1 / 2 → deriv H s ≤ 4 * (a : ℝ) ^ 2 := by
    intro s hs0 hs_half
    have hs_upd : ∀ (x : ι → ℝ) (j : ι),
        deriv (fun y ↦ s * G (Function.update x j y)) (x j) =
          s * deriv (fun y ↦ G (Function.update x j y)) (x j) := fun x j ↦
      deriv_const_mul s ((contDiff_update_slice hG x j).differentiable one_ne_zero (x j))
    have hmlsi := entropy_exp_pi_laplaceMeasure_le
      (M := s * M) (M₁ := s * M₁) (K := (a : ℝ) ^ 2 * s ^ 2)
      (contDiff_const.mul hG)
      (fun x ↦ by rw [abs_mul, abs_of_pos hs0]; exact mul_le_mul_of_nonneg_left (hM x) hs0.le)
      (fun x j ↦ by
        rw [hs_upd, abs_mul, abs_of_pos hs0]; exact mul_le_mul_of_nonneg_left (hM₁ x j) hs0.le)
      (fun x j ↦ by
        rw [hs_upd, abs_mul, abs_of_pos hs0]
        exact (mul_le_mul hs_half (hinf x j) (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
      (fun x ↦ by
        simp_rw [hs_upd, mul_pow, ← Finset.mul_sum]
        rw [mul_comm ((a : ℝ) ^ 2) (s ^ 2)]
        exact mul_le_mul_of_nonneg_left (hl2 x) (sq_nonneg s))
    rw [Measure.entropy_def] at hmlsi
    simp_rw [show ∀ x, Real.exp (s * G x) * Real.log (Real.exp (s * G x)) =
        s * (G x * Real.exp (s * G x)) from fun x ↦ by rw [Real.log_exp]; ring] at hmlsi
    rw [integral_const_mul] at hmlsi
    rw [(hH_deriv hs0).deriv, div_le_iff₀ (sq_pos_of_pos hs0)]
    set I : ℝ := ∫ x, G x * Real.exp (s * G x) ∂μι
    have hZs_ne : Z s ≠ 0 := (hZ_pos s).ne'
    have hnum : I / Z s * s - Real.log (Z s) * 1 = (s * I - Z s * Real.log (Z s)) / Z s := by
      field_simp
    rw [hnum, div_le_iff₀ (hZ_pos s)]
    linarith
  let Φ : ℝ → ℝ := fun s ↦ 4 * (a : ℝ) ^ 2 * s - H s
  have hΦ_diff : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), DifferentiableAt ℝ Φ s := fun s hs ↦
    (differentiableAt_id.const_mul _).sub (hH_deriv hs.1).differentiableAt
  have hΦ_mono : MonotoneOn Φ (Ioc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2))
      (fun s hs ↦ (hΦ_diff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΦ_diff s (interior_subset hs)).differentiableWithinAt) (fun s hs ↦ ?_)
    rw [interior_Ioc] at hs
    have hd : HasDerivAt Φ (4 * (a : ℝ) ^ 2 - deriv H s) s :=
      (by simpa using (hasDerivAt_id s).const_mul (4 * (a : ℝ) ^ 2) :
        HasDerivAt (fun u : ℝ ↦ 4 * (a : ℝ) ^ 2 * u) (4 * (a : ℝ) ^ 2) s).sub
        (hH_deriv hs.1).differentiableAt.hasDerivAt
    rw [hd.deriv]
    linarith [hH_deriv_le hs.1 hs.2.le]
  have hZ0 : Z 0 = 1 := by simp [Z]
  have hderiv0 : HasDerivAt (fun u ↦ Real.log (Z u)) (∫ x, G x ∂μι) 0 := by
    simpa [hZ0] using hlogZ_deriv 0
  have hH_tend : Tendsto H (𝓝[>] 0) (𝓝 (∫ x, G x ∂μι)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hderiv0).mono_left
      (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) fun _ hu ↦ ne_of_gt hu)).congr
      fun u ↦ by simp [slope_def_field, hZ0, H]
  have hΦ_tend : Tendsto Φ (𝓝[>] 0) (𝓝 (-(∫ x, G x ∂μι))) := by
    have h1 : Tendsto (fun s : ℝ ↦ 4 * (a : ℝ) ^ 2 * s) (𝓝[>] 0)
        (𝓝 (4 * (a : ℝ) ^ 2 * 0)) :=
      (continuous_const.mul continuous_id').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h1
    simpa [Φ] using h1.sub hH_tend
  have hle : -(∫ x, G x ∂μι) ≤ Φ t := le_of_tendsto hΦ_tend <| by
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
    exact hΦ_mono ⟨hε.1, hε.2.le.trans ht_hi⟩ ⟨ht_pos, ht_hi⟩ hε.2.le
  dsimp only [Φ, H] at hle
  have hlog_le : Real.log (Z t) ≤ t * (∫ x, G x ∂μι) + 4 * (a : ℝ) ^ 2 * t ^ 2 := by
    have hdiv : Real.log (Z t) / t ≤ (∫ x, G x ∂μι) + 4 * (a : ℝ) ^ 2 * t := by linarith
    rw [div_le_iff₀ ht_pos] at hdiv
    linarith
  change Z t ≤ Real.exp (t * (∫ x, G x ∂μι) + 4 * (a : ℝ) ^ 2 * t ^ 2)
  rw [← Real.exp_log (hZ_pos t)]
  exact Real.exp_le_exp.mpr hlog_le

private lemma herbst_bounded_pi_laplace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : (ι → ℝ) → ℝ} {M M₁ : ℝ} {a : ℝ≥0}
    (hG : ContDiff ℝ 1 G) (hM : ∀ x, |G x| ≤ M)
    (hM₁ : ∀ x j, |deriv (fun y ↦ G (Function.update x j y)) (x j)| ≤ M₁)
    (hinf : ∀ x j, |deriv (fun y ↦ G (Function.update x j y)) (x j)| ≤ 1)
    (hl2 : ∀ x, ∑ j : ι, deriv (fun y ↦ G (Function.update x j y)) (x j) ^ 2 ≤ (a : ℝ) ^ 2)
    {t : ℝ} (ht_lo : -1 / 2 ≤ t) (ht_hi : t ≤ 1 / 2) :
    ∫ x, Real.exp (t * G x)
        ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) ≤
      Real.exp (t * (∫ x, G x
          ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1)) +
        4 * (a : ℝ) ^ 2 * t ^ 2) := by
  have hprob₁ : IsProbabilityMeasure stdLaplace := isProbabilityMeasure_stdLaplace
  let μι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ stdLaplace
  have hprobι : IsProbabilityMeasure μι := inferInstance
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hneg_d : ∀ x j, deriv (fun y ↦ -G (Function.update x j y)) (x j) =
        -deriv (fun y ↦ G (Function.update x j y)) (x j) := fun x j ↦ deriv.neg
    have hneg := herbst_bounded_pi_laplace_pos (G := fun x ↦ -G x) (M := M) (M₁ := M₁) (a := a)
      hG.neg (fun x ↦ by simpa using hM x) (fun x j ↦ by simp [hneg_d, hM₁ x j])
      (fun x j ↦ by simp [hneg_d, hinf x j]) (fun x ↦ by simp [hneg_d, hl2 x])
      (neg_pos.mpr ht_neg) (by linarith)
    have hL : ∫ x, Real.exp ((-t) * (-G x)) ∂μι = ∫ x, Real.exp (t * G x) ∂μι :=
      integral_congr_ae (.of_forall fun x ↦ by ring_nf)
    have hR : (-t) * (∫ x, -G x ∂μι) + 4 * (a : ℝ) ^ 2 * (-t) ^ 2 =
        t * (∫ x, G x ∂μι) + 4 * (a : ℝ) ^ 2 * t ^ 2 := by rw [integral_neg]; ring
    rw [hL, hR] at hneg
    exact hneg
  · simp [μι]
  · exact herbst_bounded_pi_laplace_pos hG hM hM₁ hinf hl2 ht_pos ht_hi

private lemma integrable_and_integral_exp_mul_le_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {gseq : ℕ → Ω → ℝ} {g : Ω → ℝ} {bseq : ℕ → ℝ} {B t : ℝ}
    (hg : Measurable g) (hgseq : ∀ n, Measurable (gseq n))
    (htend : ∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x)))
    (hb : Tendsto bseq atTop (𝓝 B))
    (hint : ∀ n, Integrable (fun x ↦ Real.exp (t * gseq n x)) μ)
    (hle : ∀ n, ∫ x, Real.exp (t * gseq n x) ∂μ ≤ Real.exp (bseq n)) :
    Integrable (fun x ↦ Real.exp (t * g x)) μ ∧
      ∫ x, Real.exp (t * g x) ∂μ ≤ Real.exp B := by
  have hlim (x : Ω) : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (t * gseq n x))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (t * g x)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (htend x)))
  have hlimB : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (bseq n))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp B))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.tendsto _ |>.comp hb)
  have hbound : ∫⁻ x, ENNReal.ofReal (Real.exp (t * g x)) ∂μ ≤ ENNReal.ofReal (Real.exp B) := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (t * g x)) ∂μ
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (Real.exp (t * gseq n x))) atTop ∂μ :=
          lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (t * gseq n x)) ∂μ) atTop :=
          lintegral_liminf_le (f := fun n x ↦ ENNReal.ofReal (Real.exp (t * gseq n x)))
            fun n ↦ ENNReal.measurable_ofReal.comp ((hgseq n).const_mul t).exp
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (Real.exp (bseq n))) atTop := by
          refine liminf_le_liminf (.of_forall fun n ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hint n)
            (.of_forall fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal (Real.exp B) := hlimB.liminf_eq
  have hint_g : Integrable (fun x ↦ Real.exp (t * g x)) μ :=
    (integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp (hg.const_mul t).exp).aemeasurable
      (hbound.trans_lt ENNReal.ofReal_lt_top).ne).congr
      (.of_forall fun x ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)
  refine ⟨hint_g, (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact hbound

private lemma integrable_and_integral_exp_mul_pi_laplaceMeasure_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hmean : ∫ x, F x ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) = 0)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    {a : ℝ} (hl2 : ∀ x, ∑ j : ι, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2)
    (ha : 0 ≤ a) {t : ℝ} (ht_lo : -1 / 2 ≤ t) (ht_hi : t ≤ 1 / 2) :
    Integrable (fun x ↦ Real.exp (t * F x))
        (Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) ∧
      ∫ x, Real.exp (t * F x) ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) ≤
        Real.exp (4 * a ^ 2 * t ^ 2) := by
  let aNN : ℝ≥0 := ⟨a, ha⟩
  have hprob₁ : IsProbabilityMeasure stdLaplace := isProbabilityMeasure_stdLaplace
  let μι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ stdLaplace
  have hprobι : IsProbabilityMeasure μι := inferInstance
  have hF_int : Integrable F μι := integrable_of_differentiable_partialDeriv_bdd hF hinf
  let μH : Measure (ι → ℝ) := Measure.addHaar
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by positivity
  let Fseq : ℕ → (ι → ℝ) → ℝ := fun k ↦ mollifyFn μH F (δ k) (hδ_pos k)
  have hFseq_c1 : ∀ k : ℕ, ContDiff ℝ 1 (Fseq k) :=
    fun k ↦ contDiff_mollifyFn μH hF.continuous (δ k) (hδ_pos k)
  have hFseq_diff : ∀ k : ℕ, Differentiable ℝ (Fseq k) :=
    fun k ↦ (hFseq_c1 k).differentiable one_ne_zero
  have hFseq_dist : ∀ k : ℕ, ∀ x, |Fseq k x - F x| ≤ (Fintype.card ι : ℝ) * δ k := fun k x ↦
    dist_mollifyFn_le μH hF.continuous (abs_sub_le_card_mul_norm hF hinf)
      (Nat.cast_nonneg _) (δ k) (hδ_pos k) x
  have hFseq_int : ∀ k : ℕ, Integrable (Fseq k) μι := fun k ↦
    (hF_int.abs.add (integrable_const ((Fintype.card ι : ℝ) * δ k))).mono'
      (hFseq_c1 k).continuous.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        calc |Fseq k x| = |(Fseq k x - F x) + F x| := by ring_nf
          _ ≤ |Fseq k x - F x| + |F x| := abs_add_le _ _
          _ ≤ |F x| + (Fintype.card ι : ℝ) * δ k := by linarith [hFseq_dist k x])
  have hFseq_step : ∀ k : ℕ,
      Integrable (fun x ↦ Real.exp (t * Fseq k x)) μι ∧
        ∫ x, Real.exp (t * Fseq k x) ∂μι ≤
          Real.exp (t * (∫ x, Fseq k x ∂μι) + 4 * (aNN : ℝ) ^ 2 * t ^ 2) := by
    intro k
    let G : ℕ → (ι → ℝ) → ℝ := fun n ↦ truncSat (Fseq k) n
    have hG_c1 : ∀ n : ℕ, ContDiff ℝ 1 (G n) := fun n ↦ contDiff_truncSat (hFseq_c1 k) n
    have hG_bdd : ∀ n : ℕ, ∀ x, |G n x| ≤ 2 * ((n : ℝ) + 1) :=
      fun n x ↦ abs_truncSat_le_mul (Fseq k) n x
    have hG_deriv : ∀ n : ℕ, ∀ x j,
        deriv (fun y ↦ G n (Function.update x j y)) (x j) =
          satBump (Fseq k x / ((n : ℝ) + 1)) *
            deriv (fun y ↦ Fseq k (Function.update x j y)) (x j) :=
      fun n x j ↦ (hasDerivAt_truncSat_slice (hFseq_diff k) n x j).deriv
    have hG_inf : ∀ n : ℕ, ∀ x j,
        |deriv (fun y ↦ G n (Function.update x j y)) (x j)| ≤ 1 := fun n x j ↦ by
      rw [hG_deriv n x j, abs_mul, abs_of_nonneg (satBump_nonneg _)]
      exact (mul_le_mul (satBump_le_one _)
        (abs_partialDeriv_mollifyFn_le μH hF hinf (δ k) (hδ_pos k) x j)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hG_l2 : ∀ n : ℕ, ∀ x,
        ∑ j : ι, deriv (fun y ↦ G n (Function.update x j y)) (x j) ^ 2 ≤ (aNN : ℝ) ^ 2 := by
      intro n x
      simp_rw [hG_deriv n x, mul_pow, ← Finset.mul_sum]
      calc satBump (Fseq k x / ((n : ℝ) + 1)) ^ 2 *
            ∑ j : ι, deriv (fun y ↦ Fseq k (Function.update x j y)) (x j) ^ 2
          ≤ 1 * (aNN : ℝ) ^ 2 := mul_le_mul
            (pow_le_one₀ (satBump_nonneg _) (satBump_le_one _))
            (sum_sq_partialDeriv_mollifyFn_le μH hF hinf hl2 (δ k) (hδ_pos k) x)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
        _ = (aNN : ℝ) ^ 2 := one_mul _
    have hG_int_tend : Tendsto (fun n ↦ ∫ x, G n x ∂μι) atTop (𝓝 (∫ x, Fseq k x ∂μι)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ ‖Fseq k x‖)
        (fun n ↦ (hG_c1 n).continuous.aestronglyMeasurable) (hFseq_int k).norm
        (fun n ↦ .of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using abs_truncSat_le_abs (Fseq k) n x)
        (.of_forall (tendsto_truncSat (Fseq k)))
    refine integrable_and_integral_exp_mul_le_of_tendsto
      (hFseq_c1 k).continuous.measurable (fun n ↦ (hG_c1 n).continuous.measurable)
      (tendsto_truncSat (Fseq k))
      ((tendsto_const_nhds.mul hG_int_tend).add tendsto_const_nhds)
      (fun n ↦ integrable_exp_mul_of_mem_Icc
        (a := -(2 * ((n : ℝ) + 1))) (b := 2 * ((n : ℝ) + 1))
        (hG_c1 n).continuous.measurable.aemeasurable
        (.of_forall fun x ↦ abs_le.mp (hG_bdd n x)))
      (fun n ↦ herbst_bounded_pi_laplace (hG_c1 n) (hG_bdd n) (hG_inf n) (hG_inf n) (hG_l2 n)
        ht_lo ht_hi)
  have hdom_zero : Tendsto (fun k : ℕ ↦ (Fintype.card ι : ℝ) * δ k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv : Tendsto δ atTop (𝓝 0) := by simpa [δ] using h1
    simpa using hinv.const_mul (Fintype.card ι : ℝ)
  have hFseq_mean_tend : Tendsto (fun k ↦ ∫ x, Fseq k x ∂μι) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) hdom_zero
    have hsub : (∫ x, Fseq k x ∂μι) = ∫ x, (Fseq k x - F x) ∂μι := by
      rw [← sub_zero (∫ x, Fseq k x ∂μι), ← hmean, ← integral_sub (hFseq_int k) hF_int]
    rw [hsub]
    calc ‖∫ x, (Fseq k x - F x) ∂μι‖
        ≤ ∫ x, ‖Fseq k x - F x‖ ∂μι := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (Fintype.card ι : ℝ) * δ k ∂μι :=
          integral_mono (hFseq_int k |>.sub hF_int).norm (integrable_const _)
            fun x ↦ by simpa [Real.norm_eq_abs] using hFseq_dist k x
      _ = (Fintype.card ι : ℝ) * δ k := by simp
  have hb_tend : Tendsto (fun k ↦ t * (∫ x, Fseq k x ∂μι) + 4 * (aNN : ℝ) ^ 2 * t ^ 2)
      atTop (𝓝 (4 * a ^ 2 * t ^ 2)) := by
    have hlim : t * (0 : ℝ) + 4 * (aNN : ℝ) ^ 2 * t ^ 2 = 4 * a ^ 2 * t ^ 2 := by
      simp only [aNN, mul_zero, zero_add]; rfl
    rw [← hlim]
    exact (tendsto_const_nhds.mul hFseq_mean_tend).add tendsto_const_nhds
  exact integrable_and_integral_exp_mul_le_of_tendsto hF.continuous.measurable
    (fun k ↦ (hFseq_c1 k).continuous.measurable)
    (fun x ↦ tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm
      (fun k ↦ by rw [Real.norm_eq_abs]; exact hFseq_dist k x) hdom_zero))
    hb_tend (fun k ↦ (hFseq_step k).1) (fun k ↦ (hFseq_step k).2)

/-- **Exponential integrability on product Laplace space**: for any Fréchet-differentiable
centered function `F : (ι → ℝ) → ℝ` with coordinatewise partial derivatives bounded by `1` in
`ℓ^∞` and by `a` in `ℓ^2`, `exp (t * F)` is integrable under the product Laplace measure for
all `t ∈ [-1 / 2, 1 / 2]`. -/
theorem integrable_exp_mul_pi_laplaceMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hmean : ∫ x, F x ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) = 0)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    {a : ℝ} (hl2 : ∀ x, ∑ j : ι, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2)
    (ha : 0 ≤ a) {t : ℝ} (ht_lo : -1 / 2 ≤ t) (ht_hi : t ≤ 1 / 2) :
    Integrable (fun x ↦ Real.exp (t * F x))
      (Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) :=
  (integrable_and_integral_exp_mul_pi_laplaceMeasure_le hF hmean hinf hl2 ha ht_lo ht_hi).1

/-- **Moment-generating function bound on product Laplace space**: for any Fréchet-differentiable
centered function `F : (ι → ℝ) → ℝ` with coordinatewise partial derivatives bounded by `1` in
`ℓ^∞` and by `a` in `ℓ^2`,
`∫ x, exp (t * F x) ∂(Measure.pi fun _ ↦ laplaceMeasure 0 1) ≤ exp (4 * a ^ 2 * t ^ 2)` for
all `t ∈ [-1 / 2, 1 / 2]`. -/
theorem integral_exp_mul_pi_laplaceMeasure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hmean : ∫ x, F x ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) = 0)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    {a : ℝ} (hl2 : ∀ x, ∑ j : ι, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2)
    (ha : 0 ≤ a) {t : ℝ} (ht_lo : -1 / 2 ≤ t) (ht_hi : t ≤ 1 / 2) :
    ∫ x, Real.exp (t * F x) ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) ≤
      Real.exp (4 * a ^ 2 * t ^ 2) :=
  (integrable_and_integral_exp_mul_pi_laplaceMeasure_le hF hmean hinf hl2 ha ht_lo ht_hi).2

private lemma two_level_exponent_le {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    let t : ℝ := min (1 / 2 : ℝ) (r / (8 * a ^ 2));
    -t * r + 4 * a ^ 2 * t ^ 2 ≤ -1 / 4 * min r (r ^ 2 / (4 * a ^ 2)) := by
  intro t
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  rcases le_total r (4 * a ^ 2) with hr_le | hr_ge
  · have ht_eq : t = r / (8 * a ^ 2) :=
      min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith))
    have hmin_eq : min r (r ^ 2 / (4 * a ^ 2)) = r ^ 2 / (4 * a ^ 2) :=
      min_eq_right ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    rw [ht_eq, hmin_eq]
    have heq : -(r / (8 * a ^ 2)) * r + 4 * a ^ 2 * (r / (8 * a ^ 2)) ^ 2 =
        -1 / 4 * (r ^ 2 / (4 * a ^ 2)) := by field_simp [ha.ne']; ring
    exact heq.le
  · have ht_eq : t = 1 / 2 := min_eq_left ((le_div_iff₀ (by positivity)).mpr (by linarith))
    have hmin_eq : min r (r ^ 2 / (4 * a ^ 2)) = r :=
      min_eq_left ((le_div_iff₀ (by positivity)).mpr (by nlinarith))
    rw [ht_eq, hmin_eq]
    linarith

/-- **One-sided two-level exponential concentration inequality on product Laplace space**:
for any Fréchet-differentiable centered function `F : (ι → ℝ) → ℝ` with coordinatewise partial
derivatives bounded by `1` in `ℓ^∞` and by `a > 0` in `ℓ^2`, for every `r ≥ 0`,
`(Measure.pi fun _ ↦ laplaceMeasure 0 1).real {x | r ≤ F x} ≤`
`exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2)))`. -/
theorem measureReal_ge_pi_laplaceMeasure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hmean : ∫ x, F x ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) = 0)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    {a : ℝ} (ha : 0 < a)
    (hl2 : ∀ x, ∑ j : ι, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1).real {x | r ≤ F x} ≤
      Real.exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2))) := by
  have hprob₁ : IsProbabilityMeasure stdLaplace := isProbabilityMeasure_stdLaplace
  let μι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ stdLaplace
  have hprobι : IsProbabilityMeasure μι := inferInstance
  let t : ℝ := min (1 / 2 : ℝ) (r / (8 * a ^ 2))
  have ht_nonneg : 0 ≤ t := le_min (by norm_num) (by positivity)
  have ht_hi : t ≤ 1 / 2 := min_le_left _ _
  have ht_lo : -1 / 2 ≤ t := by linarith
  have hexp_int := integrable_exp_mul_pi_laplaceMeasure hF hmean hinf hl2 ha.le ht_lo ht_hi
  have hexp_le := integral_exp_mul_pi_laplaceMeasure_le hF hmean hinf hl2 ha.le ht_lo ht_hi
  have hmarkov : Real.exp (t * r) * μι.real {x | r ≤ F x} ≤ ∫ x, Real.exp (t * F x) ∂μι := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μι)
      (.of_forall fun x ↦ (Real.exp_pos (t * F x)).le) hexp_int (Real.exp (t * r))
    have hmono : μι.real {x | r ≤ F x} ≤ μι.real {x | Real.exp (t * r) ≤ Real.exp (t * F x)} :=
      measureReal_mono fun x hx ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht_nonneg)
    calc Real.exp (t * r) * μι.real {x | r ≤ F x}
        ≤ Real.exp (t * r) * μι.real {x | Real.exp (t * r) ≤ Real.exp (t * F x)} :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ ≤ ∫ x, Real.exp (t * F x) ∂μι := h1
  have htail : μι.real {x | r ≤ F x} ≤ Real.exp (-t * r + 4 * a ^ 2 * t ^ 2) := by
    have hdiv : μι.real {x | r ≤ F x} ≤ Real.exp (4 * a ^ 2 * t ^ 2) / Real.exp (t * r) :=
      (le_div_iff₀' (Real.exp_pos (t * r))).mpr (hmarkov.trans hexp_le)
    rw [← Real.exp_sub] at hdiv
    exact hdiv.trans_eq (by congr 1; ring)
  exact htail.trans (Real.exp_le_exp.mpr (two_level_exponent_le hr ha))

/-- **Two-sided two-level exponential concentration inequality on product Laplace space**:
for any Fréchet-differentiable centered function `F : (ι → ℝ) → ℝ` with coordinatewise partial
derivatives bounded by `1` in `ℓ^∞` and by `a > 0` in `ℓ^2`, for every `r ≥ 0`,
`(Measure.pi fun _ ↦ laplaceMeasure 0 1).real {x | r ≤ |F x|} ≤`
`2 * exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2)))`. -/
theorem measureReal_abs_ge_pi_laplaceMeasure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hmean : ∫ x, F x ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1) = 0)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    {a : ℝ} (ha : 0 < a)
    (hl2 : ∀ x, ∑ j : ι, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.laplaceMeasure 0 1).real {x | r ≤ |F x|} ≤
      2 * Real.exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2))) := by
  have hprob₁ : IsProbabilityMeasure stdLaplace := isProbabilityMeasure_stdLaplace
  let μι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ stdLaplace
  have hprobι : IsProbabilityMeasure μι := inferInstance
  have hpos := measureReal_ge_pi_laplaceMeasure_le hF hmean hinf ha hl2 hr
  have hneg_mean : ∫ x, (-F) x ∂μι = 0 := by
    simp_rw [Pi.neg_apply]; rw [integral_neg, hmean, neg_zero]
  have hneg_inf : ∀ x j, |deriv (fun y ↦ (-F) (Function.update x j y)) (x j)| ≤ 1 :=
    fun x j ↦ by
      change |deriv (-(fun y ↦ F (Function.update x j y))) (x j)| ≤ 1
      rw [deriv.neg, abs_neg]
      exact hinf x j
  have hneg_l2 : ∀ x, ∑ j : ι, deriv (fun y ↦ (-F) (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2 :=
    fun x ↦ by
      have hderiv : ∀ j, deriv (fun y ↦ (-F) (Function.update x j y)) (x j) ^ 2 =
          deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 := fun j ↦ by
        change deriv (-(fun y ↦ F (Function.update x j y))) (x j) ^ 2 = _
        rw [deriv.neg, neg_sq]
      simp_rw [hderiv]
      exact hl2 x
  have hneg := measureReal_ge_pi_laplaceMeasure_le hF.neg hneg_mean hneg_inf ha hneg_l2 hr
  have hsub : {x | r ≤ |F x|} ⊆ {x | r ≤ F x} ∪ {x | r ≤ (-F) x} := fun x hx ↦ by
    rw [mem_ofPred_eq, le_abs'] at hx
    exact hx.elim (fun h1 ↦ Or.inr (by simp only [mem_ofPred_eq, Pi.neg_apply]; linarith)) Or.inl
  calc μι.real {x | r ≤ |F x|}
      ≤ μι.real {x | r ≤ F x} + μι.real {x | r ≤ (-F) x} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2))) +
          Real.exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2))) := add_le_add hpos hneg
    _ = 2 * Real.exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2))) := by ring

end TwoLevelConcentration

/-! ### 5. Non-vacuity witness on `Fin 2 → ℝ` -/

section Witness

/-- **Non-vacuity witness for two-level Laplace concentration**: on `Fin 2 → ℝ` equipped with
the product standard Laplace measure, the concrete linear functional
`F x = (3 / 5) * x 0 + (4 / 5) * x 1` is nontrivial, centered, Fréchet-differentiable, and
satisfies both the moment-generating function bound and the one-sided and two-sided two-level
tail bounds at `a = 1`. -/
theorem exists_laplace_two_level_witness :
    ∃ (F : (Fin 2 → ℝ) → ℝ) (a : ℝ),
      Differentiable ℝ F ∧
      0 < a ∧
      (∫ x, F x ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.laplaceMeasure 0 1) = 0) ∧
      (∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1) ∧
      (∀ x, ∑ j : Fin 2, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2) ∧
      (∃ x, F x ≠ 0) ∧
      (∀ t : ℝ, -1 / 2 ≤ t → t ≤ 1 / 2 →
        Integrable (fun x ↦ Real.exp (t * F x))
          (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.laplaceMeasure 0 1) ∧
        ∫ x, Real.exp (t * F x)
          ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.laplaceMeasure 0 1) ≤
          Real.exp (4 * a ^ 2 * t ^ 2)) ∧
      (∀ r : ℝ, 0 ≤ r →
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.laplaceMeasure 0 1).real
          {x | r ≤ F x} ≤ Real.exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2))) ∧
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.laplaceMeasure 0 1).real
          {x | r ≤ |F x|} ≤ 2 * Real.exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2)))) := by
  have hprob₁ : IsProbabilityMeasure stdLaplace := isProbabilityMeasure_stdLaplace
  let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ stdLaplace
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ (3 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * x 1
  have hF : Differentiable ℝ F :=
    ((differentiable_apply 0).const_mul (3 / 5 : ℝ)).add
      ((differentiable_apply 1).const_mul (4 / 5 : ℝ))
  have hid_int : Integrable id stdLaplace := TauCeti.Probability.integrable_id_laplaceMeasure 0
  have hid_mean : ∫ y : ℝ, y ∂stdLaplace = 0 :=
    TauCeti.Probability.integral_id_laplaceMeasure zero_lt_one 0
  have hcoord_int : ∀ j : Fin 2, Integrable (fun x : Fin 2 → ℝ ↦ x j) μ₂ := fun j ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ stdLaplace) j).integrable_comp_of_integrable hid_int
  have hcoord_mean : ∀ j : Fin 2, ∫ x : Fin 2 → ℝ, x j ∂μ₂ = 0 := fun j ↦ by
    have hmap : Measure.map (Function.eval j) μ₂ = stdLaplace :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ stdLaplace) j).map_eq
    have h1 : ∫ x : Fin 2 → ℝ, id (Function.eval j x) ∂μ₂ =
        ∫ y : ℝ, id y ∂(Measure.map (Function.eval j) μ₂) :=
      (integral_map (μ := μ₂) (φ := Function.eval j) (measurable_pi_apply j).aemeasurable
        measurable_id.aestronglyMeasurable).symm
    change ∫ x : Fin 2 → ℝ, id (Function.eval j x) ∂μ₂ = 0
    rw [h1, hmap]
    exact hid_mean
  have hmean : ∫ x, F x ∂μ₂ = 0 := by
    dsimp [F]
    rw [integral_add ((hcoord_int 0).const_mul _) ((hcoord_int 1).const_mul _),
      integral_const_mul, integral_const_mul, hcoord_mean 0, hcoord_mean 1]
    norm_num
  have hd0 : ∀ x : Fin 2 → ℝ, deriv (fun y ↦ F (Function.update x 0 y)) (x 0) = 3 / 5 := fun x ↦ by
    rw [show (fun y : ℝ ↦ F (Function.update x 0 y)) =
        fun y : ℝ ↦ (3 / 5 : ℝ) * y + (4 / 5 : ℝ) * x 1 by ext y; simp [F]]
    exact (((hasDerivAt_id (x 0)).const_mul (3 / 5 : ℝ)).add_const
      ((4 / 5 : ℝ) * x 1)).congr_deriv (by ring) |>.deriv
  have hd1 : ∀ x : Fin 2 → ℝ, deriv (fun y ↦ F (Function.update x 1 y)) (x 1) = 4 / 5 := fun x ↦ by
    rw [show (fun y : ℝ ↦ F (Function.update x 1 y)) =
        fun y : ℝ ↦ (3 / 5 : ℝ) * x 0 + (4 / 5 : ℝ) * y by ext y; simp [F]]
    exact (((hasDerivAt_id (x 1)).const_mul (4 / 5 : ℝ)).const_add
      ((3 / 5 : ℝ) * x 0)).congr_deriv (by ring) |>.deriv
  have hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1 := by
    intro x j; fin_cases j <;> simp [hd0 x, hd1 x] <;> norm_num
  have hl2 : ∀ x, ∑ j : Fin 2, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    fun x ↦ by rw [Fin.sum_univ_two, hd0 x, hd1 x]; norm_num
  refine ⟨F, 1, hF, zero_lt_one, hmean, hinf, hl2, ⟨fun _ ↦ 1, by simp [F]; norm_num⟩,
    fun t ht_lo ht_hi ↦
      ⟨integrable_exp_mul_pi_laplaceMeasure hF hmean hinf hl2 zero_le_one ht_lo ht_hi,
       integral_exp_mul_pi_laplaceMeasure_le hF hmean hinf hl2 zero_le_one ht_lo ht_hi⟩,
    fun r hr ↦
      ⟨measureReal_ge_pi_laplaceMeasure_le hF hmean hinf zero_lt_one hl2 hr,
       measureReal_abs_ge_pi_laplaceMeasure_le hF hmean hinf zero_lt_one hl2 hr⟩⟩

end Witness

end ProbabilityTheory
