module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Pearson Chi-Squared Moment and Expectation Perturbation Bounds

This module develops $L^2$ Radon–Nikodym moment identities and Cauchy–Schwarz perturbation bounds
controlled by the Pearson $\chi^2$-divergence `InformationTheory.chiSqDiv`, linking expectation
differences, event probability shifts, and second-moment transfers to `ProbabilityTheory.variance`
and higher reference moments.

## Main declarations

* `InformationTheory.absolutelyContinuous_of_chiSqDiv_ne_top`: finiteness of `chiSqDiv μ ν` implies
  `μ ≪ ν`.
* `InformationTheory.integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top`,
  `InformationTheory.memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top`,
  `InformationTheory.memLp_two_rnDeriv_of_chiSqDiv_ne_top`: $L^2(\nu)$ integrability of the
  Radon–Nikodym derivative and its centered fluctuation when `chiSqDiv μ ν ≠ ∞`.
* `InformationTheory.integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv`,
  `InformationTheory.variance_rnDeriv_eq_toReal_chiSqDiv`,
  `InformationTheory.integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one`: Bochner integral and variance
  identities for `(μ.rnDeriv ν x).toReal` under finite `chiSqDiv μ ν`.
* `InformationTheory.integrable_of_memLp_two_of_chiSqDiv_ne_top`,
  `InformationTheory.integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top`,
  `InformationTheory.integral_sub_integral_eq_covariance_rnDeriv`: $L^2(\nu) \to L^1(\mu)$ transfer
  and the exact covariance representation of expectation shifts.
* `InformationTheory.abs_integral_sub_integral_le_sqrt_variance_mul_sqrt_chiSqDiv`,
  `InformationTheory.abs_integral_sub_integral_le_sqrt_integral_sq_mul_sqrt_chiSqDiv`:
  Hammersley–Chapman–Robbins centered variance and uncentered second-moment expectation perturbation
  bounds.
* `InformationTheory.abs_measureReal_sub_measureReal_le_sqrt_mul_sqrt_chiSqDiv`,
  `InformationTheory.abs_measureReal_sub_measureReal_le_half_sqrt_chiSqDiv`,
  `InformationTheory.abs_measureReal_sub_measureReal_le_sqrt_chiSqDiv`,
  `InformationTheory.sub_sqrt_chiSqDiv_le_measureReal`: sharp variance-weighted and uniform event
  probability perturbation bounds.
* `InformationTheory.abs_integral_le_sqrt_integral_sq_mul_sqrt_one_add_chiSqDiv`,
  `InformationTheory.integrable_sq_of_memLp_four_of_chiSqDiv_ne_top`,
  `InformationTheory.integral_sq_le_sqrt_integral_pow_four_mul_sqrt_one_add_chiSqDiv`: $L^2$
  expectation transfer and $L^4$-to-$L^2$ second-moment change-of-measure bounds.
* `InformationTheory.chiSqDiv_bernoulliMeasure_of_pos_of_lt_one`,
  `InformationTheory.abs_integral_sub_integral_bernoulliMeasure_eq`,
  `InformationTheory.exists_bernoulliMeasure_chiSqDiv_sharp_witness`: closed-form Bernoulli
  $\chi^2$-divergence and exact sharpness witnesses on `Bool`.

## References

* Pierre Clavier, Stéphanie Allassonière, Erwan Le Pennec, *Robust Reinforcement Learning with
  Distributional Risk-averse formulation*, arXiv:2206.06841 (2022) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### $L^2$ Cauchy–Schwarz helper -/

section CauchySchwarzHelper

variable {α : Type*} [MeasurableSpace α]

private lemma sq_integral_mul_le_integral_sq_mul_integral_sq {ρ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    (∫ x, f x * g x ∂ρ) ^ 2 ≤ (∫ x, f x ^ 2 ∂ρ) * (∫ x, g x ^ 2 ∂ρ) := by
  have hf2 : Integrable (fun x ↦ f x ^ 2) ρ := hf.integrable_sq
  have hg2 : Integrable (fun x ↦ g x ^ 2) ρ := hg.integrable_sq
  have hfg : Integrable (fun x ↦ f x * g x) ρ := hf.integrable_mul hg
  set A := ∫ x, f x ^ 2 ∂ρ
  set B := ∫ x, g x ^ 2 ∂ρ
  set C := ∫ x, f x * g x ∂ρ
  rcases (integral_nonneg fun _ ↦ sq_nonneg (g _)).eq_or_lt with hB_eq | hB_pos
  · have hg_ae : (fun x ↦ g x ^ 2) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hg2).mp hB_eq.symm
    have hfg_ae : (fun x ↦ f x * g x) =ᵐ[ρ] 0 :=
      hg_ae.mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]
    have hC0 : C = 0 := by dsimp [C]; rw [integral_congr_ae hfg_ae]; simp
    dsimp [B]; rw [hC0, ← hB_eq]; simp
  · have hquad_nonneg : 0 ≤ B ^ 2 * A - 2 * B * C * C + C ^ 2 * B := by
      have hquad_eq : (fun x ↦ (B * f x - C * g x) ^ 2) =
          fun x ↦ B ^ 2 * f x ^ 2 - 2 * B * C * (f x * g x) + C ^ 2 * g x ^ 2 := by
        ext x; ring
      calc 0 ≤ ∫ x, (B * f x - C * g x) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
        _ = B ^ 2 * A - 2 * B * C * C + C ^ 2 * B := by
          rw [hquad_eq, integral_add ?_ (hg2.const_mul (C ^ 2)),
            integral_sub (hf2.const_mul (B ^ 2)) (hfg.const_mul (2 * B * C)),
            integral_const_mul, integral_const_mul, integral_const_mul]
          exact (hf2.const_mul (B ^ 2)).sub (hfg.const_mul (2 * B * C))
    have hsub : 0 ≤ A * B - C ^ 2 := nonneg_of_mul_nonneg_right (by linarith) hB_pos
    linarith

private lemma abs_integral_mul_le_sqrt_mul_sqrt {ρ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    |∫ x, f x * g x ∂ρ| ≤ √(∫ x, f x ^ 2 ∂ρ) * √(∫ x, g x ^ 2 ∂ρ) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (sq_integral_mul_le_integral_sq_mul_integral_sq hf hg)

private lemma memLp_two_sq_of_memLp_four {ρ : Measure α} {f : α → ℝ} (hf : MemLp f 4 ρ) :
    MemLp (fun x ↦ f x ^ 2) 2 ρ := by
  have htriple : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  simpa only [sq] using hf.fun_mul hf

end CauchySchwarzHelper

/-! ### Radon–Nikodym $L^2$ moment identities under finite chi-squared divergence -/

section RadonNikodymMoments

variable {α : Type*} [MeasurableSpace α]

/-- If `chiSqDiv μ ν ≠ ∞`, then `μ` is absolutely continuous with respect to `ν`. -/
theorem absolutelyContinuous_of_chiSqDiv_ne_top {μ ν : Measure α} (hχ : chiSqDiv μ ν ≠ ∞) :
    μ ≪ ν := by
  by_contra hnac
  exact hχ (chiSqDiv_of_not_ac hnac)

/-- If `chiSqDiv μ ν ≠ ∞`, then `((μ.rnDeriv ν x).toReal - 1) ^ 2` is integrable with respect to
`ν`. -/
theorem integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top {μ ν : Measure α}
    (hχ : chiSqDiv μ ν ≠ ∞) :
    Integrable (fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2) ν := by
  have hμν := absolutelyContinuous_of_chiSqDiv_ne_top hχ
  refine (lintegral_ofReal_ne_top_iff_integrable
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun _ ↦ sq_nonneg _)).mp ?_
  rwa [← chiSqDiv_of_ac hμν]

/-- If `chiSqDiv μ ν ≠ ∞`, then `x ↦ (μ.rnDeriv ν x).toReal - 1` lies in `L²(ν)`. -/
theorem memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top {μ ν : Measure α}
    (hχ : chiSqDiv μ ν ≠ ∞) :
    MemLp (fun x ↦ (μ.rnDeriv ν x).toReal - 1) 2 ν :=
  (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
    (integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hχ)

/-- If `ν` is a finite measure and `chiSqDiv μ ν ≠ ∞`, then `x ↦ (μ.rnDeriv ν x).toReal` lies in
`L²(ν)`. -/
theorem memLp_two_rnDeriv_of_chiSqDiv_ne_top {μ ν : Measure α} [IsFiniteMeasure ν]
    (hχ : chiSqDiv μ ν ≠ ∞) :
    MemLp (fun x ↦ (μ.rnDeriv ν x).toReal) 2 ν := by
  have h := (memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top hχ).add (memLp_const (1 : ℝ))
  exact h.ae_eq (ae_of_all _ fun x ↦ by simp)

/-- If `chiSqDiv μ ν ≠ ∞`, then the Bochner integral of `((μ.rnDeriv ν x).toReal - 1) ^ 2` with
respect to `ν` equals `(chiSqDiv μ ν).toReal`. -/
theorem integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv {μ ν : Measure α}
    (hχ : chiSqDiv μ ν ≠ ∞) :
    ∫ x, ((μ.rnDeriv ν x).toReal - 1) ^ 2 ∂ν = (chiSqDiv μ ν).toReal := by
  have hμν := absolutelyContinuous_of_chiSqDiv_ne_top hχ
  have hint := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hχ
  rw [chiSqDiv_of_ac hμν,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- For probability measures `μ` and `ν` with `chiSqDiv μ ν ≠ ∞`, the `ν`-variance of the
Radon–Nikodym derivative `x ↦ (μ.rnDeriv ν x).toReal` equals `(chiSqDiv μ ν).toReal`. -/
theorem variance_rnDeriv_eq_toReal_chiSqDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSqDiv μ ν ≠ ∞) :
    variance (fun x ↦ (μ.rnDeriv ν x).toReal) ν = (chiSqDiv μ ν).toReal := by
  have hμν := absolutelyContinuous_of_chiSqDiv_ne_top hχ
  rw [variance_eq_integral (by fun_prop), Measure.integral_toReal_rnDeriv hμν, probReal_univ]
  exact integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv hχ

/-- For probability measures `μ` and `ν` with `chiSqDiv μ ν ≠ ∞`, the second moment of the
Radon–Nikodym derivative under `ν` equals `(chiSqDiv μ ν).toReal + 1`. -/
theorem integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSqDiv μ ν ≠ ∞) :
    ∫ x, (μ.rnDeriv ν x).toReal ^ 2 ∂ν = (chiSqDiv μ ν).toReal + 1 := by
  have hμν := absolutelyContinuous_of_chiSqDiv_ne_top hχ
  have hsq_int := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hχ
  have hr_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hr2_eq : (fun x ↦ (μ.rnDeriv ν x).toReal ^ 2) =
      fun x ↦ ((μ.rnDeriv ν x).toReal - 1) ^ 2 + 2 * (μ.rnDeriv ν x).toReal - 1 := by
    ext x; ring
  rw [hr2_eq, integral_sub ?_ (integrable_const 1),
    integral_add hsq_int (hr_int.const_mul 2), integral_const_mul,
    integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv hχ,
    Measure.integral_toReal_rnDeriv hμν, integral_const, probReal_univ, probReal_univ, smul_eq_mul]
  · ring
  · exact hsq_int.add (hr_int.const_mul 2)

/-- If `μ` and `ν` are finite measures with `chiSqDiv μ ν ≠ ∞`, then every function in `L²(ν)` is
integrable with respect to `μ`. -/
theorem integrable_of_memLp_two_of_chiSqDiv_ne_top {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → ℝ}
    (hf : MemLp f 2 ν) (hχ : chiSqDiv μ ν ≠ ∞) :
    Integrable f μ :=
  (integrable_toReal_rnDeriv_mul_iff (absolutelyContinuous_of_chiSqDiv_ne_top hχ)).mp
    ((memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ).integrable_mul hf)

/-- Change-of-measure formula under finite `chiSqDiv μ ν`: for finite measures `μ` and `ν` with
`chiSqDiv μ ν ≠ ∞`, `∫ x, f x ∂μ = ∫ x, (μ.rnDeriv ν x).toReal * f x ∂ν`. -/
theorem integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → ℝ} (hχ : chiSqDiv μ ν ≠ ∞) :
    ∫ x, f x ∂μ = ∫ x, (μ.rnDeriv ν x).toReal * f x ∂ν :=
  (integral_toReal_rnDeriv_mul (absolutelyContinuous_of_chiSqDiv_ne_top hχ)).symm

/-- If `μ` and `ν` are finite measures with `chiSqDiv μ ν ≠ ∞` and `f ∈ L⁴(ν)`, then `f ^ 2` is
integrable with respect to `μ`. -/
theorem integrable_sq_of_memLp_four_of_chiSqDiv_ne_top {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → ℝ}
    (hf : MemLp f 4 ν) (hχ : chiSqDiv μ ν ≠ ∞) :
    Integrable (fun x ↦ f x ^ 2) μ :=
  integrable_of_memLp_two_of_chiSqDiv_ne_top (memLp_two_sq_of_memLp_four hf) hχ

end RadonNikodymMoments

/-! ### Expectation, event probability, and second-moment perturbation bounds -/

section PerturbationBounds

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Covariance representation of expectation shifts**: for probability measures `μ` and `ν` with
`chiSqDiv μ ν ≠ ∞` and `f ∈ L²(ν)`, `∫ x, f x ∂μ - ∫ x, f x ∂ν` equals the `ν`-covariance of `f`
with the Radon–Nikodym derivative `x ↦ (μ.rnDeriv ν x).toReal`. -/
theorem integral_sub_integral_eq_covariance_rnDeriv {f : α → ℝ}
    (hf : MemLp f 2 ν) (hχ : chiSqDiv μ ν ≠ ∞) :
    ∫ x, f x ∂μ - ∫ x, f x ∂ν = covariance f (fun x ↦ (μ.rnDeriv ν x).toReal) ν := by
  have hμν := absolutelyContinuous_of_chiSqDiv_ne_top hχ
  have hr := memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ
  rw [covariance_eq_sub hf hr, Measure.integral_toReal_rnDeriv hμν, probReal_univ, mul_one,
    integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top hχ]
  congr 2 with x
  exact mul_comm _ _

/-- **Hammersley–Chapman–Robbins / Cauchy–Schwarz centered expectation perturbation bound**: for
probability measures `μ` and `ν` with `chiSqDiv μ ν ≠ ∞` and `f ∈ L²(ν)`,
`|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ √(variance f ν) * √(chiSqDiv μ ν).toReal`. -/
theorem abs_integral_sub_integral_le_sqrt_variance_mul_sqrt_chiSqDiv {f : α → ℝ}
    (hf : MemLp f 2 ν) (hχ : chiSqDiv μ ν ≠ ∞) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ √(variance f ν) * √(chiSqDiv μ ν).toReal := by
  have hμν := absolutelyContinuous_of_chiSqDiv_ne_top hχ
  have hcov : ∫ x, f x ∂μ - ∫ x, f x ∂ν =
      ∫ x, (f x - ∫ y, f y ∂ν) * ((μ.rnDeriv ν x).toReal - 1) ∂ν := by
    rw [integral_sub_integral_eq_covariance_rnDeriv hf hχ, covariance,
      Measure.integral_toReal_rnDeriv hμν, probReal_univ]
  rw [hcov]
  refine (abs_integral_mul_le_sqrt_mul_sqrt (hf.sub (memLp_const _))
    (memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top hχ)).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [← variance_eq_integral hf.aemeasurable,
    integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv hχ]

/-- **Uncentered second-moment expectation perturbation bound**: for probability measures `μ` and
`ν` with `chiSqDiv μ ν ≠ ∞` and `f ∈ L²(ν)`,
`|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ √(∫ x, f x ^ 2 ∂ν) * √(chiSqDiv μ ν).toReal`. -/
theorem abs_integral_sub_integral_le_sqrt_integral_sq_mul_sqrt_chiSqDiv {f : α → ℝ}
    (hf : MemLp f 2 ν) (hχ : chiSqDiv μ ν ≠ ∞) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ √(∫ x, f x ^ 2 ∂ν) * √(chiSqDiv μ ν).toReal :=
  (abs_integral_sub_integral_le_sqrt_variance_mul_sqrt_chiSqDiv hf hχ).trans
    (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (variance_le_expectation_sq hf.aestronglyMeasurable))
      (Real.sqrt_nonneg _))

/-- **Variance-weighted event probability perturbation bound**: for probability measures `μ` and
`ν` with `chiSqDiv μ ν ≠ ∞` and any measurable set `s`,
`|μ.real s - ν.real s| ≤ √(ν.real s * (1 - ν.real s)) * √(chiSqDiv μ ν).toReal`. -/
theorem abs_measureReal_sub_measureReal_le_sqrt_mul_sqrt_chiSqDiv {s : Set α}
    (hs : MeasurableSet s) (hχ : chiSqDiv μ ν ≠ ∞) :
    |μ.real s - ν.real s| ≤ √(ν.real s * (1 - ν.real s)) * √(chiSqDiv μ ν).toReal := by
  let f : α → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hf : MemLp f 2 ν := (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have hμs : ∫ x, f x ∂μ = μ.real s := integral_indicator_one hs
  have hνs : ∫ x, f x ∂ν = ν.real s := integral_indicator_one hs
  have hsq_eq : (fun x ↦ f x ^ 2) = f := by
    ext x; dsimp [f]; by_cases hx : x ∈ s <;> simp [hx]
  have hvar : variance f ν = ν.real s * (1 - ν.real s) := by
    rw [variance_eq_sub hf]
    change (∫ x, f x ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2 = ν.real s * (1 - ν.real s)
    rw [hsq_eq, hνs]; ring
  simpa only [hμs, hνs, hvar] using
    abs_integral_sub_integral_le_sqrt_variance_mul_sqrt_chiSqDiv hf hχ

/-- **Sharp uniform event probability perturbation bound**: for probability measures `μ` and `ν`
with `chiSqDiv μ ν ≠ ∞` and any measurable set `s`,
`|μ.real s - ν.real s| ≤ 2⁻¹ * √(chiSqDiv μ ν).toReal`. -/
theorem abs_measureReal_sub_measureReal_le_half_sqrt_chiSqDiv {s : Set α}
    (hs : MeasurableSet s) (hχ : chiSqDiv μ ν ≠ ∞) :
    |μ.real s - ν.real s| ≤ 2⁻¹ * √(chiSqDiv μ ν).toReal := by
  have hprod : ν.real s * (1 - ν.real s) ≤ (2⁻¹ : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (ν.real s - 2⁻¹)]
  have hsqrt : √(ν.real s * (1 - ν.real s)) ≤ 2⁻¹ := by
    calc √(ν.real s * (1 - ν.real s))
        ≤ √((2⁻¹ : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 2⁻¹ := Real.sqrt_sq (by norm_num)
  exact (abs_measureReal_sub_measureReal_le_sqrt_mul_sqrt_chiSqDiv hs hχ).trans
    (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _))

/-- **Event probability perturbation bound**: for probability measures `μ` and `ν` with
`chiSqDiv μ ν ≠ ∞` and any measurable set `s`,
`|μ.real s - ν.real s| ≤ √(chiSqDiv μ ν).toReal`. -/
theorem abs_measureReal_sub_measureReal_le_sqrt_chiSqDiv {s : Set α}
    (hs : MeasurableSet s) (hχ : chiSqDiv μ ν ≠ ∞) :
    |μ.real s - ν.real s| ≤ √(chiSqDiv μ ν).toReal :=
  (abs_measureReal_sub_measureReal_le_half_sqrt_chiSqDiv hs hχ).trans
    (by linarith [Real.sqrt_nonneg (chiSqDiv μ ν).toReal])

/-- **Lower event probability perturbation bound**: for probability measures `μ` and `ν` with
`chiSqDiv μ ν ≠ ∞` and any measurable set `s`,
`ν.real s - √(chiSqDiv μ ν).toReal ≤ μ.real s`. -/
theorem sub_sqrt_chiSqDiv_le_measureReal {s : Set α}
    (hs : MeasurableSet s) (hχ : chiSqDiv μ ν ≠ ∞) :
    ν.real s - √(chiSqDiv μ ν).toReal ≤ μ.real s := by
  have h := (abs_le.mp (abs_measureReal_sub_measureReal_le_sqrt_chiSqDiv hs hχ)).1
  linarith

/-- **$L^2$ expectation change-of-measure bound**: for probability measures `μ` and `ν` with
`chiSqDiv μ ν ≠ ∞` and `f ∈ L²(ν)`,
`|∫ x, f x ∂μ| ≤ √(∫ x, f x ^ 2 ∂ν) * √(1 + (chiSqDiv μ ν).toReal)`. -/
theorem abs_integral_le_sqrt_integral_sq_mul_sqrt_one_add_chiSqDiv {f : α → ℝ}
    (hf : MemLp f 2 ν) (hχ : chiSqDiv μ ν ≠ ∞) :
    |∫ x, f x ∂μ| ≤ √(∫ x, f x ^ 2 ∂ν) * √(1 + (chiSqDiv μ ν).toReal) := by
  rw [integral_eq_integral_toReal_rnDeriv_mul_of_chiSqDiv_ne_top hχ]
  have hcomm : ∫ x, (μ.rnDeriv ν x).toReal * f x ∂ν = ∫ x, f x * (μ.rnDeriv ν x).toReal ∂ν := by
    congr 1 with x; ring
  rw [hcomm]
  refine (abs_integral_mul_le_sqrt_mul_sqrt hf
    (memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ)).trans_eq ?_
  rw [integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ, add_comm]

/-- **Second-moment transfer via $L^4$ norm**: for probability measures `μ` and `ν` with
`chiSqDiv μ ν ≠ ∞` and `f ∈ L⁴(ν)`,
`∫ x, f x ^ 2 ∂μ ≤ √(∫ x, f x ^ 4 ∂ν) * √(1 + (chiSqDiv μ ν).toReal)`. -/
theorem integral_sq_le_sqrt_integral_pow_four_mul_sqrt_one_add_chiSqDiv {f : α → ℝ}
    (hf : MemLp f 4 ν) (hχ : chiSqDiv μ ν ≠ ∞) :
    ∫ x, f x ^ 2 ∂μ ≤ √(∫ x, f x ^ 4 ∂ν) * √(1 + (chiSqDiv μ ν).toReal) := by
  have hsq := abs_integral_le_sqrt_integral_sq_mul_sqrt_one_add_chiSqDiv
    (memLp_two_sq_of_memLp_four hf) hχ
  have hpow : (fun x ↦ (f x ^ 2) ^ 2) = fun x ↦ f x ^ 4 := by ext x; ring
  rw [hpow] at hsq
  exact (le_abs_self _).trans hsq

end PerturbationBounds

/-! ### Bernoulli closed form and sharpness witnesses on `Bool` -/

section Witnesses

private lemma bernoulliMeasure_true_singleton (p : unitInterval) :
    bernoulliMeasure true false p {true} = (unitInterval.toNNReal p : ℝ≥0∞) :=
  bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulliMeasure_false_singleton (p : unitInterval) :
    bernoulliMeasure true false p {false} =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) :=
  bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma bernoulliMeasure_true_real_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)

private lemma bernoulliMeasure_false_real_singleton (p : unitInterval) :
    (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl

private lemma integral_bernoulliMeasure (p : unitInterval) (f : Bool → ℝ) :
    ∫ x, f x ∂bernoulliMeasure true false p = (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, bernoulliMeasure_true_real_singleton,
    bernoulliMeasure_false_real_singleton]

private lemma variance_bernoulliMeasure (q : unitInterval) (f : Bool → ℝ) :
    variance f (bernoulliMeasure true false q) =
      (q : ℝ) * (1 - (q : ℝ)) * (f true - f false) ^ 2 := by
  rw [variance_eq_integral (AEMeasurable.of_discrete), integral_bernoulliMeasure,
    integral_bernoulliMeasure]
  ring

/-- Closed-form Pearson `χ²`-divergence between Bernoulli measures on `Bool` when `0 < q < 1`:
`chiSqDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
ENNReal.ofReal ((p - q) ^ 2 / (q * (1 - q)))`. -/
theorem chiSqDiv_bernoulliMeasure_of_pos_of_lt_one (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    chiSqDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal (((p : ℝ) - q) ^ 2 / ((q : ℝ) * (1 - q))) := by
  set μ := bernoulliMeasure true false p
  set ν := bernoulliMeasure true false q
  have hν_pos : ∀ x : Bool, ν {x} ≠ 0 := by
    rintro (_ | _)
    · rw [bernoulliMeasure_false_singleton, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
      change (1 - (q : ℝ)) ≠ 0; linarith
    · rw [bernoulliMeasure_true_singleton, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
      exact hq0.ne'
  have hac : μ ≪ ν := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_pos
  have hq1_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  rw [chiSqDiv_of_ac hac, lintegral_fintype, Fintype.sum_bool]
  have hrn (x : Bool) : (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hν_pos x) (measure_ne_top ν _),
      ENNReal.toReal_div]
    rfl
  rw [hrn true, hrn false, bernoulliMeasure_true_real_singleton,
    bernoulliMeasure_false_real_singleton, bernoulliMeasure_true_real_singleton,
    bernoulliMeasure_false_real_singleton]
  have hνt : ν {true} = ENNReal.ofReal (q : ℝ) := by
    rw [bernoulliMeasure_true_singleton, ENNReal.ofReal_eq_coe_nnreal hq0.le]
    rfl
  have hνf : ν {false} = ENNReal.ofReal (1 - (q : ℝ)) := by
    rw [bernoulliMeasure_false_singleton, ENNReal.ofReal_eq_coe_nnreal hq1_pos.le]
    rfl
  rw [hνt, hνf, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hq0.le) (mul_nonneg (sq_nonneg _) hq1_pos.le)]
  congr 1
  field_simp [hq0.ne', hq1_pos.ne']
  ring

/-- **Exact sharpness on `Bool`**: for any Bernoulli probability measures `Ber(p)` and `Ber(q)`
with `0 < q < 1` and any test function `f : Bool → ℝ`, the Cauchy–Schwarz centered expectation
perturbation bound holds with exact equality. -/
theorem abs_integral_sub_integral_bernoulliMeasure_eq (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (f : Bool → ℝ) :
    |∫ x, f x ∂bernoulliMeasure true false p - ∫ x, f x ∂bernoulliMeasure true false q| =
      √(variance f (bernoulliMeasure true false q)) *
        √(chiSqDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q)).toReal := by
  have hq1_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hprod_pos : 0 < (q : ℝ) * (1 - (q : ℝ)) := mul_pos hq0 hq1_pos
  rw [integral_bernoulliMeasure, integral_bernoulliMeasure, variance_bernoulliMeasure,
    chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p hq0 hq1,
    ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hprod_pos.le),
    Real.sqrt_mul hprod_pos.le, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  have hsqrt_ne : √((q : ℝ) * (1 - (q : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
  calc |(p : ℝ) * f true + (1 - (p : ℝ)) * f false -
          ((q : ℝ) * f true + (1 - (q : ℝ)) * f false)|
      = |((p : ℝ) - q) * (f true - f false)| := by congr 1; ring
    _ = |(p : ℝ) - q| * |f true - f false| := abs_mul _ _
    _ = √((q : ℝ) * (1 - (q : ℝ))) * |f true - f false| *
          (|(p : ℝ) - q| / √((q : ℝ) * (1 - (q : ℝ)))) := by
        field_simp [hsqrt_ne]

/-- Explicit `[Nontrivial]` sharpness witness on `Bool`: taking `μ = Ber(3/4)`, `ν = Ber(1/2)`,
and `f = fun b ↦ if b then 1 else 0` gives strictly positive finite `chiSqDiv μ ν`, strictly
positive `variance f ν`, and exact equality in the centered expectation perturbation bound. -/
theorem exists_bernoulliMeasure_chiSqDiv_sharp_witness :
    ∃ (μ ν : Measure Bool) (f : Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < chiSqDiv μ ν ∧ chiSqDiv μ ν < ∞ ∧
      0 < variance f ν ∧
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| = √(variance f ν) * √(chiSqDiv μ ν).toReal := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hq0 : 0 < (q : ℝ) := by norm_num [q]
  have hq1 : (q : ℝ) < 1 := by norm_num [q]
  refine ⟨bernoulliMeasure true false p, bernoulliMeasure true false q, f,
    inferInstance, inferInstance, ?_, ?_, ?_,
    abs_integral_sub_integral_bernoulliMeasure_eq p hq0 hq1 f⟩
  · rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p hq0 hq1, ENNReal.ofReal_pos]
    norm_num [p, q]
  · rw [chiSqDiv_bernoulliMeasure_of_pos_of_lt_one p hq0 hq1]
    exact ENNReal.ofReal_lt_top
  · rw [variance_bernoulliMeasure]
    norm_num [q, f]

end Witnesses

end InformationTheory
