/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.Survival.Defs

import PaperLib.Probability.Cdf.Distortion
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Exponentiated (Lehmann Alternative) Distributions and the Exponentiated Exponential Family

This module develops the general Lehmann-alternative exponentiated distribution transform on `ℝ`
and its canonical specialization to the two-parameter Gupta–Kundu exponentiated exponential
distribution:

1. **Exponentiated CDFs and Lebesgue–Stieltjes measures**: `ProbabilityTheory.exponentiatedCdf`
   and `ProbabilityTheory.exponentiatedMeasure μ α` raising `cdf μ` to a positive shape exponent
   `α > 0` (totalized to the zero measure outside `IsProbabilityMeasure μ ∧ 0 < α`), with
   probability normalization, power-composition closure
   `exponentiatedMeasure (exponentiatedMeasure μ α) β = exponentiatedMeasure μ (α * β)`,
   unit-exponent reduction, identification with the law of the maximum of i.i.d. random variables,
   half-line support preservation, strict monotonicity, and atomlessness.
2. **Half-line density reconstruction and exponentiated PDFs**: the general Lebesgue–Stieltjes
   density bridge `ProbabilityTheory.eq_withDensity_of_hasDerivAt_Ioi` for CDFs vanishing on
   `(-∞, 0]`, continuous on `[0, ∞)`, and differentiable on `(0, ∞)`, together with
   `ProbabilityTheory.exponentiatedPDFReal`, `ProbabilityTheory.exponentiatedPDF`,
   `ProbabilityTheory.exponentiatedMeasure_eq_withDensity_of_continuousOn_Ioi`, unit-mass
   normalization, and `MeasureTheory.HasPDF` / `MeasureTheory.pdf` identifications.
3. **Survival, hazard factorization, stochastic dominance, and quantiles**: closed-form survival
   functions, `ProbabilityTheory.exponentiatedHazard` and its baseline-hazard factorization
   `ProbabilityTheory.exponentiatedHazard_eq_mul_hazard`, first-order stochastic dominance and
   antitonicity in the shape exponent `α`, and generalized quantile transformation
   `ProbabilityTheory.genInvCdf_exponentiatedMeasure`.
4. **The exponentiated exponential family (`expExpMeasure`)**: `ProbabilityTheory.expExpPDFReal`,
   `ProbabilityTheory.expExpPDF`, and `ProbabilityTheory.expExpMeasure rate shape` for `rate > 0`
   and `shape > 0`, with closed-form CDF, survival, quantile, `HasPDF` density, unit-shape
   exponential reduction, i.i.d. finite-maximum realization, and non-vacuity witnesses.

## Main declarations

* `ProbabilityTheory.exponentiatedCdf`, `ProbabilityTheory.exponentiatedMeasure`,
  `ProbabilityTheory.isCdf_exponentiatedCdf`,
  `ProbabilityTheory.isProbabilityMeasure_exponentiatedMeasure_iff`,
  `ProbabilityTheory.cdf_exponentiatedMeasure`, `ProbabilityTheory.exponentiatedMeasure_one`,
  `ProbabilityTheory.exponentiatedMeasure_exponentiatedMeasure`,
  `ProbabilityTheory.exponentiatedMeasure_natCast_eq_map_sup'`.
* `ProbabilityTheory.exponentiatedPDFReal`, `ProbabilityTheory.exponentiatedPDF`,
  `ProbabilityTheory.eq_withDensity_of_hasDerivAt_Ioi`,
  `ProbabilityTheory.exponentiatedMeasure_eq_withDensity_of_continuousOn_Ioi`,
  `ProbabilityTheory.integrable_exponentiatedPDFReal`,
  `ProbabilityTheory.integral_exponentiatedPDFReal_eq_one`,
  `ProbabilityTheory.hasPDF_of_hasLaw_exponentiatedMeasure`,
  `ProbabilityTheory.pdf_eq_exponentiatedPDF_of_hasLaw_exponentiatedMeasure`.
* `ProbabilityTheory.survivalFun_exponentiatedMeasure`, `ProbabilityTheory.exponentiatedHazard`,
  `ProbabilityTheory.exponentiatedHazard_eq_mul_hazard`,
  `ProbabilityTheory.cdf_exponentiatedMeasure_le_cdf_of_one_le`,
  `ProbabilityTheory.cdf_le_cdf_exponentiatedMeasure_of_le_one`,
  `ProbabilityTheory.cdf_exponentiatedMeasure_anti_exp`,
  `ProbabilityTheory.genInvCdf_exponentiatedMeasure`.
* `ProbabilityTheory.expExpPDFReal`, `ProbabilityTheory.expExpPDF`,
  `ProbabilityTheory.expExpMeasure`, `ProbabilityTheory.isProbabilityMeasure_expExpMeasure_iff`,
  `ProbabilityTheory.cdf_expExpMeasure_eq`, `ProbabilityTheory.expExpMeasure_eq_withDensity`,
  `ProbabilityTheory.integrable_expExpPDFReal`, `ProbabilityTheory.integral_expExpPDFReal_eq_one`,
  `ProbabilityTheory.hasPDF_of_hasLaw_expExpMeasure`,
  `ProbabilityTheory.pdf_eq_expExpPDF_of_hasLaw_expExpMeasure`,
  `ProbabilityTheory.expExpMeasure_one`, `ProbabilityTheory.expExpMeasure_natCast_eq_map_sup'`,
  `ProbabilityTheory.survivalFun_expExpMeasure_of_nonneg`.

## References

* Anass Nassabein, Therrar Kadri, Seifideen Kadry, Khaled Smaili, *The Exponentiated
  Hypoexponential Disribution*, arXiv:2308.01209 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Exponentiated cumulative distribution functions and measures -/

section ExponentiatedMeasure

/-- Exponentiated cumulative distribution function `x ↦ (cdf μ x) ^ α` with shape `α`. -/
def exponentiatedCdf (μ : Measure ℝ) (α x : ℝ) : ℝ :=
  (cdf μ x) ^ α

/-- Function-level unfolding of `ProbabilityTheory.exponentiatedCdf`. -/
theorem exponentiatedCdf_def (μ : Measure ℝ) (α : ℝ) :
    exponentiatedCdf μ α = fun x ↦ (cdf μ x) ^ α :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.exponentiatedCdf`. -/
@[simp, grind =]
theorem exponentiatedCdf_apply (μ : Measure ℝ) (α x : ℝ) :
    exponentiatedCdf μ α x = (cdf μ x) ^ α :=
  (rfl)

/-- For any Borel measure `μ` on `ℝ` and positive exponent `α > 0`, `exponentiatedCdf μ α` is a
cumulative distribution function. -/
theorem isCdf_exponentiatedCdf (μ : Measure ℝ) {α : ℝ} (hα : 0 < α) :
    IsCdf (exponentiatedCdf μ α) :=
  (isCdf_cdf μ).comp_isDistortionFun (isDistortionFun_rpow hα)

private lemma not_isProbabilityMeasure_zero : ¬ IsProbabilityMeasure (0 : Measure ℝ) := by
  intro h
  have huniv : (0 : Measure ℝ) Set.univ = 0 := by simp
  exact zero_ne_one (huniv.symm.trans h.measure_univ)

/-- Lebesgue–Stieltjes probability measure on `ℝ` with cumulative distribution function
`(cdf μ) ^ α` when `μ` is a probability measure and `α > 0`, and `0` otherwise. -/
def exponentiatedMeasure (μ : Measure ℝ) (α : ℝ) : Measure ℝ :=
  @dite _ (IsProbabilityMeasure μ ∧ 0 < α) (Classical.propDecidable _)
    (fun h ↦ (isCdf_exponentiatedCdf μ h.2).toStieltjesFunction.measure)
    (fun _ ↦ 0)

/-- Definitional expansion of `ProbabilityTheory.exponentiatedMeasure`. -/
theorem exponentiatedMeasure_def (μ : Measure ℝ) (α : ℝ) :
    exponentiatedMeasure μ α =
      @dite _ (IsProbabilityMeasure μ ∧ 0 < α) (Classical.propDecidable _)
        (fun h ↦ (isCdf_exponentiatedCdf μ h.2).toStieltjesFunction.measure)
        (fun _ ↦ 0) :=
  (rfl)

/-- On the valid domain `IsProbabilityMeasure μ` and `0 < α`, `exponentiatedMeasure μ α` is the
Lebesgue–Stieltjes measure of `isCdf_exponentiatedCdf μ hα`. -/
theorem exponentiatedMeasure_of_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) :
    exponentiatedMeasure μ α = (isCdf_exponentiatedCdf μ hα).toStieltjesFunction.measure := by
  rw [exponentiatedMeasure_def, dite_eq_left ⟨inferInstance, hα⟩]

/-- For nonpositive exponent `α ≤ 0`, `exponentiatedMeasure μ α` vanishes. -/
@[simp]
theorem exponentiatedMeasure_of_nonpos (μ : Measure ℝ) {α : ℝ} (hα : α ≤ 0) :
    exponentiatedMeasure μ α = 0 := by
  rw [exponentiatedMeasure_def, dite_eq_right fun h ↦ hα.not_gt h.2]

/-- If `μ` is not a probability measure, `exponentiatedMeasure μ α` vanishes. -/
theorem exponentiatedMeasure_of_not_isProbabilityMeasure {μ : Measure ℝ}
    (hμ : ¬ IsProbabilityMeasure μ) (α : ℝ) : exponentiatedMeasure μ α = 0 := by
  rw [exponentiatedMeasure_def, dite_eq_right fun h ↦ hμ h.1]

/-- For a probability measure `μ` and positive exponent `α > 0`, `exponentiatedMeasure μ α` is a
probability measure. -/
theorem isProbabilityMeasure_exponentiatedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) : IsProbabilityMeasure (exponentiatedMeasure μ α) := by
  rw [exponentiatedMeasure_of_pos μ hα]
  exact (isCdf_exponentiatedCdf μ hα).isProbabilityMeasure_measure

/-- `exponentiatedMeasure μ α` is a probability measure if and only if `μ` is a probability measure
and `0 < α`. -/
@[simp]
theorem isProbabilityMeasure_exponentiatedMeasure_iff (μ : Measure ℝ) (α : ℝ) :
    IsProbabilityMeasure (exponentiatedMeasure μ α) ↔ IsProbabilityMeasure μ ∧ 0 < α := by
  constructor
  · intro hp
    by_contra h
    have hzero : exponentiatedMeasure μ α = 0 := by
      rw [exponentiatedMeasure_def, dite_eq_right h]
    rw [hzero] at hp
    exact not_isProbabilityMeasure_zero hp
  · rintro ⟨hμ, hα⟩
    exact isProbabilityMeasure_exponentiatedMeasure μ hα

/-- Cumulative distribution function of `exponentiatedMeasure μ α` for `IsProbabilityMeasure μ`
and `0 < α`. -/
@[simp, grind =]
theorem cdf_exponentiatedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    (x : ℝ) : cdf (exponentiatedMeasure μ α) x = (cdf μ x) ^ α := by
  rw [exponentiatedMeasure_of_pos μ hα, congrFun (isCdf_exponentiatedCdf μ hα).cdf_measure x,
    exponentiatedCdf_apply]

/-- Exponentiating a probability measure by `1` recovers the original measure. -/
theorem exponentiatedMeasure_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    exponentiatedMeasure μ 1 = μ := by
  have hprob : IsProbabilityMeasure (exponentiatedMeasure μ 1) :=
    isProbabilityMeasure_exponentiatedMeasure μ zero_lt_one
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_exponentiatedMeasure μ zero_lt_one x, Real.rpow_one]

/-- Iterated exponentiation multiplies exponents: `(μ ^ α) ^ β = μ ^ (α * β)` for `α, β > 0`. -/
theorem exponentiatedMeasure_exponentiatedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    exponentiatedMeasure (exponentiatedMeasure μ α) β = exponentiatedMeasure μ (α * β) := by
  have hprobα : IsProbabilityMeasure (exponentiatedMeasure μ α) :=
    isProbabilityMeasure_exponentiatedMeasure μ hα
  have hprobβ : IsProbabilityMeasure (exponentiatedMeasure (exponentiatedMeasure μ α) β) :=
    isProbabilityMeasure_exponentiatedMeasure (exponentiatedMeasure μ α) hβ
  have hprobαβ : IsProbabilityMeasure (exponentiatedMeasure μ (α * β)) :=
    isProbabilityMeasure_exponentiatedMeasure μ (mul_pos hα hβ)
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_exponentiatedMeasure (exponentiatedMeasure μ α) hβ x,
    cdf_exponentiatedMeasure μ hα x, cdf_exponentiatedMeasure μ (mul_pos hα hβ) x,
    ← Real.rpow_mul (cdf_nonneg μ x)]

/-- Exponentiating `μ` by a positive integer `d = Fintype.card ι` gives the law of the maximum of
`d` independent `μ`-distributed random variables. -/
theorem exponentiatedMeasure_natCast_eq_map_sup' {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    exponentiatedMeasure μ (Fintype.card ι) =
      P.map (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hprob_exp : IsProbabilityMeasure (exponentiatedMeasure μ (Fintype.card ι)) :=
    isProbabilityMeasure_exponentiatedMeasure μ hd
  have hprob_P : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  have hmax : AEMeasurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) P := by
    simp_rw [Finset.sup'_univ_eq_ciSup]
    exact AEMeasurable.iSup fun i ↦ (hlaw i).aemeasurable
  have hprob_map :
      IsProbabilityMeasure (P.map fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hmax).mpr hprob_P
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_exponentiatedMeasure μ hd x, Real.rpow_natCast,
    TauCeti.Probability.cdf_max_iid hindep hlaw x]

/-- If `μ` assigns zero mass to `(-∞, c]`, so does `exponentiatedMeasure μ α`. -/
theorem exponentiatedMeasure_measure_Iic_eq_zero (μ : Measure ℝ) (α : ℝ) {c : ℝ}
    (hc : μ (Set.Iic c) = 0) : exponentiatedMeasure μ α (Set.Iic c) = 0 := by
  by_cases h : IsProbabilityMeasure μ ∧ 0 < α
  · rcases h with ⟨hμ, hα⟩
    have hprob : IsProbabilityMeasure (exponentiatedMeasure μ α) :=
      isProbabilityMeasure_exponentiatedMeasure μ hα
    have hcdf : cdf μ c = 0 := by
      rw [cdf_eq_real, measureReal_def, hc, ENNReal.toReal_zero]
    rw [← measureReal_eq_zero_iff, ← cdf_eq_real, cdf_exponentiatedMeasure μ hα c, hcdf,
      Real.zero_rpow hα.ne']
  · rw [exponentiatedMeasure_def, dite_eq_right h]
    simp

/-- If `μ` is concentrated on `(0, ∞)`, so is `exponentiatedMeasure μ α`. -/
theorem ae_pos_exponentiatedMeasure (μ : Measure ℝ) (α : ℝ) (hμ : ∀ᵐ x ∂μ, 0 < x) :
    ∀ᵐ x ∂exponentiatedMeasure μ α, 0 < x := by
  have h0 : μ (Set.Iic 0) = 0 := by
    rw [ae_iff] at hμ
    simpa only [not_lt, ← Set.Iic_def] using hμ
  rw [ae_iff]
  simpa only [not_lt, ← Set.Iic_def] using exponentiatedMeasure_measure_Iic_eq_zero μ α h0

/-- Strict monotonicity of `cdf μ` on `s` transfers to `cdf (exponentiatedMeasure μ α)` for `α > 0`.
-/
theorem strictMonoOn_cdf_exponentiatedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) {s : Set ℝ} (hs : StrictMonoOn (cdf μ) s) :
    StrictMonoOn (cdf (exponentiatedMeasure μ α)) s := by
  intro x hx y hy hxy
  rw [cdf_exponentiatedMeasure μ hα x, cdf_exponentiatedMeasure μ hα y]
  exact Real.rpow_lt_rpow (cdf_nonneg μ x) (hs hx hy hxy) hα

/-- Atomlessness (`NullSingletonClass`) transfers from `μ` to `exponentiatedMeasure μ α`. -/
instance instNullSingletonClassExponentiatedMeasure (μ : Measure ℝ) (α : ℝ)
    [NullSingletonClass μ] :
    NullSingletonClass (exponentiatedMeasure μ α) := by
  by_cases h : IsProbabilityMeasure μ ∧ 0 < α
  · rcases h with ⟨hμ, hα⟩
    have hprob : IsProbabilityMeasure (exponentiatedMeasure μ α) :=
      isProbabilityMeasure_exponentiatedMeasure μ hα
    have hcont : Continuous (cdf (exponentiatedMeasure μ α)) := by
      have hfn : (cdf (exponentiatedMeasure μ α) : ℝ → ℝ) = fun x ↦ (cdf μ x) ^ α :=
        funext (cdf_exponentiatedMeasure μ hα)
      rw [hfn]
      exact (Measure.continuous_cdf_of_noAtoms μ).rpow_const fun _ ↦ Or.inr hα.le
    exact ⟨fun x ↦ (Measure.continuousAt_cdf_iff (exponentiatedMeasure μ α) x).mp
      hcont.continuousAt⟩
  · rw [exponentiatedMeasure_def, dite_eq_right h]
    exact ⟨fun x ↦ by simp⟩

end ExponentiatedMeasure

/-! ### 2. Exponentiated density functions and half-line density reconstruction -/

section ExponentiatedDensity

/-- Real-valued exponentiated probability density `α * (F x) ^ (α - 1) * f x` on `{x | 0 < F x}`
for `α > 0`, and `0` elsewhere. -/
def exponentiatedPDFReal (F f : ℝ → ℝ) (α x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < F x then α * (F x) ^ (α - 1) * f x else 0

/-- Definitional expansion of `ProbabilityTheory.exponentiatedPDFReal`. -/
theorem exponentiatedPDFReal_def (F f : ℝ → ℝ) (α x : ℝ) :
    exponentiatedPDFReal F f α x =
      if 0 < α ∧ 0 < F x then α * (F x) ^ (α - 1) * f x else 0 :=
  (rfl)

/-- Extended nonnegative exponentiated probability density `ENNReal.ofReal ∘ exponentiatedPDFReal`.
-/
def exponentiatedPDF (F f : ℝ → ℝ) (α x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exponentiatedPDFReal F f α x)

/-- Definitional expansion of `ProbabilityTheory.exponentiatedPDF`. -/
theorem exponentiatedPDF_def (F f : ℝ → ℝ) (α x : ℝ) :
    exponentiatedPDF F f α x = ENNReal.ofReal (exponentiatedPDFReal F f α x) :=
  (rfl)

/-- Coercion identity expressing `exponentiatedPDF` as `ENNReal.ofReal` of `exponentiatedPDFReal`.
-/
theorem exponentiatedPDF_eq_ofReal (F f : ℝ → ℝ) (α x : ℝ) :
    exponentiatedPDF F f α x = ENNReal.ofReal (exponentiatedPDFReal F f α x) :=
  (rfl)

/-- Explicit formula for `exponentiatedPDFReal F f α x` when `0 < α` and `0 < F x`. -/
@[simp, grind =]
theorem exponentiatedPDFReal_of_pos {F f : ℝ → ℝ} {α x : ℝ} (hα : 0 < α) (hF : 0 < F x) :
    exponentiatedPDFReal F f α x = α * (F x) ^ (α - 1) * f x := by
  rw [exponentiatedPDFReal_def, ite_eq_left ⟨hα, hF⟩]

/-- `exponentiatedPDFReal` vanishes when the exponent `α` is nonpositive. -/
@[simp]
theorem exponentiatedPDFReal_of_nonpos_exp (F f : ℝ → ℝ) {α : ℝ} (hα : α ≤ 0) (x : ℝ) :
    exponentiatedPDFReal F f α x = 0 := by
  rw [exponentiatedPDFReal_def, ite_eq_right fun h ↦ hα.not_gt h.1]

/-- `exponentiatedPDFReal` vanishes wherever `F x ≤ 0`. -/
@[simp]
theorem exponentiatedPDFReal_of_cdf_nonpos {F : ℝ → ℝ} (f : ℝ → ℝ) (α : ℝ) {x : ℝ}
    (hF : F x ≤ 0) : exponentiatedPDFReal F f α x = 0 := by
  rw [exponentiatedPDFReal_def, ite_eq_right fun h ↦ hF.not_gt h.2]

/-- `exponentiatedPDFReal` is nonnegative wherever `f x` is nonnegative. -/
theorem exponentiatedPDFReal_nonneg {F f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (α x : ℝ) :
    0 ≤ exponentiatedPDFReal F f α x := by
  rw [exponentiatedPDFReal_def]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg h.1.le (Real.rpow_nonneg h.2.le _)) (hf x)
  · exact le_rfl

/-- Borel measurability of `exponentiatedPDFReal F f α` from measurability of `F` and `f`. -/
@[fun_prop]
theorem measurable_exponentiatedPDFReal {F f : ℝ → ℝ} (hF : Measurable F) (hf : Measurable f)
    (α : ℝ) : Measurable (exponentiatedPDFReal F f α) := by
  change Measurable (fun x ↦ if 0 < α ∧ 0 < F x then α * (F x) ^ (α - 1) * f x else 0)
  refine Measurable.ite ?_ ?_ measurable_const
  · have hα_set : MeasurableSet {x : ℝ | 0 < α} := by
      by_cases hα : 0 < α <;> simp [hα]
    exact hα_set.inter (hF measurableSet_Ioi)
  · exact (measurable_const.mul (Measurable.pow_const hF (α - 1))).mul hf

/-- Borel measurability of `exponentiatedPDF F f α` from measurability of `F` and `f`. -/
@[fun_prop]
theorem measurable_exponentiatedPDF {F f : ℝ → ℝ} (hF : Measurable F) (hf : Measurable f)
    (α : ℝ) : Measurable (exponentiatedPDF F f α) :=
  (measurable_exponentiatedPDFReal hF hf α).ennreal_ofReal

private lemma eq_withDensity_of_hasDerivAt_Ioi_aux {F f : ℝ → ℝ} {a : ℝ} (hF : IsCdf F)
    (hFa : ∀ x ≤ a, F x = 0) (hF_cont : ContinuousOn F (Set.Ici a))
    (hF_deriv : ∀ x > a, HasDerivAt F (f x) x) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nonpos : ∀ x ≤ a, f x = 0) :
    hF.toStieltjesFunction.measure = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      Integrable f volume ∧ ∫ x, f x = 1 := by
  have ha_mem : a ∈ Set.Ici a := Set.mem_Ici.mpr le_rfl
  have hIoi : IntegrableOn f (Set.Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg (hF_cont a ha_mem)
      (fun x hx ↦ hF_deriv x hx) (fun x _ ↦ hf_nonneg x) hF.tendsto_atTop
  have hint : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hfin := hIoi.2
    rw [hasFiniteIntegral_def] at hfin ⊢
    have hEq : (fun x ↦ ‖f x‖ₑ) = (Set.Ioi a).indicator (fun x ↦ ‖f x‖ₑ) := by
      funext x
      by_cases hx : x ∈ Set.Ioi a
      · simp [hx]
      · simp [hx, hf_nonpos x (not_lt.mp hx)]
    rw [hEq, lintegral_indicator measurableSet_Ioi]
    exact hfin
  have hint_eq : ∫ x, f x = 1 := by
    have h1 : ∫ x in Set.Ioi a, f x = ∫ x, f x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf_nonpos x (not_lt.mp hx)
    have h2 : ∫ x in Set.Ioi a, f x = 1 - F a :=
      integral_Ioi_of_hasDerivAt_of_nonneg (hF_cont a ha_mem)
        (fun x hx ↦ hF_deriv x hx) (fun x _ ↦ hf_nonneg x) hF.tendsto_atTop
    rw [← h1, h2, hFa a le_rfl, sub_zero]
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nonneg), hint_eq,
      ENNReal.ofReal_one]
  have hμ_prob : IsProbabilityMeasure hF.toStieltjesFunction.measure :=
    hF.isProbabilityMeasure_measure
  refine ⟨?_, hint, hint_eq⟩
  apply Measure.eq_of_cdf
  ext x
  rw [congrFun hF.cdf_measure x, cdf_eq_real,
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal (ae_of_all _ hf_nonneg)
      measurableSet_Iic.nullMeasurableSet hf_meas.aemeasurable]
  by_cases hxa : x ≤ a
  · rw [hFa x hxa]
    symm
    exact integral_eq_zero_of_ae
      ((ae_restrict_mem measurableSet_Iic).mono fun t ht ↦ hf_nonpos t (ht.trans hxa))
  · have hax : a < x := not_le.mp hxa
    have hunion : Set.Iic a ∪ Set.Ioc a x = Set.Iic x := Iic_union_Ioc_eq_Iic hax.le
    rw [← hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn
      hint.integrableOn]
    have hleft : ∫ t in Set.Iic a, f t = 0 :=
      integral_eq_zero_of_ae
        ((ae_restrict_mem measurableSet_Iic).mono fun t ht ↦ hf_nonpos t ht)
    have hint_ab : IntervalIntegrable f volume a x := hint.intervalIntegrable
    have hright : ∫ t in Set.Ioc a x, f t = F x - F a := by
      rw [← intervalIntegral.integral_of_le hax.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax.le
        (hF_cont.mono Icc_subset_Ici_self) (fun t ht ↦ hF_deriv t ht.1) hint_ab
    rw [hleft, zero_add, hright, hFa a le_rfl, sub_zero]

/-- If `F` is a CDF vanishing on `(-∞, 0]`, continuous on `[0, ∞)`, and differentiable on `(0, ∞)`
with measurable nonnegative derivative `f` vanishing on `(-∞, 0]`, then the Lebesgue–Stieltjes
measure of `F` equals `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem eq_withDensity_of_hasDerivAt_Ioi {F f : ℝ → ℝ} (hF : IsCdf F) (hF0 : ∀ x ≤ 0, F x = 0)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_deriv : ∀ x > 0, HasDerivAt F (f x) x)
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nonpos : ∀ x ≤ 0, f x = 0) :
    hF.toStieltjesFunction.measure = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
  (eq_withDensity_of_hasDerivAt_Ioi_aux hF hF0 hF_cont hF_deriv hf_meas hf_nonneg hf_nonpos).1

/-- Under the hypotheses of `eq_withDensity_of_hasDerivAt_Ioi`, `f` is Lebesgue integrable on `ℝ`.
-/
theorem integrable_of_hasDerivAt_Ioi {F f : ℝ → ℝ} (hF : IsCdf F) (hF0 : ∀ x ≤ 0, F x = 0)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_deriv : ∀ x > 0, HasDerivAt F (f x) x)
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nonpos : ∀ x ≤ 0, f x = 0) :
    Integrable f volume :=
  (eq_withDensity_of_hasDerivAt_Ioi_aux hF hF0 hF_cont hF_deriv hf_meas hf_nonneg hf_nonpos).2.1

/-- Under the hypotheses of `eq_withDensity_of_hasDerivAt_Ioi`, `f` integrates to `1` over `ℝ`. -/
theorem integral_eq_one_of_hasDerivAt_Ioi {F f : ℝ → ℝ} (hF : IsCdf F) (hF0 : ∀ x ≤ 0, F x = 0)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_deriv : ∀ x > 0, HasDerivAt F (f x) x)
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_nonpos : ∀ x ≤ 0, f x = 0) :
    ∫ x, f x = 1 :=
  (eq_withDensity_of_hasDerivAt_Ioi_aux hF hF0 hF_cont hF_deriv hf_meas hf_nonneg hf_nonpos).2.2

private lemma exponentiated_density_triple (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {α : ℝ} (hα : 0 < α) (hμ0 : μ (Set.Iic 0) = 0) (hcont : ContinuousOn (cdf μ) (Set.Ici 0))
    (hderiv : ∀ x > 0, HasDerivAt (cdf μ) (f x) x) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) :
    exponentiatedMeasure μ α = volume.withDensity (exponentiatedPDF (cdf μ) f α) ∧
      Integrable (exponentiatedPDFReal (cdf μ) f α) volume ∧
      ∫ x, exponentiatedPDFReal (cdf μ) f α x = 1 := by
  have hcdf0 : ∀ x ≤ 0, cdf μ x = 0 := by
    intro x hx
    rw [cdf_eq_real, measureReal_def, measure_mono_null (Set.Iic_subset_Iic.mpr hx) hμ0,
      ENNReal.toReal_zero]
  have hcdf_cont_all : Continuous (cdf μ) := by
    have hleft : ContinuousOn (cdf μ) (Set.Iic 0) :=
      continuousOn_const.congr fun x hx ↦ hcdf0 x hx
    exact continuous_iff_continuousAt.mpr fun x ↦
      (ContinuousOn.union_of_isClosed hleft hcont isClosed_Iic isClosed_Ici).continuousAt
        (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  let S : Set ℝ := {x : ℝ | cdf μ x = 0}
  have hS_ne : S.Nonempty := ⟨0, hcdf0 0 le_rfl⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    refine ⟨M, fun x (hx : cdf μ x = 0) ↦ le_of_not_gt fun hMx ↦ ?_⟩
    have hgt := hM x hMx.le
    linarith
  have hS_cl : IsClosed S := isClosed_singleton.preimage hcdf_cont_all
  let a : ℝ := sSup S
  have ha_nonneg : 0 ≤ a := le_csSup hS_bdd (hcdf0 0 le_rfl)
  have ha_mem : cdf μ a = 0 := hS_cl.csSup_mem hS_ne hS_bdd
  have hF_le_a : ∀ x ≤ a, cdf μ x = 0 := fun x hx ↦
    le_antisymm ((monotone_cdf μ hx).trans_eq ha_mem) (cdf_nonneg μ x)
  have hF_gt_a : ∀ x > a, 0 < cdf μ x := by
    intro x hx
    refine lt_of_le_of_ne (cdf_nonneg μ x) fun hzero ↦ ?_
    exact hx.not_ge (le_csSup hS_bdd hzero.symm)
  have hG_cdf : IsCdf (exponentiatedCdf μ α) := isCdf_exponentiatedCdf μ hα
  have hGa : ∀ x ≤ a, exponentiatedCdf μ α x = 0 := by
    intro x hx
    rw [exponentiatedCdf_apply, hF_le_a x hx, Real.zero_rpow hα.ne']
  have hG_cont : ContinuousOn (exponentiatedCdf μ α) (Set.Ici a) := by
    rw [exponentiatedCdf_def]
    exact (hcdf_cont_all.rpow_const fun _ ↦ Or.inr hα.le).continuousOn
  have hG_deriv : ∀ x > a, HasDerivAt (exponentiatedCdf μ α)
      (exponentiatedPDFReal (cdf μ) f α x) x := by
    intro x hx
    have hx0 : 0 < x := ha_nonneg.trans_lt hx
    have hFx : 0 < cdf μ x := hF_gt_a x hx
    rw [exponentiatedPDFReal_of_pos hα hFx, exponentiatedCdf_def]
    exact ((hderiv x hx0).rpow_const (Or.inl hFx.ne')).congr_deriv (by ring)
  have hg_meas : Measurable (exponentiatedPDFReal (cdf μ) f α) :=
    measurable_exponentiatedPDFReal (monotone_cdf μ).measurable hf_meas α
  have hg_nn : ∀ x, 0 ≤ exponentiatedPDFReal (cdf μ) f α x :=
    exponentiatedPDFReal_nonneg hf_nonneg α
  have hg_np : ∀ x ≤ a, exponentiatedPDFReal (cdf μ) f α x = 0 := fun x hx ↦
    exponentiatedPDFReal_of_cdf_nonpos f α (hF_le_a x hx).le
  obtain ⟨hmeas, hint, hint1⟩ :=
    eq_withDensity_of_hasDerivAt_Ioi_aux hG_cdf hGa hG_cont hG_deriv hg_meas hg_nn hg_np
  refine ⟨?_, hint, hint1⟩
  rw [exponentiatedMeasure_of_pos μ hα, hmeas]
  rfl

/-- Density presentation of `exponentiatedMeasure μ α` on `(0, ∞)` when `μ` is carried by `(0, ∞)`
and `cdf μ` is continuous on `[0, ∞)` and differentiable on `(0, ∞)` with derivative `f`. -/
theorem exponentiatedMeasure_eq_withDensity_of_continuousOn_Ioi (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α) (hμ0 : μ (Set.Iic 0) = 0)
    (hcont : ContinuousOn (cdf μ) (Set.Ici 0)) (hderiv : ∀ x > 0, HasDerivAt (cdf μ) (f x) x)
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    exponentiatedMeasure μ α = volume.withDensity (exponentiatedPDF (cdf μ) f α) :=
  (exponentiated_density_triple μ hα hμ0 hcont hderiv hf_meas hf_nonneg).1

/-- Integrability of `exponentiatedPDFReal (cdf μ) f α` under the hypotheses of
`exponentiatedMeasure_eq_withDensity_of_continuousOn_Ioi`. -/
theorem integrable_exponentiatedPDFReal (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {α : ℝ} (hα : 0 < α) (hμ0 : μ (Set.Iic 0) = 0) (hcont : ContinuousOn (cdf μ) (Set.Ici 0))
    (hderiv : ∀ x > 0, HasDerivAt (cdf μ) (f x) x) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) : Integrable (exponentiatedPDFReal (cdf μ) f α) volume :=
  (exponentiated_density_triple μ hα hμ0 hcont hderiv hf_meas hf_nonneg).2.1

/-- Unit-mass normalization `∫ x, exponentiatedPDFReal (cdf μ) f α x = 1`. -/
theorem integral_exponentiatedPDFReal_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {α : ℝ} (hα : 0 < α) (hμ0 : μ (Set.Iic 0) = 0) (hcont : ContinuousOn (cdf μ) (Set.Ici 0))
    (hderiv : ∀ x > 0, HasDerivAt (cdf μ) (f x) x) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) : ∫ x, exponentiatedPDFReal (cdf μ) f α x = 1 :=
  (exponentiated_density_triple μ hα hμ0 hcont hderiv hf_meas hf_nonneg).2.2

/-- Any random variable with law `exponentiatedMeasure μ α` admits a Lebesgue density under the
regularity hypotheses of `exponentiatedMeasure_eq_withDensity_of_continuousOn_Ioi`. -/
theorem hasPDF_of_hasLaw_exponentiatedMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hμ0 : μ (Set.Iic 0) = 0) (hcont : ContinuousOn (cdf μ) (Set.Ici 0))
    (hderiv : ∀ x > 0, HasDerivAt (cdf μ) (f x) x) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hX : HasLaw X (exponentiatedMeasure μ α) P) :
    HasPDF X P volume := by
  rw [exponentiatedMeasure_eq_withDensity_of_continuousOn_Ioi μ hα hμ0 hcont hderiv hf_meas
    hf_nonneg] at hX
  exact hX.hasPDF
    (measurable_exponentiatedPDF (monotone_cdf μ).measurable hf_meas α).aemeasurable

/-- The canonical Lebesgue density of a random variable with law `exponentiatedMeasure μ α` agrees
almost everywhere with `exponentiatedPDF (cdf μ) f α`. -/
theorem pdf_eq_exponentiatedPDF_of_hasLaw_exponentiatedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hμ0 : μ (Set.Iic 0) = 0) (hcont : ContinuousOn (cdf μ) (Set.Ici 0))
    (hderiv : ∀ x > 0, HasDerivAt (cdf μ) (f x) x) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hX : HasLaw X (exponentiatedMeasure μ α) P) :
    pdf X P volume =ᵐ[volume] exponentiatedPDF (cdf μ) f α := by
  rw [exponentiatedMeasure_eq_withDensity_of_continuousOn_Ioi μ hα hμ0 hcont hderiv hf_meas
    hf_nonneg] at hX
  exact hX.pdf_eq
    (measurable_exponentiatedPDF (monotone_cdf μ).measurable hf_meas α).aemeasurable

end ExponentiatedDensity

/-! ### 3. Survival, hazard factorization, stochastic dominance, and quantiles -/

section SurvivalHazardOrderQuantile

/-- Survival function `1 - (cdf μ x) ^ α` of `exponentiatedMeasure μ α` for `IsProbabilityMeasure μ`
and `0 < α`. -/
theorem survivalFun_exponentiatedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) (x : ℝ) : survivalFun (exponentiatedMeasure μ α) x = 1 - (cdf μ x) ^ α := by
  rw [survivalFun_def, cdf_exponentiatedMeasure μ hα x]

/-- Hazard rate `exponentiatedPDFReal F f α x / (1 - (F x) ^ α)` of an exponentiated distribution.
-/
def exponentiatedHazard (F f : ℝ → ℝ) (α x : ℝ) : ℝ :=
  exponentiatedPDFReal F f α x / (1 - (F x) ^ α)

/-- Function-level unfolding of `ProbabilityTheory.exponentiatedHazard`. -/
theorem exponentiatedHazard_def (F f : ℝ → ℝ) (α : ℝ) :
    exponentiatedHazard F f α = fun x ↦ exponentiatedPDFReal F f α x / (1 - (F x) ^ α) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.exponentiatedHazard`. -/
@[simp, grind =]
theorem exponentiatedHazard_apply (F f : ℝ → ℝ) (α x : ℝ) :
    exponentiatedHazard F f α x = exponentiatedPDFReal F f α x / (1 - (F x) ^ α) :=
  (rfl)

/-- Factorization of `exponentiatedHazard F f α x` in terms of the baseline hazard `f x / (1 - F x)`
for `0 < α`, `0 < F x`, and `F x < 1`. -/
theorem exponentiatedHazard_eq_mul_hazard {F f : ℝ → ℝ} {α x : ℝ} (hα : 0 < α) (hF0 : 0 < F x)
    (hF1 : F x < 1) :
    exponentiatedHazard F f α x =
      (α * (F x) ^ (α - 1) * (1 - F x) / (1 - (F x) ^ α)) * (f x / (1 - F x)) := by
  have hS : 1 - F x ≠ 0 := (sub_pos.mpr hF1).ne'
  have hnum : α * (F x) ^ (α - 1) * (1 - F x) * f x = (α * (F x) ^ (α - 1) * f x) * (1 - F x) := by
    ring
  rw [exponentiatedHazard_apply, exponentiatedPDFReal_of_pos hα hF0, div_mul_div_comm, hnum,
    mul_div_mul_right _ _ hS]

/-- First-order stochastic dominance: for `1 ≤ α`, `cdf (exponentiatedMeasure μ α) x ≤ cdf μ x`.
-/
theorem cdf_exponentiatedMeasure_le_cdf_of_one_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 ≤ α) (x : ℝ) : cdf (exponentiatedMeasure μ α) x ≤ cdf μ x := by
  rw [cdf_exponentiatedMeasure μ (zero_lt_one.trans_le hα) x]
  exact Real.rpow_le_self_of_le_one (cdf_nonneg μ x) (cdf_le_one μ x) hα

/-- Reverse stochastic dominance: for `0 < α ≤ 1`, `cdf μ x ≤ cdf (exponentiatedMeasure μ α) x`.
-/
theorem cdf_le_cdf_exponentiatedMeasure_of_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    cdf μ x ≤ cdf (exponentiatedMeasure μ α) x := by
  rw [cdf_exponentiatedMeasure μ hα0 x]
  exact Real.self_le_rpow_of_le_one (cdf_nonneg μ x) (cdf_le_one μ x) hα1

/-- Antitonicity of `α ↦ cdf (exponentiatedMeasure μ α) x` in the shape exponent `α ∈ (0, ∞)`. -/
theorem cdf_exponentiatedMeasure_anti_exp (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    AntitoneOn (fun α ↦ cdf (exponentiatedMeasure μ α) x) (Set.Ioi 0) := by
  intro α hα β hβ hab
  dsimp only
  rw [cdf_exponentiatedMeasure μ hα x, cdf_exponentiatedMeasure μ hβ x]
  exact Real.rpow_le_rpow_of_exponent_ge' (cdf_nonneg μ x) (cdf_le_one μ x) (le_of_lt hα) hab

/-- Pointwise exponent monotonicity: if `0 < α ≤ β`, then
`cdf (exponentiatedMeasure μ β) x ≤ cdf (exponentiatedMeasure μ α) x`. -/
theorem cdf_exponentiatedMeasure_le_of_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 < α) (hab : α ≤ β) (x : ℝ) :
    cdf (exponentiatedMeasure μ β) x ≤ cdf (exponentiatedMeasure μ α) x :=
  cdf_exponentiatedMeasure_anti_exp μ x hα (hα.trans_le hab) hab

/-- Generalized quantile transformation: for `IsProbabilityMeasure μ`, `0 < α`, and `u ∈ [0, 1]`,
`genInvCdf (cdf (exponentiatedMeasure μ α)) u = genInvCdf (cdf μ) (u ^ (1 / α))`. -/
theorem genInvCdf_exponentiatedMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] {α u : ℝ}
    (hα : 0 < α) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    genInvCdf (cdf (exponentiatedMeasure μ α)) u = genInvCdf (cdf μ) (u ^ (1 / α)) := by
  have hd : IsDistortionFun (fun t : ℝ ↦ t ^ α) := isDistortionFun_rpow hα
  have hcdf : (cdf (exponentiatedMeasure μ α) : ℝ → ℝ) = (fun t : ℝ ↦ t ^ α) ∘ cdf μ :=
    funext (cdf_exponentiatedMeasure μ hα)
  have hpow_mem : u ^ (1 / α) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hu0 _, Real.rpow_le_one hu0 hu1 (by positivity)⟩
  have hq : distortionQuantile (fun t : ℝ ↦ t ^ α) u = u ^ (1 / α) := by
    refine le_antisymm ?_ ?_
    · rw [hd.unitQuantile_le_iff hu1 hpow_mem, ← Real.rpow_mul hu0, one_div_mul_cancel hα.ne',
        Real.rpow_one]
    · have hle := (hd.unitQuantile_le_iff hu1 (hd.unitQuantile_mem_Icc hu1)).mp le_rfl
      calc
        u ^ (1 / α) ≤ ((distortionQuantile (fun t : ℝ ↦ t ^ α) u) ^ α) ^ (1 / α) :=
          Real.rpow_le_rpow hu0 hle (by positivity)
        _ = distortionQuantile (fun t : ℝ ↦ t ^ α) u := by
          rw [← Real.rpow_mul (hd.unitQuantile_mem_Icc hu1).1, mul_one_div_cancel hα.ne',
            Real.rpow_one]
  rw [hcdf, hd.genInvCdf_comp (isCdf_cdf μ) hu1, hq]

end SurvivalHazardOrderQuantile

/-! ### 4. The Gupta–Kundu exponentiated exponential distribution -/

section ExponentiatedExponential

/-- Real-valued probability density of the exponentiated exponential distribution with rate `rate`
and shape `shape`: `shape * rate * (1 - exp (-rate * x)) ^ (shape - 1) * exp (-rate * x)` for
`rate, shape, x > 0`, and `0` otherwise. -/
def expExpPDFReal (rate shape x : ℝ) : ℝ :=
  if 0 < rate ∧ 0 < shape ∧ 0 < x then
    shape * rate * (1 - Real.exp (-rate * x)) ^ (shape - 1) * Real.exp (-rate * x)
  else 0

/-- Definitional expansion of `ProbabilityTheory.expExpPDFReal`. -/
theorem expExpPDFReal_def (rate shape x : ℝ) :
    expExpPDFReal rate shape x =
      if 0 < rate ∧ 0 < shape ∧ 0 < x then
        shape * rate * (1 - Real.exp (-rate * x)) ^ (shape - 1) * Real.exp (-rate * x)
      else 0 :=
  (rfl)

/-- Extended nonnegative probability density `ENNReal.ofReal ∘ expExpPDFReal` of the exponentiated
exponential distribution. -/
def expExpPDF (rate shape x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (expExpPDFReal rate shape x)

/-- Definitional expansion of `ProbabilityTheory.expExpPDF`. -/
theorem expExpPDF_def (rate shape x : ℝ) :
    expExpPDF rate shape x = ENNReal.ofReal (expExpPDFReal rate shape x) :=
  (rfl)

/-- Coercion identity expressing `expExpPDF` as `ENNReal.ofReal` of `expExpPDFReal`. -/
theorem expExpPDF_eq_ofReal (rate shape x : ℝ) :
    expExpPDF rate shape x = ENNReal.ofReal (expExpPDFReal rate shape x) :=
  (rfl)

/-- Two-parameter exponentiated exponential distribution
`exponentiatedMeasure (expMeasure rate) shape`. -/
def expExpMeasure (rate shape : ℝ) : Measure ℝ :=
  exponentiatedMeasure (expMeasure rate) shape

/-- Definitional expansion of `ProbabilityTheory.expExpMeasure`. -/
theorem expExpMeasure_def (rate shape : ℝ) :
    expExpMeasure rate shape = exponentiatedMeasure (expMeasure rate) shape :=
  (rfl)

/-- Explicit formula for `expExpPDFReal rate shape x` when `rate`, `shape`, and `x` are positive.
-/
@[simp, grind =]
theorem expExpPDFReal_of_pos {rate shape x : ℝ} (hrate : 0 < rate) (hshape : 0 < shape)
    (hx : 0 < x) :
    expExpPDFReal rate shape x =
      shape * rate * (1 - Real.exp (-rate * x)) ^ (shape - 1) * Real.exp (-rate * x) := by
  rw [expExpPDFReal_def, ite_eq_left ⟨hrate, hshape, hx⟩]

/-- `expExpPDFReal` vanishes on the nonpositive half-line `x ≤ 0`. -/
@[simp]
theorem expExpPDFReal_of_nonpos (rate shape : ℝ) {x : ℝ} (hx : x ≤ 0) :
    expExpPDFReal rate shape x = 0 := by
  rw [expExpPDFReal_def, ite_eq_right fun h ↦ hx.not_gt h.2.2]

/-- `expExpPDFReal` vanishes when the rate parameter is nonpositive. -/
@[simp]
theorem expExpPDFReal_of_rate_nonpos {rate : ℝ} (hrate : rate ≤ 0) (shape x : ℝ) :
    expExpPDFReal rate shape x = 0 := by
  rw [expExpPDFReal_def, ite_eq_right fun h ↦ hrate.not_gt h.1]

/-- `expExpPDFReal` vanishes when the shape parameter is nonpositive. -/
@[simp]
theorem expExpPDFReal_of_shape_nonpos (rate : ℝ) {shape : ℝ} (hshape : shape ≤ 0) (x : ℝ) :
    expExpPDFReal rate shape x = 0 := by
  rw [expExpPDFReal_def, ite_eq_right fun h ↦ hshape.not_gt h.2.1]

/-- `expExpPDF` vanishes on the nonpositive half-line `x ≤ 0`. -/
@[simp]
theorem expExpPDF_of_nonpos (rate shape : ℝ) {x : ℝ} (hx : x ≤ 0) :
    expExpPDF rate shape x = 0 := by
  rw [expExpPDF_eq_ofReal, expExpPDFReal_of_nonpos rate shape hx, ENNReal.ofReal_zero]

/-- `expExpPDF` vanishes when the rate parameter is nonpositive. -/
@[simp]
theorem expExpPDF_of_rate_nonpos {rate : ℝ} (hrate : rate ≤ 0) (shape x : ℝ) :
    expExpPDF rate shape x = 0 := by
  rw [expExpPDF_eq_ofReal, expExpPDFReal_of_rate_nonpos hrate shape x, ENNReal.ofReal_zero]

/-- `expExpPDF` vanishes when the shape parameter is nonpositive. -/
@[simp]
theorem expExpPDF_of_shape_nonpos (rate : ℝ) {shape : ℝ} (hshape : shape ≤ 0) (x : ℝ) :
    expExpPDF rate shape x = 0 := by
  rw [expExpPDF_eq_ofReal, expExpPDFReal_of_shape_nonpos rate hshape x, ENNReal.ofReal_zero]

/-- `expExpPDFReal` is nonnegative everywhere. -/
theorem expExpPDFReal_nonneg (rate shape x : ℝ) : 0 ≤ expExpPDFReal rate shape x := by
  rw [expExpPDFReal_def]
  split_ifs with h
  · have hexp : Real.exp (-rate * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [h.1, h.2.2])
    exact mul_nonneg (mul_nonneg (mul_nonneg h.2.1.le h.1.le)
      (Real.rpow_nonneg (sub_nonneg.mpr hexp) _)) (Real.exp_pos _).le
  · exact le_rfl

/-- Borel measurability of `expExpPDFReal rate shape`. -/
@[fun_prop]
theorem measurable_expExpPDFReal (rate shape : ℝ) : Measurable (expExpPDFReal rate shape) := by
  change Measurable (fun x ↦ if 0 < rate ∧ 0 < shape ∧ 0 < x then
    shape * rate * (1 - Real.exp (-rate * x)) ^ (shape - 1) * Real.exp (-rate * x) else 0)
  refine Measurable.ite ?_ ?_ measurable_const
  · have hr_set : MeasurableSet {x : ℝ | 0 < rate} := by
      by_cases hr : 0 < rate <;> simp [hr]
    have hs_set : MeasurableSet {x : ℝ | 0 < shape} := by
      by_cases hs : 0 < shape <;> simp [hs]
    exact hr_set.inter (hs_set.inter measurableSet_Ioi)
  · have h1 : Measurable (fun x : ℝ ↦ 1 - Real.exp (-rate * x)) :=
      measurable_const.sub ((measurable_const.mul measurable_id).exp)
    exact (measurable_const.mul (Measurable.pow_const h1 (shape - 1))).mul
      ((measurable_const.mul measurable_id).exp)

/-- Borel measurability of `expExpPDF rate shape`. -/
@[fun_prop]
theorem measurable_expExpPDF (rate shape : ℝ) : Measurable (expExpPDF rate shape) :=
  (measurable_expExpPDFReal rate shape).ennreal_ofReal

/-- For nonpositive rate `rate ≤ 0`, `expExpMeasure rate shape` is the zero measure. -/
@[simp]
theorem expExpMeasure_of_rate_nonpos {rate : ℝ} (hrate : rate ≤ 0) (shape : ℝ) :
    expExpMeasure rate shape = 0 := by
  rw [expExpMeasure_def, expMeasure_of_nonpos hrate]
  exact exponentiatedMeasure_of_not_isProbabilityMeasure not_isProbabilityMeasure_zero shape

/-- For nonpositive shape `shape ≤ 0`, `expExpMeasure rate shape` is the zero measure. -/
@[simp]
theorem expExpMeasure_of_shape_nonpos (rate : ℝ) {shape : ℝ} (hshape : shape ≤ 0) :
    expExpMeasure rate shape = 0 := by
  rw [expExpMeasure_def, exponentiatedMeasure_of_nonpos _ hshape]

/-- For `0 < rate` and `0 < shape`, `expExpMeasure rate shape` is a probability measure. -/
theorem isProbabilityMeasure_expExpMeasure {rate shape : ℝ} (hrate : 0 < rate)
    (hshape : 0 < shape) : IsProbabilityMeasure (expExpMeasure rate shape) := by
  have hprob : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  rw [expExpMeasure_def]
  exact isProbabilityMeasure_exponentiatedMeasure (expMeasure rate) hshape

/-- `expExpMeasure rate shape` is a probability measure iff both `rate` and `shape` are positive.
-/
@[simp]
theorem isProbabilityMeasure_expExpMeasure_iff (rate shape : ℝ) :
    IsProbabilityMeasure (expExpMeasure rate shape) ↔ 0 < rate ∧ 0 < shape := by
  rw [expExpMeasure_def, isProbabilityMeasure_exponentiatedMeasure_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩,
    fun ⟨hrate, hshape⟩ ↦ ⟨isProbabilityMeasure_expMeasure hrate, hshape⟩⟩
  by_contra hrate
  rw [expMeasure_of_nonpos (not_lt.mp hrate)] at h1
  exact not_isProbabilityMeasure_zero h1

/-- On `(-∞, 0]`, the CDF of `expExpMeasure rate shape` (`rate, shape > 0`) vanishes. -/
@[simp]
theorem cdf_expExpMeasure_of_nonpos {rate shape : ℝ} (hrate : 0 < rate) (hshape : 0 < shape)
    {x : ℝ} (hx : x ≤ 0) : cdf (expExpMeasure rate shape) x = 0 := by
  have hprob : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  rw [expExpMeasure_def, cdf_exponentiatedMeasure (expMeasure rate) hshape x,
    cdf_expMeasure_eq hrate x]
  rcases hx.eq_or_lt with rfl | hneg
  · simp [Real.zero_rpow hshape.ne']
  · rw [ite_eq_right (not_le.mpr hneg), Real.zero_rpow hshape.ne']

/-- On `[0, ∞)`, the CDF of `expExpMeasure rate shape` (`rate, shape > 0`) equals
`(1 - Real.exp (-rate * x)) ^ shape`. -/
@[simp]
theorem cdf_expExpMeasure_of_nonneg {rate shape : ℝ} (hrate : 0 < rate) (hshape : 0 < shape)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (expExpMeasure rate shape) x = (1 - Real.exp (-rate * x)) ^ shape := by
  have hprob : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  rw [expExpMeasure_def, cdf_exponentiatedMeasure (expMeasure rate) hshape x,
    cdf_expMeasure_eq hrate x, ite_eq_left hx, neg_mul]

/-- Closed-form CDF of `expExpMeasure rate shape` across all of `ℝ`. -/
theorem cdf_expExpMeasure_eq {rate shape : ℝ} (hrate : 0 < rate) (hshape : 0 < shape) (x : ℝ) :
    cdf (expExpMeasure rate shape) x =
      if 0 ≤ x then (1 - Real.exp (-rate * x)) ^ shape else 0 := by
  split_ifs with hx
  · exact cdf_expExpMeasure_of_nonneg hrate hshape hx
  · exact cdf_expExpMeasure_of_nonpos hrate hshape (not_le.mp hx).le

private lemma hasDerivAt_cdf_expMeasure {rate x : ℝ} (hrate : 0 < rate) (hx : 0 < x) :
    HasDerivAt (cdf (expMeasure rate)) (exponentialPDFReal rate x) x := by
  have h1 : HasDerivAt (fun t ↦ 1 + -Real.exp (-(rate * t))) (rate * Real.exp (-(rate * x))) x := by
    simpa using (hasDerivAt_neg_exp_mul_exp (r := rate) (x := x)).const_add 1
  have heq : cdf (expMeasure rate) =ᶠ[𝓝 x] fun t ↦ 1 + -Real.exp (-(rate * t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [cdf_expMeasure_eq hrate t, ite_eq_left ht.le]
    ring
  rw [exponentialPDFReal, gammaPDFReal, ite_eq_left hx.le]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  exact h1.congr_of_eventuallyEq heq

private lemma expExpPDFReal_eq_exponentiatedPDFReal {rate shape : ℝ} (hrate : 0 < rate)
    (hshape : 0 < shape) (x : ℝ) :
    expExpPDFReal rate shape x =
      exponentiatedPDFReal (cdf (expMeasure rate)) (exponentialPDFReal rate) shape x := by
  by_cases hx : 0 < x
  · have hcdf_pos : 0 < cdf (expMeasure rate) x := by
      rw [cdf_expMeasure_eq hrate x, ite_eq_left hx.le]
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    rw [expExpPDFReal_of_pos hrate hshape hx, exponentiatedPDFReal_of_pos hshape hcdf_pos,
      cdf_expMeasure_eq hrate x, ite_eq_left hx.le, exponentialPDFReal, gammaPDFReal,
      ite_eq_left hx.le]
    simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, neg_mul]
    ring
  · have hx' : x ≤ 0 := not_lt.mp hx
    have hcdf_le : cdf (expMeasure rate) x ≤ 0 := by
      rw [cdf_expMeasure_eq hrate x]
      rcases hx'.eq_or_lt with rfl | hneg
      · simp
      · rw [ite_eq_right (not_le.mpr hneg)]
    rw [expExpPDFReal_of_nonpos rate shape hx',
      exponentiatedPDFReal_of_cdf_nonpos (exponentialPDFReal rate) shape hcdf_le]

/-- Lebesgue density presentation
`expExpMeasure rate shape = volume.withDensity (expExpPDF rate shape)`. -/
theorem expExpMeasure_eq_withDensity (rate shape : ℝ) :
    expExpMeasure rate shape = volume.withDensity (expExpPDF rate shape) := by
  by_cases h : 0 < rate ∧ 0 < shape
  · rcases h with ⟨hrate, hshape⟩
    have hprob : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
    have hμ0 : expMeasure rate (Set.Iic 0) = 0 := by
      have hae := TauCeti.Probability.ae_pos_expMeasure rate
      rw [ae_iff] at hae
      simpa only [not_lt, ← Set.Iic_def] using hae
    have hcont : ContinuousOn (cdf (expMeasure rate)) (Set.Ici 0) :=
      (Measure.continuous_cdf_of_noAtoms (expMeasure rate)).continuousOn
    have hbridge := exponentiatedMeasure_eq_withDensity_of_continuousOn_Ioi (expMeasure rate)
      hshape hμ0 hcont (fun x hx ↦ hasDerivAt_cdf_expMeasure hrate hx)
      (measurable_exponentialPDFReal rate) (exponentialPDFReal_nonneg hrate)
    rw [expExpMeasure_def, hbridge]
    congr 1
    funext x
    rw [expExpPDF_eq_ofReal, exponentiatedPDF_eq_ofReal,
      expExpPDFReal_eq_exponentiatedPDFReal hrate hshape x]
  · have hzero_meas : expExpMeasure rate shape = 0 := by
      by_cases hr : 0 < rate
      · exact expExpMeasure_of_shape_nonpos rate (not_lt.mp fun hs ↦ h ⟨hr, hs⟩)
      · exact expExpMeasure_of_rate_nonpos (not_lt.mp hr) shape
    have hzero_pdf : expExpPDF rate shape = 0 := by
      funext x
      by_cases hr : 0 < rate
      · exact expExpPDF_of_shape_nonpos rate (not_lt.mp fun hs ↦ h ⟨hr, hs⟩) x
      · exact expExpPDF_of_rate_nonpos (not_lt.mp hr) shape x
    rw [hzero_meas, hzero_pdf, withDensity_zero]

/-- `expExpPDFReal rate shape` is Lebesgue integrable on `ℝ` for all `rate, shape : ℝ`. -/
theorem integrable_expExpPDFReal (rate shape : ℝ) :
    Integrable (expExpPDFReal rate shape) volume := by
  have hmeas : Measurable (expExpPDFReal rate shape) := measurable_expExpPDFReal rate shape
  have hnn : 0 ≤ᵐ[volume] expExpPDFReal rate shape :=
    ae_of_all _ (expExpPDFReal_nonneg rate shape)
  by_cases h : 0 < rate ∧ 0 < shape
  · have hprob : IsProbabilityMeasure (expExpMeasure rate shape) :=
      isProbabilityMeasure_expExpMeasure h.1 h.2
    have hwith : expExpMeasure rate shape =
        volume.withDensity fun x ↦ ENNReal.ofReal (expExpPDFReal rate shape x) :=
      expExpMeasure_eq_withDensity rate shape
    exact TauCeti.MeasureTheory.integrable_of_eq_withDensity hwith hmeas.aemeasurable hnn
  · have hzero : expExpPDFReal rate shape = fun _ ↦ 0 := by
      funext x
      by_cases hr : 0 < rate
      · exact expExpPDFReal_of_shape_nonpos rate (not_lt.mp fun hs ↦ h ⟨hr, hs⟩) x
      · exact expExpPDFReal_of_rate_nonpos (not_lt.mp hr) shape x
    rw [hzero]
    exact integrable_zero ℝ ℝ volume

/-- For `0 < rate` and `0 < shape`, `expExpPDFReal rate shape` integrates to `1` over `ℝ`. -/
theorem integral_expExpPDFReal_eq_one {rate shape : ℝ} (hrate : 0 < rate) (hshape : 0 < shape) :
    ∫ x, expExpPDFReal rate shape x = 1 := by
  have hprob : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  have hμ0 : expMeasure rate (Set.Iic 0) = 0 := by
    have hae := TauCeti.Probability.ae_pos_expMeasure rate
    rw [ae_iff] at hae
    simpa only [not_lt, ← Set.Iic_def] using hae
  have hcont : ContinuousOn (cdf (expMeasure rate)) (Set.Ici 0) :=
    (Measure.continuous_cdf_of_noAtoms (expMeasure rate)).continuousOn
  have h1 := integral_exponentiatedPDFReal_eq_one (expMeasure rate) hshape hμ0 hcont
    (fun x hx ↦ hasDerivAt_cdf_expMeasure hrate hx) (measurable_exponentialPDFReal rate)
    (exponentialPDFReal_nonneg hrate)
  rw [← h1]
  exact integral_congr_ae
    (ae_of_all _ fun x ↦ expExpPDFReal_eq_exponentiatedPDFReal hrate hshape x)

/-- Any random variable with law `expExpMeasure rate shape` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_expExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {rate shape : ℝ} (hX : HasLaw X (expExpMeasure rate shape) P) :
    HasPDF X P volume := by
  rw [expExpMeasure_eq_withDensity rate shape] at hX
  exact hX.hasPDF (measurable_expExpPDF rate shape).aemeasurable

/-- The canonical Lebesgue density of a random variable with law `expExpMeasure rate shape` agrees
almost everywhere with `expExpPDF rate shape`. -/
theorem pdf_eq_expExpPDF_of_hasLaw_expExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {rate shape : ℝ} (hX : HasLaw X (expExpMeasure rate shape) P) :
    pdf X P volume =ᵐ[volume] expExpPDF rate shape := by
  rw [expExpMeasure_eq_withDensity rate shape] at hX
  exact hX.pdf_eq (measurable_expExpPDF rate shape).aemeasurable

/-- At shape `1`, `expExpMeasure rate 1` reduces to the exponential measure `expMeasure rate`. -/
theorem expExpMeasure_one (rate : ℝ) : expExpMeasure rate 1 = expMeasure rate := by
  by_cases hrate : 0 < rate
  · have hprob : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
    rw [expExpMeasure_def, exponentiatedMeasure_one]
  · rw [expExpMeasure_of_rate_nonpos (not_lt.mp hrate) 1, expMeasure_of_nonpos (not_lt.mp hrate)]

/-- The maximum of `d = Fintype.card ι` independent `expMeasure rate` (`rate > 0`) random variables
has law `expExpMeasure rate d`. -/
theorem expExpMeasure_natCast_eq_map_sup' {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {rate : ℝ} (hrate : 0 < rate) {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) :
    expExpMeasure rate (Fintype.card ι) =
      P.map (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) := by
  have hprob : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  rw [expExpMeasure_def, exponentiatedMeasure_natCast_eq_map_sup' hindep hlaw]

/-- On `[0, ∞)`, the survival function of `expExpMeasure rate shape` (`rate, shape > 0`) equals
`1 - (1 - Real.exp (-rate * x)) ^ shape`. -/
theorem survivalFun_expExpMeasure_of_nonneg {rate shape x : ℝ} (hrate : 0 < rate)
    (hshape : 0 < shape) (hx : 0 ≤ x) :
    survivalFun (expExpMeasure rate shape) x = 1 - (1 - Real.exp (-rate * x)) ^ shape := by
  rw [survivalFun_def, cdf_expExpMeasure_of_nonneg hrate hshape hx]

/-- Closed-form quantile function `-Real.log (1 - u ^ (1 / shape)) / rate` of
`expExpMeasure rate shape` for `rate, shape > 0` and `u ∈ (0, 1)`. -/
theorem genInvCdf_expExpMeasure {rate shape u : ℝ} (hrate : 0 < rate) (hshape : 0 < shape)
    (hu0 : 0 < u) (hu1 : u < 1) :
    genInvCdf (cdf (expExpMeasure rate shape)) u = -Real.log (1 - u ^ (1 / shape)) / rate := by
  have hprob : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  have hprob_ee : IsProbabilityMeasure (expExpMeasure rate shape) :=
    isProbabilityMeasure_expExpMeasure hrate hshape
  have hupow_pos : 0 < u ^ (1 / shape) := Real.rpow_pos_of_pos hu0 _
  have hupow_lt : u ^ (1 / shape) < 1 := Real.rpow_lt_one hu0.le hu1 (by positivity)
  have hsub_pos : 0 < 1 - u ^ (1 / shape) := sub_pos.mpr hupow_lt
  have hsub_lt : 1 - u ^ (1 / shape) < 1 := by linarith
  let q : ℝ := -Real.log (1 - u ^ (1 / shape)) / rate
  have hq_pos : 0 < q := div_pos (neg_pos.mpr (Real.log_neg hsub_pos hsub_lt)) hrate
  have hcdf_q : cdf (expExpMeasure rate shape) q = u := by
    rw [cdf_expExpMeasure_of_nonneg hrate hshape hq_pos.le]
    have hmul : -rate * q = Real.log (1 - u ^ (1 / shape)) := by
      dsimp only [q]
      field_simp [hrate.ne']
    rw [hmul, Real.exp_log hsub_pos, sub_sub_cancel, ← Real.rpow_mul hu0.le,
      one_div_mul_cancel hshape.ne', Real.rpow_one]
  have hstrict : StrictMonoOn (cdf (expExpMeasure rate shape)) (Set.Ici 0) := by
    rw [expExpMeasure_def]
    refine strictMonoOn_cdf_exponentiatedMeasure (expMeasure rate) hshape ?_
    intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    rw [cdf_expMeasure_eq hrate x, cdf_expMeasure_eq hrate y, ite_eq_left hx, ite_eq_left hy]
    have hexp_lt : Real.exp (-(rate * y)) < Real.exp (-(rate * x)) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    exact sub_lt_sub_left hexp_lt 1
  refine le_antisymm ((isCdf_cdf (expExpMeasure rate shape)).genInvCdf_le_of_le hu0 hcdf_q.ge) ?_
  rw [genInvCdf_apply]
  refine le_csInf ((isCdf_cdf (expExpMeasure rate shape)).nonempty_setOf_le hu1) ?_
  intro y (hy : u ≤ cdf (expExpMeasure rate shape) y)
  have hy_pos : 0 < y := by
    by_contra! hy_le
    rw [cdf_expExpMeasure_of_nonpos hrate hshape hy_le] at hy
    exact hu0.not_ge hy
  by_contra! hlt
  exact (hstrict hy_pos.le hq_pos.le hlt).not_ge (hcdf_q ▸ hy)

end ExponentiatedExponential

/-! ### 5. Non-vacuity and parameter-sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `ProbabilityTheory.exponentiatedMeasure`. -/
theorem exists_isProbabilityMeasure_exponentiatedMeasure :
    ∃ (μ : Measure ℝ) (α : ℝ), IsProbabilityMeasure μ ∧ 0 < α ∧
      IsProbabilityMeasure (exponentiatedMeasure μ α) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact ⟨expMeasure 1, 2, isProbabilityMeasure_expMeasure zero_lt_one, two_pos,
    isProbabilityMeasure_exponentiatedMeasure (expMeasure 1) two_pos⟩

/-- Negative sharpness witness: `exponentiatedMeasure μ 0` is never a probability measure. -/
theorem not_isProbabilityMeasure_exponentiatedMeasure_zero (μ : Measure ℝ) :
    ¬ IsProbabilityMeasure (exponentiatedMeasure μ 0) := by
  rw [isProbabilityMeasure_exponentiatedMeasure_iff]
  exact fun h ↦ lt_irrefl 0 h.2

/-- Positive non-vacuity witness for `ProbabilityTheory.expExpMeasure`. -/
theorem exists_isProbabilityMeasure_expExpMeasure :
    ∃ rate shape : ℝ, IsProbabilityMeasure (expExpMeasure rate shape) :=
  ⟨1, 2, isProbabilityMeasure_expExpMeasure zero_lt_one two_pos⟩

/-- Negative sharpness witness: `expExpMeasure rate shape` fails to be a probability measure
whenever `rate ≤ 0` or `shape ≤ 0`. -/
theorem not_isProbabilityMeasure_expExpMeasure_nonpos {rate shape : ℝ}
    (h : rate ≤ 0 ∨ shape ≤ 0) :
    ¬ IsProbabilityMeasure (expExpMeasure rate shape) := by
  rw [isProbabilityMeasure_expExpMeasure_iff]
  rintro ⟨hrate, hshape⟩
  rcases h with hrate' | hshape'
  · exact hrate'.not_gt hrate
  · exact hshape'.not_gt hshape

/-- Non-degeneracy witness: `expExpMeasure 1 2` is distinct from `expMeasure 1`. -/
theorem expExpMeasure_one_two_ne_expMeasure_one : expExpMeasure 1 2 ≠ expMeasure 1 := by
  intro h
  have hcdf : cdf (expExpMeasure 1 2) (Real.log 2) = cdf (expMeasure 1) (Real.log 2) := by
    rw [h]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [cdf_expExpMeasure_of_nonneg zero_lt_one two_pos hlog, cdf_expMeasure_eq zero_lt_one,
    ite_eq_left hlog] at hcdf
  simp only [neg_mul, one_mul, Real.exp_neg, Real.exp_log two_pos] at hcdf
  norm_num at hcdf

end Witnesses

end ProbabilityTheory
