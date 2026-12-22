module

public import PaperLib.Probability.ConvexOrder.SupermodularComparison
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Copula-Induced Quantile Couplings and Extremal Supermodular Bounds

This module defines the copula-induced quantile coupling `copulaCoupling C μ ν` for arbitrary
(possibly atomic) real probability measures `μ` and `ν`, verifies its marginal and Sklar-quantile
CDF formulas, identifies the Fréchet–Hoeffding and independence specializations, and establishes
concordance monotonicity together with antithetic/comonotone extremal expectation bounds.

## Main declarations

* `ProbabilityTheory.copulaCoupling`, `ProbabilityTheory.copulaCoupling_def`,
  `ProbabilityTheory.instIsProbabilityMeasureCopulaCoupling`,
  `ProbabilityTheory.isCoupling_copulaCoupling`: copula-induced quantile coupling and marginal
  verification.
* `ProbabilityTheory.jointCdf_copulaCoupling`, `ProbabilityTheory.copulaCoupling_frechetUpper`,
  `ProbabilityTheory.copulaCoupling_frechetLower`, `ProbabilityTheory.copulaCoupling_indep`,
  `ProbabilityTheory.integral_copulaCoupling`, `ProbabilityTheory.lintegral_copulaCoupling`:
  Sklar-quantile CDF identity, Fréchet/independence identifications, and integral change of
  variables.
* `ProbabilityTheory.integral_copulaCoupling_mono_of_bounded`,
  `ProbabilityTheory.integral_copulaCoupling_mono`,
  `ProbabilityTheory.integral_antitheticCoupling_le_of_bounded`,
  `ProbabilityTheory.integral_antitheticCoupling_le`,
  `ProbabilityTheory.integral_le_quantileCoupling_of_bounded`,
  `ProbabilityTheory.integral_le_quantileCoupling`,
  `ProbabilityTheory.integral_le_antitheticCoupling`,
  `ProbabilityTheory.integral_quantileCoupling_le`: concordance monotonicity and Fréchet–Hoeffding
  extremal expectation inequalities for supermodular and submodular integrands.
* `ProbabilityTheory.strict_copulaCoupling_separation_twoPointMeasure`: non-vacuity and strict
  separation witness on `twoPointMeasure 0 1`.

## References

* Roberto Vila, Eduardo Nakano, Chang C. Y. Dorea, *Unified formulas for conditional quantities
  and transportation functionals*, arXiv:2606.06346 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Copula-Induced Couplings -/

section CopulaCoupling

/-- The **copula-induced coupling** `copulaCoupling C μ ν` of two real measures `μ` and `ν` via a
bivariate copula `C`, defined as the pushforward of `C.measure` along the marginal quantile map
`p ↦ (μ.quantile p.1, ν.quantile p.2)`. -/
def copulaCoupling (C : Copula) (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  C.measure.map fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)

/-- Definitional unfolding of `ProbabilityTheory.copulaCoupling`. -/
theorem copulaCoupling_def (C : Copula) (μ ν : Measure ℝ) :
    copulaCoupling C μ ν = C.measure.map fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) :=
  (rfl)

/-- Every copula-induced coupling `copulaCoupling C μ ν` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureCopulaCoupling (C : Copula) (μ ν : Measure ℝ) :
    IsProbabilityMeasure (copulaCoupling C μ ν) := by
  rw [copulaCoupling_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- For probability measures `μ` and `ν` on `ℝ`, `copulaCoupling C μ ν` is a genuine transport
coupling (`TauCeti.IsCoupling`) of `μ` and `ν`. -/
theorem isCoupling_copulaCoupling (C : Copula) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.IsCoupling (copulaCoupling C μ ν) μ ν where
  fst_eq := by
    have hq : Measurable fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) := by fun_prop
    rw [Measure.fst, copulaCoupling_def, Measure.map_map measurable_fst hq]
    have hcomp : Prod.fst ∘ (fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) =
        μ.quantile ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (Measure.measurable_quantile μ) measurable_fst, ← Measure.fst,
      C.fst_measure, unitUniformMeasure_eq_Ioo, μ.map_quantile_volume_Ioo]
  snd_eq := by
    have hq : Measurable fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) := by fun_prop
    rw [Measure.snd, copulaCoupling_def, Measure.map_map measurable_snd hq]
    have hcomp : Prod.snd ∘ (fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) =
        ν.quantile ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (Measure.measurable_quantile ν) measurable_snd, ← Measure.snd,
      C.snd_measure, unitUniformMeasure_eq_Ioo, ν.map_quantile_volume_Ioo]

/-- **Sklar-quantile joint CDF formula**: for every bivariate copula `C` and any measures `μ, ν` on
`ℝ` (including atomic probability measures),
`jointCdf (copulaCoupling C μ ν) x y = C (cdfUnit μ x) (cdfUnit ν y)`. -/
theorem jointCdf_copulaCoupling (C : Copula) (μ ν : Measure ℝ) (x y : ℝ) :
    jointCdf (copulaCoupling C μ ν) x y = C (cdfUnit μ x) (cdfUnit ν y) := by
  have hq : Measurable fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2) := by fun_prop
  have hp1 : ∀ᵐ p ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ u ∂C.measure.fst, u ∈ Set.Ioo (0 : ℝ) 1
    rw [C.fst_measure]; exact ae_mem_Ioo_unitUniformMeasure
  have hp2 : ∀ᵐ p ∂C.measure, p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ v ∂C.measure.snd, v ∈ Set.Ioo (0 : ℝ) 1
    rw [C.snd_measure]; exact ae_mem_Ioo_unitUniformMeasure
  have hae : ((fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) ⁻¹'
      (Set.Iic x ×ˢ Set.Iic y)) =ᵐ[C.measure] (Set.Iic (cdf μ x) ×ˢ Set.Iic (cdf ν y)) := by
    filter_upwards [hp1, hp2] with p h1 h2
    simp only [mem_preimage, mem_prod, mem_Iic]
    rw [μ.quantile_le_iff h1.1 h1.2, ν.quantile_le_iff h2.1 h2.2]
  rw [jointCdf_def, copulaCoupling_def,
    map_measureReal_apply hq (measurableSet_Iic.prod measurableSet_Iic), measureReal_congr hae,
    ← jointCdf_def, C.jointCdf_measure, C.cdf_def, projIcc_cdf, projIcc_cdf]

/-- `copulaCoupling Copula.frechetUpper μ ν` coincides with `μ.quantileCoupling ν`. -/
@[simp]
theorem copulaCoupling_frechetUpper (μ ν : Measure ℝ) :
    copulaCoupling Copula.frechetUpper μ ν = μ.quantileCoupling ν := by
  rw [copulaCoupling_def, Copula.measure_frechetUpper, unitUniformMeasure_eq_Ioo,
    Measure.map_map (f := fun u : ℝ ↦ (u, u))
      (g := fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) (by fun_prop) (by fun_prop),
    Measure.quantileCoupling_def]
  rfl

/-- `copulaCoupling Copula.frechetLower μ ν` coincides with `μ.antitheticCoupling ν`. -/
@[simp]
theorem copulaCoupling_frechetLower (μ ν : Measure ℝ) :
    copulaCoupling Copula.frechetLower μ ν = μ.antitheticCoupling ν := by
  rw [copulaCoupling_def, Copula.measure_frechetLower, unitUniformMeasure_eq_Ioo,
    Measure.map_map (f := fun u : ℝ ↦ (u, 1 - u))
      (g := fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) (by fun_prop) (by fun_prop),
    Measure.antitheticCoupling_def]
  rfl

/-- For probability measures `μ` and `ν` on `ℝ`, `copulaCoupling Copula.indep μ ν` coincides with
the product measure `μ.prod ν`. -/
@[simp]
theorem copulaCoupling_indep (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    copulaCoupling Copula.indep μ ν = μ.prod ν := by
  refine eq_of_jointCdf_eq fun x y ↦ ?_
  rw [jointCdf_copulaCoupling, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit, jointCdf_prod]

/-- Change of variables for the Bochner integral against `copulaCoupling C μ ν`. -/
theorem integral_copulaCoupling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Copula) (μ ν : Measure ℝ) {f : ℝ × ℝ → E}
    (hf : AEStronglyMeasurable f (copulaCoupling C μ ν)) :
    ∫ z, f z ∂(copulaCoupling C μ ν) = ∫ p, f (μ.quantile p.1, ν.quantile p.2) ∂C.measure := by
  rw [copulaCoupling_def] at hf ⊢
  exact integral_map (by fun_prop) hf

/-- Change of variables for the Lebesgue `lintegral` against `copulaCoupling C μ ν`. -/
theorem lintegral_copulaCoupling (C : Copula) (μ ν : Measure ℝ) {f : ℝ × ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (copulaCoupling C μ ν)) :
    ∫⁻ z, f z ∂(copulaCoupling C μ ν) = ∫⁻ p, f (μ.quantile p.1, ν.quantile p.2) ∂C.measure := by
  rw [copulaCoupling_def] at hf ⊢
  exact lintegral_map' hf (by fun_prop)

end CopulaCoupling

/-! ### 2. Concordance Monotonicity and Extremal Coupling Bounds -/

section ExtremalBounds

/-- **Concordance monotonicity for copula couplings (bounded form)**. -/
theorem integral_copulaCoupling_mono_of_bounded {C₁ C₂ : Copula} (hC : C₁ ≤ C₂)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hfsm : IsSupermodular2D f)
    (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    (∫ p, f p.1 p.2 ∂(copulaCoupling C₁ μ ν)) ≤ ∫ p, f p.1 p.2 ∂(copulaCoupling C₂ μ ν) :=
  integral_le_of_jointCdf_le_of_bounded
    ((isCoupling_copulaCoupling C₁ μ ν).fst_eq.trans (isCoupling_copulaCoupling C₂ μ ν).fst_eq.symm)
    ((isCoupling_copulaCoupling C₁ μ ν).snd_eq.trans (isCoupling_copulaCoupling C₂ μ ν).snd_eq.symm)
    (fun x y ↦ by rw [jointCdf_copulaCoupling, jointCdf_copulaCoupling]; exact hC _ _)
    hfc hfsm hbound

/-- **Concordance monotonicity for copula couplings**: if `C₁ ≤ C₂` and `f` is continuous,
supermodular, integrable under both copula couplings, and slice-integrable under `μ` and `ν`,
then `∫ p, f p.1 p.2 ∂(copulaCoupling C₁ μ ν) ≤ ∫ p, f p.1 p.2 ∂(copulaCoupling C₂ μ ν)`. -/
theorem integral_copulaCoupling_mono {C₁ C₂ : Copula} (hC : C₁ ≤ C₂)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hfsm : IsSupermodular2D f)
    (hf₁ : Integrable (Function.uncurry f) (copulaCoupling C₁ μ ν))
    (hf₂ : Integrable (Function.uncurry f) (copulaCoupling C₂ μ ν))
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ p, f p.1 p.2 ∂(copulaCoupling C₁ μ ν)) ≤ ∫ p, f p.1 p.2 ∂(copulaCoupling C₂ μ ν) := by
  have hc₁ := isCoupling_copulaCoupling C₁ μ ν
  have hc₂ := isCoupling_copulaCoupling C₂ μ ν
  refine integral_le_of_jointCdf_le (hc₁.fst_eq.trans hc₂.fst_eq.symm)
    (hc₁.snd_eq.trans hc₂.snd_eq.symm) (fun x y ↦ ?_) hfc hfsm hf₁ hf₂ ?_
  · rw [jointCdf_copulaCoupling, jointCdf_copulaCoupling]; exact hC _ _
  · rwa [hc₁.fst_eq, hc₁.snd_eq]

/-- **Antithetic lower bound for supermodular costs (bounded form)**. -/
theorem integral_antitheticCoupling_le_of_bounded {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hfsm : IsSupermodular2D f)
    (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    (∫ p, f p.1 p.2 ∂(μ.antitheticCoupling ν)) ≤ ∫ p, f p.1 p.2 ∂π := by
  have _ := hπ.isProbabilityMeasure; have _ := hπ.isProbabilityMeasure_right
  have ha := μ.isCoupling_antitheticCoupling ν
  exact integral_le_of_jointCdf_le_of_bounded (ha.fst_eq.trans hπ.fst_eq.symm)
    (ha.snd_eq.trans hπ.snd_eq.symm)
    (fun x y ↦ by rw [jointCdf_antitheticCoupling]; exact frechetLower_le_jointCdf hπ x y)
    hfc hfsm hbound

/-- **Antithetic lower bound for supermodular costs**: among all couplings `π` of `μ` and `ν`,
`μ.antitheticCoupling ν` minimizes the expectation of any continuous supermodular `f` satisfying
integrability and slice integrability. -/
theorem integral_antitheticCoupling_le {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hfsm : IsSupermodular2D f)
    (hfa : Integrable (Function.uncurry f) (μ.antitheticCoupling ν))
    (hfπ : Integrable (Function.uncurry f) π)
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ p, f p.1 p.2 ∂(μ.antitheticCoupling ν)) ≤ ∫ p, f p.1 p.2 ∂π := by
  have _ := hπ.isProbabilityMeasure; have _ := hπ.isProbabilityMeasure_right
  have ha := μ.isCoupling_antitheticCoupling ν
  refine integral_le_of_jointCdf_le (ha.fst_eq.trans hπ.fst_eq.symm)
    (ha.snd_eq.trans hπ.snd_eq.symm) (fun x y ↦ ?_) hfc hfsm hfa hfπ ?_
  · rw [jointCdf_antitheticCoupling]; exact frechetLower_le_jointCdf hπ x y
  · rwa [ha.fst_eq, ha.snd_eq]

/-- **Comonotone upper bound for supermodular costs (bounded form)**. -/
theorem integral_le_quantileCoupling_of_bounded {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hfsm : IsSupermodular2D f)
    (hbound : ∃ B : ℝ, ∀ x y, |f x y| ≤ B) :
    (∫ p, f p.1 p.2 ∂π) ≤ ∫ p, f p.1 p.2 ∂(μ.quantileCoupling ν) := by
  have _ := hπ.isProbabilityMeasure; have _ := hπ.isProbabilityMeasure_right
  have hq := μ.isCoupling_quantileCoupling ν
  exact integral_le_of_jointCdf_le_of_bounded (hπ.fst_eq.trans hq.fst_eq.symm)
    (hπ.snd_eq.trans hq.snd_eq.symm)
    (fun x y ↦ by rw [jointCdf_quantileCoupling]; exact jointCdf_le_frechetUpper hπ x y)
    hfc hfsm hbound

/-- **Comonotone upper bound for supermodular costs**: among all couplings `π` of `μ` and `ν`,
`μ.quantileCoupling ν` maximizes the expectation of any continuous supermodular `f` satisfying
integrability and slice integrability. -/
theorem integral_le_quantileCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hfsm : IsSupermodular2D f)
    (hfπ : Integrable (Function.uncurry f) π)
    (hfq : Integrable (Function.uncurry f) (μ.quantileCoupling ν))
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ p, f p.1 p.2 ∂π) ≤ ∫ p, f p.1 p.2 ∂(μ.quantileCoupling ν) := by
  have _ := hπ.isProbabilityMeasure; have _ := hπ.isProbabilityMeasure_right
  have hq := μ.isCoupling_quantileCoupling ν
  refine integral_le_of_jointCdf_le (hπ.fst_eq.trans hq.fst_eq.symm)
    (hπ.snd_eq.trans hq.snd_eq.symm) (fun x y ↦ ?_) hfc hfsm hfπ hfq ?_
  · rw [jointCdf_quantileCoupling]; exact jointCdf_le_frechetUpper hπ x y
  · rwa [hπ.fst_eq, hπ.snd_eq]

/-- **Antithetic upper bound for submodular costs** (when `-f` is supermodular). -/
theorem integral_le_antitheticCoupling {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hfsm : IsSupermodular2D (fun x y ↦ -f x y))
    (hfa : Integrable (Function.uncurry f) (μ.antitheticCoupling ν))
    (hfπ : Integrable (Function.uncurry f) π)
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ p, f p.1 p.2 ∂π) ≤ ∫ p, f p.1 p.2 ∂(μ.antitheticCoupling ν) := by
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := hslice
  have hle := integral_antitheticCoupling_le hπ
    (show Continuous (Function.uncurry fun x y ↦ -f x y) from continuous_neg.comp hfc)
    hfsm hfa.neg hfπ.neg ⟨x₀, y₀, hx₀.neg, hy₀.neg⟩
  simp only [integral_neg] at hle; linarith

/-- **Comonotone lower bound for submodular costs** (when `-f` is supermodular). -/
theorem integral_quantileCoupling_le {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hπ : TauCeti.IsCoupling π μ ν)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    (hfsm : IsSupermodular2D (fun x y ↦ -f x y))
    (hfπ : Integrable (Function.uncurry f) π)
    (hfq : Integrable (Function.uncurry f) (μ.quantileCoupling ν))
    (hslice : ∃ x₀ y₀ : ℝ, Integrable (fun x ↦ f x y₀) μ ∧ Integrable (fun y ↦ f x₀ y) ν) :
    (∫ p, f p.1 p.2 ∂(μ.quantileCoupling ν)) ≤ ∫ p, f p.1 p.2 ∂π := by
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := hslice
  have hle := integral_le_quantileCoupling hπ
    (show Continuous (Function.uncurry fun x y ↦ -f x y) from continuous_neg.comp hfc)
    hfsm hfπ.neg hfq.neg ⟨x₀, y₀, hx₀.neg, hy₀.neg⟩
  simp only [integral_neg] at hle; linarith

/-- Strict separation witness for `copulaCoupling` across `frechetLower`, `indep`, and
`frechetUpper` on `twoPointMeasure 0 1`. -/
theorem strict_copulaCoupling_separation_twoPointMeasure :
    let μ := twoPointMeasure 0 1
    (∫ p, p.1 * p.2 ∂(copulaCoupling Copula.frechetLower μ μ)) <
      (∫ p, p.1 * p.2 ∂(copulaCoupling Copula.indep μ μ)) ∧
    (∫ p, p.1 * p.2 ∂(copulaCoupling Copula.indep μ μ)) <
      (∫ p, p.1 * p.2 ∂(copulaCoupling Copula.frechetUpper μ μ)) := by
  intro μ
  rw [copulaCoupling_frechetLower, copulaCoupling_indep, copulaCoupling_frechetUpper]
  exact strict_supermodular_comparison_twoPointMeasure

end ExtremalBounds

end ProbabilityTheory

end

end
