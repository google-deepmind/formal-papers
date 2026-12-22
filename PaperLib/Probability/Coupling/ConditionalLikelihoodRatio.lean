module

public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conditional Likelihood-Ratio Dominance and Stochastic Dominance

This module establishes the preservation of likelihood-ratio dominance under subset restriction
and event conditioning, proving that conditioning likelihood-ratio ordered densities or discrete
probability mass functions on a common measurable event preserves first-order stochastic dominance
and orders conditional expectations of monotone observables (Shaked & Shanthikumar, Theorems 1.C.6
and 1.C.1). It also provides concrete positive and separation witnesses, showing in particular that
ordinary first-order stochastic dominance need not persist under conditioning even on a compact
interval.

## Main declarations

* `ProbabilityTheory.IsLikelihoodRatioDominated.indicator`
* `ProbabilityTheory.cond_withDensity_ofReal`
* `ProbabilityTheory.IsLikelihoodRatioDominated.isStochasticallyDominated_cond_withDensity`
* `ProbabilityTheory.IsLikelihoodRatioDominated.isStochasticallyDominated_cond_volume_withDensity`
* `ProbabilityTheory.IsLikelihoodRatioDominated.integral_cond_withDensity_le`
* `ProbabilityTheory.map_cond_of_measurableEmbedding`
* `ProbabilityTheory.map_natCast_cond`
* `ProbabilityTheory.withDensity_count_ofReal_ne_zero_iff`
* `ProbabilityTheory.isStochasticallyDominated_cond_map_cast_of_pmf_lr`
* `ProbabilityTheory.isStochasticallyDominated_cond_image_map_cast_of_pmf_lr`
* `ProbabilityTheory.integral_cond_nat_le_of_pmf_lr`
* `ProbabilityTheory.integral_cond_map_cast_id_le_of_pmf_lr`
* `ProbabilityTheory.exists_cond_withDensity_isStochasticallyDominated_of_lr`
* `ProbabilityTheory.exists_cond_not_isStochasticallyDominated_of_st`

## References

* Jake Clarkson, Konstantin Avrachenkov, Eitan Altman, *Queues with inspection cost: To see or
  not to see?*, arXiv:2503.13232 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### Restriction and Conditioning of Likelihood-Ratio Dominated Densities -/

section IndicatorAndConditioning

/-- Likelihood-ratio dominance is preserved under restriction to any subset `S : Set α` via
`Set.indicator`. -/
theorem IsLikelihoodRatioDominated.indicator {α : Type*} [Preorder α]
    {f g : α → ℝ} (h : IsLikelihoodRatioDominated f g) (S : Set α) :
    IsLikelihoodRatioDominated (S.indicator f) (S.indicator g) := by
  refine isLikelihoodRatioDominated_iff.2 ⟨indicator_nonneg fun x _ ↦ h.nonneg_left x,
    indicator_nonneg fun x _ ↦ h.nonneg_right x, fun x y _ ↦ ?_⟩
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [indicator_of_mem hx, indicator_of_mem hy]
    exact h.mul_le_mul ‹_›
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

/-- Conditioning a finite density measure `ρ.withDensity (ENNReal.ofReal ∘ f)` on a measurable set
`S` rescales and restricts the density to `S` as
`ρ.withDensity (fun x ↦ ENNReal.ofReal ((μ.real S)⁻¹ * S.indicator f x))`. -/
theorem cond_withDensity_ofReal {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {f : α → ℝ} {S : Set α} (hf_meas : Measurable f) (hS_meas : MeasurableSet S)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    cond (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) S =
      ρ.withDensity fun x ↦
        ENNReal.ofReal
          (((ρ.withDensity fun y ↦ ENNReal.ofReal (f y)).real S)⁻¹ * S.indicator f x) := by
  set μ : Measure α := ρ.withDensity fun x ↦ ENNReal.ofReal (f x)
  rcases eq_or_ne (μ S) 0 with hS0 | hS0
  · have hreal0 : μ.real S = 0 := by simp [measureReal_def, hS0]
    have hcond0 : cond μ S = 0 := by
      ext A _
      have hSA : μ (S ∩ A) = 0 := measure_mono_null inter_subset_left hS0
      simp [cond_apply hS_meas μ A, hSA]
    simp [hcond0, hreal0]
  · have hS_top : μ S ≠ ⊤ := measure_ne_top μ S
    have hreal_pos : 0 < μ.real S := ENNReal.toReal_pos hS0 hS_top
    have hinv_eq : (μ S)⁻¹ = ENNReal.ofReal (μ.real S)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hreal_pos, measureReal_def, ENNReal.ofReal_toReal hS_top]
    have hc_nonneg : 0 ≤ (μ.real S)⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
    ext A hA
    rw [cond_apply hS_meas μ A, withDensity_apply _ (hS_meas.inter hA), withDensity_apply _ hA,
      ← Measure.restrict_restrict hS_meas, ← lintegral_indicator hS_meas]
    have hind : (fun x ↦ S.indicator (fun y ↦ ENNReal.ofReal (f y)) x) =
        fun x ↦ ENNReal.ofReal (S.indicator f x) := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [hind, ← lintegral_const_mul _ (hf_meas.indicator hS_meas).ennreal_ofReal]
    refine lintegral_congr fun x ↦ ?_
    rw [hinv_eq, ← ENNReal.ofReal_mul hc_nonneg]

/-- **Conditional likelihood-ratio dominance implies conditional stochastic dominance.** On any
linearly ordered measurable space `α` with reference measure `ρ`, if measurable functions
`f, g : α → ℝ` satisfy `IsLikelihoodRatioDominated f g`, the weighted measures
`μ = ρ.withDensity (ENNReal.ofReal ∘ f)` and `ν = ρ.withDensity (ENNReal.ofReal ∘ g)` are finite,
and `S : Set α` is measurable with positive mass under both `μ` and `ν`, then
`IsStochasticallyDominated (cond μ S) (cond ν S)`. -/
theorem IsLikelihoodRatioDominated.isStochasticallyDominated_cond_withDensity
    {α : Type*} [MeasurableSpace α] [LinearOrder α] {ρ : Measure α}
    {f g : α → ℝ} {S : Set α}
    (hlr : IsLikelihoodRatioDominated f g)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hS_meas : MeasurableSet S)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hS_f : (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) S ≠ 0)
    (hS_g : (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) S ≠ 0) :
    IsStochasticallyDominated
      (cond (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) S)
      (cond (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) S) := by
  set μ : Measure α := ρ.withDensity fun x ↦ ENNReal.ofReal (f x)
  set ν : Measure α := ρ.withDensity fun x ↦ ENNReal.ofReal (g x)
  let f' : α → ℝ := fun x ↦ (μ.real S)⁻¹ * S.indicator f x
  let g' : α → ℝ := fun x ↦ (ν.real S)⁻¹ * S.indicator g x
  have hμ_eq : cond μ S = ρ.withDensity fun x ↦ ENNReal.ofReal (f' x) :=
    cond_withDensity_ofReal hf_meas hS_meas
  have hν_eq : cond ν S = ρ.withDensity fun x ↦ ENNReal.ofReal (g' x) :=
    cond_withDensity_ofReal hg_meas hS_meas
  have hlr' : IsLikelihoodRatioDominated f' g' :=
    ((hlr.indicator S).smul_left (inv_nonneg.2 ENNReal.toReal_nonneg)).smul_right
      (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hf'_meas : Measurable f' := measurable_const.mul (hf_meas.indicator hS_meas)
  have hg'_meas : Measurable g' := measurable_const.mul (hg_meas.indicator hS_meas)
  have hprob_f : IsProbabilityMeasure (cond μ S) := cond_isProbabilityMeasure hS_f
  have hprob_g : IsProbabilityMeasure (cond ν S) := cond_isProbabilityMeasure hS_g
  rw [hμ_eq] at hprob_f ⊢
  rw [hν_eq] at hprob_g ⊢
  exact hlr'.isStochasticallyDominated_withDensity hf'_meas hg'_meas
    (by rw [measure_univ, measure_univ])

/-- Specialization of `IsLikelihoodRatioDominated.isStochasticallyDominated_cond_withDensity` to
Lebesgue probability densities on `ℝ`. -/
theorem IsLikelihoodRatioDominated.isStochasticallyDominated_cond_volume_withDensity
    {f g : ℝ → ℝ} {S : Set ℝ} (hlr : IsLikelihoodRatioDominated f g)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hS_meas : MeasurableSet S)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hS_f : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) S ≠ 0)
    (hS_g : (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) S ≠ 0) :
    IsStochasticallyDominated
      (cond (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) S)
      (cond (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) S) :=
  hlr.isStochasticallyDominated_cond_withDensity hf_meas hg_meas hS_meas hS_f hS_g

/-- **Monotone conditional expectation inequality under likelihood-ratio dominance.** Under the
hypotheses of `IsLikelihoodRatioDominated.isStochasticallyDominated_cond_withDensity`, every
monotone measurable observable integrable against both conditional laws has nondecreasing
conditional expectation. -/
theorem IsLikelihoodRatioDominated.integral_cond_withDensity_le
    {α : Type*} [MeasurableSpace α] [LinearOrder α] {ρ : Measure α}
    {f g : α → ℝ} {S : Set α}
    (hlr : IsLikelihoodRatioDominated f g)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hS_meas : MeasurableSet S)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hS_f : (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) S ≠ 0)
    (hS_g : (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) S ≠ 0)
    {φ : α → ℝ} (hφ_mono : Monotone φ) (hφ_meas : Measurable φ)
    (hint_f : Integrable φ (cond (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) S))
    (hint_g : Integrable φ (cond (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) S)) :
    ∫ x, φ x ∂(cond (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) S) ≤
      ∫ y, φ y ∂(cond (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) S) := by
  let _ : IsProbabilityMeasure (cond (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) S) :=
    cond_isProbabilityMeasure hS_f
  exact (hlr.isStochasticallyDominated_cond_withDensity
    hf_meas hg_meas hS_meas hS_f hS_g).integral_le_of_monotone hφ_mono hφ_meas hint_f hint_g

end IndicatorAndConditioning

/-! ### Discrete `ℕ`-PMF Specialization and Conditional Expectations -/

section DiscretePMF

private lemma measurableEmbedding_natCast : MeasurableEmbedding (Nat.cast : ℕ → ℝ) :=
  ⟨Nat.cast_injective, Measurable.of_discrete,
    fun s _ ↦ ((Set.to_countable s).image _).measurableSet⟩

private lemma isFiniteMeasure_withDensity_count_of_hasSum {r : ℕ → ℝ}
    (hr0 : ∀ k, 0 ≤ r k) (hr1 : HasSum r 1) :
    IsFiniteMeasure ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (r k)) := by
  refine ⟨?_⟩
  have hsum : (∑' k : ℕ, ENNReal.ofReal (r k)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hr0 hr1.summable, hr1.tsum_eq, ENNReal.ofReal_one]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, hsum]
  exact ENNReal.one_lt_top

/-- Pushing a conditional measure forward along a `MeasurableEmbedding` commutes with
conditioning on the image of a measurable event. -/
theorem map_cond_of_measurableEmbedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : MeasurableEmbedding f) (μ : Measure α) {S : Set α}
    (hS : MeasurableSet S) :
    (cond μ S).map f = cond (μ.map f) (f '' S) := by
  ext A hA
  have hfS : MeasurableSet (f '' S) := hf.measurableSet_image.2 hS
  rw [Measure.map_apply hf.measurable hA, cond_apply hS, cond_apply hfS,
    Measure.map_apply hf.measurable hfS, Measure.map_apply hf.measurable (hfS.inter hA),
    preimage_inter, hf.injective.preimage_image]

/-- Pushing a conditional measure on `ℕ` forward along `Nat.cast : ℕ → ℝ` equals conditioning
the pushed-forward measure on the embedded event `(Nat.cast : ℕ → ℝ) '' S`. -/
theorem map_natCast_cond (μ : Measure ℕ) (S : Set ℕ) :
    (cond μ S).map (Nat.cast : ℕ → ℝ) =
      cond (μ.map (Nat.cast : ℕ → ℝ)) ((Nat.cast : ℕ → ℝ) '' S) :=
  map_cond_of_measurableEmbedding measurableEmbedding_natCast μ MeasurableSet.of_discrete

/-- For any function `p : ℕ → ℝ`, a set `S : Set ℕ` has nonzero weighted counting measure under
`ENNReal.ofReal ∘ p` if and only if `0 < p k` for some `k ∈ S`. -/
theorem withDensity_count_ofReal_ne_zero_iff (p : ℕ → ℝ) (S : Set ℕ) :
    ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S ≠ 0 ↔
      ∃ k ∈ S, 0 < p k := by
  rw [withDensity_apply _ MeasurableSet.of_discrete,
    ← lintegral_indicator MeasurableSet.of_discrete,
    lintegral_count, ne_eq, tsum_eq_zero_iff, not_forall]
  refine exists_congr fun k ↦ ?_
  by_cases hk : k ∈ S
  · simp [hk, ENNReal.ofReal_eq_zero, not_le]
  · simp [hk]

/-- **Conditional likelihood-ratio to stochastic-dominance theorem for discrete `ℕ`-PMFs.**
If `p, q : ℕ → ℝ` are probability mass functions (`HasSum p 1`, `HasSum q 1`) satisfying
`IsLikelihoodRatioDominated p q`, and `S : Set ℕ` has nonzero probability under both `p` and `q`,
then the pushforwards along `Nat.cast : ℕ → ℝ` of the conditional measures satisfy
`IsStochasticallyDominated`. -/
theorem isStochasticallyDominated_cond_map_cast_of_pmf_lr {p q : ℕ → ℝ}
    (hp1 : HasSum p 1) (hq1 : HasSum q 1) (hlr : IsLikelihoodRatioDominated p q)
    {S : Set ℕ}
    (hSp : ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S ≠ 0)
    (hSq : ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)) S ≠ 0) :
    IsStochasticallyDominated
      ((cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S).map
        (Nat.cast : ℕ → ℝ))
      ((cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)) S).map
        (Nat.cast : ℕ → ℝ)) := by
  let _ := isFiniteMeasure_withDensity_count_of_hasSum hlr.nonneg_left hp1
  let _ := isFiniteMeasure_withDensity_count_of_hasSum hlr.nonneg_right hq1
  exact (hlr.isStochasticallyDominated_cond_withDensity
    Measurable.of_discrete Measurable.of_discrete MeasurableSet.of_discrete hSp hSq).map
    Nat.mono_cast Measurable.of_discrete

/-- Equivalent statement of `isStochasticallyDominated_cond_map_cast_of_pmf_lr` written directly
using conditioning on `(Nat.cast : ℕ → ℝ) '' S` for the pushed-forward measures on `ℝ`. -/
theorem isStochasticallyDominated_cond_image_map_cast_of_pmf_lr {p q : ℕ → ℝ}
    (hp1 : HasSum p 1) (hq1 : HasSum q 1) (hlr : IsLikelihoodRatioDominated p q)
    {S : Set ℕ}
    (hSp : ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S ≠ 0)
    (hSq : ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)) S ≠ 0) :
    IsStochasticallyDominated
      (cond (((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)).map
        (Nat.cast : ℕ → ℝ)) ((Nat.cast : ℕ → ℝ) '' S))
      (cond (((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)).map
        (Nat.cast : ℕ → ℝ)) ((Nat.cast : ℕ → ℝ) '' S)) := by
  rw [← map_natCast_cond, ← map_natCast_cond]
  exact isStochasticallyDominated_cond_map_cast_of_pmf_lr hp1 hq1 hlr hSp hSq

/-- **Conditional expectation inequality for discrete `ℕ`-PMFs.** Under likelihood-ratio
dominance `IsLikelihoodRatioDominated p q` and positive conditioning mass on `S : Set ℕ`, every
monotone observable `φ : ℕ → ℝ` integrable under both conditional laws has nondecreasing
conditional expectation. -/
theorem integral_cond_nat_le_of_pmf_lr {p q : ℕ → ℝ}
    (hp1 : HasSum p 1) (hq1 : HasSum q 1) (hlr : IsLikelihoodRatioDominated p q)
    {S : Set ℕ}
    (hSp : ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S ≠ 0)
    (hSq : ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)) S ≠ 0)
    {φ : ℕ → ℝ} (hφ_mono : Monotone φ)
    (hint_p : Integrable φ
      (cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S))
    (hint_q : Integrable φ
      (cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)) S)) :
    ∫ k, φ k ∂(cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S) ≤
      ∫ k, φ k ∂(cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)) S)
        := by
  let _ := isFiniteMeasure_withDensity_count_of_hasSum hlr.nonneg_left hp1
  let _ := isFiniteMeasure_withDensity_count_of_hasSum hlr.nonneg_right hq1
  exact hlr.integral_cond_withDensity_le Measurable.of_discrete Measurable.of_discrete
    MeasurableSet.of_discrete hSp hSq hφ_mono Measurable.of_discrete hint_p hint_q

/-- **Conditional mean inequality for pushed-forward `ℕ`-PMFs on `ℝ`.** Under
`IsLikelihoodRatioDominated p q` and positive conditioning mass on `S : Set ℕ`, the conditional
mean of `p` given `S` is at most the conditional mean of `q` given `S`, assuming first-moment
integrability under both conditioned laws. -/
theorem integral_cond_map_cast_id_le_of_pmf_lr {p q : ℕ → ℝ}
    (hp1 : HasSum p 1) (hq1 : HasSum q 1) (hlr : IsLikelihoodRatioDominated p q)
    {S : Set ℕ}
    (hSp : ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S ≠ 0)
    (hSq : ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)) S ≠ 0)
    (hint_p : Integrable id
      ((cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S).map
        (Nat.cast : ℕ → ℝ)))
    (hint_q : Integrable id
      ((cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)) S).map
        (Nat.cast : ℕ → ℝ))) :
    ∫ x, x ∂((cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S).map
      (Nat.cast : ℕ → ℝ)) ≤
      ∫ y, y ∂((cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)) S).map
        (Nat.cast : ℕ → ℝ)) := by
  let _ := isFiniteMeasure_withDensity_count_of_hasSum hlr.nonneg_left hp1
  let _ := cond_isProbabilityMeasure hSp
  let _ : IsProbabilityMeasure
      ((cond ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) S).map
        (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurableEmbedding_natCast.measurable.aemeasurable).2
      inferInstance
  exact (isStochasticallyDominated_cond_map_cast_of_pmf_lr
    hp1 hq1 hlr hSp hSq).integral_id_le hint_p hint_q

end DiscretePMF

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma lintegral_Icc_two_mul {t : ℝ} (ht0 : 0 ≤ t) :
    ∫⁻ x in Icc (0 : ℝ) t, ENNReal.ofReal (2 * x) ∂volume = ENNReal.ofReal (t ^ 2) := by
  have hint_on : IntegrableOn (fun x : ℝ ↦ 2 * x) (Icc 0 t) volume :=
    (continuous_const.mul continuous_id).integrableOn_Icc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc 0 t)] (fun x : ℝ ↦ 2 * x) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ mul_nonneg zero_le_two hx.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht0, intervalIntegral.integral_const_mul, integral_id]
  congr 1
  ring

/-- Nontrivial positive witness for conditional likelihood-ratio dominance on `ℝ`: conditioning the
uniform density `1_{[0, 1]}` and triangular density `2x · 1_{[0, 1]}` on `[0, 1 / 2]` yields
distinct conditional probability measures satisfying `IsStochasticallyDominated`. -/
theorem exists_cond_withDensity_isStochasticallyDominated_of_lr :
    ∃ (f g : ℝ → ℝ) (S : Set ℝ),
      Measurable f ∧ Measurable g ∧ MeasurableSet S ∧
        IsLikelihoodRatioDominated f g ∧
        IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
        IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ∧
        (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) S ≠ 0 ∧
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) S ≠ 0 ∧
        cond (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) S ≠
          cond (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) S ∧
        IsStochasticallyDominated
          (cond (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) S)
          (cond (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) S) := by
  let f : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ ↦ 1
  let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun x ↦ 2 * x
  let S : Set ℝ := Icc (0 : ℝ) (1 / 2)
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hg_meas : Measurable g := (measurable_const.mul measurable_id).indicator measurableSet_Icc
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hlr : IsLikelihoodRatioDominated f g :=
    isLikelihoodRatioDominated_of_monotoneOn_div (S := Icc 0 1)
      (indicator_nonneg fun _ _ ↦ zero_le_one)
      (indicator_nonneg fun _ hx ↦ by linarith [hx.1])
      (fun x hx ↦ by simp [f, hx]) (fun x hx ↦ by simp [g, hx])
      (fun x hx ↦ by simp [f, hx])
      (fun x hx y hy hxy ↦ by
        simp only [f, g, indicator_of_mem hx, indicator_of_mem hy, div_one]
        linarith)
  have hμ_eval : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → μ (Icc 0 t) = ENNReal.ofReal t := fun {t} ht0 ht1 ↦ by
    rw [withDensity_apply _ measurableSet_Icc]
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht1
    have hcongr : EqOn (fun x ↦ ENNReal.ofReal (f x)) (fun _ ↦ 1) (Icc 0 t) := fun x hx ↦ by
      simp [f, hsub hx]
    rw [setLIntegral_congr_fun measurableSet_Icc hcongr, setLIntegral_one, Real.volume_Icc,
      sub_zero]
  have hν_eval : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ν (Icc 0 t) = ENNReal.ofReal (t ^ 2) :=
    fun {t} ht0 ht1 ↦ by
      rw [withDensity_apply _ measurableSet_Icc]
      have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht1
      have hcongr : EqOn (fun x ↦ ENNReal.ofReal (g x)) (fun x ↦ ENNReal.ofReal (2 * x))
          (Icc 0 t) := fun x hx ↦ by simp [g, hsub hx]
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr, lintegral_Icc_two_mul ht0]
  have hμ_univ : μ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      show (fun x ↦ ENNReal.ofReal (f x)) = (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) by
        ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [f, hx],
      lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]
  have hν_univ : ν univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      show (fun x ↦ ENNReal.ofReal (g x)) =
          (Icc (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (2 * x)) by
        ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [g, hx],
      lintegral_indicator measurableSet_Icc, lintegral_Icc_two_mul zero_le_one, one_pow,
      ENNReal.ofReal_one]
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hS_f : μ S ≠ 0 := by
    rw [show S = Icc (0 : ℝ) (1 / 2) from rfl, hμ_eval (by norm_num) (by norm_num)]
    simp
  have hS_g : ν S ≠ 0 := by
    rw [show S = Icc (0 : ℝ) (1 / 2) from rfl, hν_eval (by norm_num) (by norm_num)]
    norm_num
  have hne : cond μ S ≠ cond ν S := by
    intro heq
    have hval := congrArg (fun m : Measure ℝ ↦ m (Icc 0 (1 / 4))) heq
    have hinter : S ∩ Icc (0 : ℝ) (1 / 4) = Icc 0 (1 / 4) :=
      inter_eq_right.2 (Icc_subset_Icc_right (by norm_num))
    rw [cond_apply hS_meas, cond_apply hS_meas, hinter,
      show S = Icc (0 : ℝ) (1 / 2) from rfl, hμ_eval (by norm_num) (by norm_num),
      hμ_eval (by norm_num) (by norm_num), hν_eval (by norm_num) (by norm_num),
      hν_eval (by norm_num) (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at hval
    have hreal := congrArg ENNReal.toReal hval
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hreal
    norm_num at hreal
  exact ⟨f, g, S, hf_meas, hg_meas, hS_meas, hlr, hμ_prob, hν_prob, hS_f, hS_g, hne,
    hlr.isStochasticallyDominated_cond_withDensity hf_meas hg_meas hS_meas hS_f hS_g⟩

/-- **Separation witness (`≤_st` is NOT closed under interval conditioning).** There exist Borel
probability measures `μ` and `ν` on `ℝ` and a measurable interval `S` (explicitly
`μ = (1/4) δ_0 + (1/2) δ_1 + (1/4) δ_2`, `ν = (1/4) δ_0 + (1/4) δ_1 + (1/2) δ_2`, and
`S = [0, 1]`) such that `IsStochasticallyDominated μ ν`, both `μ S ≠ 0` and `ν S ≠ 0`, yet
`¬ IsStochasticallyDominated (cond μ S) (cond ν S)`. This shows why likelihood-ratio dominance
cannot be weakened to ordinary stochastic dominance in Shaked & Shanthikumar Theorem 1.C.6. -/
theorem exists_cond_not_isStochasticallyDominated_of_st :
    ∃ (μ ν : Measure ℝ) (S : Set ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        IsStochasticallyDominated μ ν ∧
        MeasurableSet S ∧ Set.OrdConnected S ∧
        μ S ≠ 0 ∧ ν S ≠ 0 ∧
        ¬ IsStochasticallyDominated (cond μ S) (cond ν S) := by
  let q : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
  let μ : Measure ℝ := q • Measure.dirac 0 + (q + q) • Measure.dirac 1 + q • Measure.dirac 2
  let ν : Measure ℝ := q • Measure.dirac 0 + q • Measure.dirac 1 + (q + q) • Measure.dirac 2
  let S : Set ℝ := Icc 0 1
  have hq2 : q + q = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsum4 : q + (q + q) + q = 1 := by
    rw [hq2, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsum4' : q + q + (q + q) = 1 := by
    rw [hq2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, hsum4]⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, hsum4']⟩
  have hst : IsStochasticallyDominated μ ν := by
    let π : Measure (ℝ × ℝ) :=
      q • Measure.dirac (0, 0) + q • Measure.dirac (1, 1) +
        q • Measure.dirac (1, 2) + q • Measure.dirac (2, 2)
    have hπ : IsMonotoneCoupling π μ ν := by
      have h00 := (isMonotoneCoupling_dirac_of_le (le_refl (0 : ℝ))).smul q
      have h11 := (isMonotoneCoupling_dirac_of_le (le_refl (1 : ℝ))).smul q
      have h12 := (isMonotoneCoupling_dirac_of_le (by norm_num : (1 : ℝ) ≤ 2)).smul q
      have h22 := (isMonotoneCoupling_dirac_of_le (le_refl (2 : ℝ))).smul q
      have hcomb := ((h00.add h11).add h12).add h22
      have hfst : q • Measure.dirac 0 + q • Measure.dirac 1 +
          q • Measure.dirac 1 + q • Measure.dirac 2 = μ := by
        simp only [μ, add_smul, add_assoc]
      have hsnd : q • Measure.dirac 0 + q • Measure.dirac 1 +
          q • Measure.dirac 2 + q • Measure.dirac 2 = ν := by
        simp only [ν, add_smul, add_assoc]
      rwa [hfst, hsnd] at hcomb
    exact hπ.isStochasticallyDominated
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hS_ord : Set.OrdConnected S := Set.ordConnected_Icc
  have h0S : (0 : ℝ) ∈ S := by norm_num [S]
  have h1S : (1 : ℝ) ∈ S := by norm_num [S]
  have h2S : (2 : ℝ) ∉ S := by norm_num [S]
  have hμS_eq : μ S = ENNReal.ofReal (3 / 4) := by
    simp only [μ, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply_of_mem h0S, Measure.dirac_apply_of_mem h1S,
      Measure.dirac_apply' 2 hS_meas, indicator_of_notMem h2S]
    simp only [mul_one, mul_zero, add_zero]
    rw [hq2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hνS_eq : ν S = ENNReal.ofReal (1 / 2) := by
    simp only [ν, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply_of_mem h0S, Measure.dirac_apply_of_mem h1S,
      Measure.dirac_apply' 2 hS_meas, indicator_of_notMem h2S]
    simp only [mul_one, mul_zero, add_zero]
    exact hq2
  have hμS : μ S ≠ 0 := by rw [hμS_eq]; norm_num
  have hνS : ν S ≠ 0 := by rw [hνS_eq]; norm_num
  refine ⟨μ, ν, S, hμ_prob, hν_prob, hst, hS_meas, hS_ord, hμS, hνS, fun hcond ↦ ?_⟩
  have hU := hcond.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici (1 : ℝ))
  have hinter : S ∩ Ici (1 : ℝ) = {1} := by
    ext x
    simp only [S, mem_inter_iff, mem_Icc, mem_Ici, mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, hx1⟩, hx2⟩; linarith
    · rintro rfl; norm_num
  rw [cond_apply hS_meas, cond_apply hS_meas, hinter, hμS_eq, hνS_eq] at hU
  have h01 : (0 : ℝ) ∉ ({1} : Set ℝ) := by norm_num
  have h11 : (1 : ℝ) ∈ ({1} : Set ℝ) := mem_singleton 1
  have h21 : (2 : ℝ) ∉ ({1} : Set ℝ) := by norm_num
  have hs1 : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
  have hμ1 : μ {1} = ENNReal.ofReal (1 / 2) := by
    simp only [μ, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' 0 hs1, indicator_of_notMem h01,
      Measure.dirac_apply_of_mem h11, Measure.dirac_apply' 2 hs1, indicator_of_notMem h21]
    simp only [mul_zero, mul_one, zero_add, add_zero]
    exact hq2
  have hν1 : ν {1} = ENNReal.ofReal (1 / 4) := by
    simp only [ν, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' 0 hs1, indicator_of_notMem h01,
      Measure.dirac_apply_of_mem h11, Measure.dirac_apply' 2 hs1, indicator_of_notMem h21]
    simp only [mul_zero, mul_one, zero_add, add_zero]
    rfl
  rw [hμ1, hν1, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)] at hU
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hreal
  norm_num at hreal

end Witnesses

end ProbabilityTheory
