module

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Transforms
public import TauCeti.Probability.HasLaw
public import TauCeti.Probability.StochasticOrder.Basic
public import TauCeti.Probability.StochasticOrder.Conditional
public import TauCeti.Probability.StochasticOrder.Coupling
public import TauCeti.Probability.StochasticOrder.Density
public import TauCeti.Probability.StochasticOrder.Dispersive
public import TauCeti.Probability.StochasticOrder.HazardRate
public import TauCeti.Probability.StochasticOrder.Integral
public import TauCeti.Probability.StochasticOrder.LikelihoodRatio
public import TauCeti.Probability.StochasticOrder.Mixture
public import TauCeti.Probability.StochasticOrder.Sequential
public import TauCeti.Probability.StochasticOrder.UpperSets
public import TauCeti.Probability.StochasticOrder.WeakLimit

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Real

/-!
# Tail Conditional Expectations and Fréchet–Hoeffding Dominance

This module develops Marginal Expected Shortfall ($\mathrm{MES}$), Left Expected Shortfall
($\mathrm{LES}$), comonotone and antimonotone quantile copies, quantile-integral bridges, and
closed-form Gaussian formulas, first-order stochastic dominance expectation bounds,
Fréchet–Hoeffding joint and conditional tail inequalities, and conditional mixture bounds.

## Main declarations

* `ProbabilityTheory.marginalExpectedShortfall`, `ProbabilityTheory.leftExpectedShortfall`,
  `ProbabilityTheory.comonotoneCopy`, `ProbabilityTheory.antimonotoneCopy`: tail conditional
  expectations and quantile rearrangements.
* `ProbabilityTheory.marginalExpectedShortfall_congr_ae`,
  `ProbabilityTheory.leftExpectedShortfall_congr_ae`,
  `ProbabilityTheory.marginalExpectedShortfall_const_mul`,
  `ProbabilityTheory.marginalExpectedShortfall_add_const`,
  `ProbabilityTheory.marginalExpectedShortfall_add`,
  `ProbabilityTheory.marginalExpectedShortfall_sum`: invariance and linearity of tail expected
  shortfalls.
* `ProbabilityTheory.cdf_rvValueAtRisk_eq_of_continuous_cdf`,
  `ProbabilityTheory.marginalExpectedShortfall_self_eq_rvExpectedShortfall`,
  `ProbabilityTheory.leftExpectedShortfall_eq_quantile_integral`,
  `ProbabilityTheory.one_sub_mul_rvExpectedShortfall_add_mul_leftExpectedShortfall`,
  `ProbabilityTheory.rvExpectedShortfall_gaussianReal`,
  `ProbabilityTheory.leftExpectedShortfall_gaussianReal`: continuous-CDF attainment, quantile
  integral representations, and closed-form Gaussian tail expectations.
* `ProbabilityTheory.integral_le_of_cdf_le`, `ProbabilityTheory.frechetHoeffding_joint_le`,
  `ProbabilityTheory.frechetHoeffding_le_joint`, `ProbabilityTheory.cdf_cond_Ioi_eq`,
  `ProbabilityTheory.preimage_quantile_Ioi_ae_eq_Ioo`,
  `ProbabilityTheory.preimage_quantile_one_sub_Ioi_ae_eq_Ioo`,
  `ProbabilityTheory.cdf_cond_Ioi_quantile_comonotone`,
  `ProbabilityTheory.cdf_cond_Ioi_quantile_antimonotone`,
  `ProbabilityTheory.marginalExpectedShortfall_antimonotone_le`,
  `ProbabilityTheory.le_marginalExpectedShortfall_comonotone`,
  `ProbabilityTheory.marginalExpectedShortfall_antimonotoneCopy_le`,
  `ProbabilityTheory.le_marginalExpectedShortfall_comonotoneCopy`,
  `ProbabilityTheory.lintegral_min_le_min_lintegral`,
  `ProbabilityTheory.integral_min_le_min_integral`,
  `ProbabilityTheory.max_integral_le_integral_max`: first-order stochastic dominance,
  Fréchet–Hoeffding tail comparison, and conditional mixture bounds.
* `ProbabilityTheory.exists_marginalExpectedShortfall_witness`,
  `ProbabilityTheory.exists_leftExpectedShortfall_witness`,
  `ProbabilityTheory.exists_not_marginalExpectedShortfall_add_const_of_measure_zero`,
  `ProbabilityTheory.exists_not_marginalExpectedShortfall_self_eq_rvExpectedShortfall`:
  non-vacuity and sharpness witnesses.

## References

* Jinghui Chen, Edward Furman, X. Sheldon Lin, *Static marginal expected shortfall: Systemic
  risk measurement under dependence uncertainty*, arXiv:2504.19953 (2025) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Marginal and Left Expected Shortfall and Quantile Copies -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Marginal Expected Shortfall** (`MES`) of `X` with respect to `S` at confidence level `p`:
the conditional expectation `E[X | S > VaR_p(S)]`. -/
def marginalExpectedShortfall (P : Measure Ω) (p : ℝ) (X S : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂(P[| S ⁻¹' Set.Ioi (rvValueAtRisk P p S)])

/-- Definitional equality for `ProbabilityTheory.marginalExpectedShortfall`. -/
lemma marginalExpectedShortfall_def (P : Measure Ω) (p : ℝ) (X S : Ω → ℝ) :
    marginalExpectedShortfall P p X S =
      ∫ ω, X ω ∂(P[| S ⁻¹' Set.Ioi (rvValueAtRisk P p S)]) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.marginalExpectedShortfall`. -/
@[simp, grind =]
lemma marginalExpectedShortfall_apply (P : Measure Ω) (p : ℝ) (X S : Ω → ℝ) :
    marginalExpectedShortfall P p X S =
      ∫ ω, X ω ∂(P[| S ⁻¹' Set.Ioi (rvValueAtRisk P p S)]) := (rfl)

/-- **Left Expected Shortfall** (`LES`) of `X` at confidence level `p`:
the conditional expectation `E[X | X ≤ VaR_p(X)]`. -/
def leftExpectedShortfall (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂(P[| X ⁻¹' Set.Iic (rvValueAtRisk P p X)])

/-- Definitional equality for `ProbabilityTheory.leftExpectedShortfall`. -/
lemma leftExpectedShortfall_def (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) :
    leftExpectedShortfall P p X = ∫ ω, X ω ∂(P[| X ⁻¹' Set.Iic (rvValueAtRisk P p X)]) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.leftExpectedShortfall`. -/
@[simp, grind =]
lemma leftExpectedShortfall_apply (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) :
    leftExpectedShortfall P p X = ∫ ω, X ω ∂(P[| X ⁻¹' Set.Iic (rvValueAtRisk P p X)]) := (rfl)

/-- **Comonotone quantile copy** `X^c(u) = F_X⁻¹(u)` driven by a uniform random variable `U`. -/
def comonotoneCopy (P : Measure Ω) (X : Ω → ℝ) (U : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ (P.map X).quantile (U ω)

/-- Definitional equality for `ProbabilityTheory.comonotoneCopy`. -/
lemma comonotoneCopy_def (P : Measure Ω) (X : Ω → ℝ) (U : Ω → ℝ) :
    comonotoneCopy P X U = fun ω ↦ (P.map X).quantile (U ω) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.comonotoneCopy`. -/
@[simp, grind =]
lemma comonotoneCopy_apply (P : Measure Ω) (X : Ω → ℝ) (U : Ω → ℝ) (ω : Ω) :
    comonotoneCopy P X U ω = (P.map X).quantile (U ω) := (rfl)

/-- **Antimonotone quantile copy** `X^a(u) = F_X⁻¹(1 - u)` driven by `U`. -/
def antimonotoneCopy (P : Measure Ω) (X : Ω → ℝ) (U : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ (P.map X).quantile (1 - U ω)

/-- Definitional equality for `ProbabilityTheory.antimonotoneCopy`. -/
lemma antimonotoneCopy_def (P : Measure Ω) (X : Ω → ℝ) (U : Ω → ℝ) :
    antimonotoneCopy P X U = fun ω ↦ (P.map X).quantile (1 - U ω) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.antimonotoneCopy`. -/
@[simp, grind =]
lemma antimonotoneCopy_apply (P : Measure Ω) (X : Ω → ℝ) (U : Ω → ℝ) (ω : Ω) :
    antimonotoneCopy P X U ω = (P.map X).quantile (1 - U ω) := (rfl)

end Definitions

/-! ### 2. Linearity, Almost-Everywhere Invariance, and Quantile Bridges -/

section LinearityAndBridges

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_eq_set_preimage {α β : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → β}
    (hfg : f =ᵐ[μ] g) (s : Set β) : (f ⁻¹' s : Set α) =ᵐ[μ] (g ⁻¹' s : Set α) := by
  filter_upwards [hfg] with ω hω
  simp only [Set.mem_preimage, hω]

/-- `marginalExpectedShortfall` is invariant under `P`-almost-everywhere equality of `X` and `S`. -/
theorem marginalExpectedShortfall_congr_ae {P : Measure Ω} {p : ℝ} {X X' S S' : Ω → ℝ}
    (hX : X =ᵐ[P] X') (hS : S =ᵐ[P] S') :
    marginalExpectedShortfall P p X S = marginalExpectedShortfall P p X' S' := by
  have hvar : rvValueAtRisk P p S = rvValueAtRisk P p S' := by
    rw [rvValueAtRisk_apply, rvValueAtRisk_apply, Measure.map_congr hS]
  have hset : (S ⁻¹' Set.Ioi (rvValueAtRisk P p S) : Set Ω) =ᵐ[P]
      (S' ⁻¹' Set.Ioi (rvValueAtRisk P p S') : Set Ω) := by
    rw [hvar]
    exact ae_eq_set_preimage hS _
  rw [marginalExpectedShortfall_apply, marginalExpectedShortfall_apply, cond_congr_ae hset]
  exact integral_congr_ae (cond_absolutelyContinuous hX)

/-- `leftExpectedShortfall` is invariant under `P`-almost-everywhere equality of `X`. -/
theorem leftExpectedShortfall_congr_ae {P : Measure Ω} {p : ℝ} {X X' : Ω → ℝ} (hX : X =ᵐ[P] X') :
    leftExpectedShortfall P p X = leftExpectedShortfall P p X' := by
  have hvar : rvValueAtRisk P p X = rvValueAtRisk P p X' := by
    rw [rvValueAtRisk_apply, rvValueAtRisk_apply, Measure.map_congr hX]
  have hset : (X ⁻¹' Set.Iic (rvValueAtRisk P p X) : Set Ω) =ᵐ[P]
      (X' ⁻¹' Set.Iic (rvValueAtRisk P p X') : Set Ω) := by
    rw [hvar]
    exact ae_eq_set_preimage hX _
  rw [leftExpectedShortfall_apply, leftExpectedShortfall_apply, cond_congr_ae hset]
  exact integral_congr_ae (cond_absolutelyContinuous hX)

/-- Positive or negative homogeneity: `MES_p(c * X, S) = c * MES_p(X, S)`. -/
theorem marginalExpectedShortfall_const_mul (P : Measure Ω) (p : ℝ) (c : ℝ) (X S : Ω → ℝ) :
    marginalExpectedShortfall P p (fun ω ↦ c * X ω) S =
      c * marginalExpectedShortfall P p X S := by
  rw [marginalExpectedShortfall_apply, marginalExpectedShortfall_apply, integral_const_mul]

private lemma integrable_cond_of_integrable {P : Measure Ω}
    {A : Set Ω} (hA : P A ≠ 0) {X : Ω → ℝ} (hX : Integrable X P) :
    Integrable X (P[|A]) := by
  rw [ProbabilityTheory.cond]
  exact hX.restrict.smul_measure (ENNReal.inv_ne_top.mpr hA)

/-- Cash-translation equivariance of `marginalExpectedShortfall` when the conditioning event has
positive measure. -/
theorem marginalExpectedShortfall_add_const {P : Measure Ω} [IsFiniteMeasure P] {p : ℝ}
    {X S : Ω → ℝ} (hX : Integrable X P)
    (hpos : P (S ⁻¹' Set.Ioi (rvValueAtRisk P p S)) ≠ 0) (c : ℝ) :
    marginalExpectedShortfall P p (fun ω ↦ X ω + c) S =
      marginalExpectedShortfall P p X S + c := by
  have : IsProbabilityMeasure (P[| S ⁻¹' Set.Ioi (rvValueAtRisk P p S)]) :=
    cond_isProbabilityMeasure hpos
  rw [marginalExpectedShortfall_apply, marginalExpectedShortfall_apply,
    integral_add (integrable_cond_of_integrable hpos hX) (integrable_const c),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Additivity of `marginalExpectedShortfall` in the individual risk `X`. -/
theorem marginalExpectedShortfall_add {P : Measure Ω} {p : ℝ}
    {X Y S : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hpos : P (S ⁻¹' Set.Ioi (rvValueAtRisk P p S)) ≠ 0) :
    marginalExpectedShortfall P p (fun ω ↦ X ω + Y ω) S =
      marginalExpectedShortfall P p X S + marginalExpectedShortfall P p Y S := by
  rw [marginalExpectedShortfall_apply, marginalExpectedShortfall_apply,
    marginalExpectedShortfall_apply,
    integral_add (integrable_cond_of_integrable hpos hX) (integrable_cond_of_integrable hpos hY)]

/-- Finite-sum linearity of `marginalExpectedShortfall` across a portfolio `∑ i ∈ s, X i`. -/
theorem marginalExpectedShortfall_sum {ι : Type*} (s : Finset ι) {P : Measure Ω}
    {p : ℝ} {X : ι → Ω → ℝ} {S : Ω → ℝ}
    (hX : ∀ i ∈ s, Integrable (X i) P)
    (hpos : P (S ⁻¹' Set.Ioi (rvValueAtRisk P p S)) ≠ 0) :
    marginalExpectedShortfall P p (fun ω ↦ ∑ i ∈ s, X i ω) S =
      ∑ i ∈ s, marginalExpectedShortfall P p (X i) S := by
  classical
  have hind : ∀ t : Finset ι, (∀ i ∈ t, Integrable (X i) P) →
      Integrable (fun ω ↦ ∑ i ∈ t, X i ω) P ∧
        marginalExpectedShortfall P p (fun ω ↦ ∑ i ∈ t, X i ω) S =
          ∑ i ∈ t, marginalExpectedShortfall P p (X i) S := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨integrable_zero Ω ℝ P, ?_⟩
      simp [marginalExpectedShortfall_apply]
    | insert a t ha ih =>
      have ha_int : Integrable (X a) P := ht a (Finset.mem_insert_self a t)
      obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have hsum_fn : (fun ω ↦ ∑ i ∈ insert a t, X i ω) =
          fun ω ↦ X a ω + ∑ i ∈ t, X i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hsum_fn, Finset.sum_insert ha]
      exact ⟨ha_int.add ht_int,
        (marginalExpectedShortfall_add ha_int ht_int hpos).trans (congrArg _ ht_eq)⟩
  exact (hind s hX).2

/-- Whenever `cdf (P.map X)` is continuous and `p ∈ Set.Ioo 0 1`, `cdf (P.map X)` attains `p` at
`rvValueAtRisk P p X`. -/
theorem cdf_rvValueAtRisk_eq_of_continuous_cdf {P : Measure Ω} {p : ℝ} {X : Ω → ℝ}
    (hcont : Continuous (cdf (P.map X))) (hp : p ∈ Set.Ioo 0 1) :
    cdf (P.map X) (rvValueAtRisk P p X) = p := by
  rw [rvValueAtRisk_apply, valueAtRisk_apply]
  exact Measure.cdf_quantile (P.map X) hcont hp.1 hp.2

private lemma integral_cond_eq_inv_mul_setIntegral {P : Measure Ω} (A : Set Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(P[|A]) = (P.real A)⁻¹ * ∫ ω in A, f ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    measureReal_def]

private lemma preimage_quantile_Ioi_eq_Ioo {ν : Measure ℝ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf ν (ν.quantile p) = p) :
    Set.Ioo (0 : ℝ) 1 ∩ ν.quantile ⁻¹' Set.Ioi (ν.quantile p) = Set.Ioo p 1 := by
  ext u
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage, Set.mem_Ioi]
  refine ⟨fun ⟨⟨hu0, hu1⟩, hpu⟩ ↦ ⟨?_, hu1⟩, fun ⟨hpu, hu1⟩ ↦ ⟨⟨hp.1.trans hpu, hu1⟩, ?_⟩⟩
  · rw [← hcdf]
    exact (Measure.lt_quantile_iff ν hu0 hu1).mp hpu
  · exact (Measure.lt_quantile_iff ν (hp.1.trans hpu) hu1).mpr (hcdf.symm ▸ hpu)

private lemma preimage_quantile_Iic_eq_Ioc {ν : Measure ℝ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf ν (ν.quantile p) = p) :
    Set.Ioo (0 : ℝ) 1 ∩ ν.quantile ⁻¹' Set.Iic (ν.quantile p) = Set.Ioc 0 p := by
  ext u
  simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc]
  refine ⟨fun ⟨⟨hu0, hu1⟩, hup⟩ ↦ ⟨hu0, ?_⟩, fun ⟨hu0, hup⟩ ↦ ⟨⟨hu0, hup.trans_lt hp.2⟩, ?_⟩⟩
  · rw [← hcdf]
    exact (Measure.quantile_le_iff ν hu0 hu1).mp hup
  · exact (Measure.quantile_le_iff ν hu0 (hup.trans_lt hp.2)).mpr (hcdf.symm ▸ hup)

/-- **Quantile integral bridge for Marginal Expected Shortfall**: when `F_S(VaR_p(S)) = p` and
`p ∈ Set.Ioo 0 1`, `MES_p(S, S)` coincides with `rvExpectedShortfall P p S`. -/
theorem marginalExpectedShortfall_self_eq_rvExpectedShortfall
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {S : Ω → ℝ}
    (hS : Integrable S P) (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (P.map S) (rvValueAtRisk P p S) = p) :
    marginalExpectedShortfall P p S S = rvExpectedShortfall P p S := by
  set ν := P.map S
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  set s := ν.quantile p
  have hcdf' : cdf ν s = p := by
    simpa only [rvValueAtRisk_apply, valueAtRisk_apply] using hcdf
  have hmass : P.real (S ⁻¹' Set.Ioi s) = 1 - p := by
    rw [← map_measureReal_apply_of_aemeasurable hS.aemeasurable measurableSet_Ioi]
    change ν.real (Set.Ioi s) = 1 - p
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf']
  have hint : ∫ ω in S ⁻¹' Set.Ioi s, S ω ∂P = ∫ u in Set.Ioo p 1, ν.quantile u := by
    have h1 : ∫ x in Set.Ioi s, x ∂ν = ∫ ω in S ⁻¹' Set.Ioi s, S ω ∂P :=
      setIntegral_map measurableSet_Ioi
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _) hS.aemeasurable
    have h2 : ∫ x in Set.Ioi s, x ∂ν =
        ∫ u in ν.quantile ⁻¹' Set.Ioi s, ν.quantile u ∂(volume.restrict (Set.Ioo 0 1)) := by
      conv_lhs => rw [← Measure.map_quantile_volume_Ioo ν]
      exact setIntegral_map measurableSet_Ioi
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
        (Measure.measurable_quantile ν).aemeasurable
    rw [← h1, h2, Measure.restrict_restrict (Measure.measurable_quantile ν measurableSet_Ioi),
      Set.inter_comm, preimage_quantile_Ioi_eq_Ioo hp hcdf']
  rw [marginalExpectedShortfall_apply, rvValueAtRisk_apply, valueAtRisk_apply]
  change (∫ ω, S ω ∂(P[| S ⁻¹' Set.Ioi s])) = _
  rw [integral_cond_eq_inv_mul_setIntegral, hmass, hint, rvExpectedShortfall_apply,
    expectedShortfall_apply]

/-- **Quantile integral bridge for Left Expected Shortfall**: when `F_X(VaR_p(X)) = p` and
`p ∈ Set.Ioo 0 1`, `LES_p(X) = p⁻¹ * ∫ u in Set.Ioo 0 p, (P.map X).quantile u`. -/
theorem leftExpectedShortfall_eq_quantile_integral
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : Ω → ℝ}
    (hX : Integrable X P) (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (P.map X) (rvValueAtRisk P p X) = p) :
    leftExpectedShortfall P p X = p⁻¹ * ∫ u in Set.Ioo 0 p, (P.map X).quantile u := by
  set ν := P.map X
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  set s := ν.quantile p
  have hcdf' : cdf ν s = p := by
    simpa only [rvValueAtRisk_apply, valueAtRisk_apply] using hcdf
  have hmass : P.real (X ⁻¹' Set.Iic s) = p := by
    rw [← Measure.cdf_map P X hX.aemeasurable]
    exact hcdf'
  have hint : ∫ ω in X ⁻¹' Set.Iic s, X ω ∂P = ∫ u in Set.Ioo 0 p, ν.quantile u := by
    have h1 : ∫ x in Set.Iic s, x ∂ν = ∫ ω in X ⁻¹' Set.Iic s, X ω ∂P :=
      setIntegral_map measurableSet_Iic
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _) hX.aemeasurable
    have h2 : ∫ x in Set.Iic s, x ∂ν =
        ∫ u in ν.quantile ⁻¹' Set.Iic s, ν.quantile u ∂(volume.restrict (Set.Ioo 0 1)) := by
      conv_lhs => rw [← Measure.map_quantile_volume_Ioo ν]
      exact setIntegral_map measurableSet_Iic
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
        (Measure.measurable_quantile ν).aemeasurable
    rw [← h1, h2, Measure.restrict_restrict (Measure.measurable_quantile ν measurableSet_Iic),
      Set.inter_comm, preimage_quantile_Iic_eq_Ioc hp hcdf', integral_Ioc_eq_integral_Ioo]
  rw [leftExpectedShortfall_apply, rvValueAtRisk_apply, valueAtRisk_apply]
  change (∫ ω, X ω ∂(P[| X ⁻¹' Set.Iic s])) = _
  rw [integral_cond_eq_inv_mul_setIntegral, hmass, hint]

/-- **Tail-splitting expectation identity**: when `F_X(VaR_p(X)) = p` and `p ∈ Set.Ioo 0 1`,
`(1 - p) * rvExpectedShortfall P p X + p * leftExpectedShortfall P p X = ∫ ω, X ω ∂P`. -/
theorem one_sub_mul_rvExpectedShortfall_add_mul_leftExpectedShortfall
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : Ω → ℝ}
    (hX : Integrable X P) (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (P.map X) (rvValueAtRisk P p X) = p) :
    (1 - p) * rvExpectedShortfall P p X + p * leftExpectedShortfall P p X = ∫ ω, X ω ∂P := by
  set ν := P.map X
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hν_int : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hq : IntegrableOn ν.quantile (Set.Ioo 0 1) :=
    (Measure.integrableOn_quantile_iff ν).mpr hν_int
  have hq1 : IntegrableOn ν.quantile (Set.Ioc 0 p) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hq.mono_set (Set.Ioo_subset_Ioo le_rfl hp.2.le)
  have hq2 : IntegrableOn ν.quantile (Set.Ioo p 1) :=
    hq.mono_set (Set.Ioo_subset_Ioo hp.1.le le_rfl)
  rw [rvExpectedShortfall_apply, expectedShortfall_apply,
    leftExpectedShortfall_eq_quantile_integral hX hp hcdf,
    mul_inv_cancel_left₀ (sub_pos.mpr hp.2).ne', mul_inv_cancel_left₀ hp.1.ne', add_comm]
  have hunion : ∫ u in Set.Ioo 0 1, ν.quantile u =
      (∫ u in Set.Ioo 0 p, ν.quantile u) + ∫ u in Set.Ioo p 1, ν.quantile u := by
    rw [← Set.Ioc_union_Ioo_eq_Ioo hp.1.le hp.2, setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc 0 p) (h2 : _ ∈ Set.Ioo p 1) ↦
        h1.2.not_gt h2.1)
      measurableSet_Ioo hq1 hq2, integral_Ioc_eq_integral_Ioo]
  have him : ∫ x : ℝ, x ∂ν = ∫ ω, X ω ∂P :=
    integral_map hX.aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
  rw [← hunion, Measure.setIntegral_quantile_eq_integral ν, him]

private lemma integrable_id_gaussianReal_zero_one :
    Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

private lemma integral_Ioi_mul_gaussianPDFReal_zero_one (z : ℝ) :
    ∫ x in Set.Ioi z, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 z := by
  have hφ_eq : gaussianPDFReal 0 1 =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
    funext TauCeti.Probability.gaussianPDFReal_zero_one
  have hcont : Continuous (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) := by
    rw [hφ_eq]; fun_prop
  have hint : Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) volume := by
    have hsmul := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := id)).mp integrable_id_gaussianReal_zero_one
    refine hsmul.congr (ae_of_all _ fun x ↦ ?_)
    simp [mul_comm]
  have hlim1 : Tendsto (fun b : ℝ ↦ ∫ x in z..b, x * gaussianPDFReal 0 1 x) atTop
      (𝓝 (∫ x in Set.Ioi z, x * gaussianPDFReal 0 1 x)) :=
    intervalIntegral_tendsto_integral_Ioi z hint.integrableOn tendsto_id
  have hlim2 : Tendsto (fun b : ℝ ↦ ∫ x in z..b, x * gaussianPDFReal 0 1 x) atTop
      (𝓝 (gaussianPDFReal 0 1 z)) := by
    have hftc : ∀ b : ℝ, ∫ x in z..b, x * gaussianPDFReal 0 1 x =
        gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 b := fun b ↦ by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := z) (b := b)
        (f := fun x ↦ -gaussianPDFReal 0 1 x) (f' := fun x ↦ x * gaussianPDFReal 0 1 x)
        (fun x _ ↦ by
          convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg using 1
          simp)
        (hcont.intervalIntegrable z b)
      linarith
    simp_rw [hftc]
    have hφ0 : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
      have hexp : Tendsto (fun b : ℝ ↦ Real.exp (-(b ^ 2 / 2))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
        exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
      rw [hφ_eq]
      simpa using hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    simpa using tendsto_const_nhds.sub hφ0
  exact tendsto_nhds_unique hlim1 hlim2

private lemma setIntegral_Ioo_quantile_gaussianReal_zero_one {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ u in Set.Ioo p 1, (gaussianReal 0 1).quantile u =
      gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) := by
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  set z := (gaussianReal 0 1).quantile p
  have hcdf : cdf (gaussianReal 0 1) z = p :=
    Measure.cdf_quantile (gaussianReal 0 1)
      (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)) hp.1 hp.2
  have hpre : Set.Ioo (0 : ℝ) 1 ∩ (gaussianReal 0 1).quantile ⁻¹' Set.Ioi z = Set.Ioo p 1 :=
    preimage_quantile_Ioi_eq_Ioo hp hcdf
  have him : ∫ x in Set.Ioi z, x ∂(gaussianReal 0 1) =
      ∫ u in (gaussianReal 0 1).quantile ⁻¹' Set.Ioi z,
        (gaussianReal 0 1).quantile u ∂(volume.restrict (Set.Ioo 0 1)) := by
    conv_lhs => rw [← Measure.map_quantile_volume_Ioo (gaussianReal 0 1)]
    exact setIntegral_map measurableSet_Ioi
      (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
      (Measure.measurable_quantile (gaussianReal 0 1)).aemeasurable
  calc
    ∫ u in Set.Ioo p 1, (gaussianReal 0 1).quantile u
        = ∫ u in (gaussianReal 0 1).quantile ⁻¹' Set.Ioi z,
            (gaussianReal 0 1).quantile u ∂(volume.restrict (Set.Ioo 0 1)) := by
          rw [Measure.restrict_restrict
            (Measure.measurable_quantile (gaussianReal 0 1) measurableSet_Ioi),
            Set.inter_comm, hpre]
    _ = ∫ x in Set.Ioi z, x ∂(gaussianReal 0 1) := him.symm
    _ = ∫ x in Set.Ioi z, x * gaussianPDFReal 0 1 x := by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
            restrict_withDensity measurableSet_Ioi,
            integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
              (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          rw [toReal_gaussianPDF, smul_eq_mul, mul_comm]
    _ = gaussianPDFReal 0 1 z := integral_Ioi_mul_gaussianPDFReal_zero_one z

private lemma quantile_gaussianReal_zero_one_symm {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
  have hnull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have hstrict : StrictMono (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  refine hstrict.injective ?_
  rw [Measure.cdf_quantile (gaussianReal 0 1) hcont hu'.1 hu'.2,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    Measure.cdf_quantile (gaussianReal 0 1) hcont hu.1 hu.2]

/-- **Closed-form Gaussian Expected Shortfall**: for `X ~ N(m, v)` with `v ≥ 0` and
`p ∈ Set.Ioo 0 1`, `expectedShortfall (gaussianReal m v) p =
m + √(v : ℝ) * gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p)`. -/
theorem rvExpectedShortfall_gaussianReal (m : ℝ) (v : ℝ≥0) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    expectedShortfall (gaussianReal m v) p =
      m + √(v : ℝ) * gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  rw [expectedShortfall_apply]
  rcases eq_or_ne v 0 with rfl | hv
  · have hcongr : Set.EqOn (fun u ↦ (gaussianReal m 0).quantile u) (fun _ ↦ m) (Set.Ioo p 1) :=
      fun u hu ↦ by
        dsimp only
        rw [gaussianReal_zero_var, Measure.quantile_dirac m (hp.1.trans hu.1) hu.2.le]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal h1p.le, smul_eq_mul,
      inv_mul_cancel_left₀ h1p.ne']
    simp
  · have hcongr : Set.EqOn (fun u ↦ (gaussianReal m v).quantile u)
        (fun u ↦ m + √(v : ℝ) * (gaussianReal 0 1).quantile u) (Set.Ioo p 1) := fun u hu ↦
      TauCeti.Probability.quantile_gaussianReal_eq_add_mul m v ⟨hp.1.trans hu.1, hu.2⟩
    have hq_int : IntegrableOn (fun u ↦ (gaussianReal 0 1).quantile u) (Set.Ioo p 1) :=
      ((Measure.integrableOn_quantile_iff (gaussianReal 0 1)).mpr
        integrable_id_gaussianReal_zero_one).mono_set (Set.Ioo_subset_Ioo hp.1.le le_rfl)
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      integral_add (integrableOn_const (by simp)) (hq_int.const_mul _),
      setIntegral_const, integral_const_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal h1p.le, smul_eq_mul,
      setIntegral_Ioo_quantile_gaussianReal_zero_one hp]
    field_simp [h1p.ne']

/-- **Closed-form Gaussian Left Expected Shortfall**: for `X ~ N(m, v)` with `v ≥ 0` and
`p ∈ Set.Ioo 0 1`, `leftExpectedShortfall (gaussianReal m v) (1 - p) id =
m - √(v : ℝ) * gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - p)) / (1 - p)`. -/
theorem leftExpectedShortfall_gaussianReal (m : ℝ) (v : ℝ≥0) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    leftExpectedShortfall (gaussianReal m v) (1 - p) id =
      m - √(v : ℝ) * gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - p)) / (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hp' : 1 - p ∈ Set.Ioo 0 1 := ⟨h1p, sub_lt_self 1 hp.1⟩
  rcases eq_or_ne v 0 with rfl | hv
  · have hvar : rvValueAtRisk (gaussianReal m 0) (1 - p) id = m := by
      rw [rvValueAtRisk_apply, valueAtRisk_apply, Measure.map_id, gaussianReal_zero_var,
        Measure.quantile_dirac m hp'.1 hp'.2.le]
    have hrest : (Measure.dirac m).restrict (Set.Iic m) = Measure.dirac m := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter measurableSet_Iic),
        Measure.dirac_apply' _ hs]
      by_cases hm : m ∈ s <;> simp [hm]
    have hcond : (gaussianReal m 0)[| (id : ℝ → ℝ) ⁻¹' Set.Iic m] = Measure.dirac m := by
      rw [gaussianReal_zero_var, ProbabilityTheory.cond, Set.preimage_id, hrest,
        Measure.dirac_apply' m measurableSet_Iic, Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl),
        Pi.one_apply, inv_one, one_smul]
    rw [leftExpectedShortfall_apply, hvar, hcond, integral_dirac]
    simp
  · have hnull : NullSingletonClass (gaussianReal m v) :=
      nullSingletonClass_gaussianReal (μ := m) hv
    have hcdf : cdf ((gaussianReal m v).map id) (rvValueAtRisk (gaussianReal m v) (1 - p) id) =
        1 - p := by
      rw [rvValueAtRisk_apply, valueAtRisk_apply, Measure.map_id]
      exact Measure.cdf_quantile (gaussianReal m v)
        (Measure.continuous_cdf_of_noAtoms (gaussianReal m v)) hp'.1 hp'.2
    have hid_int : Integrable (id : ℝ → ℝ) (gaussianReal m v) := by
      have hv_pos : (0 : ℝ) < √(v : ℝ) :=
        Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
      have h0 : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
      have h1 : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 1 y * y) volume :=
        (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
          (μ := 0) (v := 1) one_ne_zero (g := id)).mp integrable_id_gaussianReal_zero_one
      have hlin : Integrable (fun y : ℝ ↦
          (m / √(v : ℝ)) * gaussianPDFReal 0 1 y + gaussianPDFReal 0 1 y * y) volume :=
        (h0.const_mul _).add h1
      let T : ℝ → ℝ := fun x ↦ (√(v : ℝ))⁻¹ * x + (-m / √(v : ℝ))
      have hT_map : volume.map T = ENNReal.ofReal |(√(v : ℝ))⁻¹⁻¹| • volume :=
        TauCeti.map_volume_mul_add (inv_ne_zero hv_pos.ne') (-m / √(v : ℝ))
      have hcomp_T : Integrable (fun x : ℝ ↦
          (m / √(v : ℝ)) * gaussianPDFReal 0 1 (T x) +
            gaussianPDFReal 0 1 (T x) * T x) volume := by
        have hmap_int : Integrable (fun y : ℝ ↦
            (m / √(v : ℝ)) * gaussianPDFReal 0 1 y +
              gaussianPDFReal 0 1 y * y) (volume.map T) := by
          rw [hT_map]
          exact hlin.smul_measure ENNReal.ofReal_ne_top
        have haesm : AEStronglyMeasurable (fun y : ℝ ↦
            (m / √(v : ℝ)) * gaussianPDFReal 0 1 y +
              gaussianPDFReal 0 1 y * y) (volume.map T) := by
          rw [hT_map]
          exact hlin.aestronglyMeasurable.smul_measure _
        exact (integrable_map_measure haesm (by fun_prop)).mp hmap_int
      refine (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := m) (v := v) hv (g := id)).mpr (hcomp_T.congr (ae_of_all _ fun x ↦ ?_))
      have hTx : T x = (x - m) / √(v : ℝ) := by simp only [T]; ring
      dsimp only
      rw [hTx, gaussianPDFReal_def, gaussianPDFReal_def, smul_eq_mul, id_eq]
      dsimp only
      have hsqrt : √(2 * Real.pi * (v : ℝ)) = √(2 * Real.pi) * √(v : ℝ) :=
        Real.sqrt_mul (by positivity) (v : ℝ)
      have hv_sq : (√(v : ℝ)) ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
      have hexp : -((x - m) / √(v : ℝ) - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) =
          -(x - m) ^ 2 / (2 * (v : ℝ)) := by
        simp only [NNReal.coe_one, sub_zero, mul_one]
        field_simp [hv_pos.ne']
        rw [hv_sq]
      rw [hsqrt, hexp]
      simp only [NNReal.coe_one, mul_one]
      field_simp [hv_pos.ne']
      ring
    rw [leftExpectedShortfall_eq_quantile_integral hid_int hp' hcdf, Measure.map_id]
    have hcongr : Set.EqOn (fun u ↦ (gaussianReal m v).quantile u)
        (fun u ↦ m + √(v : ℝ) * (gaussianReal 0 1).quantile u) (Set.Ioo 0 (1 - p)) := fun u hu ↦
      TauCeti.Probability.quantile_gaussianReal_eq_add_mul m v ⟨hu.1, hu.2.trans hp'.2⟩
    have hq_int : IntegrableOn (fun u ↦ (gaussianReal 0 1).quantile u) (Set.Ioo 0 (1 - p)) :=
      ((Measure.integrableOn_quantile_iff (gaussianReal 0 1)).mpr
        integrable_id_gaussianReal_zero_one).mono_set (Set.Ioo_subset_Ioo le_rfl hp'.2.le)
    have hq_neg : ∫ u in Set.Ioo 0 (1 - p), (gaussianReal 0 1).quantile u =
        -gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - p)) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u ↦ (gaussianReal 0 1).quantile u) (1 : ℝ) (a := p) (b := 1)
      simp only [sub_self] at hsub
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1p.le, ← hsub]
      have hae : ∀ᵐ u : ℝ, u ∈ Set.Ioc p 1 →
          (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
        filter_upwards [Set.Countable.ae_notMem (Set.countable_singleton (1 : ℝ)) volume]
          with u hu1 huIoc
        exact quantile_gaussianReal_zero_one_symm ⟨hp.1.trans huIoc.1, lt_of_le_of_ne huIoc.2 hu1⟩
      rw [intervalIntegral.integral_of_le hp.2.le, setIntegral_congr_ae measurableSet_Ioc hae,
        integral_neg, integral_Ioc_eq_integral_Ioo,
        setIntegral_Ioo_quantile_gaussianReal_zero_one hp,
        ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 ((gaussianReal 0 1).quantile p),
        ← quantile_gaussianReal_zero_one_symm hp]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      integral_add (integrableOn_const (by simp)) (hq_int.const_mul _),
      setIntegral_const, integral_const_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal h1p.le, smul_eq_mul, hq_neg]
    field_simp [h1p.ne']
    ring

end LinearityAndBridges

/-! ### 3. First-Order Stochastic Dominance and Fréchet–Hoeffding Tail Comparison -/

section StochasticDominanceAndFrechet

/-- **First-order stochastic dominance expectation bound**: if `cdf (Q.map Y) t ≤ cdf (P.map X) t`
for all `t : ℝ` and `X, Y` are integrable, then `∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂Q`. -/
theorem integral_le_of_cdf_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Integrable X P) (hY : Integrable Y Q)
    (hcdf : ∀ t : ℝ, cdf (Q.map Y) t ≤ cdf (P.map X) t) :
    ∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂Q := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  obtain ⟨π, hπ, hle⟩ :=
    (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le (P.map X) (Q.map Y)).mpr hcdf
  have hfst_int : Integrable Prod.fst π := by
    have hid : Integrable (id : ℝ → ℝ) (P.map X) :=
      (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
    rw [← hπ.fst_eq, Measure.fst] at hid
    exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp hid
  have hsnd_int : Integrable Prod.snd π := by
    have hid : Integrable (id : ℝ → ℝ) (Q.map Y) :=
      (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY
    rw [← hπ.snd_eq, Measure.snd] at hid
    exact (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp hid
  have hmono : ∫ z, z.1 ∂π ≤ ∫ z, z.2 ∂π := integral_mono_ae hfst_int hsnd_int hle
  have h1 : ∫ z : ℝ × ℝ, z.1 ∂π = ∫ ω, X ω ∂P := by
    have ha : ∫ x : ℝ, x ∂π.fst = ∫ z : ℝ × ℝ, z.1 ∂π :=
      integral_map measurable_fst.aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
    have hb : ∫ x : ℝ, x ∂(P.map X) = ∫ ω, X ω ∂P :=
      integral_map hX.aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
    rw [← ha, hπ.fst_eq, hb]
  have h2 : ∫ z : ℝ × ℝ, z.2 ∂π = ∫ ω, Y ω ∂Q := by
    have ha : ∫ x : ℝ, x ∂π.snd = ∫ z : ℝ × ℝ, z.2 ∂π :=
      integral_map measurable_snd.aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
    have hb : ∫ x : ℝ, x ∂(Q.map Y) = ∫ ω, Y ω ∂Q :=
      integral_map hY.aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
    rw [← ha, hπ.snd_eq, hb]
  linarith [hmono, h1, h2]

private lemma isCoupling_map_prodMk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X S : Ω → ℝ} (hX : Measurable X) (hS : Measurable S) :
    TauCeti.IsCoupling (P.map fun ω ↦ (X ω, S ω)) (P.map X) (P.map S) :=
  ⟨Measure.fst_map_prodMk₀ hX.aemeasurable hS.aemeasurable,
    Measure.snd_map_prodMk₀ hX.aemeasurable hS.aemeasurable⟩

private lemma jointCdf_map_prodMk_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X S : Ω → ℝ} (hX : Measurable X) (hS : Measurable S) (x s : ℝ) :
    jointCdf (P.map fun ω ↦ (X ω, S ω)) x s = P.real {ω | X ω ≤ x ∧ S ω ≤ s} := by
  rw [jointCdf_def, map_measureReal_apply (hX.prodMk hS) (measurableSet_Iic.prod measurableSet_Iic)]
  congr 1

/-- **Fréchet–Hoeffding joint upper bound**:
`P.real {ω | X ω ≤ x ∧ S ω ≤ s} ≤ min (cdf (P.map X) x) (cdf (P.map S) s)`. -/
theorem frechetHoeffding_joint_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X S : Ω → ℝ} (hX : Measurable X) (hS : Measurable S)
    (x s : ℝ) :
    P.real {ω | X ω ≤ x ∧ S ω ≤ s} ≤ min (cdf (P.map X) x) (cdf (P.map S) s) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  rw [← jointCdf_map_prodMk_eq hX hS x s]
  exact jointCdf_le_frechetUpper (isCoupling_map_prodMk hX hS) x s

/-- **Fréchet–Hoeffding joint lower bound**:
`max (cdf (P.map X) x + cdf (P.map S) s - 1) 0 ≤ P.real {ω | X ω ≤ x ∧ S ω ≤ s}`. -/
theorem frechetHoeffding_le_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X S : Ω → ℝ} (hX : Measurable X) (hS : Measurable S)
    (x s : ℝ) :
    max (cdf (P.map X) x + cdf (P.map S) s - 1) 0 ≤ P.real {ω | X ω ≤ x ∧ S ω ≤ s} := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  rw [← jointCdf_map_prodMk_eq hX hS x s]
  exact frechetLower_le_jointCdf (isCoupling_map_prodMk hX hS) x s

/-- **Upper-tail conditional CDF identity**: for `0 < P.real (S ⁻¹' Set.Ioi s)`,
`cdf ((P[| S ⁻¹' Set.Ioi s]).map X) t =
(cdf (P.map X) t - P.real {ω | X ω ≤ t ∧ S ω ≤ s}) / P.real (S ⁻¹' Set.Ioi s)`. -/
theorem cdf_cond_Ioi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X S : Ω → ℝ} (hX : Measurable X) (hS : Measurable S)
    (s : ℝ) (hpos : 0 < P.real (S ⁻¹' Set.Ioi s)) (t : ℝ) :
    cdf ((P[| S ⁻¹' Set.Ioi s]).map X) t =
      (cdf (P.map X) t - P.real {ω | X ω ≤ t ∧ S ω ≤ s}) / P.real (S ⁻¹' Set.Ioi s) := by
  have hA_ne : P (S ⁻¹' Set.Ioi s) ≠ 0 :=
    fun h0 ↦ by simp [measureReal_def, h0] at hpos
  have : IsProbabilityMeasure (P[| S ⁻¹' Set.Ioi s]) := cond_isProbabilityMeasure hA_ne
  rw [Measure.cdf_map _ X hX.aemeasurable, measureReal_def,
    ProbabilityTheory.cond_apply (hS measurableSet_Ioi), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  have hsplit :
      X ⁻¹' Set.Iic t = {ω | X ω ≤ t ∧ S ω ≤ s} ∪ (S ⁻¹' Set.Ioi s ∩ X ⁻¹' Set.Iic t) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi,
      Set.mem_ofPred_eq]
    rcases le_or_gt (S ω) s with h | h <;> tauto
  have hdisj : Disjoint {ω | X ω ≤ t ∧ S ω ≤ s} (S ⁻¹' Set.Ioi s ∩ X ⁻¹' Set.Iic t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
  have hunion :=
    measureReal_union (μ := P) hdisj ((hS measurableSet_Ioi).inter (hX measurableSet_Iic))
  rw [← hsplit, ← Measure.cdf_map P X hX.aemeasurable] at hunion
  congr 1
  linarith

/-- Under `unitUniformMeasure`, the upper-tail event `{u | νS.quantile u > νS.quantile p}`
agrees almost everywhere with `Set.Ioo (cdf νS (νS.quantile p)) 1`. -/
theorem preimage_quantile_Ioi_ae_eq_Ioo (νS : Measure ℝ) (p : ℝ) :
    ((fun u ↦ νS.quantile u) ⁻¹' Set.Ioi (νS.quantile p) : Set ℝ) =ᵐ[unitUniformMeasure]
      Set.Ioo (cdf νS (νS.quantile p)) 1 := by
  filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
  exact ⟨fun hsu ↦ ⟨(Measure.lt_quantile_iff νS hu.1 hu.2).mp hsu, hu.2⟩,
    fun ⟨hqu, _⟩ ↦ (Measure.lt_quantile_iff νS hu.1 hu.2).mpr hqu⟩

/-- Under `unitUniformMeasure`, the upper-tail event `{u | νS.quantile (1 - u) > νS.quantile p}`
agrees almost everywhere with `Set.Ioo 0 (1 - cdf νS (νS.quantile p))`. -/
theorem preimage_quantile_one_sub_Ioi_ae_eq_Ioo (νS : Measure ℝ) (p : ℝ) :
    ((fun u ↦ νS.quantile (1 - u)) ⁻¹' Set.Ioi (νS.quantile p) : Set ℝ) =ᵐ[unitUniformMeasure]
      Set.Ioo 0 (1 - cdf νS (νS.quantile p)) := by
  filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
  have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  refine ⟨fun hsu ↦ ⟨hu.1, ?_⟩, fun ⟨_, huq⟩ ↦ ?_⟩
  · have h := (Measure.lt_quantile_iff νS hu'.1 hu'.2).mp hsu
    linarith
  · exact (Measure.lt_quantile_iff νS hu'.1 hu'.2).mpr (by linarith)

private lemma unitUniformMeasure_real_Ioo_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitUniformMeasure.real (Set.Ioo a b) = b - a := by
  rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo]
  have hinter : Set.Ioo a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ioo a b := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc]
    exact ⟨And.left, fun h ↦ ⟨h, ha.trans h.1.le, h.2.le.trans hb⟩⟩
  rw [hinter, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma unitUniformMeasure_real_Icc_eq {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitUniformMeasure.real (Set.Icc a b) = max (b - a) 0 := by
  rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨And.left, fun h ↦ ⟨h, ha.trans h.1, h.2.trans hb⟩⟩
  rw [hinter, Real.volume_Icc]
  rcases le_total a b with hab | hab
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab), max_eq_left (sub_nonneg.mpr hab)]
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hab), ENNReal.toReal_zero,
      max_eq_right (sub_nonpos.mpr hab)]

private lemma map_unitUniformMeasure_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    unitUniformMeasure.map ν.quantile = ν := by
  rw [unitUniformMeasure_eq_Ioo, Measure.map_quantile_volume_Ioo ν]

/-- **Comonotone tail conditional CDF formula**: for a probability measure `νX` and a measure `νS`
on `ℝ` with `q := cdf νS (νS.quantile p) < 1`, the conditional CDF of `νX.quantile` given
`νS.quantile u > νS.quantile p` is `(cdf νX t - min (cdf νX t) q) / (1 - q)`. -/
theorem cdf_cond_Ioi_quantile_comonotone (νX νS : Measure ℝ) [IsProbabilityMeasure νX]
    {p : ℝ} (hq : cdf νS (νS.quantile p) < 1) (t : ℝ) :
    cdf ((unitUniformMeasure[| (fun u ↦ νS.quantile u) ⁻¹' Set.Ioi (νS.quantile p)]).map
        νX.quantile) t =
      (cdf νX t - min (cdf νX t) (cdf νS (νS.quantile p))) / (1 - cdf νS (νS.quantile p)) := by
  set s := νS.quantile p
  set q := cdf νS s
  have hq0 : 0 ≤ q := cdf_nonneg νS s
  have hmass : unitUniformMeasure.real ((fun u ↦ νS.quantile u) ⁻¹' Set.Ioi s) = 1 - q := by
    rw [measureReal_congr (preimage_quantile_Ioi_ae_eq_Ioo νS p)]
    exact unitUniformMeasure_real_Ioo_eq hq0 hq.le le_rfl
  have hpos : 0 < unitUniformMeasure.real ((fun u ↦ νS.quantile u) ⁻¹' Set.Ioi s) := by
    rw [hmass]; exact sub_pos.mpr hq
  rw [cdf_cond_Ioi_eq (Measure.measurable_quantile νX) (Measure.measurable_quantile νS) s hpos t,
    hmass, map_unitUniformMeasure_quantile νX]
  have hae : ({u | νX.quantile u ≤ t ∧ νS.quantile u ≤ s} : Set ℝ) =ᵐ[unitUniformMeasure]
      Set.Icc 0 (min (cdf νX t) q) := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    simp only [Set.mem_Icc, le_min_iff]
    rw [Measure.quantile_le_iff νX hu.1 hu.2, Measure.quantile_le_iff νS hu.1 hu.2]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hu.1.le, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [measureReal_congr hae,
    unitUniformMeasure_real_Icc_eq le_rfl (min_le_of_right_le hq.le), sub_zero,
    max_eq_left (le_min (cdf_nonneg νX t) hq0)]

/-- **Antimonotone tail conditional CDF formula**: for a probability measure `νX` and a measure
`νS` on `ℝ` with `q := cdf νS (νS.quantile p) < 1`, the conditional CDF of `νX.quantile` given
`νS.quantile (1 - u) > νS.quantile p` is `(cdf νX t - max (cdf νX t + q - 1) 0) / (1 - q)`. -/
theorem cdf_cond_Ioi_quantile_antimonotone (νX νS : Measure ℝ) [IsProbabilityMeasure νX]
    {p : ℝ} (hq : cdf νS (νS.quantile p) < 1) (t : ℝ) :
    cdf ((unitUniformMeasure[| (fun u ↦ νS.quantile (1 - u)) ⁻¹' Set.Ioi (νS.quantile p)]).map
        νX.quantile) t =
      (cdf νX t - max (cdf νX t + cdf νS (νS.quantile p) - 1) 0) /
        (1 - cdf νS (νS.quantile p)) := by
  set s := νS.quantile p
  set q := cdf νS s
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.le
  have h1q1 : 1 - q ≤ 1 := sub_le_self 1 (cdf_nonneg νS s)
  let Sa : ℝ → ℝ := fun u ↦ νS.quantile (1 - u)
  have hSa : Measurable Sa := (Measure.measurable_quantile νS).comp (by fun_prop)
  have hmass : unitUniformMeasure.real (Sa ⁻¹' Set.Ioi s) = 1 - q := by
    rw [measureReal_congr (preimage_quantile_one_sub_Ioi_ae_eq_Ioo νS p)]
    exact (unitUniformMeasure_real_Ioo_eq le_rfl h1q h1q1).trans (sub_zero _)
  have hpos : 0 < unitUniformMeasure.real (Sa ⁻¹' Set.Ioi s) := by
    rw [hmass]; exact sub_pos.mpr hq
  change cdf ((unitUniformMeasure[| Sa ⁻¹' Set.Ioi s]).map νX.quantile) t = _
  rw [cdf_cond_Ioi_eq (Measure.measurable_quantile νX) hSa s hpos t,
    hmass, map_unitUniformMeasure_quantile νX]
  have hae : ({u | νX.quantile u ≤ t ∧ νS.quantile (1 - u) ≤ s} : Set ℝ) =ᵐ[unitUniformMeasure]
      Set.Icc (1 - q) (cdf νX t) := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    have hu' : 1 - u ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
    simp only [Set.mem_Icc]
    rw [Measure.quantile_le_iff νX hu.1 hu.2, Measure.quantile_le_iff νS hu'.1 hu'.2]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩
  rw [measureReal_congr hae, unitUniformMeasure_real_Icc_eq h1q (cdf_le_one νX t),
    show cdf νX t - (1 - q) = cdf νX t + q - 1 by ring]

private lemma integrable_quantile_cond {νX : Measure ℝ} [IsProbabilityMeasure νX]
    (hνX : Integrable id νX) {A : Set ℝ} (hA : unitUniformMeasure A ≠ 0) :
    Integrable νX.quantile (unitUniformMeasure[|A]) := by
  have hq : Integrable νX.quantile unitUniformMeasure := by
    rw [unitUniformMeasure_eq_Ioo]
    exact (Measure.integrableOn_quantile_iff νX).mpr hνX
  exact integrable_cond_of_integrable hA hq

private lemma hasLaw_one_sub_unitUniformMeasure :
    HasLaw (fun u : ℝ ↦ 1 - u) unitUniformMeasure unitUniformMeasure := by
  refine ⟨(by fun_prop : Measurable fun u : ℝ ↦ 1 - u).aemeasurable, ?_⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [map_measureReal_apply (by fun_prop : Measurable fun u : ℝ ↦ 1 - u) measurableSet_Iic]
  have hpre : ((fun u : ℝ ↦ 1 - u) ⁻¹' Set.Iic x : Set ℝ) =ᵐ[unitUniformMeasure]
      (Set.Iio (1 - x))ᶜ := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u _
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, Set.mem_Iio, not_lt]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [measureReal_congr hpre, probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic' (measure_singleton (1 - x))),
    measureReal_Iic_unitUniformMeasure, measureReal_Iic_unitUniformMeasure]
  rcases le_total x 0 with hx0 | hx0 <;> rcases le_total x 1 with hx1 | hx1 <;> grind

/-- **Fréchet–Hoeffding antimonotone lower bound for Marginal Expected Shortfall**:
`MES_p(F_X⁻¹, F_S⁻¹ ∘ (1 - ·)) ≤ MES_p(X, S)`. -/
theorem marginalExpectedShortfall_antimonotone_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S) {p : ℝ}
    (hpos : P (S ⁻¹' Set.Ioi (rvValueAtRisk P p S)) ≠ 0) :
    marginalExpectedShortfall unitUniformMeasure p (P.map X).quantile
        (fun u ↦ (P.map S).quantile (1 - u)) ≤
      marginalExpectedShortfall P p X S := by
  let X' := hX.aemeasurable.mk X
  have hXX' : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  have hX'm : Measurable X' := hX.aemeasurable.measurable_mk
  have hX'int : Integrable X' P := hX.congr hXX'
  have hmapX : P.map X = P.map X' := Measure.map_congr hXX'
  rw [hmapX, marginalExpectedShortfall_congr_ae hXX' EventuallyEq.rfl]
  set νX := P.map X'
  set νS := P.map S
  set s := νS.quantile p
  set q := cdf νS s
  have : IsProbabilityMeasure νX :=
    (Measure.isProbabilityMeasure_map_iff hX'm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure νS :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hs_eq : rvValueAtRisk P p S = s := by rw [rvValueAtRisk_apply, valueAtRisk_apply]
  have hS_real : 0 < P.real (S ⁻¹' Set.Ioi s) :=
    ENNReal.toReal_pos (hs_eq ▸ hpos) (measure_ne_top P _)
  have hmass_P : P.real (S ⁻¹' Set.Ioi s) = 1 - q := by
    rw [← map_measureReal_apply hS measurableSet_Ioi]
    exact Measure.measureReal_Ioi_eq_one_sub_cdf νS s
  have hq : q < 1 := by linarith
  let Sa : ℝ → ℝ := fun u ↦ νS.quantile (1 - u)
  have hSa_map : unitUniformMeasure.map Sa = νS := by
    change unitUniformMeasure.map (νS.quantile ∘ fun u : ℝ ↦ 1 - u) = νS
    rw [← Measure.map_map (Measure.measurable_quantile νS) (by fun_prop),
      hasLaw_one_sub_unitUniformMeasure.map_eq, map_unitUniformMeasure_quantile νS]
  have hSa_var : rvValueAtRisk unitUniformMeasure p Sa = s := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, hSa_map]
  have hSa_mass : unitUniformMeasure.real (Sa ⁻¹' Set.Ioi s) = 1 - q := by
    rw [measureReal_congr (preimage_quantile_one_sub_Ioi_ae_eq_Ioo νS p)]
    exact (unitUniformMeasure_real_Ioo_eq le_rfl (sub_nonneg.mpr hq.le)
      (sub_le_self 1 (cdf_nonneg νS s))).trans (sub_zero _)
  have hSa_ne : unitUniformMeasure (Sa ⁻¹' Set.Ioi s) ≠ 0 := by
    intro h0
    have h1 : unitUniformMeasure.real (Sa ⁻¹' Set.Ioi s) = 0 := by simp [measureReal_def, h0]
    linarith
  have : IsProbabilityMeasure (unitUniformMeasure[| Sa ⁻¹' Set.Ioi s]) :=
    cond_isProbabilityMeasure hSa_ne
  have : IsProbabilityMeasure (P[| S ⁻¹' Set.Ioi s]) :=
    cond_isProbabilityMeasure (hs_eq ▸ hpos)
  have hνX_int : Integrable id νX :=
    (integrable_map_measure aestronglyMeasurable_id hX'm.aemeasurable).mpr hX'int
  have hcdf_le : ∀ t : ℝ, cdf ((P[| S ⁻¹' Set.Ioi s]).map X') t ≤
      cdf ((unitUniformMeasure[| Sa ⁻¹' Set.Ioi s]).map νX.quantile) t := by
    intro t
    rw [cdf_cond_Ioi_eq hX'm hS s hS_real t, hmass_P,
      cdf_cond_Ioi_quantile_antimonotone νX νS hq t]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (frechetHoeffding_le_joint hX'm hS t s) _)
      (sub_nonneg.mpr hq.le)
  rw [marginalExpectedShortfall_apply, marginalExpectedShortfall_apply, hSa_var, hs_eq]
  exact integral_le_of_cdf_le (integrable_quantile_cond hνX_int hSa_ne)
    (integrable_cond_of_integrable (hs_eq ▸ hpos) hX'int) hcdf_le

/-- **Fréchet–Hoeffding comonotone upper bound for Marginal Expected Shortfall**:
`MES_p(X, S) ≤ MES_p(F_X⁻¹, F_S⁻¹)`. -/
theorem le_marginalExpectedShortfall_comonotone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S) {p : ℝ}
    (hpos : P (S ⁻¹' Set.Ioi (rvValueAtRisk P p S)) ≠ 0) :
    marginalExpectedShortfall P p X S ≤
      marginalExpectedShortfall unitUniformMeasure p (P.map X).quantile (P.map S).quantile := by
  let X' := hX.aemeasurable.mk X
  have hXX' : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  have hX'm : Measurable X' := hX.aemeasurable.measurable_mk
  have hX'int : Integrable X' P := hX.congr hXX'
  have hmapX : P.map X = P.map X' := Measure.map_congr hXX'
  rw [hmapX, marginalExpectedShortfall_congr_ae hXX' EventuallyEq.rfl]
  set νX := P.map X'
  set νS := P.map S
  set s := νS.quantile p
  set q := cdf νS s
  have : IsProbabilityMeasure νX :=
    (Measure.isProbabilityMeasure_map_iff hX'm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure νS :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hs_eq : rvValueAtRisk P p S = s := by rw [rvValueAtRisk_apply, valueAtRisk_apply]
  have hS_real : 0 < P.real (S ⁻¹' Set.Ioi s) :=
    ENNReal.toReal_pos (hs_eq ▸ hpos) (measure_ne_top P _)
  have hmass_P : P.real (S ⁻¹' Set.Ioi s) = 1 - q := by
    rw [← map_measureReal_apply hS measurableSet_Ioi]
    exact Measure.measureReal_Ioi_eq_one_sub_cdf νS s
  have hq : q < 1 := by linarith
  have hSc_var : rvValueAtRisk unitUniformMeasure p νS.quantile = s := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, map_unitUniformMeasure_quantile νS]
  have hSc_mass : unitUniformMeasure.real (νS.quantile ⁻¹' Set.Ioi s) = 1 - q := by
    rw [measureReal_congr (preimage_quantile_Ioi_ae_eq_Ioo νS p)]
    exact unitUniformMeasure_real_Ioo_eq (cdf_nonneg νS s) hq.le le_rfl
  have hSc_ne : unitUniformMeasure (νS.quantile ⁻¹' Set.Ioi s) ≠ 0 := by
    intro h0
    have h1 : unitUniformMeasure.real (νS.quantile ⁻¹' Set.Ioi s) = 0 := by
      simp [measureReal_def, h0]
    linarith
  have : IsProbabilityMeasure (unitUniformMeasure[| νS.quantile ⁻¹' Set.Ioi s]) :=
    cond_isProbabilityMeasure hSc_ne
  have : IsProbabilityMeasure (P[| S ⁻¹' Set.Ioi s]) :=
    cond_isProbabilityMeasure (hs_eq ▸ hpos)
  have hνX_int : Integrable id νX :=
    (integrable_map_measure aestronglyMeasurable_id hX'm.aemeasurable).mpr hX'int
  have hcdf_le : ∀ t : ℝ,
      cdf ((unitUniformMeasure[| νS.quantile ⁻¹' Set.Ioi s]).map νX.quantile) t ≤
        cdf ((P[| S ⁻¹' Set.Ioi s]).map X') t := by
    intro t
    rw [cdf_cond_Ioi_quantile_comonotone νX νS hq t,
      cdf_cond_Ioi_eq hX'm hS s hS_real t, hmass_P]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (frechetHoeffding_joint_le hX'm hS t s) _)
      (sub_nonneg.mpr hq.le)
  rw [marginalExpectedShortfall_apply, marginalExpectedShortfall_apply, hSc_var, hs_eq]
  exact integral_le_of_cdf_le (integrable_cond_of_integrable (hs_eq ▸ hpos) hX'int)
    (integrable_quantile_cond hνX_int hSc_ne) hcdf_le

/-- General uniform-copy form of the Fréchet–Hoeffding tail bounds when
`HasLaw U unitUniformMeasure P`. -/
theorem marginalExpectedShortfall_antimonotoneCopy_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X S U : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S) (hU : HasLaw U unitUniformMeasure P)
    {p : ℝ} (hpos : P (S ⁻¹' Set.Ioi (rvValueAtRisk P p S)) ≠ 0) :
    marginalExpectedShortfall P p (comonotoneCopy P X U) (antimonotoneCopy P S U) ≤
      marginalExpectedShortfall P p X S := by
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  set νS := P.map S
  set s := νS.quantile p
  let Sa : ℝ → ℝ := fun u ↦ νS.quantile (1 - u)
  have hSa_meas : Measurable Sa :=
    (Measure.measurable_quantile νS).comp (by fun_prop)
  have hq_law : HasLaw νS.quantile νS unitUniformMeasure :=
    ⟨(Measure.measurable_quantile νS).aemeasurable, map_unitUniformMeasure_quantile νS⟩
  have hSa_law : HasLaw (antimonotoneCopy P S U) νS P :=
    hq_law.comp (hasLaw_one_sub_unitUniformMeasure.comp hU)
  have hvar : rvValueAtRisk P p (antimonotoneCopy P S U) = s := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, hSa_law.map_eq]
  have hcond_law : HasLaw U (unitUniformMeasure[| Sa ⁻¹' Set.Ioi s])
      (P[| antimonotoneCopy P S U ⁻¹' Set.Ioi s]) := by
    have hpre : antimonotoneCopy P S U ⁻¹' Set.Ioi s = U ⁻¹' (Sa ⁻¹' Set.Ioi s) := rfl
    rw [hpre]
    exact hU.cond (hSa_meas measurableSet_Ioi)
  have heq : marginalExpectedShortfall P p (comonotoneCopy P X U) (antimonotoneCopy P S U) =
      marginalExpectedShortfall unitUniformMeasure p (P.map X).quantile Sa := by
    rw [marginalExpectedShortfall_apply, marginalExpectedShortfall_apply, hvar]
    have hvarU : rvValueAtRisk unitUniformMeasure p Sa = s := by
      have hSaU : HasLaw Sa νS unitUniformMeasure :=
        hq_law.comp hasLaw_one_sub_unitUniformMeasure
      rw [rvValueAtRisk_apply, valueAtRisk_apply, hSaU.map_eq]
    rw [hvarU, ← hcond_law.map_eq,
      integral_map hcond_law.aemeasurable
        (Measure.measurable_quantile (P.map X)).aestronglyMeasurable]
    rfl
  rw [heq]
  exact marginalExpectedShortfall_antimonotone_le hX hS hpos

/-- General uniform-copy form of the Fréchet–Hoeffding comonotone upper bound when
`HasLaw U unitUniformMeasure P`. -/
theorem le_marginalExpectedShortfall_comonotoneCopy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X S U : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S) (hU : HasLaw U unitUniformMeasure P)
    {p : ℝ} (hpos : P (S ⁻¹' Set.Ioi (rvValueAtRisk P p S)) ≠ 0) :
    marginalExpectedShortfall P p X S ≤
      marginalExpectedShortfall P p (comonotoneCopy P X U) (comonotoneCopy P S U) := by
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  set νS := P.map S
  set s := νS.quantile p
  have hq_law : HasLaw νS.quantile νS unitUniformMeasure :=
    ⟨(Measure.measurable_quantile νS).aemeasurable, map_unitUniformMeasure_quantile νS⟩
  have hSc_law : HasLaw (comonotoneCopy P S U) νS P := hq_law.comp hU
  have hvar : rvValueAtRisk P p (comonotoneCopy P S U) = s := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, hSc_law.map_eq]
  have hcond_law : HasLaw U (unitUniformMeasure[| νS.quantile ⁻¹' Set.Ioi s])
      (P[| comonotoneCopy P S U ⁻¹' Set.Ioi s]) := by
    have hpre : comonotoneCopy P S U ⁻¹' Set.Ioi s = U ⁻¹' (νS.quantile ⁻¹' Set.Ioi s) := rfl
    rw [hpre]
    exact hU.cond (Measure.measurable_quantile νS measurableSet_Ioi)
  have heq : marginalExpectedShortfall P p (comonotoneCopy P X U) (comonotoneCopy P S U) =
      marginalExpectedShortfall unitUniformMeasure p (P.map X).quantile νS.quantile := by
    rw [marginalExpectedShortfall_apply, marginalExpectedShortfall_apply, hvar]
    have hvarU : rvValueAtRisk unitUniformMeasure p νS.quantile = s := by
      rw [rvValueAtRisk_apply, valueAtRisk_apply, map_unitUniformMeasure_quantile νS]
    rw [hvarU, ← hcond_law.map_eq,
      integral_map hcond_law.aemeasurable
        (Measure.measurable_quantile (P.map X)).aestronglyMeasurable]
    rfl
  rw [heq]
  exact le_marginalExpectedShortfall_comonotone hX hS hpos

/-- **Conditional mixture `lintegral` upper bound**:
`∫⁻ y, min (a y) (b y) ∂μ ≤ min (∫⁻ y, a y ∂μ) (∫⁻ y, b y ∂μ)`. -/
theorem lintegral_min_le_min_lintegral {ΩY : Type*} [MeasurableSpace ΩY] (μ : Measure ΩY)
    (a b : ΩY → ℝ≥0∞) :
    ∫⁻ y, min (a y) (b y) ∂μ ≤ min (∫⁻ y, a y ∂μ) (∫⁻ y, b y ∂μ) :=
  le_min (lintegral_mono fun _ ↦ min_le_left _ _) (lintegral_mono fun _ ↦ min_le_right _ _)

/-- **Conditional mixture Bochner upper bound**:
`∫ y, min (a y) (b y) ∂μ ≤ min (∫ y, a y ∂μ) (∫ y, b y ∂μ)`. -/
theorem integral_min_le_min_integral {ΩY : Type*} [MeasurableSpace ΩY] {μ : Measure ΩY}
    {a b : ΩY → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) :
    ∫ y, min (a y) (b y) ∂μ ≤ min (∫ y, a y ∂μ) (∫ y, b y ∂μ) :=
  le_min (integral_mono (ha.inf hb) ha fun _ ↦ min_le_left _ _)
    (integral_mono (ha.inf hb) hb fun _ ↦ min_le_right _ _)

/-- **Conditional mixture Bochner lower bound**: on a probability space `(ΩY, PY)`,
`max ((∫ y, a y ∂PY) + (∫ y, b y ∂PY) - 1) 0 ≤ ∫ y, max (a y + b y - 1) 0 ∂PY`. -/
theorem max_integral_le_integral_max {ΩY : Type*} [MeasurableSpace ΩY] {PY : Measure ΩY}
    [IsProbabilityMeasure PY] {a b : ΩY → ℝ} (ha : Integrable a PY) (hb : Integrable b PY) :
    max ((∫ y, a y ∂PY) + (∫ y, b y ∂PY) - 1) 0 ≤ ∫ y, max (a y + b y - 1) 0 ∂PY := by
  have hab1 : Integrable (fun y ↦ a y + b y - 1) PY := (ha.add hb).sub (integrable_const 1)
  have hmax : Integrable (fun y ↦ max (a y + b y - 1) 0) PY := hab1.sup (integrable_const 0)
  refine max_le ?_ (integral_nonneg fun _ ↦ le_max_right _ _)
  have hsub : ∫ y, (a y + b y - 1) ∂PY = (∫ y, (a y + b y) ∂PY) - ∫ y, (1 : ℝ) ∂PY :=
    integral_sub (ha.add hb) (integrable_const 1)
  have hadd : ∫ y, (a y + b y) ∂PY = (∫ y, a y ∂PY) + ∫ y, b y ∂PY := integral_add ha hb
  have hconst : ∫ y : ΩY, (1 : ℝ) ∂PY = 1 := by simp
  linarith [integral_mono hab1 hmax fun _ ↦ le_max_left _ _]

end StochasticDominanceAndFrechet

/-! ### 4. Non-Vacuity and Negative Witnesses -/

section Witnesses

private lemma rvValueAtRisk_uniformOn_fin3_eq {X : Fin 3 → ℝ} {v : ℝ} {s₁ s₂ : Finset (Fin 3)}
    (h₁ : (Finset.univ.filter fun i : Fin 3 ↦ X i < v) = s₁)
    (h₂ : (Finset.univ.filter fun i : Fin 3 ↦ X i ≤ v) = s₂)
    (hb₁ : (s₁.card : ℝ) / 3 < 1 / 2) (hb₂ : 1 / 2 ≤ (s₂.card : ℝ) / 3) :
    rvValueAtRisk (uniformOn (Set.univ : Set (Fin 3))) (1 / 2) X = v := by
  rw [rvValueAtRisk_apply, valueAtRisk_apply,
    TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff _ (by constructor <;> norm_num),
    h₁, h₂, Fintype.card_fin]
  exact ⟨hb₁, hb₂⟩

private lemma mes_uniformOn_fin3_id :
    let P := uniformOn (Set.univ : Set (Fin 3))
    let X : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 else if i = 1 then 0 else 1
    let S : Fin 3 → ℝ := fun i ↦ (i.val : ℝ)
    marginalExpectedShortfall P (1 / 2) X S = 1 := by
  intro P X S
  have hvar : rvValueAtRisk P (1 / 2) S = 1 :=
    rvValueAtRisk_uniformOn_fin3_eq (s₁ := {0}) (s₂ := {0, 1})
      (by ext i; fin_cases i <;> simp [S]) (by ext i; fin_cases i <;> simp [S])
      (by norm_num) (by norm_num)
  have hset : S ⁻¹' Set.Ioi (1 : ℝ) = {2} := by
    ext i; fin_cases i <;> simp [S]
  have hcond : P[| {2}] = Measure.dirac (2 : Fin 3) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [ProbabilityTheory.cond_apply (measurableSet_singleton (2 : Fin 3)) P s,
      Measure.dirac_apply' _ hs]
    have hP2 : P {2} = (3 : ℝ≥0∞)⁻¹ := by
      rw [uniformOn_univ, Measure.count_apply (measurableSet_singleton (2 : Fin 3)),
        Set.encard_singleton, Fintype.card_fin]
      norm_num
    by_cases h2 : (2 : Fin 3) ∈ s
    · rw [Set.singleton_inter_of_mem h2, hP2, ENNReal.inv_mul_cancel (by simp) (by simp)]
      simp [h2]
    · have hinter : ({2} ∩ s : Set (Fin 3)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ h2 (hx.1 ▸ hx.2)
      rw [hinter, measure_empty, mul_zero]
      simp [h2]
  rw [marginalExpectedShortfall_apply, hvar, hset, hcond, integral_dirac]
  simp [X]

/-- **Non-vacuity witness for `marginalExpectedShortfall`**: on `Fin 3` with `uniformOn Set.univ`,
`MES_{1/2}(X, S) = 1` with positive conditioning mass. -/
theorem exists_marginalExpectedShortfall_witness :
    ∃ (P : Measure (Fin 3)) (X S : Fin 3 → ℝ) (p : ℝ),
      IsProbabilityMeasure P ∧ p ∈ Set.Ioo 0 1 ∧
      P (S ⁻¹' Set.Ioi (rvValueAtRisk P p S)) ≠ 0 ∧
      marginalExpectedShortfall P p X S = 1 := by
  refine ⟨uniformOn (Set.univ : Set (Fin 3)),
    fun i ↦ if i = 0 then 2 else if i = 1 then 0 else 1,
    fun i ↦ (i.val : ℝ), 1 / 2, inferInstance, ⟨by norm_num, by norm_num⟩, ?_,
    mes_uniformOn_fin3_id⟩
  have hvar : rvValueAtRisk (uniformOn (Set.univ : Set (Fin 3))) (1 / 2)
      (fun i : Fin 3 ↦ (i.val : ℝ)) = 1 :=
    rvValueAtRisk_uniformOn_fin3_eq (s₁ := {0}) (s₂ := {0, 1})
      (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
      (by norm_num) (by norm_num)
  have hset : (fun i : Fin 3 ↦ (i.val : ℝ)) ⁻¹' Set.Ioi (1 : ℝ) = {2} := by
    ext i; fin_cases i <;> simp
  rw [hvar, hset, uniformOn_univ, Measure.count_apply (measurableSet_singleton (2 : Fin 3)),
    Set.encard_singleton]
  simp

/-- **Non-vacuity witness for `leftExpectedShortfall`**: for a standard Gaussian at `p = 1 / 2`,
`LES_{1/2}(id) = -2 * gaussianPDFReal 0 1 0`. -/
theorem exists_leftExpectedShortfall_witness :
    ∃ (P : Measure ℝ) (X : ℝ → ℝ) (p : ℝ),
      IsProbabilityMeasure P ∧ p ∈ Set.Ioo 0 1 ∧
      leftExpectedShortfall P p X = -2 * gaussianPDFReal 0 1 0 := by
  refine ⟨gaussianReal 0 1, id, 1 / 2, inferInstance, ⟨by norm_num, by norm_num⟩, ?_⟩
  have h := leftExpectedShortfall_gaussianReal 0 1 (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hq0 : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
    rw [TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩]
    norm_num
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, hq0] at h
  rw [h]
  norm_num
  ring

/-- **Negative sharpness witness for `marginalExpectedShortfall_add_const`**: when the conditioning
event `{S > VaR_p(S)}` has measure zero, cash-translation equivariance fails (`0 ≠ 1`). -/
theorem exists_not_marginalExpectedShortfall_add_const_of_measure_zero :
    ∃ (P : Measure ℝ) (X S : ℝ → ℝ) (p c : ℝ),
      IsProbabilityMeasure P ∧ p ∈ Set.Ioo 0 1 ∧
      P (S ⁻¹' Set.Ioi (rvValueAtRisk P p S)) = 0 ∧
      marginalExpectedShortfall P p (fun ω ↦ X ω + c) S ≠
        marginalExpectedShortfall P p X S + c := by
  have hvar : rvValueAtRisk (Measure.dirac (0 : ℝ)) (1 / 2) (fun _ ↦ (0 : ℝ)) = 0 := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, Measure.map_const, measure_univ, one_smul,
      Measure.quantile_dirac (0 : ℝ) (by norm_num) (by norm_num)]
  have hset : (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹'
      Set.Ioi (rvValueAtRisk (Measure.dirac (0 : ℝ)) (1 / 2) (fun _ ↦ (0 : ℝ))) = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, hvar]
    exact ⟨lt_irrefl 0, False.elim⟩
  refine ⟨Measure.dirac 0, fun _ ↦ 0, fun _ ↦ 0, 1 / 2, 1, inferInstance,
    ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [hset, measure_empty]
  · rw [marginalExpectedShortfall_apply, marginalExpectedShortfall_apply, hset]
    simp

/-- **Negative sharpness witness for `marginalExpectedShortfall_self_eq_rvExpectedShortfall`**:
for a two-point atomic law with a CDF plateau straddling `VaR_p(S)`, `MES_p(S, S) ≠ ES_p(S)`. -/
theorem exists_not_marginalExpectedShortfall_self_eq_rvExpectedShortfall :
    ∃ (P : Measure ℝ) (S : ℝ → ℝ) (p : ℝ),
      IsProbabilityMeasure P ∧ Integrable S P ∧ p ∈ Set.Ioo 0 1 ∧
      cdf (P.map S) (rvValueAtRisk P p S) ≠ p ∧
      marginalExpectedShortfall P p S S ≠ rvExpectedShortfall P p S := by
  classical
  let p0 : ℝ≥0 := 2 / 3
  let p1 : ℝ≥0 := 1 / 3
  have hp01 : p0 + p1 = 1 := by ext; norm_num [p0, p1]
  let P : Measure ℝ := (p0 : ℝ≥0∞) • Measure.dirac 0 + (p1 : ℝ≥0∞) • Measure.dirac 1
  have hP_eval : ∀ s : Set ℝ, MeasurableSet s →
      P s = (if (0 : ℝ) ∈ s then (p0 : ℝ≥0∞) else 0) +
        (if (1 : ℝ) ∈ s then (p1 : ℝ≥0∞) else 0) :=
    fun s hs ↦ by simp [P, Measure.dirac_apply' _ hs, Set.indicator_apply]
  have hP_univ : P Set.univ = 1 := by
    rw [hP_eval Set.univ MeasurableSet.univ]
    simp only [Set.mem_univ, ↓reduceIte, ← ENNReal.coe_add, hp01, ENNReal.coe_one]
  have hprob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hcdf_eq : ∀ x : ℝ, cdf P x = if x < 0 then 0 else if x < 1 then 2 / 3 else 1 := by
    intro x
    rw [cdf_eq_real, measureReal_def, hP_eval (Set.Iic x) measurableSet_Iic]
    simp only [Set.mem_Iic]
    rcases lt_or_ge x 0 with hx0 | hx0
    · have hx1 : x < 1 := hx0.trans one_pos
      simp [hx0, hx0.not_ge, hx1.not_ge]
    · rcases lt_or_ge x 1 with hx1 | hx1
      · simp only [hx0.not_gt, ↓reduceIte, hx1, hx0, hx1.not_ge, add_zero, ENNReal.coe_toReal]
        norm_num [p0]
      · simp only [hx0.not_gt, ↓reduceIte, hx1.not_gt, hx0, hx1, ← ENNReal.coe_add, hp01,
          ENNReal.coe_one, ENNReal.toReal_one]
  have hq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, P.quantile u = if u ≤ 2 / 3 then 0 else 1 := by
    intro u hu
    refine eq_of_forall_ge_iff fun x ↦ ?_
    rw [Measure.quantile_le_iff P hu.1 hu.2, hcdf_eq x]
    rcases le_or_gt u (2 / 3) with hu23 | hu23
    · simp only [hu23, ↓reduceIte]
      rcases lt_or_ge x 0 with hx0 | hx0
      · simp only [hx0, ↓reduceIte]
        exact ⟨fun h ↦ False.elim (by linarith [hu.1]), fun h ↦ False.elim (by linarith)⟩
      · rcases lt_or_ge x 1 with hx1 | hx1
        · simp only [hx0.not_gt, ↓reduceIte, hx1]
          exact ⟨fun _ ↦ hx0, fun _ ↦ hu23⟩
        · simp only [hx0.not_gt, ↓reduceIte, hx1.not_gt]
          exact ⟨fun _ ↦ hx0, fun _ ↦ hu.2.le⟩
    · simp only [hu23.not_ge, ↓reduceIte]
      rcases lt_or_ge x 0 with hx0 | hx0
      · simp only [hx0, ↓reduceIte]
        exact ⟨fun h ↦ False.elim (by linarith [hu.1]), fun h ↦ False.elim (by linarith)⟩
      · rcases lt_or_ge x 1 with hx1 | hx1
        · simp only [hx0.not_gt, ↓reduceIte, hx1]
          exact ⟨fun h ↦ False.elim (hu23.not_ge h), fun h ↦ False.elim (hx1.not_ge h)⟩
        · simp only [hx0.not_gt, ↓reduceIte, hx1.not_gt]
          exact ⟨fun _ ↦ hx1, fun _ ↦ hu.2.le⟩
  have hvar : rvValueAtRisk P (1 / 2) id = 0 := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, Measure.map_id,
      hq (1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num
  have hcdf_ne : cdf (P.map id) (rvValueAtRisk P (1 / 2) id) ≠ 1 / 2 := by
    rw [hvar, Measure.map_id, hcdf_eq 0]
    norm_num
  have hmes : marginalExpectedShortfall P (1 / 2) id id = 1 := by
    rw [marginalExpectedShortfall_apply, hvar]
    have hP1 : P (Set.Ioi (0 : ℝ)) = (p1 : ℝ≥0∞) := by
      rw [hP_eval (Set.Ioi 0) measurableSet_Ioi]
      simp [zero_lt_one]
    have hcond : P[| (id : ℝ → ℝ) ⁻¹' Set.Ioi 0] = Measure.dirac 1 := by
      refine Measure.ext fun s hs ↦ ?_
      rw [ProbabilityTheory.cond_apply (measurableSet_Ioi.preimage measurable_id) P s,
        Measure.dirac_apply' _ hs, Set.preimage_id, hP1,
        hP_eval (Set.Ioi 0 ∩ s) (measurableSet_Ioi.inter hs)]
      simp only [Set.mem_inter_iff, Set.mem_Ioi, lt_self_iff_false, false_and, ↓reduceIte,
        zero_lt_one, true_and, zero_add]
      have hp1_ne : (p1 : ℝ≥0∞) ≠ 0 := by
        intro h
        have h' : (p1 : ℝ) = 0 := by exact_mod_cast h
        norm_num [p1] at h'
      by_cases h1 : (1 : ℝ) ∈ s
      · simp [h1, ENNReal.inv_mul_cancel hp1_ne ENNReal.coe_ne_top]
      · simp [h1]
    rw [hcond, integral_dirac, id_eq]
  have hes : rvExpectedShortfall P (1 / 2) id = 2 / 3 := by
    rw [rvExpectedShortfall_apply, expectedShortfall_apply, Measure.map_id]
    have hcongr : Set.EqOn P.quantile (Set.indicator (Set.Ioi (2 / 3 : ℝ)) (fun _ ↦ 1))
        (Set.Ioo (1 / 2 : ℝ) 1) := by
      intro u hu
      rw [hq u ⟨by linarith [hu.1], hu.2⟩]
      by_cases hu23 : u ≤ 2 / 3
      · simp [hu23, not_lt.mpr hu23]
      · simp [hu23, lt_of_not_ge hu23]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_indicator measurableSet_Ioi]
    have hinter : Set.Ioo (1 / 2 : ℝ) 1 ∩ Set.Ioi (2 / 3 : ℝ) = Set.Ioo (2 / 3) 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩
    rw [hinter, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, mul_one]
    norm_num
  have hint_id : Integrable (id : ℝ → ℝ) P := by
    refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
    have hm : MeasurableSet ({(0 : ℝ), 1} : Set ℝ) :=
      MeasurableSet.insert (measurableSet_singleton (1 : ℝ)) (0 : ℝ)
    have hsupp : P ({(0 : ℝ), 1}ᶜ) = 0 := by
      rw [hP_eval _ hm.compl]
      simp
    filter_upwards [ae_iff.mpr hsupp] with x hx
    rcases hx with rfl | rfl <;> norm_num
  refine ⟨P, id, 1 / 2, hprob, hint_id, ⟨by norm_num, by norm_num⟩, hcdf_ne, ?_⟩
  rw [hmes, hes]
  norm_num

end Witnesses

end ProbabilityTheory
