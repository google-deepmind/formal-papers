module

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Multinomial.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Conditioning Property of Poisson Random Measures

The conditioning (order-statistics / empirical sampling) theorem for a general Poisson random
measure `N` with intensity `Λ` on an arbitrary measurable space `X`: given that the total count
`N B` in a measurable set `B` with `0 < Λ B < ∞` equals `n : ℕ`, the restricted random measure
`N.restrict B` has the law of the empirical sum `∑ i : Fin n, Measure.dirac (U i)` of `n`
independent identically distributed points drawn from the normalized intensity `Λ[|B]`.

From this representation we derive conditional binomial laws for measurable subsets `A ⊆ B`,
conditional multinomial laws for finite measurable partitions of `B`, almost-sure simplicity of
`N.restrict B` and exact cardinality recovery for `(N ω).positiveSingletons ∩ B` under
`[MeasurableEq X]` when `Λ` is diffuse on `B`, the corresponding `PointConfig.ofFinset`
conditional law on `windowPoissonConfigMeasure`, and non-vacuity and sharpness witnesses on `ℝ`.

## Main declarations

- `ProbabilityTheory.finitePoissonLaw_eval_univ_singleton`,
  `ProbabilityTheory.cond_finitePoissonLaw_eq_map_pi_dirac`: total-mass Poisson probabilities
  and conditional i.i.d. empirical Dirac representation for `finitePoissonLaw r Q`.
- `TauCeti.Probability.IsPoissonRandomMeasure.measure_eval_eq_poissonMeasure`,
  `TauCeti.Probability.IsPoissonRandomMeasure.measure_eval_pos`: exact evaluation probability and
  positivity of `{ω | N ω B = (n : ℝ≥0∞)}`.
- `TauCeti.Probability.IsPoissonRandomMeasure.cond_map_restrict_eq_map_pi_dirac`,
  `TauCeti.Probability.IsPoissonRandomMeasure.cond_identDistrib_restrict_sum_dirac`: conditional
  empirical Dirac law and `IdentDistrib` coupling for `N.restrict B` given `N B = n`.
- `TauCeti.Probability.IsPoissonRandomMeasure.cond_hasLaw_natFloor_binomial`,
  `TauCeti.Probability.IsPoissonRandomMeasure.cond_measureReal_eq_binomial`,
  `TauCeti.Probability.IsPoissonRandomMeasure.cond_hasLaw_disjoint_counts_multinomial`: conditional
  binomial and multinomial count laws on measurable subsets and finite partitions of `B`.
- `ProbabilityTheory.ae_injective_pi_of_nullSingletonClass`,
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_restrict_isSimple_of_nullSingletonClass`,
  `TauCeti.Probability.IsPoissonRandomMeasure.cond_ae_ncard_positiveSingletons_inter`: almost-sure
  injectivity of product samples, almost-sure simplicity under diffuse intensities, and exact
  conditional point-set cardinalities under `[MeasurableEq X]`.
- `ProbabilityTheory.cond_map_window_windowPoissonConfigMeasure_eq_map_pi_ofFinset`: conditional
  i.i.d. `PointConfig.ofFinset` law for `windowPoissonConfigMeasure`.
- `ProbabilityTheory.cond_poissonLaw_Icc_real_witness`,
  `ProbabilityTheory.cond_poissonLaw_null_set_degenerates`,
  `ProbabilityTheory.not_ae_injective_pi_dirac_witness`: concrete non-vacuity and sharpness
  witnesses on `ℝ`.

## References

* Nicolas Lanchier, *Short proof of the conditioning property for multi-dimensional Poisson
  point processes*, arXiv:2508.21303 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Convexity Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section FinitePoissonLaw

variable {X : Type*} [MeasurableSpace X]

private lemma measurableSet_eval_univ_eq (n : ℕ) :
    MeasurableSet {ξ : Measure X | ξ Set.univ = (n : ℝ≥0∞)} :=
  measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const

private lemma measurable_sum_dirac_fin (n : ℕ) :
    Measurable (fun x : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (x i)) :=
  Finset.measurable_sum _ fun i _ ↦ Measure.measurable_dirac.comp (measurable_pi_apply i)

private lemma sum_dirac_range_apply_univ (n : ℕ) (x : ℕ → X) :
    (∑ i ∈ Finset.range n, Measure.dirac (x i)) Set.univ = (n : ℝ≥0∞) := by
  simp

/-- The total occurrence count of `finitePoissonLaw r Q` equals `n` with probability
`poissonMeasure r {n}`. -/
theorem finitePoissonLaw_eval_univ_singleton (r : ℝ≥0) (Q : Measure X)
    [IsProbabilityMeasure Q] (n : ℕ) :
    (finitePoissonLaw r Q) {ξ | ξ Set.univ = (n : ℝ≥0∞)} = poissonMeasure r {n} := by
  have hmap := congrArg (fun ν : Measure ℝ≥0∞ ↦ ν {(n : ℝ≥0∞)})
    (map_mass_finitePoissonLaw r Q)
  have hm1 : Measurable (fun ξ : Measure X ↦ ξ Set.univ) :=
    Measure.measurable_coe MeasurableSet.univ
  have hm2 : Measurable (Nat.cast : ℕ → ℝ≥0∞) := Measurable.of_discrete
  rw [Measure.map_apply hm1 (measurableSet_singleton _),
      Measure.map_apply hm2 (measurableSet_singleton _)] at hmap
  have hpre1 : (fun ξ : Measure X ↦ ξ Set.univ) ⁻¹' {(n : ℝ≥0∞)} =
      {ξ : Measure X | ξ Set.univ = (n : ℝ≥0∞)} := rfl
  have hpre2 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(n : ℝ≥0∞)} = {n} := by
    ext k
    simp
  rwa [hpre1, hpre2] at hmap

/-- Conditioning `finitePoissonLaw r Q` on having total count `n` produces the law of the
empirical sum `∑ i : Fin n, Measure.dirac (x i)` of `n` i.i.d. points with law `Q`, provided
`0 < r ∨ n = 0`. -/
theorem cond_finitePoissonLaw_eq_map_pi_dirac (r : ℝ≥0) (Q : Measure X)
    [IsProbabilityMeasure Q] (n : ℕ) (hrn : 0 < r ∨ n = 0) :
    (finitePoissonLaw r Q)[| {ξ | ξ Set.univ = (n : ℝ≥0∞)}] =
      (Measure.pi fun _ : Fin n ↦ Q).map
        (fun x : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (x i)) := by
  let E : Set (Measure X) := {ξ | ξ Set.univ = (n : ℝ≥0∞)}
  have hE : MeasurableSet E := measurableSet_eval_univ_eq n
  let sumDirac : (Fin n → X) → Measure X := fun x ↦ ∑ i : Fin n, Measure.dirac (x i)
  have hsum : Measurable sumDirac := measurable_sum_dirac_fin n
  let proj : (ℕ → X) → (Fin n → X) := fun x i ↦ x i.val
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hmass_ne : poissonMeasure r {n} ≠ 0 :=
    (poissonMeasure_singleton_ne_zero_iff r n).2 (hrn.imp_left ne_of_gt)
  ext S hS
  rw [ProbabilityTheory.cond_apply hE _ S, finitePoissonLaw_eval_univ_singleton r Q n,
    finitePoissonLaw_apply r Q (hE.inter hS)]
  have hcongr : (fun k : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ Q)
        {x | (∑ i ∈ Finset.range k, Measure.dirac (x i)) ∈ E ∩ S}) =
      ({n} : Set ℕ).indicator
        (fun _ ↦ ((Measure.pi fun _ : Fin n ↦ Q).map sumDirac) S) := by
    funext k
    by_cases hk : k = n
    · subst hk
      rw [indicator_of_mem (mem_singleton k)]
      have hset : {x : ℕ → X | (∑ i ∈ Finset.range k, Measure.dirac (x i)) ∈ E ∩ S} =
          proj ⁻¹' (sumDirac ⁻¹' S) := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, E, sum_dirac_range_apply_univ,
          true_and, sumDirac, proj]
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (x i)) k]
      rw [hset, ← Measure.map_apply hproj (hsum hS)]
      have hpref := TauCeti.MeasureTheory.map_prefixProj_infinitePi_const ⟨Q, inferInstance⟩ k
      simp only [ProbabilityMeasure.coe_mk] at hpref
      rw [show (fun (x : ℕ → X) (i : Fin k) ↦ x ↑i) = proj from rfl] at hpref
      rw [hpref, Measure.map_apply hsum hS]
    · rw [indicator_of_notMem (mem_singleton_iff.not.mpr hk)]
      have hset : {x : ℕ → X | (∑ i ∈ Finset.range k, Measure.dirac (x i)) ∈ E ∩ S} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, mem_empty_iff_false, iff_false, not_and, E]
        intro huniv _
        rw [sum_dirac_range_apply_univ] at huniv
        exact hk (Nat.cast_injective huniv)
      rw [hset, measure_empty]
  rw [hcongr, lintegral_indicator_const (measurableSet_singleton n), mul_comm, mul_assoc,
    ENNReal.mul_inv_cancel hmass_ne (measure_ne_top _ _), mul_one]

end FinitePoissonLaw

section GeneralPoissonConditioning

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private lemma cond_intensity_eq_restrict {B : Set X} (hB : MeasurableSet B)
    (hB_lt : Λ B < ∞) :
    ((Λ B).toNNReal : ℝ≥0∞) • (Λ[|B]) = Λ.restrict B := by
  ext A hA
  rw [smul_apply, smul_eq_mul, ENNReal.coe_toNNReal hB_lt.ne, mul_comm,
    cond_mul_eq_inter' hB hB_lt.ne, Measure.restrict_apply hA, Set.inter_comm]

private lemma ae_natCast_eq_iff {A : Set X} (h : IsPoissonRandomMeasure P N Λ)
    (hA : MeasurableSet A) (hA_lt : Λ A < ∞) (k : ℕ) :
    {ω | N ω A = (k : ℝ≥0∞)} =ᵐ[P] {ω | ⌊(N ω A).toNNReal⌋₊ = k} := by
  filter_upwards [h.ae_exists_eq_natCast hA hA_lt] with ω ⟨m, hm⟩
  simp [hm]

end GeneralPoissonConditioning

end ProbabilityTheory

namespace TauCeti.Probability.IsPoissonRandomMeasure

section

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- For any measurable set `B` of finite intensity, the count `N B` equals `n` with exact
Poisson probability `poissonMeasure (Λ B).toNNReal {n}`. -/
theorem measure_eval_eq_poissonMeasure (h : IsPoissonRandomMeasure P N Λ)
    {B : Set X} (hB : MeasurableSet B) (hB_lt : Λ B < ∞) (n : ℕ) :
    P {ω | N ω B = (n : ℝ≥0∞)} = poissonMeasure (Λ B).toNNReal {n} := by
  have hmap := congrArg (fun ν : Measure ℝ≥0∞ ↦ ν {(n : ℝ≥0∞)}) (h.hasLaw hB hB_lt).map_eq
  have hm1 : Measurable (fun ω ↦ N ω B) := (Measure.measurable_coe hB).comp h.measurable
  have hm2 : Measurable (Nat.cast : ℕ → ℝ≥0∞) := Measurable.of_discrete
  rw [Measure.map_apply hm1 (measurableSet_singleton _),
      Measure.map_apply hm2 (measurableSet_singleton _)] at hmap
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(n : ℝ≥0∞)} = {n} := by
    ext k
    simp
  rw [hpre] at hmap
  simpa only [Set.preimage, Set.mem_singleton_iff] using hmap

/-- The event `{ω | N ω B = (n : ℝ≥0∞)}` has strictly positive probability whenever `B` is
measurable with finite intensity and `0 < Λ B ∨ n = 0`. -/
theorem measure_eval_pos (h : IsPoissonRandomMeasure P N Λ)
    {B : Set X} (hB : MeasurableSet B) (hB_lt : Λ B < ∞) (n : ℕ)
    (hBn : 0 < Λ B ∨ n = 0) :
    0 < P {ω | N ω B = (n : ℝ≥0∞)} := by
  rw [h.measure_eval_eq_poissonMeasure hB hB_lt n, pos_iff_ne_zero,
    poissonMeasure_singleton_ne_zero_iff]
  exact hBn.imp_left fun hpos ↦ (ENNReal.toNNReal_pos hpos.ne' hB_lt.ne).ne'

/-- **General conditioning theorem for Poisson random measures.** Given `N ω B = n` on a
measurable set `B` with `0 < Λ B < ∞`, the restricted random measure `(N ω).restrict B` is
distributed as the empirical sum `∑ i : Fin n, Measure.dirac (x i)` of `n` independent points
with law `Λ[|B]`. -/
theorem cond_map_restrict_eq_map_pi_dirac (h : IsPoissonRandomMeasure P N Λ)
    {B : Set X} (hB : MeasurableSet B) (hB_pos : 0 < Λ B) (hB_lt : Λ B < ∞) (n : ℕ) :
    (P[| {ω | N ω B = (n : ℝ≥0∞)}]).map (fun ω ↦ (N ω).restrict B) =
      (Measure.pi fun _ : Fin n ↦ Λ[|B]).map
        (fun x : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (x i)) := by
  have : IsProbabilityMeasure (Λ[|B]) := cond_isProbabilityMeasure_of_finite hB_pos.ne' hB_lt.ne
  let r : ℝ≥0 := (Λ B).toNNReal
  have hr_pos : 0 < r := ENNReal.toNNReal_pos hB_pos.ne' hB_lt.ne
  have hres := h.restrict hB
  have hfpl : IsPoissonRandomMeasure (finitePoissonLaw r (Λ[|B])) id (Λ.restrict B) := by
    rw [← cond_intensity_eq_restrict hB hB_lt]
    exact isPoissonRandomMeasure_finitePoissonLaw r (Λ[|B])
  have hid := hres.identDistrib hfpl
  have hlaw : HasLaw (fun ω ↦ (N ω).restrict B) (finitePoissonLaw r (Λ[|B])) P :=
    ⟨hres.measurable.aemeasurable, by simpa using hid.map_eq⟩
  have hE : MeasurableSet {ξ : Measure X | ξ Set.univ = (n : ℝ≥0∞)} :=
    measurableSet_eval_univ_eq n
  have hcond_law := hlaw.cond hE
  have hpre : (fun ω ↦ (N ω).restrict B) ⁻¹' {ξ | ξ Set.univ = (n : ℝ≥0∞)} =
      {ω | N ω B = (n : ℝ≥0∞)} := by
    ext ω
    simp
  rw [hpre] at hcond_law
  exact hcond_law.map_eq.trans (cond_finitePoissonLaw_eq_map_pi_dirac r (Λ[|B]) n (Or.inl hr_pos))

/-- Coupling form of the conditioning theorem: for any `n` independent random variables
`U : Fin n → Ω' → X` with common law `Λ[|B]`, `(N ω).restrict B` under `P[| N B = n]` is
identically distributed with `∑ i : Fin n, Measure.dirac (U i ω')` under `P'`. -/
theorem cond_identDistrib_restrict_sum_dirac (h : IsPoissonRandomMeasure P N Λ)
    {B : Set X} (hB : MeasurableSet B) (hB_pos : 0 < Λ B) (hB_lt : Λ B < ∞)
    {n : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {U : Fin n → Ω' → X}
    (hU_ind : ProbabilityTheory.iIndepFun U P') (hU_law : ∀ i, HasLaw (U i) (Λ[|B]) P') :
    IdentDistrib (fun ω ↦ (N ω).restrict B)
      (fun ω' ↦ ∑ i : Fin n, Measure.dirac (U i ω'))
      (P[| {ω | N ω B = (n : ℝ≥0∞)}]) P' := by
  have hsum : Measurable (fun x : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (x i)) :=
    measurable_sum_dirac_fin n
  have hU_sum : HasLaw (fun ω' ↦ ∑ i : Fin n, Measure.dirac (U i ω'))
      ((Measure.pi fun _ : Fin n ↦ Λ[|B]).map
        (fun x : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (x i))) P' :=
    (hasLaw_map hsum.aemeasurable).comp (hU_ind.hasLaw_pi hU_law)
  have hN_law : HasLaw (fun ω ↦ (N ω).restrict B)
      ((Measure.pi fun _ : Fin n ↦ Λ[|B]).map
        (fun x : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (x i)))
      (P[| {ω | N ω B = (n : ℝ≥0∞)}]) :=
    ⟨(h.restrict hB).measurable.aemeasurable, h.cond_map_restrict_eq_map_pi_dirac hB hB_pos hB_lt n⟩
  exact hN_law.identDistrib hU_sum

/-- Conditional binomial law: for measurable `A ⊆ B` with `0 < Λ B < ∞`, the natural-valued
count `⌊(N ω A).toNNReal⌋₊` conditioned on `{ω | N ω B = (n : ℝ≥0∞)}` has law
`Bin(n, Λ.real A / Λ.real B)`. -/
theorem cond_hasLaw_natFloor_binomial (h : IsPoissonRandomMeasure P N Λ)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (hB_pos : 0 < Λ B) (hB_lt : Λ B < ∞) (n : ℕ) :
    HasLaw (fun ω ↦ ⌊(N ω A).toNNReal⌋₊)
      (binomial n ⟨Λ.real A / Λ.real B,
        Set.mem_Icc.2 ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
         div_le_one_of_le₀ (measureReal_mono hAB hB_lt.ne) measureReal_nonneg⟩⟩)
      (P[| {ω | N ω B = (n : ℝ≥0∞)}]) := by
  have : IsProbabilityMeasure (Λ[|B]) := cond_isProbabilityMeasure_of_finite hB_pos.ne' hB_lt.ne
  let p : unitInterval := ⟨Λ.real A / Λ.real B,
    Set.mem_Icc.2 ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
     div_le_one_of_le₀ (measureReal_mono hAB hB_lt.ne) measureReal_nonneg⟩⟩
  let φ : Measure X → ℕ := fun μ ↦ ⌊(μ A).toNNReal⌋₊
  have hφ : Measurable φ :=
    (by fun_prop : Measurable fun r : ℝ≥0∞ ↦ ⌊r.toNNReal⌋₊).comp (Measure.measurable_coe hA)
  have hN_law : HasLaw (fun ω ↦ (N ω).restrict B)
      ((Measure.pi fun _ : Fin n ↦ Λ[|B]).map
        (fun x : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (x i)))
      (P[| {ω | N ω B = (n : ℝ≥0∞)}]) :=
    ⟨(h.restrict hB).measurable.aemeasurable, h.cond_map_restrict_eq_map_pi_dirac hB hB_pos hB_lt n⟩
  have hcomp := (hasLaw_map hφ.aemeasurable).comp hN_law
  have heq_lhs : (φ ∘ fun ω ↦ (N ω).restrict B) = fun ω ↦ ⌊(N ω A).toNNReal⌋₊ := by
    funext ω
    simp [φ, Measure.restrict_apply hA, inter_eq_left.2 hAB]
  have hsum_dirac : Measurable (fun x : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (x i)) :=
    measurable_sum_dirac_fin n
  have heq_rhs : (φ ∘ fun x : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (x i)) =
      fun x : Fin n → X ↦ ∑ i : Fin n, A.indicator (1 : X → ℕ) (x i) := by
    funext x
    have hval : (∑ i : Fin n, Measure.dirac (x i)) A =
        ((∑ i : Fin n, A.indicator (1 : X → ℕ) (x i) : ℕ) : ℝ≥0∞) := by
      rw [FunLike.coe_sum, Finset.sum_apply, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Measure.dirac_apply' _ hA]
      by_cases hx : x i ∈ A <;> simp [hx]
    simp only [Function.comp_apply, φ, hval, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  have hY_ind : ProbabilityTheory.iIndepFun
      (fun (i : Fin n) (x : Fin n → X) ↦ A.indicator (1 : X → ℕ) (x i))
      (Measure.pi fun _ : Fin n ↦ Λ[|B]) :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ Λ[|B]) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ A.indicator (1 : X → ℕ)) (fun _ ↦ measurable_const.indicator hA)
  have hp_eq : (⟨(Λ[|B]).real A, by simp⟩ : unitInterval) = p := by
    ext
    exact cond_real_of_subset hA hAB
  have hY_law (i : Fin n) :
      HasLaw (fun x : Fin n → X ↦ A.indicator (1 : X → ℕ) (x i)) Ber((1 : ℕ), 0, p)
        (Measure.pi fun _ : Fin n ↦ Λ[|B]) := by
    rw [← hp_eq]
    exact (hasLaw_indicator_one_bernoulliMeasure (P := Λ[|B]) (M := ℕ) hA.nullMeasurableSet).comp
      (measurePreserving_eval (fun _ : Fin n ↦ Λ[|B]) i).hasLaw
  have hbin := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hY_ind hY_law
  simp only [Fintype.card_fin] at hbin
  rw [heq_lhs, Measure.map_map hφ hsum_dirac, heq_rhs, hbin.map_eq] at hcomp
  exact hcomp

/-- Exact binomial mass formula for the conditional count probability of a measurable subset
`A ⊆ B` given `N ω B = n`. -/
theorem cond_measureReal_eq_binomial (h : IsPoissonRandomMeasure P N Λ)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (hB_pos : 0 < Λ B) (hB_lt : Λ B < ∞) (n k : ℕ) :
    (P[| {ω | N ω B = (n : ℝ≥0∞)}]).real {ω | N ω A = (k : ℝ≥0∞)} =
      (n.choose k : ℝ) * (Λ.real A / Λ.real B) ^ k *
        (1 - Λ.real A / Λ.real B) ^ (n - k) := by
  have hA_lt : Λ A < ∞ := (measure_mono hAB).trans_lt hB_lt
  have hae : {ω | N ω A = (k : ℝ≥0∞)} =ᵐ[P[| {ω | N ω B = (n : ℝ≥0∞)}]]
      {ω | ⌊(N ω A).toNNReal⌋₊ = k} :=
    (ae_natCast_eq_iff h hA hA_lt k).filter_mono cond_absolutelyContinuous.ae_le
  have hlaw := (h.cond_hasLaw_natFloor_binomial hA hB hAB hB_pos hB_lt n).measureReal_eq
    (measurableSet_singleton k)
  have hsing : ({x : ℕ | x = k} : Set ℕ) = {k} := rfl
  rw [measureReal_congr hae, hlaw, hsing, binomial_real_singleton]

/-- Conditional multinomial law: for a finite measurable partition `A : ι → Set X` of `B` with
`0 < Λ B < ∞`, the joint count vector `fun ω i ↦ ⌊(N ω (A i)).toNNReal⌋₊` conditioned on
`{ω | N ω B = (n : ℝ≥0∞)}` has law `multinomialMeasure n p` with cell weights
`Λ.real (A i) / Λ.real B`. -/
theorem cond_hasLaw_disjoint_counts_multinomial (h : IsPoissonRandomMeasure P N Λ)
    {ι : Type*} [Fintype ι] {B : Set X} (hB_pos : 0 < Λ B) (hB_lt : Λ B < ∞)
    {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A))
    (hcover : (⋃ i, A i) = B) (p : StdSimplex ℝ≥0 ι)
    (hp : ∀ i, (p.weights i : ℝ) = Λ.real (A i) / Λ.real B) (n : ℕ) :
    HasLaw (fun ω i ↦ ⌊(N ω (A i)).toNNReal⌋₊) (multinomialMeasure n p)
      (P[| {ω | N ω B = (n : ℝ≥0∞)}]) := by
  classical
  let : MeasurableSpace ι := ⊤
  have hB : MeasurableSet B := hcover ▸ MeasurableSet.iUnion hA
  have : IsProbabilityMeasure (Λ[|B]) := cond_isProbabilityMeasure_of_finite hB_pos.ne' hB_lt.ne
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hBe : B = ∅ := by rw [← hcover, iUnion_of_empty]
    simp [hBe] at hB_pos
  obtain ⟨i₀⟩ := hne
  let c : X → ι := fun z ↦ if hz : ∃ i, z ∈ A i then hz.choose else i₀
  have hc_eq {z : X} {i : ι} (hz : z ∈ A i) : c z = i := by
    dsimp [c]
    rw [dite_eq_left (⟨i, hz⟩ : ∃ j, z ∈ A j)]
    by_contra hne'
    exact Set.disjoint_left.1 (hdisj hne') (Exists.choose_spec (⟨i, hz⟩ : ∃ j, z ∈ A j)) hz
  have hc_pre_inter (i : ι) : B ∩ (c ⁻¹' {i}) = A i := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨hzB, hcz⟩ ↦ ?_, fun hzi ↦ ⟨hcover ▸ mem_iUnion.2 ⟨i, hzi⟩, hc_eq hzi⟩⟩
    obtain ⟨j, hzj⟩ := mem_iUnion.1 (hcover ▸ hzB)
    have hji : j = i := (hc_eq hzj).symm.trans hcz
    exact hji ▸ hzj
  have hc_meas : Measurable c := by
    refine measurable_to_countable' fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      have hset : c ⁻¹' {i} = A i ∪ Bᶜ := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff]
        by_cases hzB : z ∈ B
        · constructor
          · intro hcz
            left
            have hmem : z ∈ B ∩ c ⁻¹' {i} := ⟨hzB, hcz⟩
            rwa [hc_pre_inter] at hmem
          · rintro (hzi | hzBc)
            · exact hc_eq hzi
            · exact False.elim (hzBc hzB)
        · have hnot : ¬ ∃ j, z ∈ A j := fun ⟨j, hzj⟩ ↦ hzB (hcover ▸ mem_iUnion.2 ⟨j, hzj⟩)
          simp [c, hnot, hzB]
      rw [hset]
      exact (hA i).union hB.compl
    · have hset : c ⁻¹' {i} = A i := by
        ext z
        simp only [mem_preimage, mem_singleton_iff]
        refine ⟨fun hcz ↦ ?_, hc_eq⟩
        by_cases hz : ∃ j, z ∈ A j
        · obtain ⟨j, hzj⟩ := hz
          have hji : j = i := (hc_eq hzj).symm.trans hcz
          exact hji ▸ hzj
        · simp [c, hz] at hcz
          exact False.elim (hi hcz.symm)
      rw [hset]
      exact hA i
  have hcat_map : (Λ[|B]).map c = categoricalMeasure p := by
    apply Measure.ext_of_singleton
    intro i
    rw [Measure.map_apply hc_meas (measurableSet_singleton i),
      ProbabilityTheory.cond_apply hB, hc_pre_inter i, categoricalMeasure_singleton]
    have hAi_lt : Λ (A i) < ∞ := (measure_mono (hcover ▸ subset_iUnion A i)).trans_lt hB_lt
    have hreal : ((Λ B)⁻¹ * Λ (A i)).toReal = (p.weights i : ℝ) := by
      rw [hp i, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
        inv_mul_eq_div]
    rw [← ENNReal.ofReal_coe_nnreal, ← hreal,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hB_pos.ne') hAi_lt.ne)]
  let ψ : Measure X → ι → ℕ := fun μ i ↦ ⌊(μ (A i)).toNNReal⌋₊
  have hψ : Measurable ψ := measurable_pi_iff.2 fun i ↦
    (by fun_prop : Measurable fun r : ℝ≥0∞ ↦ ⌊r.toNNReal⌋₊).comp (Measure.measurable_coe (hA i))
  have hN_law : HasLaw (fun ω ↦ (N ω).restrict B)
      ((Measure.pi fun _ : Fin n ↦ Λ[|B]).map
        (fun x : Fin n → X ↦ ∑ j : Fin n, Measure.dirac (x j)))
      (P[| {ω | N ω B = (n : ℝ≥0∞)}]) :=
    ⟨(h.restrict hB).measurable.aemeasurable, h.cond_map_restrict_eq_map_pi_dirac hB hB_pos hB_lt n⟩
  have hcomp := (hasLaw_map hψ.aemeasurable).comp hN_law
  have heq_lhs : (ψ ∘ fun ω ↦ (N ω).restrict B) = fun ω i ↦ ⌊(N ω (A i)).toNNReal⌋₊ := by
    funext ω i
    simp [ψ, Measure.restrict_apply (hA i), inter_eq_left.2 (hcover ▸ subset_iUnion A i)]
  have hsum_dirac : Measurable (fun x : Fin n → X ↦ ∑ j : Fin n, Measure.dirac (x j)) :=
    measurable_sum_dirac_fin n
  have hae_B : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ Λ[|B]), ∀ j : Fin n, x j ∈ B := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun _ : Fin n ↦ Λ[|B]) j).quasiMeasurePreserving.ae
      (ae_cond_mem hB)
  let cnt : (Fin n → ι) → ι → ℕ := fun y i ↦ (Finset.univ.filter fun j ↦ y j = i).card
  have heq_rhs : (ψ ∘ fun x : Fin n → X ↦ ∑ j : Fin n, Measure.dirac (x j)) =ᵐ[
      Measure.pi fun _ : Fin n ↦ Λ[|B]] (cnt ∘ fun x j ↦ c (x j)) := by
    filter_upwards [hae_B] with x hxB
    funext i
    have hval : (∑ j : Fin n, Measure.dirac (x j)) (A i) =
        ((cnt (fun j ↦ c (x j)) i : ℕ) : ℝ≥0∞) := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      dsimp only [cnt]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Measure.dirac_apply' _ (hA i)]
      have hiff : x j ∈ A i ↔ c (x j) = i :=
        ⟨hc_eq, fun hcj ↦ by
          have hmem : x j ∈ B ∩ c ⁻¹' {i} := ⟨hxB j, hcj⟩
          rwa [hc_pre_inter] at hmem⟩
      by_cases hmem : x j ∈ A i
      · simp [hmem, hiff.1 hmem]
      · simp [hmem, mt hiff.2 hmem]
    simp only [Function.comp_apply, ψ, hval, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  have hc_pi : Measurable (fun (x : Fin n → X) (j : Fin n) ↦ c (x j)) :=
    measurable_pi_iff.2 fun j ↦ hc_meas.comp (measurable_pi_apply j)
  have hcnt : Measurable cnt := Measurable.of_discrete
  have hmult : (Measure.pi fun _ : Fin n ↦ categoricalMeasure p).map cnt =
      multinomialMeasure n p := by
    simpa [cnt] using map_card_filter_pi_categoricalMeasure (J := Fin n) p
  rw [heq_lhs, Measure.map_map hψ hsum_dirac, Measure.map_congr heq_rhs,
    ← Measure.map_map hcnt hc_pi, Measure.pi_map_pi (fun _ ↦ hc_meas.aemeasurable), hcat_map,
    hmult] at hcomp
  exact hcomp

end

end TauCeti.Probability.IsPoissonRandomMeasure

namespace ProbabilityTheory

section SimpleAndPointConfig

/-- Under a finite product of an atomless probability measure `Q` on a space with measurable
diagonal, almost every `n`-tuple `x : Fin n → X` is injective. -/
theorem ae_injective_pi_of_nullSingletonClass {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (n : ℕ) (Q : Measure X) [IsProbabilityMeasure Q] [NullSingletonClass Q] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ Q), Function.Injective x := by
  rw [← Measure.infinitePi_eq_pi]
  have hpair : ∀ p : Fin n × Fin n, ∀ᵐ x ∂(Measure.infinitePi fun _ : Fin n ↦ Q),
      p.1 ≠ p.2 → x p.1 ≠ x p.2 := fun p ↦ by
    by_cases hp : p.1 = p.2
    · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne hp)
    · exact (ae_eval_ne_eval_infinitePi (fun _ : Fin n ↦ Q) hp).mono fun _ hx _ ↦ hx
  filter_upwards [ae_all_iff.2 hpair] with x hx i j hij
  by_contra hne
  exact hx (i, j) hne hij

private lemma exists_measurable_injective_cantor {X : Type*} [MeasurableSpace X] [MeasurableEq X] :
    ∃ q : X → ℕ → Bool, Measurable q ∧ Function.Injective q := by
  classical
  let f : X × X → Bool := fun p ↦ decide (p.1 = p.2)
  have hf_eq : f = fun p : X × X ↦ if p.1 = p.2 then true else false := by
    ext p
    simp [f]
  have hf : Measurable f := by
    rw [hf_eq]
    exact measurable_const.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
  obtain ⟨q, _, hq, _, hcomp⟩ := hf.exists_eq_measurable_comp_prodMap_self
  refine ⟨q, hq, fun x y hxy ↦ ?_⟩
  have heq : f (x, y) = f (x, x) := by
    calc f (x, y) = _ := congrFun hcomp (x, y)
      _ = _ := by simp [Prod.map, hxy]
      _ = f (x, x) := (congrFun hcomp (x, x)).symm
  simpa [f] using heq

private lemma finite_positiveSingletons_of_isIntegerValued {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ν : Measure Y} (hν_int : ν.IsIntegerValued)
    (hν_fin : IsFiniteMeasure ν) :
    ν.positiveSingletons.Finite := by
  have hlt : (∑' z : ν.positiveSingletons, (1 : ℝ≥0∞)) ≠ ∞ := by
    have hle : (∑' z : ν.positiveSingletons, (1 : ℝ≥0∞)) ≤ ν Set.univ := by
      calc (∑' z : ν.positiveSingletons, (1 : ℝ≥0∞))
          ≤ ∑' z : ν.positiveSingletons, ν {z.val} := tsum_le_tsum fun z ↦
              hν_int.one_le_apply ((Measure.mem_positiveSingletons_iff ν z.val).1 z.property)
        _ ≤ ν.atomicPart Set.univ := by
              rw [ν.atomicPart_eq_sum_dirac, Measure.sum_apply _ MeasurableSet.univ]
              simp [smul_apply, smul_eq_mul]
        _ ≤ ν Set.univ := ν.atomicPart_le Set.univ
    exact (hle.trans_lt (measure_lt_top ν Set.univ)).ne
  have hfin_sub : ({z : ν.positiveSingletons | (1 : ℝ≥0∞) ≤ 1}).Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top hlt one_ne_zero
  have huniv : (Set.univ : Set ν.positiveSingletons).Finite :=
    hfin_sub.subset fun x _ ↦ by simp
  exact Set.finite_coe_iff.1 (Set.finite_univ_iff.1 huniv)

private lemma measure_eq_ncard_of_subset_finite {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {ξ : Measure X} {S : Set X} (hS : S.Finite)
    (hS_compl : ξ Sᶜ = 0) (h1 : ∀ x ∈ S, ξ {x} = 1) (A : Set X) :
    ξ A = ((A ∩ S).ncard : ℝ≥0∞) := by
  classical
  have hS_meas : MeasurableSet S := hS.measurableSet
  have hAS : (A ∩ S).Finite := hS.subset Set.inter_subset_right
  have hA_eq : ξ A = ξ (A ∩ S) := by
    conv_lhs => rw [← measure_inter_add_sdiff A hS_meas]
    rw [measure_mono_null (s := A \ S) (t := Sᶜ) (fun _ hx ↦ hx.2) hS_compl, add_zero]
  conv_lhs =>
    rw [hA_eq, show A ∩ S = ⋃ x ∈ hAS.toFinset, ({x} : Set X) by ext y; simp]
    rw [measure_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.2 hxy)
      (fun x _ ↦ measurableSet_singleton x)]
  have hsum : (∑ x ∈ hAS.toFinset, ξ {x}) = (hAS.toFinset.card : ℝ≥0∞) := by
    have hmem : ∀ x ∈ hAS.toFinset, ξ {x} = 1 := fun x hx ↦ h1 x (hAS.mem_toFinset.1 hx).2
    rw [Finset.sum_eq_card_nsmul hmem, nsmul_eq_mul, mul_one]
  rw [hsum, ← Set.ncard_coe_finset hAS.toFinset, hAS.coe_toFinset]

private lemma isSimpleIntegerValued_of_map_cantor {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {q : X → ℕ → Bool} (hq : Measurable q) (hq_inj : Function.Injective q)
    {ξ : Measure X} (h_int : (ξ.map q).IsIntegerValued) (h_fin : IsFiniteMeasure (ξ.map q))
    (h_simp : ∀ z : ℕ → Bool, (ξ.map q) {z} ≤ 1) :
    ξ.IsIntegerValued ∧ IsFiniteMeasure ξ ∧ ∀ x : X, ξ {x} ≤ 1 := by
  let ν := ξ.map q
  have hξ_fin : IsFiniteMeasure ξ := ⟨by
    have hu := measure_lt_top ν Set.univ
    rwa [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ] at hu⟩
  have hξ_simp (x : X) : ξ {x} ≤ 1 := by
    have hpre : q ⁻¹' {q x} = {x} := by ext y; simp [hq_inj.eq_iff]
    rw [← hpre, ← Measure.map_apply hq (measurableSet_singleton (q x))]
    exact h_simp (q x)
  have hν_fin_pos : ν.positiveSingletons.Finite :=
    finite_positiveSingletons_of_isIntegerValued h_int h_fin
  let S : Set X := q ⁻¹' ν.positiveSingletons
  have hS_fin : S.Finite := hν_fin_pos.preimage hq_inj.injOn
  have hS_compl : ξ Sᶜ = 0 := by
    rw [show Sᶜ = q ⁻¹' (ν.positiveSingletons)ᶜ from rfl,
      ← Measure.map_apply hq hν_fin_pos.measurableSet.compl]
    calc ν ν.positiveSingletonsᶜ = ν.atomicPart ν.positiveSingletonsᶜ := by
          rw [h_int.atomicPart_eq_self]
      _ = 0 := Measure.atomicPart_apply_compl ν
  have hS_one : ∀ x ∈ S, ξ {x} = 1 := fun x hxS ↦ by
    have hxq : ν {q x} ≠ 0 := (Measure.mem_positiveSingletons_iff ν (q x)).1 hxS
    have hpre : q ⁻¹' {q x} = {x} := by ext y; simp [hq_inj.eq_iff]
    have h1 : 1 ≤ ξ {x} := by
      rw [← hpre, ← Measure.map_apply hq (measurableSet_singleton (q x))]
      exact h_int.one_le_apply hxq
    exact le_antisymm (hξ_simp x) h1
  have hξ_int : ξ.IsIntegerValued := by
    rw [Measure.isIntegerValued_def]
    intro A _ _
    exact ⟨(A ∩ S).ncard, measure_eq_ncard_of_subset_finite hS_fin hS_compl hS_one A⟩
  exact ⟨hξ_int, hξ_fin, hξ_simp⟩

private lemma isIntegerValued_positiveSingletons_apply {X : Type*} [MeasurableSpace X]
    [MeasurableEq X] {ξ : Measure X} (h_int : ξ.IsIntegerValued) (h_fin : IsFiniteMeasure ξ)
    (h_simp : ∀ x : X, ξ {x} ≤ 1) :
    ξ.positiveSingletons.Finite ∧
      ∀ A : Set X, MeasurableSet A → ξ A = ((A ∩ ξ.positiveSingletons).ncard : ℝ≥0∞) := by
  obtain ⟨q, hq, hq_inj⟩ := exists_measurable_injective_cantor (X := X)
  let ν := ξ.map q
  have hν_int : ν.IsIntegerValued := h_int.map
  have hν_fin_pos : ν.positiveSingletons.Finite :=
    finite_positiveSingletons_of_isIntegerValued hν_int inferInstance
  have hS_eq : ξ.positiveSingletons = q ⁻¹' ν.positiveSingletons := by
    ext x
    have hpre : q ⁻¹' {q x} = {x} := by ext y; simp [hq_inj.eq_iff]
    simp only [Measure.mem_positiveSingletons_iff, mem_preimage, ν,
      Measure.map_apply hq (measurableSet_singleton (q x)), hpre]
  have hS_fin : ξ.positiveSingletons.Finite := hS_eq ▸ hν_fin_pos.preimage hq_inj.injOn
  have hS_compl : ξ ξ.positiveSingletonsᶜ = 0 := by
    rw [hS_eq, show (q ⁻¹' ν.positiveSingletons)ᶜ = q ⁻¹' (ν.positiveSingletons)ᶜ from rfl,
      ← Measure.map_apply hq hν_fin_pos.measurableSet.compl]
    calc ν ν.positiveSingletonsᶜ = ν.atomicPart ν.positiveSingletonsᶜ := by
          rw [hν_int.atomicPart_eq_self]
      _ = 0 := Measure.atomicPart_apply_compl ν
  have h1 : ∀ x ∈ ξ.positiveSingletons, ξ {x} = 1 := fun x hx ↦
    le_antisymm (h_simp x) (h_int.one_le_apply ((Measure.mem_positiveSingletons_iff ξ x).1 hx))
  exact ⟨hS_fin, fun A _ ↦ measure_eq_ncard_of_subset_finite hS_fin hS_compl h1 A⟩

private def cantorCyl (m : ℕ) (b : Fin m → Bool) : Set (ℕ → Bool) :=
  {z | ∀ k : Fin m, z k.val = b k}

private lemma measurableSet_cantorCyl (m : ℕ) (b : Fin m → Bool) :
    MeasurableSet (cantorCyl m b) := by
  have heq : cantorCyl m b = ⋂ k : Fin m, {z : ℕ → Bool | z k.val = b k} := by
    ext z
    simp [cantorCyl]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun
      (measurable_pi_apply k.val) measurable_const

private lemma cantorCyl_mem_finitePoissonLaw (r : ℝ≥0) (Q : Measure (ℕ → Bool))
    [IsProbabilityMeasure Q] [NullSingletonClass Q] :
    ∀ᵐ ν ∂finitePoissonLaw r Q,
      ν ∈ ⋃ m : ℕ, ⋂ b : Fin m → Bool, {ν : Measure (ℕ → Bool) | ν (cantorCyl m b) ≤ 1} := by
  classical
  let G : Set (Measure (ℕ → Bool)) :=
    ⋃ m : ℕ, ⋂ b : Fin m → Bool, {ν | ν (cantorCyl m b) ≤ 1}
  have hG : MeasurableSet G :=
    MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun b ↦
      measurableSet_le (Measure.measurable_coe (measurableSet_cantorCyl m b)) measurable_const
  have hae_inj : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ Q), Function.Injective y := by
    have hpair : ∀ p : ℕ × ℕ, ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
        p.1 ≠ p.2 → y p.1 ≠ y p.2 := fun p ↦ by
      by_cases hp : p.1 = p.2
      · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne hp)
      · exact (ae_eval_ne_eval_infinitePi (fun _ : ℕ ↦ Q) hp).mono fun _ hy _ ↦ hy
    filter_upwards [ae_all_iff.2 hpair] with y hy i j hij
    by_contra hne
    exact hy (i, j) hne hij
  have hG_eq_one : finitePoissonLaw r Q G = 1 := by
    rw [finitePoissonLaw_apply r Q hG]
    have hinner (n : ℕ) : Measure.infinitePi (fun _ : ℕ ↦ Q)
        {y | (∑ i ∈ Finset.range n, Measure.dirac (y i)) ∈ G} = 1 := by
      have hsub : {y : ℕ → ℕ → Bool | Function.Injective y} ⊆
          {y | (∑ i ∈ Finset.range n, Measure.dirac (y i)) ∈ G} := by
        intro y hy
        let sep : Fin n × Fin n → ℕ := fun p ↦
          if hne : p.1.val ≠ p.2.val then (Function.ne_iff.1 (hy.ne hne)).choose else 0
        let m : ℕ := Finset.univ.sup sep + 1
        refine mem_iUnion.2 ⟨m, mem_iInter.2 fun b ↦ ?_⟩
        simp only [mem_ofPred_eq, FunLike.coe_sum, Finset.sum_apply,
          Measure.dirac_apply' _ (measurableSet_cantorCyl m b)]
        by_cases hex : ∃ i ∈ Finset.range n, y i ∈ cantorCyl m b
        · obtain ⟨i₀, hi₀, hyi₀⟩ := hex
          rw [Finset.sum_eq_single i₀]
          · simp [hyi₀]
          · intro j hj hji
            have hnot : y j ∉ cantorCyl m b := by
              intro hyj
              let p : Fin n × Fin n := (⟨i₀, Finset.mem_range.1 hi₀⟩, ⟨j, Finset.mem_range.1 hj⟩)
              have hne : p.1.val ≠ p.2.val := fun heq ↦ hji heq.symm
              have hspec := (Function.ne_iff.1 (hy.ne hne)).choose_spec
              have hlt : sep p < m := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p))
              have hk : sep p = (Function.ne_iff.1 (hy.ne hne)).choose := dite_eq_left hne
              have h1 := hyi₀ ⟨sep p, hlt⟩
              have h2 := hyj ⟨sep p, hlt⟩
              exact hspec (by simpa [p, hk] using h1.trans h2.symm)
            simp [hnot]
          · intro h0
            exact False.elim (h0 hi₀)
        · push Not at hex
          rw [Finset.sum_eq_zero fun i hi ↦ by simp [hex i hi]]
          exact zero_le_one
      have hcompl_null : Measure.infinitePi (fun _ : ℕ ↦ Q)
          {y | (∑ i ∈ Finset.range n, Measure.dirac (y i)) ∈ G}ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.2 hsub) (ae_iff.1 hae_inj)
      have hmeas_y : MeasurableSet {y : ℕ → ℕ → Bool |
          (∑ i ∈ Finset.range n, Measure.dirac (y i)) ∈ G} :=
        hG.preimage (Finset.measurable_sum (Finset.range n) fun i _ ↦
          Measure.measurable_dirac.comp (measurable_pi_apply i))
      exact (prob_compl_eq_zero_iff hmeas_y).1 hcompl_null
    simp_rw [hinner]
    rw [lintegral_one, measure_univ]
  exact (prob_compl_eq_zero_iff hG).2 hG_eq_one

end SimpleAndPointConfig

end ProbabilityTheory

namespace TauCeti.Probability.IsPoissonRandomMeasure

section

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- **Almost-sure simplicity on diffuse sets.** On any measurable space with measurable diagonal
`[MeasurableEq X]`, if `B` is measurable with `Λ B < ∞` and `∀ x ∈ B, Λ {x} = 0`, then `P`-almost
surely `(N ω).restrict B` is integer-valued, finite, and simple (`∀ x ∈ B, N ω {x} ≤ 1`). -/
theorem ae_restrict_isSimple_of_nullSingletonClass (h : IsPoissonRandomMeasure P N Λ)
    [MeasurableEq X] {B : Set X} (hB : MeasurableSet B) (hB_lt : Λ B < ∞)
    (hΛ_null : ∀ x ∈ B, Λ {x} = 0) :
    ∀ᵐ ω ∂P, ((N ω).restrict B).IsIntegerValued ∧
      IsFiniteMeasure ((N ω).restrict B) ∧ ∀ x ∈ B, N ω {x} ≤ 1 := by
  have := h.isProbabilityMeasure
  by_cases hB_pos : 0 < Λ B
  · obtain ⟨q, hq, hq_inj⟩ := exists_measurable_injective_cantor (X := X)
    let M : Ω → Measure (ℕ → Bool) := fun ω ↦ ((N ω).restrict B).map q
    let Λq : Measure (ℕ → Bool) := (Λ.restrict B).map q
    have hM : IsPoissonRandomMeasure P M Λq := (h.restrict hB).map hq
    have hΛq_fin : IsFiniteMeasure Λq := ⟨by
      rw [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ]
      exact hB_lt⟩
    have hΛq_null : NullSingletonClass Λq := ⟨fun z ↦ by
      rw [Measure.map_apply hq (measurableSet_singleton z), Measure.restrict_apply']
      · by_cases hz : ∃ x, q x = z
        · obtain ⟨x, rfl⟩ := hz
          have hpre : q ⁻¹' {q x} = {x} := by ext y; simp [hq_inj.eq_iff]
          rw [hpre]
          by_cases hxB : x ∈ B
          · rw [inter_eq_left.2 (singleton_subset_iff.2 hxB)]
            exact hΛ_null x hxB
          · rw [(disjoint_singleton_left.2 hxB).inter_eq, measure_empty]
        · have hpre : q ⁻¹' {z} = ∅ := by
            ext x
            simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
            exact fun hqx ↦ hz ⟨x, hqx⟩
          rw [hpre, empty_inter, measure_empty]
      · exact hB⟩
    have hΛq_pos : 0 < Λq Set.univ := by
      rw [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
      exact hB_pos
    have : IsProbabilityMeasure (Λq[|Set.univ]) :=
      cond_isProbabilityMeasure_of_finite hΛq_pos.ne' (measure_ne_top Λq Set.univ)
    have : NullSingletonClass (Λq[|Set.univ]) := ⟨fun z ↦ by
      simp [ProbabilityTheory.cond_apply' (measurableSet_singleton z)]⟩
    have hΛq_eq : ((Λq Set.univ).toNNReal : ℝ≥0∞) • (Λq[|Set.univ]) = Λq := by
      simpa using cond_intensity_eq_restrict MeasurableSet.univ (measure_ne_top Λq Set.univ).lt_top
    have hid := hM.identDistrib (hΛq_eq ▸ isPoissonRandomMeasure_finitePoissonLaw
      (Λq Set.univ).toNNReal (Λq[|Set.univ]))
    have hM_int : ∀ᵐ ω ∂P, (M ω).IsIntegerValued := hM.ae_isIntegerValued
    have hM_fin : ∀ᵐ ω ∂P, IsFiniteMeasure (M ω) := by
      filter_upwards [h.ae_lt_top hB hB_lt] with ω hω
      refine ⟨?_⟩
      rwa [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
    have hM_simp : ∀ᵐ ω ∂P, ∀ z : ℕ → Bool, M ω {z} ≤ 1 := by
      let G : Set (Measure (ℕ → Bool)) :=
        ⋃ m : ℕ, ⋂ b : Fin m → Bool, {ν | ν (cantorCyl m b) ≤ 1}
      have hG : MeasurableSet G :=
        MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun b ↦
          measurableSet_le (Measure.measurable_coe (measurableSet_cantorCyl m b)) measurable_const
      have hae_G : ∀ᵐ ω ∂P, M ω ∈ G := by
        rw [ae_iff]
        change P (M ⁻¹' Gᶜ) = 0
        rw [← Measure.map_apply hM.measurable hG.compl, hid.map_eq, Measure.map_id]
        exact ae_iff.1 (cantorCyl_mem_finitePoissonLaw (Λq Set.univ).toNNReal (Λq[|Set.univ]))
      filter_upwards [hae_G] with ω hωG z
      obtain ⟨m, hm⟩ := mem_iUnion.1 hωG
      let b : Fin m → Bool := fun k ↦ z k.val
      have hsub : ({z} : Set (ℕ → Bool)) ⊆ cantorCyl m b := by
        intro w hw
        rw [mem_singleton_iff.1 hw]
        intro k
        rfl
      exact (measure_mono hsub).trans (mem_iInter.1 hm b)
    filter_upwards [hM_int, hM_fin, hM_simp] with ω hω_int hω_fin hω_simp
    obtain ⟨h1, h2, h3⟩ := isSimpleIntegerValued_of_map_cantor hq hq_inj hω_int hω_fin hω_simp
    refine ⟨h1, h2, fun x hxB ↦ ?_⟩
    simpa only [Measure.restrict_apply (measurableSet_singleton x),
      inter_eq_left.2 (singleton_subset_iff.2 hxB)] using h3 x
  · have hB0 : Λ B = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hB_pos)
    have hae0 : ∀ᵐ ω ∂P, N ω B = 0 := by
      have hev := h.measure_eval_eq_poissonMeasure hB hB_lt 0
      rw [hB0, ENNReal.toNNReal_zero, poissonMeasure_zero, Measure.dirac_apply_of_mem rfl] at hev
      have hm : MeasurableSet {ω | N ω B = (0 : ℝ≥0∞)} :=
        measurableSet_eq_fun ((Measure.measurable_coe hB).comp h.measurable) measurable_const
      rw [Nat.cast_zero] at hev
      exact (prob_compl_eq_zero_iff hm).2 hev
    filter_upwards [hae0] with ω hω
    have hres0 : (N ω).restrict B = 0 := by
      rw [Measure.restrict_eq_zero.2 hω]
    refine ⟨hres0 ▸ Measure.isIntegerValued_zero, hres0 ▸ inferInstance, fun x hxB ↦ ?_⟩
    calc N ω {x} ≤ N ω B := measure_mono (singleton_subset_iff.2 hxB)
      _ = 0 := hω
      _ ≤ 1 := zero_le_one

/-- Under `P[| {ω | N ω B = (n : ℝ≥0∞)}]` with `Λ B < ∞` and diffuse intensity on `B`,
almost surely `(N ω).positiveSingletons ∩ B` has exact cardinality `n`, and for every measurable
`A ⊆ B`, `(A ∩ ((N ω).positiveSingletons ∩ B)).ncard = ⌊(N ω A).toNNReal⌋₊`. -/
theorem cond_ae_ncard_positiveSingletons_inter (h : IsPoissonRandomMeasure P N Λ)
    [MeasurableEq X] {B : Set X} (hB : MeasurableSet B)
    (hB_lt : Λ B < ∞) (hΛ_null : ∀ x ∈ B, Λ {x} = 0) (n : ℕ) :
    ∀ᵐ ω ∂(P[| {ω | N ω B = (n : ℝ≥0∞)}]),
      ((N ω).positiveSingletons ∩ B).ncard = n ∧
      ∀ A : Set X, MeasurableSet A → A ⊆ B →
        (A ∩ ((N ω).positiveSingletons ∩ B)).ncard = ⌊(N ω A).toNNReal⌋₊ := by
  have hmB : MeasurableSet {ω | N ω B = (n : ℝ≥0∞)} :=
    measurableSet_eq_fun ((Measure.measurable_coe hB).comp h.measurable) measurable_const
  have hae_B : ∀ᵐ ω ∂(P[| {ω | N ω B = (n : ℝ≥0∞)}]), N ω B = (n : ℝ≥0∞) :=
    ae_cond_mem hmB
  have hae_simp : ∀ᵐ ω ∂(P[| {ω | N ω B = (n : ℝ≥0∞)}]),
      ((N ω).restrict B).IsIntegerValued ∧
        IsFiniteMeasure ((N ω).restrict B) ∧ ∀ x ∈ B, N ω {x} ≤ 1 :=
    (h.ae_restrict_isSimple_of_nullSingletonClass hB hB_lt hΛ_null).filter_mono
      cond_absolutelyContinuous.ae_le
  filter_upwards [hae_B, hae_simp] with ω hωB ⟨hω_int, hω_fin, hω_simp⟩
  have hpos_eq : ((N ω).restrict B).positiveSingletons = (N ω).positiveSingletons ∩ B := by
    ext x
    simp only [Measure.mem_positiveSingletons_iff, mem_inter_iff,
      Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hxB : x ∈ B <;> simp [hxB]
  have h_apply := (isIntegerValued_positiveSingletons_apply hω_int hω_fin (fun x ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hxB : x ∈ B
    · rw [inter_eq_left.2 (singleton_subset_iff.2 hxB)]
      exact hω_simp x hxB
    · rw [(disjoint_singleton_left.2 hxB).inter_eq, measure_empty]
      exact zero_le_one)).2
  have hAcard (A : Set X) (hA : MeasurableSet A) (hAB : A ⊆ B) :
      (A ∩ ((N ω).positiveSingletons ∩ B)).ncard = ⌊(N ω A).toNNReal⌋₊ := by
    have heq := h_apply A hA
    rw [Measure.restrict_apply hA, inter_eq_left.2 hAB, hpos_eq] at heq
    rw [heq]
    simp
  refine ⟨?_, hAcard⟩
  have hBcard := hAcard B hB Subset.rfl
  rw [show B ∩ ((N ω).positiveSingletons ∩ B) = (N ω).positiveSingletons ∩ B by
    ext x; simp only [mem_inter_iff]; tauto] at hBcard
  rw [hBcard, hωB]
  simp

end

end TauCeti.Probability.IsPoissonRandomMeasure

namespace ProbabilityTheory

private lemma cond_window_intensity_eq {S : Type*} [MeasurableSpace S]
    (z : ℝ≥0) (hz : 0 < z) (ν : Measure S) {B : Set S} (hB : MeasurableSet B) :
    ((z • ν).restrict B)[|B] = ν[|B] := by
  ext A hA
  simp only [ProbabilityTheory.cond_apply hB, Measure.restrict_apply hB,
    Measure.restrict_apply (hB.inter hA), inter_self, inter_right_comm, smul_apply, smul_eq_mul,
    ENNReal.smul_def]
  rw [ENNReal.mul_inv (Or.inl (ENNReal.coe_pos.2 hz).ne') (Or.inl ENNReal.coe_ne_top),
    ← mul_assoc, mul_right_comm (z : ℝ≥0∞)⁻¹ (ν B)⁻¹ _,
    ENNReal.inv_mul_cancel (ENNReal.coe_pos.2 hz).ne' ENNReal.coe_ne_top, one_mul]

/-- **Windowed configuration conditioning.** On a proper metric Borel space `S` with decidable
equality, conditioning `windowPoissonConfigMeasure z ν B` (`z > 0`, bounded measurable `B` with
`0 < ν B`) on having `n` points in `B` yields the pushforward of `(ν[|B])^{⊗ Fin n}` under
`x ↦ PointConfig.ofFinset (Finset.image x Finset.univ)`. -/
theorem cond_map_window_windowPoissonConfigMeasure_eq_map_pi_ofFinset
    {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    [DecidableEq S] {z : ℝ≥0} (hz : 0 < z) (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {B : Set S} (hB_bdd : IsBounded B) (hB : MeasurableSet B) (hB_pos : 0 < ν B) (n : ℕ) :
    (windowPoissonConfigMeasure z ν B)[| {ω : PointConfig S | (ω.pts ∩ B).ncard = n}] =
      (Measure.pi fun _ : Fin n ↦ ν[|B]).map
        (fun x ↦ PointConfig.ofFinset (Finset.image x Finset.univ)) := by
  let P := windowPoissonConfigMeasure z ν B
  let E : Set (PointConfig S) := {ω | (ω.pts ∩ B).ncard = n}
  have hprm := isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure z ν hB
  have hB_lt : ν B < ∞ := hB_bdd.measure_lt_top
  have hΛ_pos : 0 < ((z • ν).restrict B) B := by
    rw [Measure.restrict_apply hB, inter_self, smul_apply, ENNReal.smul_def]
    exact ENNReal.mul_pos (ENNReal.coe_pos.2 hz).ne' hB_pos.ne'
  have hΛ_lt : ((z • ν).restrict B) B < ∞ := by
    rw [Measure.restrict_apply hB, inter_self, smul_apply, ENNReal.smul_def]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hB_lt
  have hE_eq : E = {ω : PointConfig S | ω.toMeasure B = (n : ℝ≥0∞)} := by
    ext ω
    simp only [E, mem_ofPred_eq, ω.toMeasure_apply hB, ← (ω.finite_inter hB_bdd).cast_ncard_eq,
      ENat.toENNReal_coe, Nat.cast_inj]
  have hcond := hprm.cond_map_restrict_eq_map_pi_dirac hB hΛ_pos hΛ_lt n
  rw [← hE_eq, cond_window_intensity_eq z hz ν hB] at hcond
  have hmap_of := congrArg (fun M : Measure (Measure S) ↦ M.map PointConfig.ofMeasure) hcond
  have hsum_m : Measurable (fun x : Fin n → S ↦ ∑ i : Fin n, Measure.dirac (x i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  rw [Measure.map_map PointConfig.measurable_ofMeasure (hprm.restrict hB).measurable,
    Measure.map_map PointConfig.measurable_ofMeasure hsum_m] at hmap_of
  have hlhs_ae :
      (PointConfig.ofMeasure ∘ fun ω : PointConfig S ↦ ω.toMeasure.restrict B) =ᵐ[P[|E]] id := by
    have hae_win : ∀ᵐ ω ∂P, ω.window B = ω := by
      have hm_win : MeasurableSet {ω : PointConfig S | ω.window B = ω} :=
        measurableSet_eq_fun (measurable_window_of_measurableSet hB) measurable_id
      exact (prob_compl_eq_zero_iff hm_win).2 (windowPoissonConfigMeasure_window_eq_self z ν hB)
    filter_upwards [cond_absolutelyContinuous.ae_le hae_win] with ω hω
    simp only [Function.comp_apply, id_eq, ← ω.toMeasure_window hB,
      PointConfig.ofMeasure_toMeasure]
    exact hω
  have : IsProbabilityMeasure (ν[|B]) := cond_isProbabilityMeasure_of_finite hB_pos.ne' hB_lt.ne
  have : NullSingletonClass (ν[|B]) := ⟨fun x ↦ by
    rw [ProbabilityTheory.cond_apply' (measurableSet_singleton x),
      measure_mono_null Set.inter_subset_right (measure_singleton x), mul_zero]⟩
  have hrhs_ae :
      (PointConfig.ofMeasure ∘ fun x : Fin n → S ↦ ∑ i : Fin n, Measure.dirac (x i)) =ᵐ[
        Measure.pi fun _ : Fin n ↦ ν[|B]]
        fun x ↦ PointConfig.ofFinset (Finset.image x Finset.univ) := by
    filter_upwards [ae_injective_pi_of_nullSingletonClass n (ν[|B])] with x hx
    let η : PointConfig S := PointConfig.ofFinset (Finset.image x Finset.univ)
    have hη_to : η.toMeasure = ∑ i : Fin n, Measure.dirac (x i) := by
      rw [PointConfig.toMeasure_def]
      have hpts : η.pts = Set.range x := by
        ext y
        simp [η]
      have hxmem (i : Fin n) : x i ∈ η.pts := hpts ▸ Set.mem_range_self i
      have hxy_rng (y : η.pts) : y.val ∈ Set.range x := hpts ▸ y.property
      let e : Fin n ≃ η.pts :=
        { toFun := fun i ↦ ⟨x i, hxmem i⟩
          invFun := fun y ↦ (Set.mem_range.1 (hxy_rng y)).choose
          left_inv := fun i ↦ hx (Set.mem_range.1 (hxy_rng ⟨x i, hxmem i⟩)).choose_spec
          right_inv := fun y ↦ Subtype.ext (Set.mem_range.1 (hxy_rng y)).choose_spec }
      ext A hA
      rw [Measure.sum_apply _ hA, FunLike.coe_sum, Finset.sum_apply]
      exact (e.tsum_eq fun y ↦ (Measure.dirac y.val) A).symm.trans (tsum_fintype _)
    rw [Function.comp_apply, ← hη_to, PointConfig.ofMeasure_toMeasure]
  rw [Measure.map_congr hlhs_ae, Measure.map_id, Measure.map_congr hrhs_ae] at hmap_of
  exact hmap_of

section Witnesses

/-- Non-vacuity witness on `ℝ`: under the canonical Lebesgue Poisson law conditioned on having
`2` points in `[0, 1]`, the count in `[0, 1 / 2]` equals `1` with probability `1 / 2`. -/
theorem cond_poissonLaw_Icc_real_witness :
    ((volume : Measure ℝ).poissonLaw[| {ξ : Measure ℝ | ξ (Icc 0 1) = (2 : ℝ≥0∞)}]).real
        {ξ : Measure ℝ | ξ (Icc 0 (1 / 2)) = (1 : ℝ≥0∞)} = 1 / 2 := by
  have hprm := isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
  have hB : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  have hA : MeasurableSet (Icc (0 : ℝ) (1 / 2)) := measurableSet_Icc
  have hAB : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hB_pos : 0 < (volume : Measure ℝ) (Icc 0 1) := by simp
  have hB_lt : (volume : Measure ℝ) (Icc 0 1) < ∞ := by simp
  have hbin := hprm.cond_measureReal_eq_binomial hA hB hAB hB_pos hB_lt 2 1
  simp only [id_eq, Nat.cast_ofNat, Nat.cast_one] at hbin
  rw [hbin]
  have hvolB : (volume : Measure ℝ).real (Icc 0 1) = 1 := by simp
  have hvolA : (volume : Measure ℝ).real (Icc 0 (1 / 2)) = 1 / 2 := by simp
  rw [hvolB, hvolA]
  norm_num

/-- Sharpness witness for `0 < Λ B`: on the null singleton `B = {(0 : ℝ)}`, the event
`{ξ | ξ {0} = 1}` has zero probability, so conditioning degenerates to `0`. -/
theorem cond_poissonLaw_null_set_degenerates :
    (volume : Measure ℝ).poissonLaw[| {ξ : Measure ℝ | ξ {(0 : ℝ)} = (1 : ℝ≥0∞)}] = 0 := by
  have hprm := isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
  have h0 : (volume : Measure ℝ).poissonLaw {ξ : Measure ℝ | ξ {(0 : ℝ)} = (1 : ℝ≥0∞)} = 0 := by
    have hev := hprm.measure_eval_eq_poissonMeasure (measurableSet_singleton 0) (by simp) 1
    simp only [id_eq, Nat.cast_one] at hev
    rw [hev]
    simp [poissonMeasure_zero]
  exact cond_eq_zero_of_meas_eq_zero h0

/-- Sharpness witness for `[NullSingletonClass Q]`: for the atomic law `Q = Measure.dirac (0 : ℝ)`
and `n = 2`, pairs are almost surely constant and hence not injective. -/
theorem not_ae_injective_pi_dirac_witness :
    ¬ ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)), Function.Injective x := by
  intro hae
  have hpi : (Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)) =
      Measure.dirac (fun _ : Fin 2 ↦ (0 : ℝ)) := by
    rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]
  rw [hpi, ae_iff] at hae
  have hnot : ¬ Function.Injective (fun _ : Fin 2 ↦ (0 : ℝ)) := by
    intro hinj
    have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact absurd h01 (by decide)
  have h1 : Measure.dirac (fun _ : Fin 2 ↦ (0 : ℝ)) {x | ¬ Function.Injective x} = 1 :=
    Measure.dirac_apply_of_mem hnot
  exact one_ne_zero (h1.symm.trans hae)

end Witnesses

end ProbabilityTheory
