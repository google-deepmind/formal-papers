module

public import PaperLib.Probability.ExtremeValue.HesitantRecord.ExpRecord
public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Quantile

/-!
# Distributions of Upper and Lower Record Values for i.i.d. Continuous Observations

This module develops the exact marginal survival functions, cumulative distribution functions,
Radon–Nikodym densities, and Lebesgue densities of the `k`-th strict upper record value
`nthRecordValue` and `k`-th strict lower record value `nthLowerRecordValue` of an i.i.d. sequence
`X : ℕ → Ω → ℝ` whose common law `μ` has a continuous cumulative distribution function:

1. **Dual probability integral transform for `cdf`**:
   `map_neg_log_cdf_eq_expMeasure` and `hasLaw_neg_log_cdf_expMeasure` prove that
   `-Real.log (cdf μ X)` has the unit-rate exponential law `expMeasure 1`, complementing
   `map_neg_log_one_sub_cdf_eq_expMeasure` and `hasLaw_neg_log_one_sub_cdf_expMeasure` for
   `-Real.log (1 - cdf μ X)`.
2. **Almost-sure record equivalence under continuous CDF**:
   for i.i.d. observations with common law `μ` satisfying `Continuous (cdf μ)`, all values
   `cdf μ (X j ω)` lie in `Set.Ioo 0 1` (`ae_cdf_mem_Ioo_of_hasLaw`) and are pairwise distinct
   (`ae_ne_cdf_of_iIndepFun`) almost surely, whence strict upper records of `X` coincide
   almost surely with strict upper records of `-Real.log (1 - cdf μ (X · ω))`
   (`ae_isStrictRecord_iff_neg_log_one_sub_cdf`, `ae_neg_log_one_sub_cdf_nthRecordValue`) and
   strict lower records of `X` coincide almost surely with strict upper records of
   `-Real.log (cdf μ (X · ω))` (`ae_isStrictLowerRecord_iff_neg_log_cdf`,
   `ae_neg_log_cdf_nthLowerRecordValue`).
3. **Exact survival, CDF, and density laws**:
   both `P.map (nthRecordValue · k)` and `P.map (nthLowerRecordValue · k)` are absolutely
   continuous with respect to `μ` (`absolutelyContinuous_map_nthRecordValue`,
   `absolutelyContinuous_map_nthLowerRecordValue_of_hasLaw`), have closed-form survival/CDF series
   (`survivalFun_map_nthRecordValue_eq`, `cdf_map_nthLowerRecordValue_eq_of_iIndepFun`), and admit
   explicit `μ.withDensity` and Lebesgue `volume.withDensity` presentations
   (`map_nthRecordValue_eq_withDensity`, `map_nthRecordValue_eq_withDensity_of_eq_withDensity`,
   `map_nthLowerRecordValue_eq_withDensity_of_iIndepFun`,
   `map_nthLowerRecordValue_eq_withDensity_of_eq_withDensity`).
4. **Non-vacuity and Erlang / Exponential / Uniform witnesses**:
   specializations to `expMeasure r` (`map_nthRecordValue_expMeasure_eq_gammaMeasure`,
   `survivalFun_map_nthRecordValue_expMeasure`, `cdf_map_nthLowerRecordValue_expMeasure_one`,
   `map_nthLowerRecordValue_eq_withDensity_expMeasure_one`), strict lower-vs-upper record survival
   comparison (`survivalFun_map_nthLowerRecordValue_lt_lt_survivalFun_map_nthRecordValue`,
   `survivalFun_map_nthLowerRecordValue_lt_nthRecordValue_expMeasure`), uniform `(0, 1)` formulas,
   and canonical `Measure.infinitePi` non-vacuity witnesses.

## Main declarations

- `ProbabilityTheory.map_neg_log_cdf_eq_expMeasure`,
  `ProbabilityTheory.hasLaw_neg_log_cdf_expMeasure`:
  dual exponential probability integral transform for `cdf`.
- `ProbabilityTheory.ae_cdf_mem_Ioo_of_hasLaw`,
  `ProbabilityTheory.ae_ne_cdf_of_iIndepFun`,
  `ProbabilityTheory.ae_isStrictRecord_iff_neg_log_one_sub_cdf`,
  `ProbabilityTheory.ae_neg_log_one_sub_cdf_nthRecordValue`,
  `ProbabilityTheory.ae_isStrictLowerRecord_iff_neg_log_cdf`,
  `ProbabilityTheory.ae_neg_log_cdf_nthLowerRecordValue`:
  almost-sure record equivalence under continuous CDF.
- `ProbabilityTheory.absolutelyContinuous_map_nthRecordValue`,
  `ProbabilityTheory.absolutelyContinuous_map_nthLowerRecordValue_of_hasLaw`,
  `ProbabilityTheory.survivalFun_map_nthRecordValue_eq`,
  `ProbabilityTheory.map_nthRecordValue_eq_withDensity`,
  `ProbabilityTheory.map_nthRecordValue_eq_withDensity_of_eq_withDensity`,
  `ProbabilityTheory.cdf_map_nthLowerRecordValue_eq_of_iIndepFun`,
  `ProbabilityTheory.map_nthLowerRecordValue_eq_withDensity_of_iIndepFun`,
  `ProbabilityTheory.map_nthLowerRecordValue_eq_withDensity_of_eq_withDensity`:
  exact survival, CDF, Radon–Nikodym, and Lebesgue density laws for i.i.d. upper and lower records.
- `ProbabilityTheory.map_nthRecordValue_expMeasure_eq_gammaMeasure`,
  `ProbabilityTheory.survivalFun_map_nthLowerRecordValue_lt_lt_survivalFun_map_nthRecordValue`,
  `ProbabilityTheory.survivalFun_map_nthLowerRecordValue_lt_nthRecordValue_expMeasure`,
  `ProbabilityTheory.survivalFun_map_nthRecordValue_uniformMeasure_zero_one`,
  `ProbabilityTheory.cdf_map_nthLowerRecordValue_uniformMeasure_zero_one`:
  Erlang, exponential, and uniform witnesses and strict lower-record survival contrast.

## References

* Mohamed Kayid, *Stochastic comparisons of record values based on their relative aging*,
  arXiv:2406.15196 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory PaperLib.ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Dual Probability Integral Transform for `cdf` -/

section DualPIT

private lemma nullSingletonClass_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : NullSingletonClass μ :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩

private lemma map_neg_log_volume_Icc :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u : ℝ ↦ -Real.log u) = expMeasure 1 := by
  have hmeas : Measurable (fun u : ℝ ↦ -Real.log u) := Real.measurable_log.neg
  have _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have _ : IsProbabilityMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map
      (fun u : ℝ ↦ -Real.log u)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun y ↦ ?_)
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hmeas measurableSet_Iic,
    Measure.restrict_apply (hmeas measurableSet_Iic), cdf_expMeasure_eq one_pos y, one_mul]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy]
    have hset : (fun u : ℝ ↦ -Real.log u) ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 =
        insert (0 : ℝ) (Set.Icc (Real.exp (-y)) 1) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, Set.mem_insert_iff]
      constructor
      · rintro ⟨hle, hu0, hu1⟩
        rcases eq_or_lt_of_le hu0 with rfl | hupos
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, hu1⟩
          exact (Real.le_log_iff_exp_le hupos).mp (by linarith)
      · rintro (rfl | ⟨hlexp, hu1⟩)
        · exact ⟨by simpa using hy, le_rfl, zero_le_one⟩
        · have hupos : 0 < u := (Real.exp_pos (-y)).trans_le hlexp
          refine ⟨?_, hupos.le, hu1⟩
          have hlog : -y ≤ Real.log u := (Real.le_log_iff_exp_le hupos).mpr hlexp
          linarith
    have hvol : volume (insert (0 : ℝ) (Set.Icc (Real.exp (-y)) 1)) =
        volume (Set.Icc (Real.exp (-y)) 1) := by
      refine le_antisymm ?_ (measure_mono (Set.subset_insert 0 _))
      calc volume (insert (0 : ℝ) (Set.Icc (Real.exp (-y)) 1))
          = volume (({0} : Set ℝ) ∪ Set.Icc (Real.exp (-y)) 1) := rfl
        _ ≤ volume ({0} : Set ℝ) + volume (Set.Icc (Real.exp (-y)) 1) :=
            measure_union_le _ _
        _ = volume (Set.Icc (Real.exp (-y)) 1) := by simp
    have hexp_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    rw [hset, hvol, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hexp_le)]
  · rw [ite_eq_right hy]
    have hset : (fun u : ℝ ↦ -Real.log u) ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u ⟨hle, hu0, hu1⟩ ↦ ?_
      have hle' : -Real.log u ≤ y := hle
      have hlog : Real.log u ≤ 0 := Real.log_nonpos hu0 hu1
      linarith [not_le.mp hy]
    rw [hset, measure_empty, ENNReal.toReal_zero]

/-- **Dual probability integral transform (measure form)**: for a probability measure `μ` on `ℝ`
with continuous `cdf μ`, pushing `μ` forward along `x ↦ -Real.log (cdf μ x)` gives `expMeasure 1`.
-/
theorem map_neg_log_cdf_eq_expMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) :
    μ.map (fun x : ℝ ↦ -Real.log (cdf μ x)) = expMeasure 1 := by
  have _ : NullSingletonClass μ := nullSingletonClass_of_continuous_cdf hcont
  have hcomp : (fun x : ℝ ↦ -Real.log (cdf μ x)) = (fun u : ℝ ↦ -Real.log u) ∘ cdf μ := rfl
  have hneglog : Measurable (fun u : ℝ ↦ -Real.log u) := Real.measurable_log.neg
  rw [hcomp, ← Measure.map_map hneglog (monotone_cdf μ).measurable,
    Measure.cdf_map_eq_volume_restrict μ]
  exact map_neg_log_volume_Icc

/-- **Dual probability integral transform (random-variable form)**: if `X` has law `μ` under `P`
with `Continuous (cdf μ)`, then `-Real.log (cdf μ (X ·))` has law `expMeasure 1` under `P`. -/
theorem hasLaw_neg_log_cdf_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : Ω → ℝ} (hX : HasLaw X μ P)
    (hcont : Continuous (cdf μ)) :
    HasLaw (fun ω ↦ -Real.log (cdf μ (X ω))) (expMeasure 1) P := by
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp ‹_›
  have hf : Measurable (fun x : ℝ ↦ -Real.log (cdf μ x)) :=
    (Real.measurable_log.comp (monotone_cdf μ).measurable).neg
  have hμ : HasLaw (fun x : ℝ ↦ -Real.log (cdf μ x)) (expMeasure 1) μ :=
    ⟨hf.aemeasurable, map_neg_log_cdf_eq_expMeasure hcont⟩
  exact hμ.comp hX

end DualPIT

/-! ### 2. Almost-Sure Equivalence of Strict Records under Continuous CDF -/

section RecordEquivalence

/-- Almost surely, every coordinate value `cdf μ (X j ω)` of a sequence of random variables with
continuous-CDF marginal law `μ` lies in the open unit interval `(0, 1)`. -/
theorem ae_cdf_mem_Ioo_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, cdf μ (X j ω) ∈ Set.Ioo (0 : ℝ) 1 := by
  have _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp ‹_›
  have _ : NullSingletonClass μ := nullSingletonClass_of_continuous_cdf hcont
  have hμ_ae : ∀ᵐ x ∂μ, cdf μ x ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ u ∂(μ.map (cdf μ)), u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Measure.cdf_map_eq_volume_restrict μ]
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0),
        ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 1)] with u hu h0 h1
      exact ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩
    exact (ae_map_iff (monotone_cdf μ).measurable.aemeasurable measurableSet_Ioo).mp h1
  refine ae_all_iff.mpr fun j ↦ ?_
  have hmeas_pre : MeasurableSet ((cdf μ) ⁻¹' Set.Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.preimage (monotone_cdf μ).measurable
  exact ((hlaw j).ae_iff hmeas_pre.mem).mpr hμ_ae

/-- Almost surely, all transformed coordinates `cdf μ (X j ω)` of an independent continuous-CDF
sequence are pairwise distinct. -/
theorem ae_ne_cdf_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) :
    ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → cdf μ (X i ω) ≠ cdf μ (X j ω) := by
  have _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp ‹_›
  have _ : NullSingletonClass μ := nullSingletonClass_of_continuous_cdf hcont
  let ν : Measure ℝ := μ.map (cdf μ)
  have _ : IsProbabilityMeasure ν := by
    dsimp only [ν]
    rw [Measure.cdf_map_eq_volume_restrict μ]
    exact ⟨by simp⟩
  have _ : NullSingletonClass ν := ⟨fun x ↦ by
    dsimp only [ν]
    rw [Measure.cdf_map_eq_volume_restrict μ, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton⟩
  let U : ℕ → Ω → ℝ := fun j ω ↦ cdf μ (X j ω)
  have hU_ind : iIndepFun U P := hind.comp (fun _ ↦ cdf μ) fun _ ↦ (monotone_cdf μ).measurable
  have hU_law (j : ℕ) : HasLaw (U j) ν P :=
    (hasLaw_map (monotone_cdf μ).measurable.aemeasurable).comp (hlaw j)
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
  · have hpair := (hU_ind.indepFun hij).hasLaw_prod (hU_law i) (hU_law j)
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hnull : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply hdiag]
      simp
    have hzero : P {ω | U i ω = U j ω} = 0 := by
      rw [show {ω | U i ω = U j ω} = (fun ω ↦ (U i ω, U j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} from rfl,
        ← Measure.map_apply_of_aemeasurable hpair.aemeasurable hdiag, hpair.map_eq, hnull]
    exact (ae_iff.mpr (by simpa using hzero)).mono fun _ hω _ ↦ hω

/-- Almost surely, the strict upper-record times of an i.i.d. continuous-CDF sequence `X` coincide
with the strict upper-record times of `-Real.log (1 - cdf μ (X · ω))`. -/
theorem ae_isStrictRecord_iff_neg_log_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) :
    ∀ᵐ ω ∂P, ∀ j : ℕ,
      IsStrictRecord (fun i ↦ X i ω) j ↔
        IsStrictRecord (fun i ↦ -Real.log (1 - cdf μ (X i ω))) j := by
  filter_upwards [ae_cdf_mem_Ioo_of_hasLaw hlaw hcont, ae_ne_cdf_of_iIndepFun hind hlaw hcont]
    with ω hIoo hne j
  simp only [isStrictRecord_iff]
  refine forall₂_congr fun m hm ↦ ?_
  have hm1 : 0 < 1 - cdf μ (X m ω) := sub_pos.mpr (hIoo m).2
  have hj1 : 0 < 1 - cdf μ (X j ω) := sub_pos.mpr (hIoo j).2
  have hcdf_iff : X m ω < X j ω ↔ cdf μ (X m ω) < cdf μ (X j ω) := by
    refine ⟨fun hlt ↦ lt_of_le_of_ne (monotone_cdf μ hlt.le) (hne m j (ne_of_lt hm)),
      fun hlt ↦ lt_of_not_ge fun hle ↦ (monotone_cdf μ hle).not_gt hlt⟩
  rw [hcdf_iff, ← sub_lt_sub_iff_left (1 : ℝ), ← Real.log_lt_log_iff hj1 hm1]
  exact ⟨fun h ↦ neg_lt_neg h, fun h ↦ neg_lt_neg_iff.mp h⟩

/-- Almost surely, `-Real.log (1 - cdf μ (nthRecordValue (X · ω) k))` equals the `k`-th strict
upper record value of `-Real.log (1 - cdf μ (X · ω))`. -/
theorem ae_neg_log_one_sub_cdf_nthRecordValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) (k : ℕ) :
    ∀ᵐ ω ∂P,
      -Real.log (1 - cdf μ (nthRecordValue (fun i ↦ X i ω) k)) =
        nthRecordValue (fun i ↦ -Real.log (1 - cdf μ (X i ω))) k := by
  filter_upwards [ae_isStrictRecord_iff_neg_log_one_sub_cdf hind hlaw hcont] with ω hiff
  have hpred : IsStrictRecord (fun i ↦ X i ω) =
      IsStrictRecord (fun i ↦ -Real.log (1 - cdf μ (X i ω))) :=
    funext fun j ↦ propext (hiff j)
  rw [nthRecordValue_def, nthRecordValue_def, nthRecordTime_def, nthRecordTime_def, hpred]

/-- Almost surely, the strict lower-record times of an i.i.d. continuous-CDF sequence `X` coincide
with the strict upper-record times of `-Real.log (cdf μ (X · ω))`. -/
theorem ae_isStrictLowerRecord_iff_neg_log_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) :
    ∀ᵐ ω ∂P, ∀ j : ℕ,
      IsStrictLowerRecord (fun i ↦ X i ω) j ↔
        IsStrictRecord (fun i ↦ -Real.log (cdf μ (X i ω))) j := by
  filter_upwards [ae_cdf_mem_Ioo_of_hasLaw hlaw hcont, ae_ne_cdf_of_iIndepFun hind hlaw hcont]
    with ω hIoo hne j
  simp only [isStrictLowerRecord_iff, isStrictRecord_iff]
  refine forall₂_congr fun m hm ↦ ?_
  have hm0 : 0 < cdf μ (X m ω) := (hIoo m).1
  have hj0 : 0 < cdf μ (X j ω) := (hIoo j).1
  have hcdf_iff : X j ω < X m ω ↔ cdf μ (X j ω) < cdf μ (X m ω) := by
    refine ⟨fun hlt ↦ lt_of_le_of_ne (monotone_cdf μ hlt.le) (hne j m (ne_of_gt hm)),
      fun hlt ↦ lt_of_not_ge fun hle ↦ (monotone_cdf μ hle).not_gt hlt⟩
  rw [hcdf_iff, ← Real.log_lt_log_iff hj0 hm0]
  exact ⟨fun h ↦ neg_lt_neg h, fun h ↦ neg_lt_neg_iff.mp h⟩

/-- Almost surely, `-Real.log (cdf μ (nthLowerRecordValue (X · ω) k))` equals the `k`-th strict
upper record value of `-Real.log (cdf μ (X · ω))`. -/
theorem ae_neg_log_cdf_nthLowerRecordValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) (k : ℕ) :
    ∀ᵐ ω ∂P,
      -Real.log (cdf μ (nthLowerRecordValue (fun i ↦ X i ω) k)) =
        nthRecordValue (fun i ↦ -Real.log (cdf μ (X i ω))) k := by
  filter_upwards [ae_isStrictLowerRecord_iff_neg_log_cdf hind hlaw hcont] with ω hiff
  have hpred : IsStrictLowerRecord (fun i ↦ X i ω) =
      IsStrictRecord (fun i ↦ -Real.log (cdf μ (X i ω))) :=
    funext fun j ↦ propext (hiff j)
  rw [nthLowerRecordValue_def, nthRecordValue_def, nthLowerRecordTime_def, nthRecordTime_def,
    hpred]

end RecordEquivalence

/-! ### 3. Exact Survival, CDF, and Density Laws for i.i.d. Upper and Lower Records -/

section RecordDistributions

private lemma aemeasurable_nthRecordValue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (X j) μ P) (k : ℕ) :
    AEMeasurable (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k) P := by
  let Y : ℕ → Ω → ℝ := fun j ↦ (hlaw j).aemeasurable.mk (X j)
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hlaw j).aemeasurable.measurable_mk
  have hXY_ae : ∀ᵐ ω ∂P, ∀ j, X j ω = Y j ω :=
    ae_all_iff.mpr fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  refine ⟨fun ω ↦ nthRecordValue (fun i ↦ Y i ω) k,
    (measurable_nthRecordValue k).comp (measurable_pi_iff.mpr hY_meas), ?_⟩
  filter_upwards [hXY_ae] with ω hω
  have hseq : (fun i ↦ X i ω) = fun i ↦ Y i ω := funext hω
  rw [hseq]

private lemma aemeasurable_nthLowerRecordValue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (X j) μ P) (k : ℕ) :
    AEMeasurable (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k) P := by
  let Y : ℕ → Ω → ℝ := fun j ↦ (hlaw j).aemeasurable.mk (X j)
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hlaw j).aemeasurable.measurable_mk
  have hXY_ae : ∀ᵐ ω ∂P, ∀ j, X j ω = Y j ω :=
    ae_all_iff.mpr fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  refine ⟨fun ω ↦ nthLowerRecordValue (fun i ↦ Y i ω) k,
    (measurable_nthLowerRecordValue k).comp (measurable_pi_iff.mpr hY_meas), ?_⟩
  filter_upwards [hXY_ae] with ω hω
  have hseq : (fun i ↦ X i ω) = fun i ↦ Y i ω := funext hω
  rw [hseq]

/-- The marginal law of the `k`-th strict upper record value `nthRecordValue (X · ω) k` is
absolutely continuous with respect to the common marginal law `μ`. -/
theorem absolutelyContinuous_map_nthRecordValue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (X j) μ P) (k : ℕ) :
    P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k) ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hsμ ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_nthRecordValue hlaw k) hs]
  refine measure_mono_null (t := ⋃ n : ℕ, X n ⁻¹' s) ?_ (measure_iUnion_null fun n ↦ ?_)
  · intro ω hω
    rw [Set.mem_preimage, nthRecordValue_def] at hω
    exact Set.mem_iUnion.mpr ⟨nthRecordTime (fun i ↦ X i ω) k, hω⟩
  · rw [← Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable hs, (hlaw n).map_eq, hsμ]

/-- The marginal law of the `k`-th strict lower record value `nthLowerRecordValue (X · ω) k` is
absolutely continuous with respect to the common marginal law `μ`. -/
theorem absolutelyContinuous_map_nthLowerRecordValue_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (X j) μ P) (k : ℕ) :
    P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k) ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hsμ ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_nthLowerRecordValue hlaw k) hs]
  refine measure_mono_null (t := ⋃ n : ℕ, X n ⁻¹' s) ?_ (measure_iUnion_null fun n ↦ ?_)
  · intro ω hω
    rw [Set.mem_preimage, nthLowerRecordValue_def] at hω
    exact Set.mem_iUnion.mpr ⟨nthLowerRecordTime (fun i ↦ X i ω) k, hω⟩
  · rw [← Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable hs, (hlaw n).map_eq, hsμ]

private lemma iIndepFun_neg_log_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) :
    iIndepFun (fun i ω ↦ -Real.log (1 - cdf μ (X i ω))) P :=
  hind.comp (fun _ y ↦ -Real.log (1 - cdf μ y)) fun _ ↦
    (Real.measurable_log.comp (measurable_const.sub (monotone_cdf μ).measurable)).neg

private lemma hasLaw_neg_log_one_sub_cdf_expMeasure_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) (j : ℕ) :
    HasLaw (fun ω ↦ -Real.log (1 - cdf μ (X j ω))) (expMeasure 1) P := by
  have hcontj : Continuous (cdf (P.map (X j))) := by rwa [(hlaw j).map_eq]
  have h := hasLaw_neg_log_one_sub_cdf_expMeasure (hlaw j).aemeasurable hcontj
  rwa [(hlaw j).map_eq] at h

private lemma iIndepFun_neg_log_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) :
    iIndepFun (fun i ω ↦ -Real.log (cdf μ (X i ω))) P :=
  hind.comp (fun _ y ↦ -Real.log (cdf μ y)) fun _ ↦
    (Real.measurable_log.comp (monotone_cdf μ).measurable).neg

/-- Under continuous `cdf μ`, `-Real.log (survivalFun μ (nthRecordValue (X · ω) k))` has the
Erlang law `gammaMeasure (k + 1) 1`. -/
theorem hasLaw_neg_log_survivalFun_nthRecordValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) (k : ℕ) :
    HasLaw (fun ω ↦ -Real.log (survivalFun μ (nthRecordValue (fun i ↦ X i ω) k)))
      (gammaMeasure (k + 1) 1) P := by
  have hZ := hasLaw_nthRecordValue_expMeasure (iIndepFun_neg_log_one_sub_cdf hind)
    (hasLaw_neg_log_one_sub_cdf_expMeasure_of_hasLaw hlaw hcont) k
  refine hZ.congr ?_
  filter_upwards [ae_neg_log_one_sub_cdf_nthRecordValue hind hlaw hcont k] with ω hω
  rw [survivalFun_def]
  exact hω

/-- Under continuous `cdf μ`, `-Real.log (cdf μ (nthLowerRecordValue (X · ω) k))` has the
Erlang law `gammaMeasure (k + 1) 1`. -/
theorem hasLaw_neg_log_cdf_nthLowerRecordValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ)) (k : ℕ) :
    HasLaw (fun ω ↦ -Real.log (cdf μ (nthLowerRecordValue (fun i ↦ X i ω) k)))
      (gammaMeasure (k + 1) 1) P := by
  have hW := hasLaw_nthRecordValue_expMeasure (iIndepFun_neg_log_cdf hind)
    (fun j ↦ hasLaw_neg_log_cdf_expMeasure (hlaw j) hcont) k
  refine hW.congr ?_
  filter_upwards [ae_neg_log_cdf_nthLowerRecordValue hind hlaw hcont k] with ω hω
  exact hω

/-- **Exact survival function of the `k`-th i.i.d. strict upper record value**:
when `X` is i.i.d. with continuous-CDF marginal law `μ`, the survival function of
`nthRecordValue (X · ω) k` at `x` equals
`survivalFun μ x * ∑ s ∈ Finset.range (k + 1), (-Real.log (survivalFun μ x)) ^ s / s!`
for `0 < survivalFun μ x` and `0` otherwise. -/
theorem survivalFun_map_nthRecordValue_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ))
    (k : ℕ) (x : ℝ) :
    survivalFun (P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k)) x =
      if 0 < survivalFun μ x then
        survivalFun μ x *
          ∑ s ∈ Finset.range (k + 1), (-Real.log (survivalFun μ x)) ^ s / (s.factorial : ℝ)
      else 0 := by
  have _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp ‹_›
  let μk := P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k)
  have hae_rk := aemeasurable_nthRecordValue hlaw k
  have _ : IsProbabilityMeasure μk := (Measure.isProbabilityMeasure_map_iff hae_rk).mpr ‹_›
  have hac : μk ≪ μ := absolutelyContinuous_map_nthRecordValue hlaw k
  by_cases hx : 0 < survivalFun μ x
  · rw [ite_eq_left hx]
    let r : ℝ := -Real.log (survivalFun μ x)
    have hr : 0 ≤ r := neg_nonneg.mpr (Real.log_nonpos hx.le (survivalFun_le_one μ x))
    have hplat_ae : ∀ᵐ ω ∂P, ¬ (x < nthRecordValue (fun i ↦ X i ω) k ∧
        cdf μ x = cdf μ (nthRecordValue (fun i ↦ X i ω) k)) := by
      have h0 : μk {z : ℝ | x < z ∧ cdf μ x = cdf μ z} = 0 :=
        hac (Measure.measure_plateau_eq_zero (ν := μ) (y := x))
      exact ae_of_ae_map hae_rk ((ae_iff.mpr (by simpa using h0)) :
        ∀ᵐ z ∂μk, ¬ (x < z ∧ cdf μ x = cdf μ z))
    have hae_ev : {ω | x < nthRecordValue (fun i ↦ X i ω) k} =ᵐ[P]
        {ω | r < nthRecordValue (fun i ↦ -Real.log (1 - cdf μ (X i ω))) k} := by
      filter_upwards [hplat_ae, ae_cdf_mem_Ioo_of_hasLaw hlaw hcont,
        ae_neg_log_one_sub_cdf_nthRecordValue hind hlaw hcont k] with ω hplat hIoo heq
      have hmem : cdf μ (nthRecordValue (fun i ↦ X i ω) k) ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [nthRecordValue_def]; exact hIoo (nthRecordTime (fun i ↦ X i ω) k)
      have hy1 : 0 < 1 - cdf μ (nthRecordValue (fun i ↦ X i ω) k) := sub_pos.mpr hmem.2
      have hx1 : 0 < 1 - cdf μ x := by rw [← survivalFun_def]; exact hx
      have hcdf_iff : x < nthRecordValue (fun i ↦ X i ω) k ↔
          cdf μ x < cdf μ (nthRecordValue (fun i ↦ X i ω) k) := by
        refine ⟨fun hlt ↦ lt_of_le_of_ne (monotone_cdf μ hlt.le) fun hEq ↦ hplat ⟨hlt, hEq⟩,
          fun hlt ↦ lt_of_not_ge fun hle ↦ (monotone_cdf μ hle).not_gt hlt⟩
      rw [← heq, hcdf_iff, ← sub_lt_sub_iff_left (1 : ℝ), ← Real.log_lt_log_iff hy1 hx1]
      dsimp only [r]
      rw [survivalFun_def]
      exact ⟨fun h ↦ neg_lt_neg h, fun h ↦ neg_lt_neg_iff.mp h⟩
    have hprob := probReal_gt_nthRecordValue_expMeasure (iIndepFun_neg_log_one_sub_cdf hind)
      (hasLaw_neg_log_one_sub_cdf_expMeasure_of_hasLaw hlaw hcont) k hr
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      Measure.map_apply_of_aemeasurable hae_rk measurableSet_Ioi, ← measureReal_def]
    change P.real {ω | x < nthRecordValue (fun i ↦ X i ω) k} = _
    rw [measureReal_congr hae_ev, hprob]
    dsimp only [r]
    rw [neg_neg, Real.exp_log hx]
  · rw [ite_eq_right hx]
    have h0 : survivalFun μ x = 0 := le_antisymm (not_lt.mp hx) (survivalFun_nonneg μ x)
    rw [survivalFun_eq_measureReal_Ioi] at h0
    have hμ_null : μ (Set.Ioi x) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0
    have hμk_null : μk (Set.Ioi x) = 0 := hac hμ_null
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def, hμk_null, ENNReal.toReal_zero]

/-- **Exact CDF of the `k`-th i.i.d. strict lower record value**:
when `X` is i.i.d. with continuous-CDF marginal law `μ`, `cdf (P.map (nthLowerRecordValue · k)) x`
equals `cdf μ x * ∑ s ∈ Finset.range (k + 1), (-Real.log (cdf μ x)) ^ s / s!`
for `0 < cdf μ x` and `0` otherwise. -/
theorem cdf_map_nthLowerRecordValue_eq_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ))
    (k : ℕ) (x : ℝ) :
    cdf (P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k)) x =
      if 0 < cdf μ x then
        cdf μ x * ∑ s ∈ Finset.range (k + 1), (-Real.log (cdf μ x)) ^ s / (s.factorial : ℝ)
      else 0 := by
  have _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp ‹_›
  let νk := P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k)
  have hae_lk := aemeasurable_nthLowerRecordValue hlaw k
  have _ : IsProbabilityMeasure νk := (Measure.isProbabilityMeasure_map_iff hae_lk).mpr ‹_›
  have hac : νk ≪ μ := absolutelyContinuous_map_nthLowerRecordValue_of_hasLaw hlaw k
  by_cases hx : 0 < cdf μ x
  · rw [ite_eq_left hx]
    let r : ℝ := -Real.log (cdf μ x)
    have hr : 0 ≤ r := neg_nonneg.mpr (Real.log_nonpos hx.le (cdf_le_one μ x))
    have hplat_ae : ∀ᵐ ω ∂P, ¬ (x < nthLowerRecordValue (fun i ↦ X i ω) k ∧
        cdf μ x = cdf μ (nthLowerRecordValue (fun i ↦ X i ω) k)) := by
      have h0 : νk {z : ℝ | x < z ∧ cdf μ x = cdf μ z} = 0 :=
        hac (Measure.measure_plateau_eq_zero (ν := μ) (y := x))
      exact ae_of_ae_map hae_lk ((ae_iff.mpr (by simpa using h0)) :
        ∀ᵐ z ∂νk, ¬ (x < z ∧ cdf μ x = cdf μ z))
    have hW_law : ∀ j, HasLaw (fun ω ↦ -Real.log (cdf μ (X j ω))) (expMeasure 1) P :=
      fun j ↦ hasLaw_neg_log_cdf_expMeasure (hlaw j) hcont
    have hWk := hasLaw_nthRecordValue_expMeasure (iIndepFun_neg_log_cdf hind) hW_law k
    have hne_r : ∀ᵐ ω ∂P, nthRecordValue (fun i ↦ -Real.log (cdf μ (X i ω))) k ≠ r := by
      have hsing : P {ω | nthRecordValue (fun i ↦ -Real.log (cdf μ (X i ω))) k = r} = 0 := by
        rw [hWk.measure_eq (p := fun y ↦ y = r) (measurableSet_singleton r),
          show {y : ℝ | y = r} = {r} from rfl, measure_singleton]
      exact ae_iff.mpr (by simpa using hsing)
    have hae_ev : {ω | nthLowerRecordValue (fun i ↦ X i ω) k ≤ x} =ᵐ[P]
        {ω | r < nthRecordValue (fun i ↦ -Real.log (cdf μ (X i ω))) k} := by
      filter_upwards [hplat_ae, ae_cdf_mem_Ioo_of_hasLaw hlaw hcont,
        ae_neg_log_cdf_nthLowerRecordValue hind hlaw hcont k, hne_r]
        with ω hplat hIoo heq hne
      have hmem : cdf μ (nthLowerRecordValue (fun i ↦ X i ω) k) ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [nthLowerRecordValue_def]; exact hIoo (nthLowerRecordTime (fun i ↦ X i ω) k)
      have hcdf_iff : nthLowerRecordValue (fun i ↦ X i ω) k ≤ x ↔
          cdf μ (nthLowerRecordValue (fun i ↦ X i ω) k) ≤ cdf μ x := by
        rw [← not_lt]
        have hlt_iff : x < nthLowerRecordValue (fun i ↦ X i ω) k ↔
            cdf μ x < cdf μ (nthLowerRecordValue (fun i ↦ X i ω) k) :=
          ⟨fun hlt ↦ lt_of_le_of_ne (monotone_cdf μ hlt.le) fun hEq ↦ hplat ⟨hlt, hEq⟩,
            fun hlt ↦ lt_of_not_ge fun hle ↦ (monotone_cdf μ hle).not_gt hlt⟩
        rw [hlt_iff, not_lt]
      rw [hcdf_iff, ← Real.log_le_log_iff hmem.1 hx]
      have hle_iff : Real.log (cdf μ (nthLowerRecordValue (fun i ↦ X i ω) k)) ≤ Real.log (cdf μ x) ↔
          r ≤ nthRecordValue (fun i ↦ -Real.log (cdf μ (X i ω))) k := by
        rw [← heq]
        dsimp only [r]
        exact ⟨fun h ↦ neg_le_neg h, fun h ↦ neg_le_neg_iff.mp h⟩
      rw [hle_iff]
      exact ⟨fun h ↦ lt_of_le_of_ne h hne.symm, fun h ↦ h.le⟩
    have hprob := probReal_gt_nthRecordValue_expMeasure (iIndepFun_neg_log_cdf hind) hW_law k hr
    rw [cdf_eq_real, measureReal_def,
      Measure.map_apply_of_aemeasurable hae_lk measurableSet_Iic, ← measureReal_def]
    change P.real {ω | nthLowerRecordValue (fun i ↦ X i ω) k ≤ x} = _
    rw [measureReal_congr hae_ev, hprob]
    dsimp only [r]
    rw [neg_neg, Real.exp_log hx]
  · rw [ite_eq_right hx]
    have h0 : cdf μ x = 0 := le_antisymm (not_lt.mp hx) (cdf_nonneg μ x)
    rw [cdf_eq_real] at h0
    have hμ_null : μ (Set.Iic x) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0
    have hνk_null : νk (Set.Iic x) = 0 := hac hμ_null
    rw [cdf_eq_real, measureReal_def, hνk_null, ENNReal.toReal_zero]

private lemma Iic_ae_eq_preimage_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    (Set.Iic x : Set ℝ) =ᵐ[μ] (cdf μ) ⁻¹' Set.Iic (cdf μ x) := by
  have hdiff : ((cdf μ) ⁻¹' Set.Iic (cdf μ x)) \ Set.Iic x ⊆
      {z : ℝ | x < z ∧ cdf μ x = cdf μ z} := by
    rintro z ⟨hz_cdf, hz_not⟩
    have hxz : x < z := not_le.mp hz_not
    exact ⟨hxz, le_antisymm (monotone_cdf μ hxz.le) hz_cdf⟩
  have hnull : μ (((cdf μ) ⁻¹' Set.Iic (cdf μ x)) \ Set.Iic x) = 0 :=
    measure_mono_null hdiff (Measure.measure_plateau_eq_zero (ν := μ) (y := x))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
  exact ⟨fun hzx ↦ monotone_cdf μ hzx, fun hzc ↦ by_contra fun hz_not ↦ hz ⟨hzc, hz_not⟩⟩

private lemma eq_of_map_cdf_eq_of_ac {μ μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ₁] (h1 : μ₁ ≪ μ) (h2 : μ₂ ≪ μ)
    (hmap : μ₁.map (cdf μ) = μ₂.map (cdf μ)) : μ₁ = μ₂ := by
  have _ : IsProbabilityMeasure μ₂ := ⟨by
    have huniv : μ₂ Set.univ = (μ₂.map (cdf μ)) Set.univ := by
      rw [Measure.map_apply (monotone_cdf μ).measurable MeasurableSet.univ, Set.preimage_univ]
    rw [huniv, ← hmap, Measure.map_apply (monotone_cdf μ).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real μ₁, cdf_eq_real μ₂, Measure.real, Measure.real,
    measure_congr (h1 (Iic_ae_eq_preimage_cdf μ x)),
    measure_congr (h2 (Iic_ae_eq_preimage_cdf μ x)),
    ← Measure.map_apply (monotone_cdf μ).measurable measurableSet_Iic,
    ← Measure.map_apply (monotone_cdf μ).measurable measurableSet_Iic, hmap]

/-- **Radon–Nikodym density of the `k`-th i.i.d. strict upper record value with respect to `μ`**:
`P.map (nthRecordValue · k)` equals
`μ.withDensity (x ↦ ENNReal.ofReal ((-Real.log (survivalFun μ x)) ^ k / k!))`. -/
theorem map_nthRecordValue_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ))
    (k : ℕ) :
    P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k) =
      μ.withDensity (fun x ↦
        ENNReal.ofReal ((-Real.log (survivalFun μ x)) ^ k / (k.factorial : ℝ))) := by
  have _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp ‹_›
  have _ : NullSingletonClass μ := nullSingletonClass_of_continuous_cdf hcont
  let μk := P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k)
  have hae_rk := aemeasurable_nthRecordValue hlaw k
  have _ : IsProbabilityMeasure μk := (Measure.isProbabilityMeasure_map_iff hae_rk).mpr ‹_›
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((-Real.log (1 - u)) ^ k / (k.factorial : ℝ))
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp
    (((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.pow_const k).div_const _)
  let νk := μ.withDensity (g ∘ cdf μ)
  have hνk_map : νk.map (cdf μ) = (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity g := by
    rw [Measure.map_withDensity_comp (monotone_cdf μ).measurable.aemeasurable hg_meas.aemeasurable,
      Measure.cdf_map_eq_volume_restrict μ, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  let φ' : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi 0) t := fun t _ ↦ by
    have h1 : HasDerivAt φ (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).const_sub 1
    exact h1.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun t₁ _ t₂ _ heq ↦ by
    have h1 : Real.exp (-t₁) = Real.exp (-t₂) := by linarith
    exact neg_injective (Real.exp_injective h1)
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    refine ⟨?_, fun ⟨hu0, hu1⟩ ↦ ⟨-Real.log (1 - u),
      neg_pos.mpr (Real.log_neg (sub_pos.mpr hu1) (sub_lt_self 1 hu0)), by
      simp only [φ, neg_neg, Real.exp_log (sub_pos.mpr hu1)]; ring⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)),
      sub_lt_self 1 (Real.exp_pos _)⟩
  have hweight : (fun t : ℝ ↦ ENNReal.ofReal |φ' t| * g (φ t)) =ᵐ[volume.restrict (Set.Ioi 0)]
      gammaPDF ((k : ℝ) + 1) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : (0 : ℝ) < t := ht
    have hφ'_abs : |φ' t| = Real.exp (-t) := abs_of_pos (Real.exp_pos _)
    have hsub : 1 - φ t = Real.exp (-t) := by dsimp only [φ]; ring
    rw [hφ'_abs, gammaPDF_of_nonneg ht_pos.le]
    dsimp only [g]
    rw [hsub, Real.log_exp, neg_neg, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [← Real.rpow_natCast t k, Real.Gamma_nat_eq_factorial, Real.one_rpow, add_sub_cancel_right,
      one_mul]
    ring
  have hgamma_map : (gammaMeasure ((k : ℝ) + 1) 1).map φ = νk.map (cdf μ) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      ← withDensity_congr_ae hweight,
      TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi hderiv hinj,
      himg, hνk_map]
  have hμk_map : μk.map (cdf μ) = (gammaMeasure ((k : ℝ) + 1) 1).map φ := by
    have hlog := hasLaw_neg_log_survivalFun_nthRecordValue hind hlaw hcont k
    have hae : (fun ω ↦ cdf μ (nthRecordValue (fun i ↦ X i ω) k)) =ᵐ[P]
        fun ω ↦ φ (-Real.log (survivalFun μ (nthRecordValue (fun i ↦ X i ω) k))) := by
      filter_upwards [ae_cdf_mem_Ioo_of_hasLaw hlaw hcont] with ω hIoo
      have hmem : cdf μ (nthRecordValue (fun i ↦ X i ω) k) ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [nthRecordValue_def]; exact hIoo (nthRecordTime (fun i ↦ X i ω) k)
      have hspos : 0 < survivalFun μ (nthRecordValue (fun i ↦ X i ω) k) :=
        survivalFun_pos_iff_cdf_lt_one.mpr hmem.2
      dsimp only [φ]
      rw [neg_neg, Real.exp_log hspos, survivalFun_def]
      ring
    have hmeas_φ : Measurable φ :=
      measurable_const.sub (Real.continuous_exp.comp continuous_neg).measurable
    have hrk : HasLaw (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k) μk P := ⟨hae_rk, rfl⟩
    have hcomp1 := ((hasLaw_map (monotone_cdf μ).measurable.aemeasurable).comp hrk).map_eq
    have hcomp2 := ((hasLaw_map hmeas_φ.aemeasurable).comp hlog).map_eq
    change μk.map (cdf μ) = _
    rw [← hcomp1, ← hcomp2]
    exact Measure.map_congr hae
  have hg_eq : (fun x ↦ ENNReal.ofReal ((-Real.log (survivalFun μ x)) ^ k / (k.factorial : ℝ))) =
      g ∘ cdf μ := by
    funext x
    dsimp only [g, Function.comp_apply]
    rw [survivalFun_def]
  rw [hg_eq]
  exact eq_of_map_cdf_eq_of_ac (absolutelyContinuous_map_nthRecordValue hlaw k)
    (withDensity_absolutelyContinuous μ (g ∘ cdf μ)) (hμk_map.trans hgamma_map)

/-- **Lebesgue density of the `k`-th i.i.d. strict upper record value**:
when `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`, `P.map (nthRecordValue · k)` has
Lebesgue density `(-Real.log (survivalFun μ x)) ^ k / k! * f x`. -/
theorem map_nthRecordValue_eq_withDensity_of_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (k : ℕ) :
    P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k) =
      volume.withDensity (fun x ↦
        ENNReal.ofReal ((-Real.log (survivalFun μ x)) ^ k / (k.factorial : ℝ) * f x)) := by
  have _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp ‹_›
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  let f₀ : ℝ → ℝ := hfm.mk f
  have hf₀_meas : Measurable f₀ := hfm.measurable_mk
  have hf₀_ae : f =ᵐ[volume] f₀ := hfm.ae_eq_mk
  have hw₁_ae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] fun x ↦ ENNReal.ofReal (f₀ x) :=
    hf₀_ae.mono fun _ h ↦ by dsimp only; rw [h]
  have hw₁_meas : Measurable fun x ↦ ENNReal.ofReal (f₀ x) := hf₀_meas.ennreal_ofReal
  let w₂ : ℝ → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((-Real.log (survivalFun μ x)) ^ k / (k.factorial : ℝ))
  have hw₂_meas : Measurable w₂ := ENNReal.measurable_ofReal.comp
    (((Real.measurable_log.comp (measurable_survivalFun μ)).neg.pow_const k).div_const _)
  rw [map_nthRecordValue_eq_withDensity hind hlaw hcont k]
  change μ.withDensity w₂ = _
  conv_lhs => rw [hμ, withDensity_congr_ae hw₁_ae]
  rw [← withDensity_mul volume hw₁_meas hw₂_meas]
  refine withDensity_congr_ae ?_
  filter_upwards [hf₀_ae, hnn] with x hfx hf_nn
  change (0 : ℝ) ≤ f x at hf_nn
  dsimp only [Pi.mul_apply, w₂]
  rw [← hfx, ← ENNReal.ofReal_mul hf_nn, mul_comm (f x)]

/-- **Radon–Nikodym density of the `k`-th i.i.d. strict lower record value with respect to `μ`**:
`P.map (nthLowerRecordValue · k)` equals
`μ.withDensity (x ↦ ENNReal.ofReal ((-Real.log (cdf μ x)) ^ k / k!))`. -/
theorem map_nthLowerRecordValue_eq_withDensity_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (hcont : Continuous (cdf μ))
    (k : ℕ) :
    P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k) =
      μ.withDensity (fun x ↦
        ENNReal.ofReal ((-Real.log (cdf μ x)) ^ k / (k.factorial : ℝ))) := by
  have _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp ‹_›
  have _ : NullSingletonClass μ := nullSingletonClass_of_continuous_cdf hcont
  let νk := P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k)
  have hae_lk := aemeasurable_nthLowerRecordValue hlaw k
  have _ : IsProbabilityMeasure νk := (Measure.isProbabilityMeasure_map_iff hae_lk).mpr ‹_›
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((-Real.log u) ^ k / (k.factorial : ℝ))
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp
    (((Real.measurable_log).neg.pow_const k).div_const _)
  let σk := μ.withDensity (g ∘ cdf μ)
  have hσk_map : σk.map (cdf μ) = (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity g := by
    rw [Measure.map_withDensity_comp (monotone_cdf μ).measurable.aemeasurable hg_meas.aemeasurable,
      Measure.cdf_map_eq_volume_restrict μ, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let φ' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi 0) t := fun t _ ↦ by
    simpa [φ'] using ((hasDerivAt_neg t).exp).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun t₁ _ t₂ _ heq ↦
    neg_injective (Real.exp_injective heq)
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    refine ⟨?_, fun ⟨hu0, hu1⟩ ↦ ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), by
      simp only [φ, neg_neg, Real.exp_log hu0]⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  have hweight : (fun t : ℝ ↦ ENNReal.ofReal |φ' t| * g (φ t)) =ᵐ[volume.restrict (Set.Ioi 0)]
      gammaPDF ((k : ℝ) + 1) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : (0 : ℝ) < t := ht
    have hφ'_abs : |φ' t| = Real.exp (-t) := by rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    rw [hφ'_abs, gammaPDF_of_nonneg ht_pos.le]
    dsimp only [g, φ]
    rw [Real.log_exp, neg_neg, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [← Real.rpow_natCast t k, Real.Gamma_nat_eq_factorial, Real.one_rpow, add_sub_cancel_right,
      one_mul]
    ring
  have hgamma_map : (gammaMeasure ((k : ℝ) + 1) 1).map φ = σk.map (cdf μ) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      ← withDensity_congr_ae hweight,
      TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi hderiv hinj,
      himg, hσk_map]
  have hνk_map : νk.map (cdf μ) = (gammaMeasure ((k : ℝ) + 1) 1).map φ := by
    have hlog := hasLaw_neg_log_cdf_nthLowerRecordValue hind hlaw hcont k
    have hae : (fun ω ↦ cdf μ (nthLowerRecordValue (fun i ↦ X i ω) k)) =ᵐ[P]
        fun ω ↦ φ (-Real.log (cdf μ (nthLowerRecordValue (fun i ↦ X i ω) k))) := by
      filter_upwards [ae_cdf_mem_Ioo_of_hasLaw hlaw hcont] with ω hIoo
      have hmem : cdf μ (nthLowerRecordValue (fun i ↦ X i ω) k) ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [nthLowerRecordValue_def]; exact hIoo (nthLowerRecordTime (fun i ↦ X i ω) k)
      dsimp only [φ]
      rw [neg_neg, Real.exp_log hmem.1]
    have hmeas_φ : Measurable φ := (Real.continuous_exp.comp continuous_neg).measurable
    have hlk : HasLaw (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k) νk P := ⟨hae_lk, rfl⟩
    have hcomp1 := ((hasLaw_map (monotone_cdf μ).measurable.aemeasurable).comp hlk).map_eq
    have hcomp2 := ((hasLaw_map hmeas_φ.aemeasurable).comp hlog).map_eq
    change νk.map (cdf μ) = _
    rw [← hcomp1, ← hcomp2]
    exact Measure.map_congr hae
  exact eq_of_map_cdf_eq_of_ac (absolutelyContinuous_map_nthLowerRecordValue_of_hasLaw hlaw k)
    (withDensity_absolutelyContinuous μ (g ∘ cdf μ)) (hνk_map.trans hgamma_map)

/-- **Lebesgue density of the `k`-th i.i.d. strict lower record value**:
when `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`, `P.map (nthLowerRecordValue · k)`
has Lebesgue density `(-Real.log (cdf μ x)) ^ k / k! * f x`. -/
theorem map_nthLowerRecordValue_eq_withDensity_of_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (k : ℕ) :
    P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k) =
      volume.withDensity (fun x ↦
        ENNReal.ofReal ((-Real.log (cdf μ x)) ^ k / (k.factorial : ℝ) * f x)) := by
  have _ : IsProbabilityMeasure μ := (hlaw 0).isProbabilityMeasure_iff.mp ‹_›
  have _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  let f₀ : ℝ → ℝ := hfm.mk f
  have hf₀_meas : Measurable f₀ := hfm.measurable_mk
  have hf₀_ae : f =ᵐ[volume] f₀ := hfm.ae_eq_mk
  have hw₁_ae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] fun x ↦ ENNReal.ofReal (f₀ x) :=
    hf₀_ae.mono fun _ h ↦ by dsimp only; rw [h]
  have hw₁_meas : Measurable fun x ↦ ENNReal.ofReal (f₀ x) := hf₀_meas.ennreal_ofReal
  let w₂ : ℝ → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((-Real.log (cdf μ x)) ^ k / (k.factorial : ℝ))
  have hw₂_meas : Measurable w₂ := ENNReal.measurable_ofReal.comp
    (((Real.measurable_log.comp (monotone_cdf μ).measurable).neg.pow_const k).div_const _)
  rw [map_nthLowerRecordValue_eq_withDensity_of_iIndepFun hind hlaw hcont k]
  change μ.withDensity w₂ = _
  conv_lhs => rw [hμ, withDensity_congr_ae hw₁_ae]
  rw [← withDensity_mul volume hw₁_meas hw₂_meas]
  refine withDensity_congr_ae ?_
  filter_upwards [hf₀_ae, hnn] with x hfx hf_nn
  change (0 : ℝ) ≤ f x at hf_nn
  dsimp only [Pi.mul_apply, w₂]
  rw [← hfx, ← ENNReal.ofReal_mul hf_nn, mul_comm (f x)]

end RecordDistributions

/-! ### 4. Non-Vacuity, Erlang Specialization, and Exponential / Uniform Contrast Witnesses -/

section Witnesses

/-- **Erlang specialization for exponential upper records**: for an i.i.d. sequence
`X : ℕ → Ω → ℝ` with marginal law `expMeasure r` (`0 < r`), the `k`-th strict upper record value
has the Erlang law `gammaMeasure (k + 1) r`. -/
theorem map_nthRecordValue_expMeasure_eq_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    {r : ℝ} (hr : 0 < r) (hlaw : ∀ j, HasLaw (X j) (expMeasure r) P) (k : ℕ) :
    P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k) = gammaMeasure (k + 1) r := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ r * X i ω
  have hY_ind : iIndepFun Y P := hind.comp (fun _ y ↦ r * y) fun _ ↦ measurable_const_mul r
  have hY_law (j : ℕ) : HasLaw (Y j) (expMeasure 1) P := by
    have hcomp := (hasLaw_map (measurable_const_mul r).aemeasurable).comp (hlaw j)
    rw [TauCeti.Probability.expMeasure_map_const_mul hr, div_self hr.ne'] at hcomp
    exact hcomp
  have hrec_eq : ∀ ω, nthRecordValue (fun i ↦ Y i ω) k =
      r * nthRecordValue (fun i ↦ X i ω) k := by
    intro ω
    have hpred : IsStrictRecord (fun i ↦ Y i ω) = IsStrictRecord (fun i ↦ X i ω) := by
      funext j
      apply propext
      simp only [isStrictRecord_iff, Y]
      exact forall₂_congr fun m _ ↦ mul_lt_mul_iff_right₀ hr
    rw [nthRecordValue_def, nthRecordValue_def, nthRecordTime_def, nthRecordTime_def, hpred]
  have h1 := hasLaw_nthRecordValue_expMeasure hY_ind hY_law k
  have hinv : (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k) =
      (fun y ↦ r⁻¹ * y) ∘ fun ω ↦ nthRecordValue (fun i ↦ Y i ω) k := by
    funext ω
    rw [Function.comp_apply, hrec_eq, inv_mul_cancel_left₀ hr.ne']
  have h2 := ((hasLaw_map (measurable_const_mul r⁻¹).aemeasurable).comp h1).map_eq
  rw [TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr hr), div_inv_eq_mul, one_mul]
    at h2
  rwa [← hinv] at h2

/-- Closed-form survival function of the `k`-th strict upper record value of an i.i.d.
`expMeasure r` (`0 < r`) sequence on `[0, ∞)`. -/
theorem survivalFun_map_nthRecordValue_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    {r : ℝ} (hr : 0 < r) (hlaw : ∀ j, HasLaw (X j) (expMeasure r) P) (k : ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    survivalFun (P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k)) x =
      Real.exp (-(r * x)) * ∑ s ∈ Finset.range (k + 1), (r * x) ^ s / (s.factorial : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : NullSingletonClass (expMeasure r) := TauCeti.Probability.nullSingletonClass_expMeasure r
  have hcont : Continuous (cdf (expMeasure r)) := Measure.continuous_cdf_of_noAtoms _
  have hsurv : survivalFun (expMeasure r) x = Real.exp (-(r * x)) := by
    rw [survivalFun_expMeasure_of_nonneg hr hx, neg_mul]
  have hpos : 0 < survivalFun (expMeasure r) x := by rw [hsurv]; exact Real.exp_pos _
  rw [survivalFun_map_nthRecordValue_eq hind hlaw hcont k x, ite_eq_left hpos, hsurv,
    Real.log_exp, neg_neg]

/-- Closed-form CDF of the `k`-th strict lower record value of an i.i.d. `expMeasure 1` sequence
on `(0, ∞)`. -/
theorem cdf_map_nthLowerRecordValue_expMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    cdf (P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k)) x =
      (1 - Real.exp (-x)) *
        ∑ s ∈ Finset.range (k + 1), (-Real.log (1 - Real.exp (-x))) ^ s / (s.factorial : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (expMeasure 1) := TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hcont : Continuous (cdf (expMeasure 1)) := Measure.continuous_cdf_of_noAtoms _
  have hcdf : cdf (expMeasure 1) x = 1 - Real.exp (-x) := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hx.le, one_mul]
  have hpos : 0 < cdf (expMeasure 1) x := by
    rw [hcdf, sub_pos, Real.exp_lt_one_iff]; linarith
  rw [cdf_map_nthLowerRecordValue_eq_of_iIndepFun hind hlaw hcont k x, ite_eq_left hpos, hcdf]

/-- Closed-form Lebesgue density of the `k`-th strict lower record value of an i.i.d.
`expMeasure 1` sequence. -/
theorem map_nthLowerRecordValue_eq_withDensity_expMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) (k : ℕ) :
    P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k) =
      volume.withDensity (fun x ↦
        if 0 ≤ x then
          ENNReal.ofReal ((-Real.log (1 - Real.exp (-x))) ^ k / (k.factorial : ℝ) *
            Real.exp (-x))
        else 0) := by
  rw [map_nthLowerRecordValue_eq_withDensity_of_eq_withDensity hind hlaw
    (TauCeti.Probability.expMeasure_eq_withDensity 1)
    (measurable_exponentialPDFReal 1).aemeasurable
    (ae_of_all _ (exponentialPDFReal_nonneg one_pos)) k]
  refine congrArg volume.withDensity (funext fun x ↦ ?_)
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, cdf_expMeasure_eq one_pos, ite_eq_left hx, one_mul,
      exponentialPDFReal, TauCeti.Probability.gammaPDFReal_of_nonneg hx]
    norm_num
  · rw [ite_eq_right hx, exponentialPDFReal, gammaPDFReal, ite_eq_right hx, mul_zero,
      ENNReal.ofReal_zero]

private lemma one_lt_sum_neg_log_range {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 < ∑ s ∈ Finset.range (k + 1), (-Real.log p) ^ s / (s.factorial : ℝ) := by
  have hlog : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp0 hp1)
  have hsub : Finset.range 2 ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_sdiff hsub]
  have h01 : ∑ s ∈ Finset.range 2, (-Real.log p) ^ s / (s.factorial : ℝ) =
      1 + (-Real.log p) := by
    simp [Finset.sum_range_succ]
  have hrest : 0 ≤ ∑ s ∈ Finset.range (k + 1) \ Finset.range 2,
      (-Real.log p) ^ s / (s.factorial : ℝ) :=
    Finset.sum_nonneg fun s _ ↦ div_nonneg (pow_nonneg hlog.le s) (Nat.cast_nonneg _)
  linarith

/-- **Strict lower-vs-upper record survival sandwich**: for any i.i.d. sequence with continuous
marginal CDF `cdf μ`, at every interior point `x` (`cdf μ x ∈ Set.Ioo 0 1`) and every `k ≥ 1`,
`survivalFun (P.map (nthLowerRecordValue · k)) x < survivalFun μ x` and
`survivalFun μ x < survivalFun (P.map (nthRecordValue · k)) x`. -/
theorem survivalFun_map_nthLowerRecordValue_lt_lt_survivalFun_map_nthRecordValue
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P)
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : cdf μ x ∈ Set.Ioo (0 : ℝ) 1) :
    survivalFun (P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k)) x < survivalFun μ x ∧
      survivalFun μ x < survivalFun (P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k)) x := by
  have hs0 : 0 < survivalFun μ x := by rw [survivalFun_def]; exact sub_pos.mpr hx.2
  have hs1 : survivalFun μ x < 1 := by rw [survivalFun_def]; exact sub_lt_self 1 hx.1
  have hsum_low := one_lt_sum_neg_log_range hk hx.1 hx.2
  have hsum_up := one_lt_sum_neg_log_range hk hs0 hs1
  refine ⟨?_, ?_⟩
  · rw [survivalFun_def, cdf_map_nthLowerRecordValue_eq_of_iIndepFun hind hlaw hcont k x,
      ite_eq_left hx.1, survivalFun_def]
    linarith [lt_mul_of_one_lt_right hx.1 hsum_low]
  · rw [survivalFun_map_nthRecordValue_eq hind hlaw hcont k x, ite_eq_left hs0]
    exact lt_mul_of_one_lt_right hs0 hsum_up

/-- Strict lower-vs-upper record survival contrast on `expMeasure 1`: for `1 ≤ k` and `0 < x`,
the `k`-th strict lower record has strictly smaller survival probability than the `k`-th strict
upper record (and strictly smaller than `expMeasure 1` itself). -/
theorem survivalFun_map_nthLowerRecordValue_lt_nthRecordValue_expMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx : 0 < x) :
    survivalFun (P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k)) x <
      survivalFun (P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k)) x := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (expMeasure 1) := TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hcont : Continuous (cdf (expMeasure 1)) := Measure.continuous_cdf_of_noAtoms _
  have hx_mem : cdf (expMeasure 1) x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hx.le, one_mul]
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)), sub_lt_self 1 (Real.exp_pos _)⟩
  have hsand := survivalFun_map_nthLowerRecordValue_lt_lt_survivalFun_map_nthRecordValue
    hind hlaw hcont hk hx_mem
  exact hsand.1.trans hsand.2

private lemma nullSingletonClass_uniformMeasure_zero_one :
    NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := ⟨fun x ↦ by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have h0 : volume ({x} ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [h0, mul_zero]⟩

private lemma cdf_uniformMeasure_zero_one_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cdf (TauCeti.Probability.uniformMeasure 0 1) x = x := by
  rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [ite_eq_left le_rfl]
  · rw [ite_eq_right (not_le.mpr hx_pos)]
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt
    · rw [ite_eq_left le_rfl]
    · rw [ite_eq_right (not_le.mpr hx_lt)]; ring

/-- Closed-form survival function of the `k`-th strict upper record value of an i.i.d.
`TauCeti.Probability.uniformMeasure 0 1` sequence on `[0, 1)`. -/
theorem survivalFun_map_nthRecordValue_uniformMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (TauCeti.Probability.uniformMeasure 0 1) P) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    survivalFun (P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k)) x =
      (1 - x) * ∑ s ∈ Finset.range (k + 1), (-Real.log (1 - x)) ^ s / (s.factorial : ℝ) := by
  have _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    nullSingletonClass_uniformMeasure_zero_one
  have hcont : Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) :=
    Measure.continuous_cdf_of_noAtoms _
  have hsurv : survivalFun (TauCeti.Probability.uniformMeasure 0 1) x = 1 - x := by
    rw [survivalFun_def, cdf_uniformMeasure_zero_one_of_mem_Icc hx.1 hx.2.le]
  have hpos : 0 < survivalFun (TauCeti.Probability.uniformMeasure 0 1) x := by
    rw [hsurv]; exact sub_pos.mpr hx.2
  rw [survivalFun_map_nthRecordValue_eq hind hlaw hcont k x, ite_eq_left hpos, hsurv]

/-- Closed-form CDF of the `k`-th strict lower record value of an i.i.d.
`TauCeti.Probability.uniformMeasure 0 1` sequence on `(0, 1]`. -/
theorem cdf_map_nthLowerRecordValue_uniformMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (TauCeti.Probability.uniformMeasure 0 1) P) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    cdf (P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k)) x =
      x * ∑ s ∈ Finset.range (k + 1), (-Real.log x) ^ s / (s.factorial : ℝ) := by
  have _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    nullSingletonClass_uniformMeasure_zero_one
  have hcont : Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) :=
    Measure.continuous_cdf_of_noAtoms _
  have hcdf : cdf (TauCeti.Probability.uniformMeasure 0 1) x = x :=
    cdf_uniformMeasure_zero_one_of_mem_Icc hx.1.le hx.2
  have hpos : 0 < cdf (TauCeti.Probability.uniformMeasure 0 1) x := by rw [hcdf]; exact hx.1
  rw [cdf_map_nthLowerRecordValue_eq_of_iIndepFun hind hlaw hcont k x, ite_eq_left hpos, hcdf]

/-- Closed-form Lebesgue density of the `k`-th strict upper record value of an i.i.d.
`TauCeti.Probability.uniformMeasure 0 1` sequence. -/
theorem map_nthRecordValue_eq_withDensity_uniformMeasure_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (TauCeti.Probability.uniformMeasure 0 1) P) (k : ℕ) :
    P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k) =
      volume.withDensity (fun x ↦
        if x ∈ Set.Ioc (0 : ℝ) 1 then
          ENNReal.ofReal ((-Real.log (1 - x)) ^ k / (k.factorial : ℝ))
        else 0) := by
  have hμ : TauCeti.Probability.uniformMeasure 0 1 =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 x) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    refine congrArg volume.withDensity (funext fun x ↦ ?_)
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.uniformPDFReal 0 1 := ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]; norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]; exact le_rfl
  rw [map_nthRecordValue_eq_withDensity_of_eq_withDensity hind hlaw hμ
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable hnn k]
  refine congrArg volume.withDensity (funext fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · rw [ite_eq_left hx, TauCeti.Probability.uniformPDFReal_of_mem hx, sub_zero, inv_one, mul_one,
      survivalFun_def, cdf_uniformMeasure_zero_one_of_mem_Icc hx.1.le hx.2]
  · rw [ite_eq_right hx, TauCeti.Probability.uniformPDFReal_of_notMem hx, mul_zero,
      ENNReal.ofReal_zero]

/-- Closed-form Lebesgue density of the `k`-th strict lower record value of an i.i.d.
`TauCeti.Probability.uniformMeasure 0 1` sequence. -/
theorem map_nthLowerRecordValue_eq_withDensity_uniformMeasure_zero_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (k : ℕ) :
    P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k) =
      volume.withDensity (fun x ↦
        if x ∈ Set.Ioc (0 : ℝ) 1 then
          ENNReal.ofReal ((-Real.log x) ^ k / (k.factorial : ℝ))
        else 0) := by
  have hμ : TauCeti.Probability.uniformMeasure 0 1 =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 x) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    refine congrArg volume.withDensity (funext fun x ↦ ?_)
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.uniformPDFReal 0 1 := ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]; norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]; exact le_rfl
  rw [map_nthLowerRecordValue_eq_withDensity_of_eq_withDensity hind hlaw hμ
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable hnn k]
  refine congrArg volume.withDensity (funext fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · rw [ite_eq_left hx, TauCeti.Probability.uniformPDFReal_of_mem hx, sub_zero, inv_one, mul_one,
      cdf_uniformMeasure_zero_one_of_mem_Icc hx.1.le hx.2]
  · rw [ite_eq_right hx, TauCeti.Probability.uniformPDFReal_of_notMem hx, mul_zero,
      ENNReal.ofReal_zero]

/-- Non-vacuity witness on `expMeasure r` (`0 < r`): the coordinate projections on
`Measure.infinitePi (fun _ : ℕ ↦ expMeasure r)` inhabit all hypotheses of the continuous-CDF
record distribution theorems and attain the Erlang law `gammaMeasure (k + 1) r`. -/
theorem exists_iid_continuousCDF_expMeasure_witness {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j, HasLaw (X j) (expMeasure r) P) ∧ Continuous (cdf (expMeasure r)) ∧
        P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k) = gammaMeasure (k + 1) r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : NullSingletonClass (expMeasure r) := TauCeti.Probability.nullSingletonClass_expMeasure r
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure r
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have _ : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hlaw : ∀ j, HasLaw (X j) (expMeasure r) P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure r) j⟩
  have hcont : Continuous (cdf (expMeasure r)) := Measure.continuous_cdf_of_noAtoms _
  exact ⟨P, X, inferInstance, hind, hlaw, hcont,
    map_nthRecordValue_expMeasure_eq_gammaMeasure hind hr hlaw k⟩

/-- Non-vacuity and strict contrast witness on `TauCeti.Probability.uniformMeasure 0 1`: the
coordinate projections on `Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)` inhabit all
hypotheses and exhibit the strict survival inequality at `x = 1 / 2` for `k ≥ 1`. -/
theorem exists_iid_continuousCDF_uniformMeasure_witness {k : ℕ} (hk : 1 ≤ k) :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j, HasLaw (X j) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
        Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) ∧
        survivalFun (P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) k)) (1 / 2) < 1 / 2 ∧
        (1 / 2 : ℝ) < survivalFun (P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) k)) (1 / 2) := by
  have _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    nullSingletonClass_uniformMeasure_zero_one
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have _ : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
  have hlaw : ∀ j, HasLaw (X j) (TauCeti.Probability.uniformMeasure 0 1) P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) j⟩
  have hcont : Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) :=
    Measure.continuous_cdf_of_noAtoms _
  have hhalf : cdf (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [cdf_uniformMeasure_zero_one_of_mem_Icc (by norm_num) (by norm_num)]
    constructor <;> norm_num
  have hsand := survivalFun_map_nthLowerRecordValue_lt_lt_survivalFun_map_nthRecordValue
    hind hlaw hcont hk hhalf
  have hsurv_half : survivalFun (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) = 1 / 2 := by
    rw [survivalFun_def, cdf_uniformMeasure_zero_one_of_mem_Icc (by norm_num) (by norm_num)]
    norm_num
  rw [hsurv_half] at hsand
  exact ⟨P, X, inferInstance, hind, hlaw, hcont, hsand.1, hsand.2⟩

end Witnesses

end ProbabilityTheory

end
