module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Vajda's Lower Bound and Binary Reduction for Relative Entropy

This module defines Vajda's tight lower bound `InformationTheory.vajdaLowerBound` on relative
entropy `InformationTheory.klDiv` as a function of normalized total variation distance
`ProbabilityTheory.probTvDist`, reduces the universe-polymorphic minimization problem over arbitrary
probability spaces to binary Bernoulli pairs on `unitInterval`, and establishes its structural
properties (boundary evaluations, finiteness on `[0, 1)`, Pinsker's quadratic lower bound,
monotonicity on `[0, 1]`, and convexity of its real value on `[0, 1)`).

## Main declarations

* `InformationTheory.vajdaLowerBound`, `InformationTheory.vajdaLowerBound_def`: infimum of
  `klDiv P Q` over all measurable spaces `(Ω : Type)` and probability measures `P, Q : Measure Ω`
  with `ProbabilityTheory.probTvDist P Q = δ`.
* `InformationTheory.probTvDist_bernoulliMeasure`, `InformationTheory.probTvDist_map_le`,
  `InformationTheory.exists_measurableSet_measureReal_sub_eq_probTvDist`: normalized total-variation
  formula for Bernoulli measures, data-processing contraction along measurable maps, and Hahn
  attainment of normalized total variation.
* `InformationTheory.vajdaLowerBound_le_klDiv`,
  `InformationTheory.vajdaLowerBound_eq_iInf_binaryKL`,
  `InformationTheory.vajdaLowerBound_eq_iInf_unitInterval`: universe-polymorphic lower bound and
  binary reduction to `binaryKL` over `unitInterval`.
* `InformationTheory.vajdaLowerBound_zero`, `InformationTheory.vajdaLowerBound_one`,
  `InformationTheory.vajdaLowerBound_eq_top_of_notMem_Icc`,
  `InformationTheory.vajdaLowerBound_lt_top_of_mem_Ico`,
  `InformationTheory.ofReal_two_mul_sq_le_vajdaLowerBound`,
  `InformationTheory.monotoneOn_vajdaLowerBound`,
  `InformationTheory.convexOn_toReal_vajdaLowerBound`,
  `InformationTheory.exists_vajdaLowerBound_pos_lt_top`: structural, Pinsker, monotonicity,
  convexity, and non-vacuity theorems.

## References

* Michele Caprio, *Refined Pinsker's and reverse Pinsker's inequalities for probability
  distributions of different dimensions*, arXiv:2203.00500 (2022) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Definition of Vajda's lower bound -/

section Definition

/-- Vajda's tight lower bound on Kullback–Leibler divergence `klDiv P Q` at normalized
total-variation distance `δ`, defined as the infimum of `klDiv P Q` over all measurable spaces
`(Ω : Type)` and probability measures `P, Q : Measure Ω` satisfying
`ProbabilityTheory.probTvDist P Q = δ`. -/
noncomputable def vajdaLowerBound (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (Q : @Measure Ω mΩ)
    (_ : @IsProbabilityMeasure Ω mΩ P) (_ : @IsProbabilityMeasure Ω mΩ Q)
    (_ : @ProbabilityTheory.probTvDist Ω mΩ P Q = δ), @klDiv Ω mΩ P Q

/-- Definitional unfolding of `vajdaLowerBound`. -/
theorem vajdaLowerBound_def (δ : ℝ) :
    vajdaLowerBound δ =
      ⨅ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (Q : @Measure Ω mΩ)
        (_ : @IsProbabilityMeasure Ω mΩ P) (_ : @IsProbabilityMeasure Ω mΩ Q)
        (_ : @ProbabilityTheory.probTvDist Ω mΩ P Q = δ), @klDiv Ω mΩ P Q := by
  rfl

end Definition

/-! ### Normalized total-variation identities and contraction -/

section TotalVariation

/-- The normalized total-variation distance between Bernoulli measures on `Bool` with parameters
`p, q : unitInterval` equals `|(p : ℝ) - (q : ℝ)|`. -/
theorem probTvDist_bernoulliMeasure (p q : unitInterval) :
    ProbabilityTheory.probTvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      |(p : ℝ) - (q : ℝ)| := by
  set P := bernoulliMeasure true false p
  set Q := bernoulliMeasure true false q
  refine le_antisymm ?_ ?_
  · rw [probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun B ↦ ?_
    have hB : MeasurableSet B := MeasurableSet.of_discrete
    rw [ciSup_pos hB]
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
    · rw [bernoulliMeasure_real_apply_of_mem_of_mem p hB ht hf,
        bernoulliMeasure_real_apply_of_mem_of_mem q hB ht hf, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [bernoulliMeasure_real_apply_of_mem_of_notMem p hB ht hf,
        bernoulliMeasure_real_apply_of_mem_of_notMem q hB ht hf]
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem p hB ht hf,
        bernoulliMeasure_real_apply_of_notMem_of_mem q hB ht hf,
        show (1 - (p : ℝ)) - (1 - (q : ℝ)) = -((p : ℝ) - (q : ℝ)) by ring, abs_neg]
    · rw [bernoulliMeasure_real_apply_of_notMem_of_notMem p hB ht hf,
        bernoulliMeasure_real_apply_of_notMem_of_notMem q hB ht hf, sub_self, abs_zero]
      exact abs_nonneg _
  · have h := abs_measureReal_sub_le_probTvDist P Q (measurableSet_singleton true)
    rwa [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl
        (by simp),
      bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl
        (by simp)] at h

/-- **Data-processing contraction for normalized total variation**: pushing forward two measures
along a measurable map `f : α → β` does not increase `ProbabilityTheory.probTvDist`. -/
theorem probTvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) {f : α → β} (hf : Measurable f) :
    ProbabilityTheory.probTvDist (μ.map f) (ν.map f) ≤ ProbabilityTheory.probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := hfin
    have hμf : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
    have hνf : IsFiniteMeasure (ν.map f) := Measure.isFiniteMeasure_map ν f
    have hetv : etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
      rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
      refine add_le_add (iSup₂_le fun B hB ↦ ?_) (iSup₂_le fun B hB ↦ ?_)
      · rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
        exact le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ μ A - ν A) (f ⁻¹' B) (hf hB)
      · rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
        exact le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ ν A - μ A) (f ⁻¹' B) (hf hB)
    exact (ENNReal.ofReal_le_ofReal_iff tvDist_nonneg).mp (by rwa [ofReal_tvDist, ofReal_tvDist])
  · have hmap : ¬ (IsFiniteMeasure (μ.map f) ∧ IsFiniteMeasure (ν.map f)) := fun ⟨h1, h2⟩ ↦ hfin
      ⟨⟨by simpa [Measure.map_apply hf MeasurableSet.univ] using h1.measure_univ_lt_top⟩,
       ⟨by simpa [Measure.map_apply hf MeasurableSet.univ] using h2.measure_univ_lt_top⟩⟩
    rw [tvDist_of_not_isFiniteMeasure hmap, tvDist_of_not_isFiniteMeasure hfin]

/-- **Hahn attainment of normalized total variation**: for probability measures `P, Q : Measure Ω`,
there exists a measurable event `s : Set Ω` such that `P.real s - Q.real s = probTvDist P Q`. -/
theorem exists_measurableSet_measureReal_sub_eq_probTvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ s : Set Ω, MeasurableSet s ∧ P.real s - Q.real s = ProbabilityTheory.probTvDist P Q := by
  obtain ⟨S, hS⟩ := exists_isHahnDecomposition P Q
  refine ⟨Sᶜ, hS.measurableSet.compl, ?_⟩
  have htv : tvDist P Q = Q.real S - P.real S + (P.real Sᶜ - Q.real Sᶜ) := hS.tvDist_eq
  rw [probReal_compl_eq_one_sub hS.measurableSet, probReal_compl_eq_one_sub hS.measurableSet] at htv
  rw [probTvDist_def, htv]
  rw [probReal_compl_eq_one_sub hS.measurableSet, probReal_compl_eq_one_sub hS.measurableSet]
  ring

end TotalVariation

/-! ### Universe-polymorphic lower bound and binary reduction -/

section BinaryReduction

private lemma exists_unitInterval_binaryKL_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ p q : unitInterval,
      |(p : ℝ) - (q : ℝ)| = ProbabilityTheory.probTvDist P Q ∧ binaryKL p q ≤ klDiv P Q := by
  obtain ⟨s, hs, hsub⟩ := exists_measurableSet_measureReal_sub_eq_probTvDist P Q
  let p : unitInterval := ⟨P.real s, by simp⟩
  let q : unitInterval := ⟨Q.real s, by simp⟩
  have hpq : |(p : ℝ) - (q : ℝ)| = probTvDist P Q := by
    change |P.real s - Q.real s| = probTvDist P Q
    rw [hsub, abs_of_nonneg (probTvDist_nonneg P Q)]
  exact ⟨p, q, hpq, binaryKL_measureReal_le_klDiv P Q hs⟩

/-- **Universe-polymorphic Vajda lower bound**: for every measurable space `(Ω : Type*)` in any
universe and all probability measures `P, Q : Measure Ω`,
`vajdaLowerBound (ProbabilityTheory.probTvDist P Q) ≤ klDiv P Q`. -/
theorem vajdaLowerBound_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    vajdaLowerBound (ProbabilityTheory.probTvDist P Q) ≤ klDiv P Q := by
  obtain ⟨p, q, hpq, hkl⟩ := exists_unitInterval_binaryKL_le_klDiv P Q
  have htv : probTvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      probTvDist P Q := by
    rw [probTvDist_bernoulliMeasure, hpq]
  have hle : vajdaLowerBound (probTvDist P Q) ≤ binaryKL p q := by
    rw [vajdaLowerBound_def, binaryKL_def]
    exact iInf_le_of_le Bool <| iInf_le_of_le inferInstance <|
      iInf_le_of_le (bernoulliMeasure true false p) <|
        iInf_le_of_le (bernoulliMeasure true false q) <|
          iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le _ htv
  exact hle.trans hkl

/-- **Binary reduction of Vajda's lower bound**: `vajdaLowerBound δ` equals the infimum of
`binaryKL p q` over all parameters `p, q : unitInterval` with `|(p : ℝ) - (q : ℝ)| = δ`. -/
theorem vajdaLowerBound_eq_iInf_binaryKL (δ : ℝ) :
    vajdaLowerBound δ =
      ⨅ (p : unitInterval) (q : unitInterval) (_ : |(p : ℝ) - (q : ℝ)| = δ),
        binaryKL p q := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ le_iInf fun q ↦ le_iInf fun hpq ↦ ?_
    have htv : probTvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) = δ := by
      rw [probTvDist_bernoulliMeasure, hpq]
    rw [vajdaLowerBound_def, binaryKL_def]
    exact iInf_le_of_le Bool <| iInf_le_of_le inferInstance <|
      iInf_le_of_le (bernoulliMeasure true false p) <|
        iInf_le_of_le (bernoulliMeasure true false q) <|
          iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le _ htv
  · rw [vajdaLowerBound_def]
    refine le_iInf fun Ω ↦ le_iInf fun mΩ ↦ le_iInf fun P ↦ le_iInf fun Q ↦
      le_iInf fun hP ↦ le_iInf fun hQ ↦ le_iInf fun hδ ↦ ?_
    obtain ⟨p, q, hpq, hkl⟩ := @exists_unitInterval_binaryKL_le_klDiv Ω mΩ P Q hP hQ
    have hpqδ : |(p : ℝ) - (q : ℝ)| = δ := hpq.trans hδ
    exact (iInf_le_of_le p <| iInf_le_of_le q <| iInf_le _ hpqδ).trans hkl

/-- **Single-parameter reduction on `unitInterval`**: for `δ ≥ 0`, `vajdaLowerBound δ` equals the
infimum of `binaryKL p ⟨(p : ℝ) + δ, ...⟩` over `p : unitInterval` with `(p : ℝ) + δ ≤ 1`. -/
theorem vajdaLowerBound_eq_iInf_unitInterval {δ : ℝ} (hδ0 : 0 ≤ δ) :
    vajdaLowerBound δ =
      ⨅ (p : unitInterval) (hp : (p : ℝ) + δ ≤ 1),
        binaryKL p ⟨(p : ℝ) + δ, add_nonneg (unitInterval.nonneg p) hδ0, hp⟩ := by
  rw [vajdaLowerBound_eq_iInf_binaryKL]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    let q : unitInterval := ⟨(p : ℝ) + δ, add_nonneg (unitInterval.nonneg p) hδ0, hp⟩
    have hpq : |(p : ℝ) - (q : ℝ)| = δ := by
      change |(p : ℝ) - ((p : ℝ) + δ)| = δ
      rw [show (p : ℝ) - ((p : ℝ) + δ) = -δ by ring, abs_neg, abs_of_nonneg hδ0]
    exact iInf_le_of_le p <| iInf_le_of_le q <| iInf_le _ hpq
  · refine le_iInf fun p ↦ le_iInf fun q ↦ le_iInf fun hpq ↦ ?_
    rcases le_total (p : ℝ) (q : ℝ) with hpq_le | hqp_le
    · have hq_eq : (q : ℝ) = (p : ℝ) + δ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hpq_le)] at hpq; linarith
      have hp_le : (p : ℝ) + δ ≤ 1 := hq_eq ▸ unitInterval.le_one q
      have hq_sub : q = ⟨(p : ℝ) + δ, add_nonneg (unitInterval.nonneg p) hδ0, hp_le⟩ :=
        Subtype.ext hq_eq
      exact (iInf_le_of_le p <| iInf_le _ hp_le).trans_eq (by rw [hq_sub])
    · have hp_eq : (p : ℝ) = (q : ℝ) + δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hqp_le)] at hpq; linarith
      let p' : unitInterval := unitInterval.symm p
      have hp'_le : (p' : ℝ) + δ ≤ 1 := by
        rw [unitInterval.coe_symm_eq, hp_eq]
        linarith [unitInterval.nonneg q]
      have hq'_sub : unitInterval.symm q =
          ⟨(p' : ℝ) + δ, add_nonneg (unitInterval.nonneg p') hδ0, hp'_le⟩ := by
        apply Subtype.ext
        change 1 - (q : ℝ) = (p' : ℝ) + δ
        rw [unitInterval.coe_symm_eq, hp_eq]
        ring
      exact (iInf_le_of_le p' <| iInf_le _ hp'_le).trans_eq
        (by rw [← hq'_sub, binaryKL_symm])

end BinaryReduction

/-! ### Structural properties of `vajdaLowerBound` -/

section StructuralProperties

/-- At total-variation distance `0`, Vajda's lower bound vanishes: `vajdaLowerBound 0 = 0`. -/
@[simp]
theorem vajdaLowerBound_zero : vajdaLowerBound 0 = 0 := by
  rw [← nonpos_iff_eq_zero]
  have h00 : |((0 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ)| = 0 := by simp
  have hle : vajdaLowerBound 0 ≤ binaryKL 0 0 := by
    rw [vajdaLowerBound_eq_iInf_binaryKL 0]
    exact iInf_le_of_le (0 : unitInterval) <| iInf_le_of_le (0 : unitInterval) <| iInf_le _ h00
  exact hle.trans_eq (binaryKL_self 0)

/-- At total-variation distance `1`, Vajda's lower bound is `⊤`: `vajdaLowerBound 1 = ⊤`. -/
@[simp]
theorem vajdaLowerBound_one : vajdaLowerBound 1 = ⊤ := by
  rw [vajdaLowerBound_eq_iInf_unitInterval zero_le_one]
  refine le_antisymm le_top (le_iInf fun p ↦ le_iInf fun hp ↦ ?_)
  have hp0 : (p : ℝ) = 0 := le_antisymm (by linarith) (unitInterval.nonneg p)
  have hp_eq : p = 0 := Subtype.ext hp0
  have hq_eq :
      (⟨(p : ℝ) + 1, add_nonneg (unitInterval.nonneg p) zero_le_one, hp⟩ : unitInterval) = 1 :=
    Subtype.ext (by simp [hp0])
  subst hp_eq
  rw [hq_eq, binaryKL_one_right 0]
  have h01 : (0 : unitInterval) ≠ 1 := fun h ↦ by
    have hv := congrArg Subtype.val h
    norm_num at hv
  simp [h01]

/-- Outside `[0, 1]`, Vajda's lower bound is `⊤`. -/
theorem vajdaLowerBound_eq_top_of_notMem_Icc {δ : ℝ} (hδ : δ ∉ Set.Icc 0 1) :
    vajdaLowerBound δ = ⊤ := by
  rw [vajdaLowerBound_eq_iInf_binaryKL δ]
  refine le_antisymm le_top (le_iInf fun p ↦ le_iInf fun q ↦ le_iInf fun hpq ↦ ?_)
  exfalso
  apply hδ
  rw [← hpq]
  refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [unitInterval.nonneg p, unitInterval.le_one q]
  · linarith [unitInterval.le_one p, unitInterval.nonneg q]

/-- On `[0, 1)`, Vajda's lower bound is strictly finite. -/
theorem vajdaLowerBound_lt_top_of_mem_Ico {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    vajdaLowerBound δ < ⊤ := by
  have h0δ : ((0 : unitInterval) : ℝ) + δ ≤ 1 := by simp [hδ1.le]
  have hle : vajdaLowerBound δ ≤
      binaryKL 0 ⟨((0 : unitInterval) : ℝ) + δ, add_nonneg (unitInterval.nonneg 0) hδ0, h0δ⟩ := by
    rw [vajdaLowerBound_eq_iInf_unitInterval hδ0]
    exact iInf_le_of_le (0 : unitInterval) (iInf_le _ h0δ)
  have hq : (⟨((0 : unitInterval) : ℝ) + δ,
      add_nonneg (unitInterval.nonneg 0) hδ0, h0δ⟩ : unitInterval) = ⟨δ, hδ0, hδ1.le⟩ :=
    Subtype.ext (by simp)
  rw [hq, binaryKL_zero_left hδ1] at hle
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- **Pinsker's lower bound** in `[0, 1]` total-variation normalization:
`ENNReal.ofReal (2 * δ ^ 2) ≤ vajdaLowerBound δ` for all `δ : ℝ`. -/
theorem ofReal_two_mul_sq_le_vajdaLowerBound (δ : ℝ) :
    ENNReal.ofReal (2 * δ ^ 2) ≤ vajdaLowerBound δ := by
  rw [vajdaLowerBound_eq_iInf_binaryKL δ]
  refine le_iInf fun p ↦ le_iInf fun q ↦ le_iInf fun hpq ↦ ?_
  have hsq : δ ^ 2 = ((p : ℝ) - (q : ℝ)) ^ 2 := by rw [← hpq, sq_abs]
  rw [hsq]
  exact ofReal_two_mul_sq_sub_le_binaryKL p q

private lemma bernoulliMeasure_smul_add_smul {a b : ℝ≥0} (hab : a + b = 1)
    (p₁ p₂ q : unitInterval) (hq : (q : ℝ) = a * (p₁ : ℝ) + b * (p₂ : ℝ)) :
    a • bernoulliMeasure true false p₁ + b • bernoulliMeasure true false p₂ =
      bernoulliMeasure true false q := by
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_ <;> intro s hs ht hf
  · rw [add_apply, smul_apply, smul_apply, bernoulliMeasure_apply_of_mem_of_mem _ hs ht hf,
      bernoulliMeasure_apply_of_mem_of_mem _ hs ht hf, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]
  · rw [add_apply, smul_apply, smul_apply, bernoulliMeasure_apply_of_mem_of_notMem _ hs ht hf,
      bernoulliMeasure_apply_of_mem_of_notMem _ hs ht hf, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
      ENNReal.coe_inj]
    ext
    simpa [unitInterval.coe_toNNReal] using hq.symm
  · rw [add_apply, smul_apply, smul_apply, bernoulliMeasure_apply_of_notMem_of_mem _ hs ht hf,
      bernoulliMeasure_apply_of_notMem_of_mem _ hs ht hf, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
      ENNReal.coe_inj]
    ext
    simp only [NNReal.coe_add, NNReal.coe_mul, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    linarith
  · rw [add_apply, smul_apply, smul_apply, bernoulliMeasure_apply_of_notMem_of_notMem _ hs ht hf,
      bernoulliMeasure_apply_of_notMem_of_notMem _ hs ht hf]
    simp

/-- **Monotonicity of Vajda's lower bound on `[0, 1]`**: if `0 ≤ δ₁ ≤ δ₂ ≤ 1`, then
`vajdaLowerBound δ₁ ≤ vajdaLowerBound δ₂`. -/
theorem monotoneOn_vajdaLowerBound : MonotoneOn vajdaLowerBound (Set.Icc 0 1) := by
  intro δ₁ hδ₁ δ₂ hδ₂ h₁₂
  rcases h₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hδ₂_pos : 0 < δ₂ := lt_of_le_of_lt hδ₁.1 hlt
  rw [vajdaLowerBound_eq_iInf_unitInterval hδ₁.1,
    vajdaLowerBound_eq_iInf_unitInterval hδ₂.1]
  refine le_iInf fun p ↦ le_iInf fun hp₂ ↦ ?_
  have hp₁ : (p : ℝ) + δ₁ ≤ 1 := by linarith
  let t : ℝ := δ₁ / δ₂
  have ht0 : 0 ≤ t := div_nonneg hδ₁.1 hδ₂_pos.le
  have ht1 : t ≤ 1 := (div_le_one hδ₂_pos).mpr hlt.le
  let a : ℝ≥0 := ⟨t, ht0⟩
  let b : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht1⟩
  have hab : a + b = 1 := by ext; change t + (1 - t) = 1; ring
  let q₁ : unitInterval := ⟨(p : ℝ) + δ₁, add_nonneg (unitInterval.nonneg p) hδ₁.1, hp₁⟩
  let q₂ : unitInterval := ⟨(p : ℝ) + δ₂, add_nonneg (unitInterval.nonneg p) hδ₂.1, hp₂⟩
  have hq_mix : (q₁ : ℝ) = a * (q₂ : ℝ) + b * (p : ℝ) := by
    have hmul : t * δ₂ = δ₁ := div_mul_cancel₀ δ₁ hδ₂_pos.ne'
    change (p : ℝ) + δ₁ = t * ((p : ℝ) + δ₂) + (1 - t) * (p : ℝ)
    linarith
  have hmeas_mix : a • bernoulliMeasure true false q₂ + b • bernoulliMeasure true false p =
      bernoulliMeasure true false q₁ :=
    bernoulliMeasure_smul_add_smul hab q₂ p q₁ hq_mix
  have hconv : binaryKL p q₁ ≤ (a : ℝ≥0∞) * binaryKL p q₂ := by
    rw [binaryKL_def, binaryKL_def, ← hmeas_mix]
    have hkl := klDiv_smul_add_smul_right_le (μ := bernoulliMeasure true false p)
      (ν₁ := bernoulliMeasure true false q₂) (ν₂ := bernoulliMeasure true false p) hab
    simpa only [klDiv_self, mul_zero, add_zero] using hkl
  have ha_le_one : (a : ℝ≥0∞) ≤ 1 := by exact_mod_cast ht1
  have hmul_le : (a : ℝ≥0∞) * binaryKL p q₂ ≤ binaryKL p q₂ :=
    mul_le_of_le_one_left' ha_le_one
  exact (iInf_le_of_le p <| iInf_le _ hp₁).trans (hconv.trans hmul_le)

/-- **Convexity of Vajda's lower bound on `[0, 1)`**: the real-valued function
`δ ↦ (vajdaLowerBound δ).toReal` is convex on `Set.Ico 0 1`. -/
theorem convexOn_toReal_vajdaLowerBound :
    ConvexOn ℝ (Set.Ico 0 1) (fun δ ↦ (vajdaLowerBound δ).toReal) := by
  refine ⟨convex_Ico 0 1, ?_⟩
  intro δ₁ hδ₁ δ₂ hδ₂ a b ha hb hab
  have hδ_mem : a * δ₁ + b * δ₂ ∈ Set.Ico (0 : ℝ) 1 :=
    convex_Ico (0 : ℝ) 1 hδ₁ hδ₂ ha hb hab
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfin₁ : vajdaLowerBound δ₁ < ⊤ := vajdaLowerBound_lt_top_of_mem_Ico hδ₁.1 hδ₁.2
  have hfin₂ : vajdaLowerBound δ₂ < ⊤ := vajdaLowerBound_lt_top_of_mem_Ico hδ₂.1 hδ₂.2
  have hlt₁ : vajdaLowerBound δ₁ < vajdaLowerBound δ₁ + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hfin₁.ne (ENNReal.ofReal_pos.mpr hε).ne'
  have hlt₂ : vajdaLowerBound δ₂ < vajdaLowerBound δ₂ + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hfin₂.ne (ENNReal.ofReal_pos.mpr hε).ne'
  conv_lhs at hlt₁ => rw [vajdaLowerBound_eq_iInf_unitInterval hδ₁.1]
  conv_lhs at hlt₂ => rw [vajdaLowerBound_eq_iInf_unitInterval hδ₂.1]
  obtain ⟨p₁, hp₁_lt⟩ := iInf_lt_iff.mp hlt₁
  obtain ⟨hp₁, hkl₁⟩ := iInf_lt_iff.mp hp₁_lt
  obtain ⟨p₂, hp₂_lt⟩ := iInf_lt_iff.mp hlt₂
  obtain ⟨hp₂, hkl₂⟩ := iInf_lt_iff.mp hp₂_lt
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := by ext; exact hab
  let p : unitInterval := ⟨a * (p₁ : ℝ) + b * (p₂ : ℝ),
    add_nonneg (mul_nonneg ha (unitInterval.nonneg p₁)) (mul_nonneg hb (unitInterval.nonneg p₂)),
    by nlinarith [unitInterval.le_one p₁, unitInterval.le_one p₂]⟩
  have hp_add : (p : ℝ) + (a * δ₁ + b * δ₂) ≤ 1 := by
    change a * (p₁ : ℝ) + b * (p₂ : ℝ) + (a * δ₁ + b * δ₂) ≤ 1
    nlinarith
  let q₁ : unitInterval := ⟨(p₁ : ℝ) + δ₁, add_nonneg (unitInterval.nonneg p₁) hδ₁.1, hp₁⟩
  let q₂ : unitInterval := ⟨(p₂ : ℝ) + δ₂, add_nonneg (unitInterval.nonneg p₂) hδ₂.1, hp₂⟩
  let q : unitInterval := ⟨(p : ℝ) + (a * δ₁ + b * δ₂),
    add_nonneg (unitInterval.nonneg p) hδ_mem.1, hp_add⟩
  have hp_mix : a' • bernoulliMeasure true false p₁ + b' • bernoulliMeasure true false p₂ =
      bernoulliMeasure true false p :=
    bernoulliMeasure_smul_add_smul hab' p₁ p₂ p rfl
  have hq_mix : a' • bernoulliMeasure true false q₁ + b' • bernoulliMeasure true false q₂ =
      bernoulliMeasure true false q :=
    bernoulliMeasure_smul_add_smul hab' q₁ q₂ q (by
      change a * (p₁ : ℝ) + b * (p₂ : ℝ) + (a * δ₁ + b * δ₂) =
        a * ((p₁ : ℝ) + δ₁) + b * ((p₂ : ℝ) + δ₂)
      ring)
  have hle_kl : vajdaLowerBound (a * δ₁ + b * δ₂) ≤
      (a' : ℝ≥0∞) * binaryKL p₁ q₁ + (b' : ℝ≥0∞) * binaryKL p₂ q₂ := by
    have hv : vajdaLowerBound (a * δ₁ + b * δ₂) ≤ binaryKL p q := by
      rw [vajdaLowerBound_eq_iInf_unitInterval hδ_mem.1]
      exact iInf_le_of_le p <| iInf_le _ hp_add
    refine hv.trans ?_
    rw [binaryKL_def, binaryKL_def, binaryKL_def, ← hp_mix, ← hq_mix]
    exact klDiv_smul_add_smul_le_add hab'
  have hle_bound : vajdaLowerBound (a * δ₁ + b * δ₂) ≤
      (a' : ℝ≥0∞) * (vajdaLowerBound δ₁ + ENNReal.ofReal ε) +
        (b' : ℝ≥0∞) * (vajdaLowerBound δ₂ + ENNReal.ofReal ε) :=
    hle_kl.trans (add_le_add (mul_le_mul_right hkl₁.le _) (mul_le_mul_right hkl₂.le _))
  have hne₁ : (vajdaLowerBound δ₁ + ENNReal.ofReal ε) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin₁.ne, ENNReal.ofReal_ne_top⟩
  have hne₂ : (vajdaLowerBound δ₂ + ENNReal.ofReal ε) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin₂.ne, ENNReal.ofReal_ne_top⟩
  have htop_rhs : (a' : ℝ≥0∞) * (vajdaLowerBound δ₁ + ENNReal.ofReal ε) +
      (b' : ℝ≥0∞) * (vajdaLowerBound δ₂ + ENNReal.ofReal ε) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hne₁, ENNReal.mul_ne_top ENNReal.coe_ne_top hne₂⟩
  have hreal := ENNReal.toReal_mono htop_rhs hle_bound
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hne₁) (ENNReal.mul_ne_top ENNReal.coe_ne_top hne₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.toReal_add hfin₁.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hfin₂.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at hreal
  change (vajdaLowerBound (a * δ₁ + b * δ₂)).toReal ≤
    a * ((vajdaLowerBound δ₁).toReal + ε) + b * ((vajdaLowerBound δ₂).toReal + ε) at hreal
  simpa only [smul_eq_mul] using
    hreal.trans_eq (by linear_combination ε * hab)

/-- Explicit non-vacuity witness at `δ = 1 / 2`: `0 < vajdaLowerBound (1 / 2) < ⊤`. -/
theorem exists_vajdaLowerBound_pos_lt_top :
    ∃ δ : ℝ, 0 < vajdaLowerBound δ ∧ vajdaLowerBound δ < ⊤ := by
  refine ⟨1 / 2, ?_, vajdaLowerBound_lt_top_of_mem_Ico (by norm_num) (by norm_num)⟩
  have hpin := ofReal_two_mul_sq_le_vajdaLowerBound (1 / 2)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ 2) :=
    ENNReal.ofReal_pos.mpr (by norm_num)
  exact hpos.trans_le hpin

end StructuralProperties

end InformationTheory
