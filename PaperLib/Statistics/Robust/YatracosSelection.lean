/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

import PaperLib.Probability.Concentration.EmpiricalL1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Measurable Yatracos Hypothesis Selection on Countably Generated Spaces

This module formalizes finite-class Yatracos (Scheffé) hypothesis selection on arbitrary
countably generated measurable spaces `(X : Type*) [MeasurableSpace X] [CountablyGenerated X]`
with full joint Giry measurability in both the candidate family `H : Fin m → ProbabilityMeasure X`
and the sample `S : Fin n → X`:

1. **Countably generated total variation coding and measurability**: Expresses normalized total
   variation `(1 / 2 : ℝ) * MeasureTheory.tvDist` between probability measures as a countable
   supremum over the canonical generating set algebra
   `TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X`, yielding joint measurability
   `ProbabilityTheory.measurable_tvDist` on `ProbabilityMeasure X × ProbabilityMeasure X`.
2. **Measurable approximate Yatracos test sets**: Constructs
   `ProbabilityTheory.approxYatracosCode`, a jointly measurable selector into
   `ProbabilityMeasureCodeIndex X` witnessing `(1 / 2 : ℝ) * MeasureTheory.tvDist` within any
   `τ > 0`, together with uniform Hoeffding concentration over arbitrary finite measurable set
   families (`ProbabilityTheory.uniform_hoeffding_set_confidence`).
3. **Proper 3-robust Yatracos selection**: Defines `ProbabilityTheory.yatracosScoreWith`,
   `ProbabilityTheory.yatracosSelectorWith`, `ProbabilityTheory.yatracosSelector`, and
   `ProbabilityTheory.yatracosSelection`, proves joint measurability
   (`ProbabilityTheory.measurable_yatracosSelection`), the deterministic `3`-robustness inequality
   (`ProbabilityTheory.half_tvDist_yatracosSelectorWith_le`), and the high-probability sample
   complexity guarantee (`ProbabilityTheory.yatracosSelection_tvDist_confidence`).
4. **Concrete examples on `Bool`**: Explicit two-candidate examples illustrating the selection
   guarantee and the failure of the additive approximation bound at `τ = 0`.

## Main declarations

- `ProbabilityTheory.half_tvDist_eq_iSup_probabilityMeasureCodeIndex`,
  `ProbabilityTheory.measurable_tvDist`, `ProbabilityTheory.measurable_tvDist_left`,
  `ProbabilityTheory.measurable_tvDist_right`: coding supremum representation and Giry
  measurability of `MeasureTheory.tvDist`.
- `ProbabilityTheory.approxYatracosCode`,
  `ProbabilityTheory.half_tvDist_le_abs_approxYatracosCode_add`,
  `ProbabilityTheory.measurableSet_approxYatracosCode_eq`: measurable approximate Scheffé witness
  selection.
- `ProbabilityTheory.sampleEventFreq`, `ProbabilityTheory.uniform_hoeffding_set_confidence`:
  empirical event frequency and finite-family uniform Hoeffding concentration.
- `ProbabilityTheory.yatracosMatrix`, `ProbabilityTheory.yatracosScoreWith`,
  `ProbabilityTheory.yatracosSelectorWith`, `ProbabilityTheory.yatracosSelector`,
  `ProbabilityTheory.yatracosSelection`, `ProbabilityTheory.measurable_yatracosSelection`,
  `ProbabilityTheory.half_tvDist_yatracosSelectorWith_le`,
  `ProbabilityTheory.half_tvDist_yatracosSelection_le_of_forall`,
  `ProbabilityTheory.yatracosSampleComplexity`,
  `ProbabilityTheory.yatracosSelection_tvDist_confidence`: proper 3-robust finite-class
  Yatracos hypothesis selection.
- `ProbabilityTheory.exists_nontrivial_yatracosSelection_witness`,
  `ProbabilityTheory.exists_yatracosSelection_sharpness`: concrete `Bool` examples.
-/

public section

noncomputable section

open MeasureTheory MeasurableSpace Set
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### 1. Total-variation coding supremum and Giry measurability -/

section TvCoding

variable {X : Type*} [MeasurableSpace X]

private lemma half_tvDist_le_one (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν ≤ 1 := by
  have h : MeasureTheory.tvDist μ ν ≤ 2 := tvDist_le_add.trans_eq (by simp; norm_num)
  linarith

private lemma abs_measureReal_sub_le_half_tvDist (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set X} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  have hdir : ∀ (μ' ν' : Measure X) [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'],
      μ'.real B - ν'.real B ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ' ν' := by
    intro μ' ν' _ _
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ' ν' :=
      mul_nonneg (by norm_num) tvDist_nonneg
    have hc : etvDist μ' ν' ≤
        2 * ENNReal.ofReal ((1 / 2 : ℝ) * MeasureTheory.tvDist μ' ν') := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
      norm_num
      rw [ofReal_tvDist]
    have hle := (etvDist_le_two_mul_iff (by simp)).mp hc B hB
    have htop : ν' B + ENNReal.ofReal ((1 / 2 : ℝ) * MeasureTheory.tvDist μ' ν') ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top ν' B, ENNReal.ofReal_ne_top⟩
    have hreal := ENNReal.toReal_mono htop hle
    rw [ENNReal.toReal_add (measure_ne_top ν' B) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hnonneg] at hreal
    simpa [measureReal_def] using sub_le_iff_le_add'.mpr hreal
  refine abs_le.mpr ⟨?_, hdir μ ν⟩
  rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add']
  exact (hdir ν μ).trans_eq (by rw [tvDist_comm])

private lemma half_tvDist_eq_iSup_abs_measureReal_sub (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν =
      ⨆ (B : Set X) (_ : MeasurableSet B), |μ.real B - ν.real B| := by
  have hbdd : BddAbove
      (Set.range fun B : Set X ↦ ⨆ (_ : MeasurableSet B), |μ.real B - ν.real B|) := by
    refine ⟨(1 / 2 : ℝ) * MeasureTheory.tvDist μ ν, ?_⟩
    rintro _ ⟨B, rfl⟩
    by_cases hB : MeasurableSet B
    · simpa [ciSup_pos hB] using abs_measureReal_sub_le_half_tvDist μ ν hB
    · simp [hB]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
    have htv := hs.tvDist_eq
    have hμc : μ.real sᶜ = 1 - μ.real s := by
      rw [measureReal_compl hs.measurableSet]
      simp
    have hνc : ν.real sᶜ = 1 - ν.real s := by
      rw [measureReal_compl hs.measurableSet]
      simp
    have hhalf : (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν = ν.real s - μ.real s := by
      rw [htv, hμc, hνc]
      ring
    have hle_abs : (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν ≤ |μ.real s - ν.real s| := by
      rw [hhalf, abs_sub_comm]
      exact le_abs_self _
    exact hle_abs.trans ((ciSup_pos hs.measurableSet).symm.le.trans (le_ciSup hbdd s))
  · refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · simpa [ciSup_pos hB] using abs_measureReal_sub_le_half_tvDist μ ν hB
    · simp [hB]

private lemma measurable_probabilityMeasure_real (S : Set X) (hS : MeasurableSet S) :
    Measurable (fun P : ProbabilityMeasure X ↦ (P : Measure X).real S) :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe hS).comp measurable_subtypeVal)

section CountablyGenerated

variable [CountablyGenerated X]

private lemma nonempty_probabilityMeasureCodeIndex :
    Nonempty (TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X) :=
  ⟨⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩⟩

private lemma bddAbove_abs_measureReal_sub (P Q : ProbabilityMeasure X) :
    BddAbove
      (Set.range fun C : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X ↦
        |(P : Measure X).real C.val - (Q : Measure X).real C.val|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨C, rfl⟩
  have hC := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex C
  exact (abs_measureReal_sub_le_half_tvDist (P : Measure X) (Q : Measure X) hC).trans
    (half_tvDist_le_one (P : Measure X) (Q : Measure X))

private lemma exists_codeIndex_symmDiff_lt (P Q : ProbabilityMeasure X) {B : Set X}
    (hB : MeasurableSet B) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
      ((P : Measure X) + (Q : Measure X)) (symmDiff C.val B) < ε := by
  let μ : Measure X := (P : Measure X) + (Q : Measure X)
  have _ : IsFiniteMeasure μ := inferInstance
  have h'C : ∃ D : Set (Set X), D.Countable ∧
      D ⊆ generateSetAlgebra (countableGeneratingSet X) ∧ μ ((⋃₀ D)ᶜ) = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr isSetAlgebra_generateSetAlgebra.univ_mem, by simp⟩
  have hgen : ‹MeasurableSpace X› =
      generateFrom (generateSetAlgebra (countableGeneratingSet X)) :=
    (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
  obtain ⟨t, ht, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ) isSetAlgebra_generateSetAlgebra.isSetRing h'C hgen hB hε
  exact ⟨⟨t, ht⟩, hlt⟩

/-- On a countably generated measurable space, normalized total variation distance between two
probability measures equals the countable supremum over the canonical generating set algebra
`TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X`. -/
theorem half_tvDist_eq_iSup_probabilityMeasureCodeIndex (P Q : ProbabilityMeasure X) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist (P : Measure X) (Q : Measure X) =
      ⨆ C : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
        |(P : Measure X).real C.val - (Q : Measure X).real C.val| := by
  have hne := nonempty_probabilityMeasureCodeIndex (X := X)
  have hbdd := bddAbove_abs_measureReal_sub P Q
  apply le_antisymm
  · rw [half_tvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · simp only [ciSup_pos hB]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨C, hlt⟩ := exists_codeIndex_symmDiff_lt P Q hB (ENNReal.ofReal_pos.mpr hδ)
      have hC := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex C
      have hP_diff : |(P : Measure X).real B - (P : Measure X).real C.val| ≤
          (P : Measure X).real (symmDiff B C.val) :=
        abs_measureReal_sub_le_measureReal_symmDiff hB.nullMeasurableSet hC.nullMeasurableSet
      have hQ_diff : |(Q : Measure X).real C.val - (Q : Measure X).real B| ≤
          (Q : Measure X).real (symmDiff C.val B) :=
        abs_measureReal_sub_le_measureReal_symmDiff hC.nullMeasurableSet hB.nullMeasurableSet
      have hsum_diff : (P : Measure X).real (symmDiff C.val B) +
          (Q : Measure X).real (symmDiff C.val B) < δ := by
        have hsum_eq : (P : Measure X).real (symmDiff C.val B) +
            (Q : Measure X).real (symmDiff C.val B) =
            ((P : Measure X) + (Q : Measure X)).real (symmDiff C.val B) := by
          rw [Measure.real, Measure.real, Measure.real, add_apply,
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        rw [hsum_eq]
        exact ENNReal.toReal_lt_of_lt_ofReal hlt
      have hPQ_tri : |(P : Measure X).real B - (Q : Measure X).real B| ≤
          |(P : Measure X).real C.val - (Q : Measure X).real C.val| +
            ((P : Measure X).real (symmDiff C.val B) +
              (Q : Measure X).real (symmDiff C.val B)) := by
        have hBC : symmDiff B C.val = symmDiff C.val B := symmDiff_comm B C.val
        rw [hBC] at hP_diff
        have h1 : |(P : Measure X).real B - (Q : Measure X).real B| ≤
            |(P : Measure X).real B - (P : Measure X).real C.val| +
              |(P : Measure X).real C.val - (Q : Measure X).real C.val| +
              |(Q : Measure X).real C.val - (Q : Measure X).real B| := by
          calc
            |(P : Measure X).real B - (Q : Measure X).real B|
                = |((P : Measure X).real B - (P : Measure X).real C.val) +
                    ((P : Measure X).real C.val - (Q : Measure X).real C.val) +
                    ((Q : Measure X).real C.val - (Q : Measure X).real B)| := by ring_nf
            _ ≤ |((P : Measure X).real B - (P : Measure X).real C.val) +
                  ((P : Measure X).real C.val - (Q : Measure X).real C.val)| +
                  |(Q : Measure X).real C.val - (Q : Measure X).real B| := abs_add_le _ _
            _ ≤ |(P : Measure X).real B - (P : Measure X).real C.val| +
                  |(P : Measure X).real C.val - (Q : Measure X).real C.val| +
                  |(Q : Measure X).real C.val - (Q : Measure X).real B| := by
                gcongr; exact abs_add_le _ _
        linarith
      have hle_sup := le_ciSup hbdd C
      linarith
    · simp only [ciSup_neg hB, Real.sSup_empty]
      exact le_ciSup_of_le hbdd hne.some (abs_nonneg _)
  · refine ciSup_le fun C ↦ ?_
    exact abs_measureReal_sub_le_half_tvDist (P : Measure X) (Q : Measure X)
      (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex C)

/-- On a countably generated measurable space, total variation distance `MeasureTheory.tvDist` is
jointly measurable on `ProbabilityMeasure X × ProbabilityMeasure X`. -/
theorem measurable_tvDist :
    Measurable (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      MeasureTheory.tvDist (p.1 : Measure X) (p.2 : Measure X)) := by
  have _ := nonempty_probabilityMeasureCodeIndex (X := X)
  have h_sup : Measurable (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      ⨆ C : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
        |(p.1 : Measure X).real C.val - (p.2 : Measure X).real C.val|) := by
    refine measurable_of_Ioi fun c ↦ ?_
    have hpre : (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
          ⨆ C : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
            |(p.1 : Measure X).real C.val - (p.2 : Measure X).real C.val|) ⁻¹' Ioi c =
        ⋃ C : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
          {p : ProbabilityMeasure X × ProbabilityMeasure X |
            c < |(p.1 : Measure X).real C.val - (p.2 : Measure X).real C.val|} := by
      ext p
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
      exact lt_ciSup_iff (bddAbove_abs_measureReal_sub p.1 p.2)
    rw [hpre]
    refine MeasurableSet.iUnion fun C ↦ ?_
    have hC := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex C
    have hm : Measurable (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
        |(p.1 : Measure X).real C.val - (p.2 : Measure X).real C.val|) :=
      continuous_abs.measurable.comp
        (((measurable_probabilityMeasure_real C.val hC).comp measurable_fst).sub
          ((measurable_probabilityMeasure_real C.val hC).comp measurable_snd))
    exact measurableSet_lt measurable_const hm
  have h_eq : (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
        MeasureTheory.tvDist (p.1 : Measure X) (p.2 : Measure X)) =
      fun p ↦ 2 * ⨆ C : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
        |(p.1 : Measure X).real C.val - (p.2 : Measure X).real C.val| := by
    ext p
    rw [← half_tvDist_eq_iSup_probabilityMeasureCodeIndex p.1 p.2]
    ring
  rw [h_eq]
  exact h_sup.const_mul 2

/-- Left-argument measurability of `MeasureTheory.tvDist` into `ProbabilityMeasure X`. -/
theorem measurable_tvDist_left (Q : ProbabilityMeasure X) :
    Measurable (fun P : ProbabilityMeasure X ↦
      MeasureTheory.tvDist (P : Measure X) (Q : Measure X)) :=
  measurable_tvDist.comp (measurable_id.prodMk measurable_const)

/-- Right-argument measurability of `MeasureTheory.tvDist` into `ProbabilityMeasure X`. -/
theorem measurable_tvDist_right (P : ProbabilityMeasure X) :
    Measurable (fun Q : ProbabilityMeasure X ↦
      MeasureTheory.tvDist (P : Measure X) (Q : Measure X)) :=
  measurable_tvDist.comp (measurable_const.prodMk measurable_id)

end CountablyGenerated

end TvCoding

/-! ### 2. Measurable approximate Yatracos test sets -/

private def codeEnum (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    ℕ → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X :=
  have _ := nonempty_probabilityMeasureCodeIndex (X := X)
  Classical.choose
    (exists_surjective_nat (TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X))

section ApproxYatracos

variable {X : Type*} [MeasurableSpace X] [CountablyGenerated X]

private lemma codeEnum_surjective : Function.Surjective (codeEnum X) :=
  have _ := nonempty_probabilityMeasureCodeIndex (X := X)
  Classical.choose_spec
    (exists_surjective_nat (TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X))

private lemma exists_codeEnum_half_tvDist_sub_le (P Q : ProbabilityMeasure X) {τ : ℝ}
    (hτ : 0 < τ) :
    ∃ k : ℕ, (1 / 2 : ℝ) * MeasureTheory.tvDist (P : Measure X) (Q : Measure X) - τ ≤
      |(P : Measure X).real (codeEnum X k).val - (Q : Measure X).real (codeEnum X k).val| := by
  have _ := nonempty_probabilityMeasureCodeIndex (X := X)
  have hlt : (1 / 2 : ℝ) * MeasureTheory.tvDist (P : Measure X) (Q : Measure X) - τ <
      ⨆ C : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
        |(P : Measure X).real C.val - (Q : Measure X).real C.val| := by
    rw [← half_tvDist_eq_iSup_probabilityMeasureCodeIndex]
    linarith
  obtain ⟨C, hC⟩ := exists_lt_of_lt_ciSup hlt
  obtain ⟨k, rfl⟩ := codeEnum_surjective C
  exact ⟨k, hC.le⟩

/-- Jointly measurable selector returning an element of `ProbabilityMeasureCodeIndex X` whose
mass difference between `P` and `Q` approximates `(1 / 2 : ℝ) * MeasureTheory.tvDist P Q` within
additive error `τ > 0` (defaulting to the empty set when `τ ≤ 0`). -/
def approxYatracosCode (τ : ℝ) (P Q : ProbabilityMeasure X) :
    TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X :=
  let _ := Classical.propDecidable
  if hτ : 0 < τ then
    codeEnum X (Nat.find (exists_codeEnum_half_tvDist_sub_le P Q hτ))
  else
    ⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩

/-- Normal form of `ProbabilityTheory.approxYatracosCode` when `τ ≤ 0`. -/
@[simp]
theorem approxYatracosCode_nonpos {τ : ℝ} (hτ : τ ≤ 0) (P Q : ProbabilityMeasure X) :
    approxYatracosCode τ P Q = ⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩ := by
  unfold approxYatracosCode
  simp [not_lt.mpr hτ]

/-- Approximation guarantee for `ProbabilityTheory.approxYatracosCode` when `0 < τ`. -/
theorem half_tvDist_le_abs_approxYatracosCode_add {τ : ℝ} (hτ : 0 < τ)
    (P Q : ProbabilityMeasure X) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist (P : Measure X) (Q : Measure X) ≤
      |(P : Measure X).real (approxYatracosCode τ P Q).val -
        (Q : Measure X).real (approxYatracosCode τ P Q).val| + τ := by
  classical
  have hdef : approxYatracosCode τ P Q =
      codeEnum X (Nat.find (exists_codeEnum_half_tvDist_sub_le P Q hτ)) := by
    unfold approxYatracosCode
    simp [hτ]
  rw [hdef]
  have hspec := Nat.find_spec (exists_codeEnum_half_tvDist_sub_le P Q hτ)
  linarith

private lemma measurableSet_codeIndex_witness (k : ℕ) (τ : ℝ) :
    MeasurableSet {p : ProbabilityMeasure X × ProbabilityMeasure X |
      (1 / 2 : ℝ) * MeasureTheory.tvDist (p.1 : Measure X) (p.2 : Measure X) - τ ≤
        |(p.1 : Measure X).real (codeEnum X k).val -
          (p.2 : Measure X).real (codeEnum X k).val|} := by
  have hk := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex (codeEnum X k)
  have hm_lhs : Measurable (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      (1 / 2 : ℝ) * MeasureTheory.tvDist (p.1 : Measure X) (p.2 : Measure X) - τ) :=
    (measurable_tvDist.const_mul (1 / 2 : ℝ)).sub_const τ
  have hm_rhs : Measurable (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      |(p.1 : Measure X).real (codeEnum X k).val -
        (p.2 : Measure X).real (codeEnum X k).val|) :=
    continuous_abs.measurable.comp
      (((measurable_probabilityMeasure_real _ hk).comp measurable_fst).sub
        ((measurable_probabilityMeasure_real _ hk).comp measurable_snd))
  exact measurableSet_le hm_lhs hm_rhs

/-- Each fiber `{p | approxYatracosCode τ p.1 p.2 = c}` is measurable in the product Giry
σ-algebra on `ProbabilityMeasure X × ProbabilityMeasure X`. -/
theorem measurableSet_approxYatracosCode_eq (τ : ℝ)
    (c : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X) :
    MeasurableSet {p : ProbabilityMeasure X × ProbabilityMeasure X |
      approxYatracosCode τ p.1 p.2 = c} := by
  classical
  by_cases hτ : 0 < τ
  · have h_eq : {p : ProbabilityMeasure X × ProbabilityMeasure X |
        approxYatracosCode τ p.1 p.2 = c} =
        ⋃ k : ℕ, ⋃ (_ : codeEnum X k = c),
          {p : ProbabilityMeasure X × ProbabilityMeasure X |
            Nat.find (exists_codeEnum_half_tvDist_sub_le p.1 p.2 hτ) = k} := by
      ext p
      have hdef : approxYatracosCode τ p.1 p.2 =
          codeEnum X (Nat.find (exists_codeEnum_half_tvDist_sub_le p.1 p.2 hτ)) := by
        unfold approxYatracosCode
        simp [hτ]
      simp only [mem_ofPred_eq, hdef, mem_iUnion, exists_prop]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨k, hk, hfind⟩ ↦ hfind ▸ hk⟩
    rw [h_eq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ ?_
    have hfind : {p : ProbabilityMeasure X × ProbabilityMeasure X |
        Nat.find (exists_codeEnum_half_tvDist_sub_le p.1 p.2 hτ) = k} =
        {p | (1 / 2 : ℝ) * MeasureTheory.tvDist (p.1 : Measure X) (p.2 : Measure X) - τ ≤
          |(p.1 : Measure X).real (codeEnum X k).val -
            (p.2 : Measure X).real (codeEnum X k).val|} \
          ⋃ j : ℕ, ⋃ (_ : j < k),
            {p | (1 / 2 : ℝ) * MeasureTheory.tvDist (p.1 : Measure X) (p.2 : Measure X) - τ ≤
              |(p.1 : Measure X).real (codeEnum X j).val -
                (p.2 : Measure X).real (codeEnum X j).val|} := by
      ext p
      simp only [mem_ofPred_eq, mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]
      rw [Nat.find_eq_iff]
    rw [hfind]
    exact (measurableSet_codeIndex_witness k τ).diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_codeIndex_witness j τ)
  · have h_le : τ ≤ 0 := not_lt.mp hτ
    simp only [approxYatracosCode_nonpos h_le]
    by_cases hc : ⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩ = c <;> simp [hc]

end ApproxYatracos

/-! ### 3. Empirical event frequencies and uniform finite-family Hoeffding concentration -/

section EmpiricalSetFreq

variable {X : Type*}

/-- Empirical frequency of a set `B : Set X` on a finite sample `S : Fin n → X` (`0` when
`n = 0`). -/
def sampleEventFreq (B : Set X) {n : ℕ} (S : Fin n → X) : ℝ :=
  let _ := Classical.propDecidable
  (n : ℝ)⁻¹ * ∑ r : Fin n, if S r ∈ B then (1 : ℝ) else 0

/-- Definitional formula for `ProbabilityTheory.sampleEventFreq`. -/
theorem sampleEventFreq_def (B : Set X) {n : ℕ} (S : Fin n → X) :
    sampleEventFreq B S =
      let _ := Classical.propDecidable
      (n : ℝ)⁻¹ * ∑ r : Fin n, if S r ∈ B then (1 : ℝ) else 0 := by
  unfold sampleEventFreq
  rfl

/-- Empirical set frequency vanishes on empty samples (`n = 0`). -/
@[simp]
theorem sampleEventFreq_zero (B : Set X) (S : Fin 0 → X) :
    sampleEventFreq B S = 0 := by
  simp [sampleEventFreq_def]

/-- Empirical set frequency is always nonnegative. -/
theorem sampleEventFreq_nonneg (B : Set X) {n : ℕ} (S : Fin n → X) :
    0 ≤ sampleEventFreq B S := by
  classical
  rw [sampleEventFreq_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Empirical set frequency is bounded above by `1`. -/
theorem sampleEventFreq_le_one (B : Set X) {n : ℕ} (S : Fin n → X) :
    sampleEventFreq B S ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sampleEventFreq_def, inv_mul_le_iff₀ (Nat.cast_pos.mpr hn), mul_one]
    exact (Finset.sum_le_sum fun r _ ↦
      (by split_ifs <;> norm_num : (if S r ∈ B then (1 : ℝ) else 0) ≤ 1)).trans_eq (by simp)

/-- For any measurable set `B : Set X`, `sampleEventFreq B` is measurable on `Fin n → X`. -/
theorem measurable_sampleEventFreq [MeasurableSpace X] {B : Set X} (hB : MeasurableSet B)
    (n : ℕ) :
    Measurable (fun S : Fin n → X ↦ sampleEventFreq B S) := by
  classical
  simp_rw [sampleEventFreq_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
  have heq : (fun S : Fin n → X ↦ if S r ∈ B then (1 : ℝ) else 0) =
      (B.indicator (fun _ ↦ (1 : ℝ))) ∘ (fun S ↦ S r) := by
    ext S; by_cases h : S r ∈ B <;> simp [h]
  rw [heq]
  exact (measurable_const.indicator hB).comp (measurable_pi_apply r)

/-- Uniform two-sided Hoeffding concentration over an arbitrary nonempty finite family of
measurable events `B : Y → Set X` under `n > 0` i.i.d. draws from `p : ProbabilityMeasure X`. -/
theorem uniform_hoeffding_set_confidence [MeasurableSpace X] {Y : Type*} [Fintype Y]
    [Nonempty Y] {n : ℕ} (hn : 0 < n) (p : ProbabilityMeasure X) {B : Y → Set X}
    (hB : ∀ y, MeasurableSet (B y)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ (p : Measure X)).real
      {S : Fin n → X | ∀ y : Y, |sampleEventFreq (B y) S - (p : Measure X).real (B y)| ≤
        Real.sqrt (Real.log (2 * (Fintype.card Y : ℝ) / δ) / (2 * (n : ℝ)))} := by
  classical
  have _ : NeZero n := ⟨hn.ne'⟩
  let μ : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ (p : Measure X)
  let f : Y → X → ℝ := fun y x ↦ if x ∈ B y then (1 : ℝ) else 0
  have hf_meas : ∀ y, Measurable (f y) := fun y ↦ by
    have heq : f y = (B y).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases h : x ∈ B y <;> simp [f, h]
    rw [heq]
    exact measurable_const.indicator (hB y)
  have hf_mem : ∀ y x, f y x ∈ Set.Icc (0 : ℝ) 1 := fun y x ↦ by
    dsimp [f]; split_ifs <;> norm_num
  have h_indep : iIndepFun (fun k (S : Fin n → X) ↦ S k) μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have h_ident : ∀ k : Fin n, IdentDistrib (fun S : Fin n → X ↦ S k)
      (fun S : Fin n → X ↦ S 0) μ μ := fun k ↦
    HasLaw.identDistrib
      ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
      ⟨(measurable_pi_apply 0).aemeasurable, (measurePreserving_eval _ 0).map_eq⟩
  have hhoeff := uniform_hoeffding_confidence (N := n) (μ := μ) h_indep h_ident hf_meas hf_mem
    hδ0 hδ1
  have hmean : ∀ y : Y,
      (∫ S' : Fin n → X, f y (S' 0) ∂μ) = (p : Measure X).real (B y) := fun y ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ (p : Measure X)) (0 : Fin n)
    have hint : ∫ S' : Fin n → X, f y (S' 0) ∂μ = ∫ x : X, f y x ∂(p : Measure X) := by
      change ∫ S' : Fin n → X, f y (Function.eval 0 S') ∂μ = ∫ x : X, f y x ∂(p : Measure X)
      rw [← integral_map (measurable_pi_apply 0).aemeasurable (hf_meas y).aestronglyMeasurable,
        hmp.map_eq]
    rw [hint]
    have heq : f y = (B y).indicator (1 : X → ℝ) := by
      ext x; by_cases h : x ∈ B y <;> simp [f, h]
    rw [heq, integral_indicator_one (hB y)]
  have havg : ∀ (y : Y) (S : Fin n → X),
      (n : ℝ)⁻¹ * ∑ k : Fin n, f y (S k) = sampleEventFreq (B y) S := fun y S ↦ by
    simp only [sampleEventFreq_def, f]
  refine hhoeff.trans (measureReal_mono fun S hS y ↦ ?_)
  simpa only [Set.mem_ofPred_eq, havg y S, hmean y, one_mul] using hS y

end EmpiricalSetFreq

/-! ### 4. Proper 3-robust Yatracos selection -/

section YatracosSelector

variable {X : Type*} [MeasurableSpace X] [CountablyGenerated X]

/-- Pairwise approximate Yatracos test matrix indexed by `Fin m × Fin m`. -/
def yatracosMatrix {m : ℕ} (τ : ℝ) (H : Fin m → ProbabilityMeasure X)
    (jk : Fin m × Fin m) : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X :=
  approxYatracosCode τ (H jk.1) (H jk.2)

/-- Unfolding formula for `ProbabilityTheory.yatracosMatrix`. -/
theorem yatracosMatrix_def {m : ℕ} (τ : ℝ) (H : Fin m → ProbabilityMeasure X)
    (jk : Fin m × Fin m) :
    yatracosMatrix τ H jk = approxYatracosCode τ (H jk.1) (H jk.2) := by
  unfold yatracosMatrix
  rfl

/-- Each fiber `{H | yatracosMatrix τ H = M}` is measurable on `Fin m → ProbabilityMeasure X`. -/
theorem measurableSet_yatracosMatrix_eq {m : ℕ} (τ : ℝ)
    (M : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X) :
    MeasurableSet {H : Fin m → ProbabilityMeasure X | yatracosMatrix τ H = M} := by
  have h_eq : {H : Fin m → ProbabilityMeasure X | yatracosMatrix τ H = M} =
      ⋂ jk : Fin m × Fin m,
        (fun H : Fin m → ProbabilityMeasure X ↦ (H jk.1, H jk.2)) ⁻¹'
          {p : ProbabilityMeasure X × ProbabilityMeasure X |
            approxYatracosCode τ p.1 p.2 = M jk} := by
    ext H
    simp [yatracosMatrix_def, funext_iff]
  rw [h_eq]
  refine MeasurableSet.iInter fun jk ↦ ?_
  have hm : Measurable (fun H : Fin m → ProbabilityMeasure X ↦ (H jk.1, H jk.2)) :=
    (measurable_pi_apply jk.1).prodMk (measurable_pi_apply jk.2)
  exact hm (measurableSet_approxYatracosCode_eq τ (M jk))

/-- Empirical discrepancy score of candidate `i : Fin m` against a fixed witness matrix `B` and
event evaluation map `f`. -/
def yatracosScoreWith {m : ℕ} [NeZero m]
    (B : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X)
    (H : Fin m → ProbabilityMeasure X)
    (f : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ) (i : Fin m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun jk : Fin m × Fin m ↦
    |(H i : Measure X).real (B jk).val - f (B jk)|

/-- Definitional formula for `ProbabilityTheory.yatracosScoreWith`. -/
theorem yatracosScoreWith_def {m : ℕ} [NeZero m]
    (B : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X)
    (H : Fin m → ProbabilityMeasure X)
    (f : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ) (i : Fin m) :
    yatracosScoreWith B H f i =
      Finset.univ.sup' Finset.univ_nonempty fun jk : Fin m × Fin m ↦
        |(H i : Measure X).real (B jk).val - f (B jk)| := by
  unfold yatracosScoreWith
  rfl

/-- Every pairwise discrepancy term is bounded by `yatracosScoreWith`. -/
theorem le_yatracosScoreWith {m : ℕ} [NeZero m]
    (B : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X)
    (H : Fin m → ProbabilityMeasure X)
    (f : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ) (i j k : Fin m) :
    |(H i : Measure X).real (B (j, k)).val - f (B (j, k))| ≤ yatracosScoreWith B H f i := by
  rw [yatracosScoreWith_def]
  exact Finset.le_sup' (fun jk : Fin m × Fin m ↦ |(H i : Measure X).real (B jk).val - f (B jk)|)
    (Finset.mem_univ (j, k))

/-- Uniform bound on `yatracosScoreWith` from a pointwise bound across all `j, k : Fin m`. -/
theorem yatracosScoreWith_le {m : ℕ} [NeZero m]
    (B : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X)
    (H : Fin m → ProbabilityMeasure X)
    (f : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ) {i : Fin m} {b : ℝ}
    (hb : ∀ j k : Fin m, |(H i : Measure X).real (B (j, k)).val - f (B (j, k))| ≤ b) :
    yatracosScoreWith B H f i ≤ b := by
  rw [yatracosScoreWith_def]
  exact Finset.sup'_le _ _ fun jk _ ↦ hb jk.1 jk.2

private lemma exists_min_yatracosScoreWith {m : ℕ} [NeZero m]
    (B : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X)
    (H : Fin m → ProbabilityMeasure X)
    (f : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ) :
    ∃ r : ℕ, ∃ h : r < m, ∀ j : Fin m,
      yatracosScoreWith B H f ⟨r, h⟩ ≤ yatracosScoreWith B H f j := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (yatracosScoreWith B H f)
    Finset.univ_nonempty
  exact ⟨i.val, i.isLt, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Deterministic tie-broken minimizer index of `yatracosScoreWith` over `Fin m`. -/
def yatracosSelectorWith {m : ℕ} [NeZero m]
    (B : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X)
    (H : Fin m → ProbabilityMeasure X)
    (f : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ) : Fin m :=
  let _ := Classical.propDecidable
  let r := Nat.find (exists_min_yatracosScoreWith B H f)
  ⟨r, (Nat.find_spec (exists_min_yatracosScoreWith B H f)).1⟩

/-- Tie-broken minimality characterization of `ProbabilityTheory.yatracosSelectorWith`. -/
theorem yatracosSelectorWith_eq_iff {m : ℕ} [NeZero m]
    (B : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X)
    (H : Fin m → ProbabilityMeasure X)
    (f : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ) (i₀ : Fin m) :
    yatracosSelectorWith B H f = i₀ ↔
      (∀ j : Fin m, yatracosScoreWith B H f i₀ ≤ yatracosScoreWith B H f j) ∧
        ∀ k : Fin m, k.val < i₀.val → yatracosScoreWith B H f i₀ < yatracosScoreWith B H f k := by
  classical
  have hval : (yatracosSelectorWith B H f).val =
      Nat.find (exists_min_yatracosScoreWith B H f) := by
    unfold yatracosSelectorWith
    dsimp only; convert rfl
  rw [Fin.ext_iff, hval, Nat.find_eq_iff]
  constructor
  · rintro ⟨⟨_, hle⟩, hlt⟩
    refine ⟨hle, fun k hk ↦ ?_⟩
    by_contra! hle_k
    exact hlt k.val hk ⟨k.isLt, fun j ↦ hle_k.trans (hle j)⟩
  · rintro ⟨hle, hlt⟩
    refine ⟨⟨i₀.isLt, hle⟩, fun r hr ⟨hr_lt, hmin⟩ ↦ ?_⟩
    exact absurd (hmin i₀) (not_le.mpr (hlt ⟨r, hr_lt⟩ hr))

/-- Minimality of `yatracosSelectorWith` against every candidate index `j : Fin m`. -/
theorem yatracosScoreWith_yatracosSelectorWith_le {m : ℕ} [NeZero m]
    (B : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X)
    (H : Fin m → ProbabilityMeasure X)
    (f : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ) (j : Fin m) :
    yatracosScoreWith B H f (yatracosSelectorWith B H f) ≤ yatracosScoreWith B H f j := by
  exact ((yatracosSelectorWith_eq_iff B H f _).mp rfl).1 j

/-- Core deterministic 3-robustness guarantee for `yatracosSelectorWith`: if `B (j, k)`
approximates `(1 / 2 : ℝ) * MeasureTheory.tvDist (H j) (H k)` within `τ₁` and `f (B (j, k))`
approximates `q.real` within `τ₂`, then `H (yatracosSelectorWith B H f)` is at most
`3 * ((1 / 2 : ℝ) * MeasureTheory.tvDist (H iStar) q) + 2 * τ₂ + τ₁` far from `q`. -/
theorem half_tvDist_yatracosSelectorWith_le {m : ℕ} [NeZero m]
    (B : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X)
    (H : Fin m → ProbabilityMeasure X)
    (f : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X → ℝ)
    (q : ProbabilityMeasure X) {τ₁ τ₂ : ℝ}
    (hB : ∀ j k : Fin m,
      (1 / 2 : ℝ) * MeasureTheory.tvDist (H j : Measure X) (H k : Measure X) ≤
        |(H j : Measure X).real (B (j, k)).val - (H k : Measure X).real (B (j, k)).val| + τ₁)
    (hf : ∀ j k : Fin m, |(q : Measure X).real (B (j, k)).val - f (B (j, k))| ≤ τ₂)
    (iStar : Fin m) :
    (1 / 2 : ℝ) *
        MeasureTheory.tvDist (H (yatracosSelectorWith B H f) : Measure X) (q : Measure X) ≤
      3 * ((1 / 2 : ℝ) * MeasureTheory.tvDist (H iStar : Measure X) (q : Measure X)) +
        2 * τ₂ + τ₁ := by
  let iHat := yatracosSelectorWith B H f
  have htri :
      (1 / 2 : ℝ) * MeasureTheory.tvDist (H iHat : Measure X) (q : Measure X) ≤
        (1 / 2 : ℝ) * MeasureTheory.tvDist (H iHat : Measure X) (H iStar : Measure X) +
          (1 / 2 : ℝ) * MeasureTheory.tvDist (H iStar : Measure X) (q : Measure X) := by
    have h := tvDist_triangle (H iHat : Measure X) (H iStar : Measure X) (q : Measure X)
    linarith
  have hB_pair := hB iHat iStar
  have hscore_min : yatracosScoreWith B H f iHat ≤ yatracosScoreWith B H f iStar :=
    yatracosScoreWith_yatracosSelectorWith_le B H f iStar
  have hscore_star : yatracosScoreWith B H f iStar ≤
      (1 / 2 : ℝ) * MeasureTheory.tvDist (H iStar : Measure X) (q : Measure X) + τ₂ := by
    refine yatracosScoreWith_le B H f fun j k ↦ ?_
    have hC := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex (B (j, k))
    have hHq := abs_measureReal_sub_le_half_tvDist (H iStar : Measure X) (q : Measure X) hC
    have hqf := hf j k
    have hsplit : (H iStar : Measure X).real (B (j, k)).val - f (B (j, k)) =
        ((H iStar : Measure X).real (B (j, k)).val - (q : Measure X).real (B (j, k)).val) +
          ((q : Measure X).real (B (j, k)).val - f (B (j, k))) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hHq hqf)
  have hpair_abs :
      |(H iHat : Measure X).real (B (iHat, iStar)).val -
          (H iStar : Measure X).real (B (iHat, iStar)).val| ≤
        yatracosScoreWith B H f iHat + yatracosScoreWith B H f iStar := by
    have h1 := le_yatracosScoreWith B H f iHat iHat iStar
    have h2 := le_yatracosScoreWith B H f iStar iHat iStar
    have hsplit : (H iHat : Measure X).real (B (iHat, iStar)).val -
          (H iStar : Measure X).real (B (iHat, iStar)).val =
        ((H iHat : Measure X).real (B (iHat, iStar)).val - f (B (iHat, iStar))) -
          ((H iStar : Measure X).real (B (iHat, iStar)).val - f (B (iHat, iStar))) := by
      ring
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  linarith

/-- Empirical Yatracos selector index on finite hypothesis family `H : Fin m → ProbabilityMeasure X`
and sample `S : Fin n → X`. -/
def yatracosSelector {m n : ℕ} [NeZero m] (τ : ℝ) (H : Fin m → ProbabilityMeasure X)
    (S : Fin n → X) : Fin m :=
  yatracosSelectorWith (yatracosMatrix τ H) H fun c ↦ sampleEventFreq c.val S

/-- Definitional formula for `ProbabilityTheory.yatracosSelector`. -/
theorem yatracosSelector_def {m n : ℕ} [NeZero m] (τ : ℝ) (H : Fin m → ProbabilityMeasure X)
    (S : Fin n → X) :
    yatracosSelector τ H S =
      yatracosSelectorWith (yatracosMatrix τ H) H fun c ↦ sampleEventFreq c.val S := by
  unfold yatracosSelector
  rfl

/-- Proper Yatracos hypothesis selection rule returning a candidate distribution from `H`. -/
def yatracosSelection {m n : ℕ} [NeZero m] (τ : ℝ) (H : Fin m → ProbabilityMeasure X)
    (S : Fin n → X) : ProbabilityMeasure X :=
  H (yatracosSelector τ H S)

/-- Definitional formula for `ProbabilityTheory.yatracosSelection`. -/
theorem yatracosSelection_def {m n : ℕ} [NeZero m] (τ : ℝ) (H : Fin m → ProbabilityMeasure X)
    (S : Fin n → X) :
    yatracosSelection τ H S = H (yatracosSelector τ H S) := by
  unfold yatracosSelection
  rfl

/-- Deterministic 3-robustness guarantee for `yatracosSelection` whenever empirical frequencies on
the pairwise Yatracos matrix approximate `q` within `τ₂`. -/
theorem half_tvDist_yatracosSelection_le_of_forall {m n : ℕ} [NeZero m] {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁)
    (H : Fin m → ProbabilityMeasure X) (S : Fin n → X) (q : ProbabilityMeasure X)
    (hf : ∀ j k : Fin m,
      |sampleEventFreq (yatracosMatrix τ₁ H (j, k)).val S -
        (q : Measure X).real (yatracosMatrix τ₁ H (j, k)).val| ≤ τ₂)
    (iStar : Fin m) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist (yatracosSelection τ₁ H S : Measure X) (q : Measure X) ≤
      3 * ((1 / 2 : ℝ) * MeasureTheory.tvDist (H iStar : Measure X) (q : Measure X)) +
        2 * τ₂ + τ₁ := by
  rw [yatracosSelection_def, yatracosSelector_def]
  refine half_tvDist_yatracosSelectorWith_le (yatracosMatrix τ₁ H) H
    (fun c ↦ sampleEventFreq c.val S) q ?_ ?_ iStar
  · intro j k
    exact half_tvDist_le_abs_approxYatracosCode_add hτ₁ (H j) (H k)
  · intro j k
    rw [abs_sub_comm]
    exact hf j k

omit [CountablyGenerated X] in
private lemma measurable_finset_univ_sup' {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty) (f : ι → α → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun a ↦ Finset.univ.sup' hne (fun i ↦ f i a)) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hpre : (fun a ↦ Finset.univ.sup' hne (fun i ↦ f i a)) ⁻¹' Ioi c =
      ⋃ i : ι, {a | c < f i a} := by
    ext a
    simp [Finset.lt_sup'_iff]
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (hf i)

private lemma measurable_yatracosScoreWith {m n : ℕ} [NeZero m]
    (M : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X) (i : Fin m) :
    Measurable (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
      yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) i) := by
  rw [show (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
      yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) i) =
      fun p ↦ Finset.univ.sup' Finset.univ_nonempty (fun jk : Fin m × Fin m ↦
        |(p.1 i : Measure X).real (M jk).val - sampleEventFreq (M jk).val p.2|) by
    ext p; exact yatracosScoreWith_def M p.1 _ i]
  refine measurable_finset_univ_sup' Finset.univ_nonempty _ fun jk ↦ ?_
  have hM := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex (M jk)
  exact continuous_abs.measurable.comp
    (((measurable_probabilityMeasure_real _ hM).comp
      ((measurable_pi_apply i).comp measurable_fst)).sub
        ((measurable_sampleEventFreq hM n).comp measurable_snd))

private lemma measurableSet_yatracosSelectorWith_eq {m n : ℕ} [NeZero m]
    (M : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X) (i₀ : Fin m) :
    MeasurableSet {p : (Fin m → ProbabilityMeasure X) × (Fin n → X) |
      yatracosSelectorWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) = i₀} := by
  have hmin : ∀ r : Fin m, MeasurableSet
      {p : (Fin m → ProbabilityMeasure X) × (Fin n → X) | ∀ j : Fin m,
        yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) r ≤
          yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) j} := fun r ↦ by
    have heq : {p : (Fin m → ProbabilityMeasure X) × (Fin n → X) | ∀ j : Fin m,
        yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) r ≤
          yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) j} =
        ⋂ j : Fin m, {p | yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) r ≤
          yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) j} := by
      ext p; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_yatracosScoreWith M r) (measurable_yatracosScoreWith M j)
  have hlt_all : MeasurableSet {p : (Fin m → ProbabilityMeasure X) × (Fin n → X) |
      ∀ k : Fin m, k.val < i₀.val →
        yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) i₀ <
          yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) k} := by
    have heq : {p : (Fin m → ProbabilityMeasure X) × (Fin n → X) |
        ∀ k : Fin m, k.val < i₀.val →
          yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) i₀ <
            yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) k} =
        ⋂ k : Fin m, ⋂ (_ : k.val < i₀.val),
          {p | yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) i₀ <
            yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) k} := by
      ext p; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_yatracosScoreWith M i₀) (measurable_yatracosScoreWith M k)
  have h_eq : {p : (Fin m → ProbabilityMeasure X) × (Fin n → X) |
        yatracosSelectorWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) = i₀} =
      {p | ∀ j : Fin m, yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) i₀ ≤
          yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) j} ∩
        {p | ∀ k : Fin m, k.val < i₀.val →
          yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) i₀ <
            yatracosScoreWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) k} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff]
    exact yatracosSelectorWith_eq_iff M p.1 _ i₀
  rw [h_eq]
  exact (hmin i₀).inter hlt_all

/-- Each fiber `{(H, S) | yatracosSelector τ H S = i₀}` is measurable in the product
σ-algebra on `(Fin m → ProbabilityMeasure X) × (Fin n → X)`. -/
theorem measurableSet_yatracosSelector_eq {m n : ℕ} [NeZero m] (τ : ℝ) (i₀ : Fin m) :
    MeasurableSet {p : (Fin m → ProbabilityMeasure X) × (Fin n → X) |
      yatracosSelector τ p.1 p.2 = i₀} := by
  have _ : Countable (Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X) :=
    inferInstance
  have h_eq : {p : (Fin m → ProbabilityMeasure X) × (Fin n → X) |
        yatracosSelector τ p.1 p.2 = i₀} =
      ⋃ M : Fin m × Fin m → TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
        ((Prod.fst ⁻¹' {H | yatracosMatrix τ H = M}) ∩
          {p | yatracosSelectorWith M p.1 (fun c ↦ sampleEventFreq c.val p.2) = i₀}) := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, yatracosSelector_def]
    exact ⟨fun h ↦ ⟨yatracosMatrix τ p.1, rfl, h⟩, fun ⟨M, hM, h⟩ ↦ hM ▸ h⟩
  rw [h_eq]
  refine MeasurableSet.iUnion fun M ↦ ?_
  exact (measurable_fst (measurableSet_yatracosMatrix_eq τ M)).inter
    (measurableSet_yatracosSelectorWith_eq M i₀)

/-- Joint Giry measurability of `yatracosSelection τ` in `(H, S)`. -/
theorem measurable_yatracosSelection {m n : ℕ} [NeZero m] (τ : ℝ) :
    Measurable (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
      yatracosSelection τ p.1 p.2) := by
  have hF : Measurable (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
      (yatracosSelection τ p.1 p.2 : Measure X)) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    refine measurable_of_Ioi fun c ↦ ?_
    have hpre : (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
          (yatracosSelection τ p.1 p.2 : Measure X) A) ⁻¹' Ioi c =
        ⋃ i : Fin m,
          ({p | yatracosSelector τ p.1 p.2 = i} ∩ {p | c < (p.1 i : Measure X) A}) := by
      ext p
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
        yatracosSelection_def]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨i, hi, hlt⟩ ↦ hi ▸ hlt⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun i ↦ (measurableSet_yatracosSelector_eq τ i).inter ?_
    have hm : Measurable (fun p : (Fin m → ProbabilityMeasure X) × (Fin n → X) ↦
        (p.1 i : Measure X) A) :=
      (Measure.measurable_coe hA).comp
        (measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_fst))
    exact measurableSet_lt measurable_const hm
  exact hF.subtype_mk

/-- Sample complexity sufficient for `yatracosSelection` to succeed with `3 * min + ε` error
and confidence `1 - δ` on any family of size `m`. -/
def yatracosSampleComplexity (m : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (9 * (2 * Real.log (max 1 (m : ℝ)) + Real.log (2 / δ)) / (2 * ε ^ 2)))

/-- Definitional formula for `ProbabilityTheory.yatracosSampleComplexity`. -/
theorem yatracosSampleComplexity_def (m : ℕ) (ε δ : ℝ) :
    yatracosSampleComplexity m ε δ =
      max 1 (Nat.ceil (9 * (2 * Real.log (max 1 (m : ℝ)) + Real.log (2 / δ)) / (2 * ε ^ 2))) := by
  unfold yatracosSampleComplexity
  rfl

/-- `ProbabilityTheory.yatracosSampleComplexity` is always at least `1`. -/
theorem yatracosSampleComplexity_pos (m : ℕ) (ε δ : ℝ) :
    0 < yatracosSampleComplexity m ε δ :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- **Yatracos' 3-robust finite-class hypothesis selection guarantee.** For any nonempty finite
family `H : Fin m → ProbabilityMeasure X`, any distribution `p : ProbabilityMeasure X`, any
`ε > 0`, `0 < δ ≤ 1`, and sample size `n ≥ yatracosSampleComplexity m ε δ`, with probability at
least `1 - δ` over `S ~ p^n`,
`(1 / 2) * tvDist (yatracosSelection (ε / 3) H S) p ≤ 3 * ((1 / 2) * tvDist (H i) p) + ε`
holds simultaneously for all `i : Fin m`. -/
theorem yatracosSelection_tvDist_confidence {m n : ℕ} [NeZero m]
    (H : Fin m → ProbabilityMeasure X) (p : ProbabilityMeasure X) {ε δ : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn : yatracosSampleComplexity m ε δ ≤ n) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ (p : Measure X)).real
      {S : Fin n → X | ∀ i : Fin m,
        (1 / 2 : ℝ) *
            MeasureTheory.tvDist (yatracosSelection (ε / 3) H S : Measure X) (p : Measure X) ≤
          3 * ((1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure X) (p : Measure X)) + ε} := by
  have hn_pos : 0 < n := (yatracosSampleComplexity_pos m ε δ).trans_le hn
  let B : Fin m × Fin m → Set X := fun jk ↦ (yatracosMatrix (ε / 3) H jk).val
  have hB : ∀ jk, MeasurableSet (B jk) := fun jk ↦
    TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex _
  have hhoeff := uniform_hoeffding_set_confidence hn_pos p hB hδ0 hδ1
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hmax_m : max 1 (m : ℝ) = (m : ℝ) := max_eq_right hm_pos
  have hn_real : 9 * (2 * Real.log (m : ℝ) + Real.log (2 / δ)) / (2 * ε ^ 2) ≤ (n : ℝ) := by
    have h1 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr ((le_max_right _ _).trans hn))
    rwa [hmax_m] at h1
  have hlog_eq : Real.log (2 * (Fintype.card (Fin m × Fin m) : ℝ) / δ) =
      2 * Real.log (m : ℝ) + Real.log (2 / δ) := by
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [show (2 : ℝ) * ((m : ℝ) * (m : ℝ)) / δ = (m : ℝ) ^ 2 * (2 / δ) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hsqrt_le : Real.sqrt (Real.log (2 * (Fintype.card (Fin m × Fin m) : ℝ) / δ) /
      (2 * (n : ℝ))) ≤ ε / 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [hlog_eq]
    have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hn_real (show (0 : ℝ) ≤ 2 * ε ^ 2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    nlinarith
  refine hhoeff.trans (measureReal_mono fun S hS i ↦ ?_)
  have h_all : ∀ j k : Fin m,
      |sampleEventFreq (yatracosMatrix (ε / 3) H (j, k)).val S -
        (p : Measure X).real (yatracosMatrix (ε / 3) H (j, k)).val| ≤ ε / 3 := fun j k ↦
    (hS (j, k)).trans hsqrt_le
  have hsel := half_tvDist_yatracosSelection_le_of_forall (div_pos hε three_pos) H S p h_all i
  linarith

end YatracosSelector

/-! ### 5. Concrete examples on `Bool` -/

section Examples

/-- Concrete two-candidate example on `Bool` with target distribution `p` at strictly positive
total variation distance from both candidates, parameters `ε = 1 / 2` and `δ = 1 / 4`, and
sample size `n = yatracosSampleComplexity 2 (1 / 2) (1 / 4)`, where `yatracosSelection` is
measurable and satisfies the 3-robust confidence bound. -/
theorem exists_nontrivial_yatracosSelection_witness :
    ∃ (H : Fin 2 → ProbabilityMeasure Bool) (p : ProbabilityMeasure Bool) (n : ℕ),
      0 < n ∧
      (∀ i : Fin 2,
        0 < (1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure Bool) (p : Measure Bool)) ∧
      Measurable (fun q : (Fin 2 → ProbabilityMeasure Bool) × (Fin n → Bool) ↦
        yatracosSelection (1 / 6) q.1 q.2) ∧
      1 - (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ (p : Measure Bool)).real
        {S : Fin n → Bool | ∀ i : Fin 2,
          (1 / 2 : ℝ) *
              MeasureTheory.tvDist (yatracosSelection (1 / 6) H S : Measure Bool)
                (p : Measure Bool) ≤
            3 * ((1 / 2 : ℝ) * MeasureTheory.tvDist (H i : Measure Bool) (p : Measure Bool)) +
              1 / 2} := by
  let q₀ : ProbabilityMeasure Bool := ⟨Measure.dirac false, inferInstance⟩
  let q₁ : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
  let H : Fin 2 → ProbabilityMeasure Bool := ![q₀, q₁]
  let pM : Measure Bool := ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac false +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac true
  have hp_prob : IsProbabilityMeasure pM := ⟨by
    simp only [pM, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  let p : ProbabilityMeasure Bool := ⟨pM, hp_prob⟩
  refine ⟨H, p, yatracosSampleComplexity 2 (1 / 2) (1 / 4),
    yatracosSampleComplexity_pos 2 (1 / 2) (1 / 4), fun i ↦ ?_,
    measurable_yatracosSelection (1 / 6), ?_⟩
  · fin_cases i
    · have h0 : (p : Measure Bool).real {false} = 1 / 2 := by
        simp [p, pM, Measure.real]
      change 0 < (1 / 2 : ℝ) * MeasureTheory.tvDist (Measure.dirac false) (p : Measure Bool)
      rw [tvDist_dirac_left, h0]
      norm_num
    · have h1 : (p : Measure Bool).real {true} = 1 / 2 := by
        simp [p, pM, Measure.real]
      change 0 < (1 / 2 : ℝ) * MeasureTheory.tvDist (Measure.dirac true) (p : Measure Bool)
      rw [tvDist_dirac_left, h1]
      norm_num
  · have hconf := yatracosSelection_tvDist_confidence H p
      (ε := (1 / 2 : ℝ)) (δ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num) le_rfl
    have hdiv : (1 / 2 : ℝ) / 3 = 1 / 6 := by norm_num
    rw [hdiv] at hconf
    exact hconf

/-- Counterexample at `τ = 0` on `Bool`: `approxYatracosCode 0` defaults to `∅`, so the
additive approximation inequality `(1 / 2) * tvDist P Q ≤ |P.real B - Q.real B| + 0` fails
for `P = Measure.dirac false` and `Q = Measure.dirac true`. -/
theorem exists_yatracosSelection_sharpness :
    ∃ P Q : ProbabilityMeasure Bool,
      |(P : Measure Bool).real (approxYatracosCode 0 P Q).val -
        (Q : Measure Bool).real (approxYatracosCode 0 P Q).val| + 0 <
        (1 / 2 : ℝ) * MeasureTheory.tvDist (P : Measure Bool) (Q : Measure Bool) := by
  let P : ProbabilityMeasure Bool := ⟨Measure.dirac false, inferInstance⟩
  let Q : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
  refine ⟨P, Q, ?_⟩
  rw [approxYatracosCode_nonpos le_rfl P Q]
  simp [P, Q, Measure.real, tvDist_dirac_left]

end Examples

end ProbabilityTheory

end
