module

public import PaperLib.Statistics.Nonparametric.ThresholdConformal

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ConditionalProbability

/-!
# Active-Subset Weighted Conformal Calibration Under Selective Covariate Shift

When logged calibration data `Z_cal : Fin m → Ω → α` contain observations from multiple regimes or
actions, selective conformal procedures restrict calibration to the random active subset
`I_act(ω) = {i : Fin m | sel (Z_cal i ω)}` matching a target regime while reweighting for covariate
shift between the conditional selected law `P₀ = (P.map (Z_cal i))[|{a | sel a}]` and the test law
`P₀.weighted w` (see L. Lei and E. J. Candès, *Conformal inference of counterfactuals and
individual treatment effects*, J. R. Stat. Soc. Ser. B 83(5), 911–938, 2021). Partitioning the
sample space by `I_act(ω) = I` and conditioning on each positive-probability atom reduces selective
calibration to `ProbabilityTheory.monotoneThreshold_weightedConformal_coverage`, yielding exact
finite-sample coverage `≥ ENNReal.ofReal (1 - α₀)` for both full and conservative split thresholds.

## Main declarations

* `ProbabilityTheory.activeSubsetFullThreshold`,
  `ProbabilityTheory.activeSubsetSplitThreshold`,
  `ProbabilityTheory.activeSubsetSplitThreshold_congr_test`,
  `ProbabilityTheory.activeSubsetFullThreshold_le_split`: active-subset full and conservative
  split calibrated thresholds in `ℝ≥0∞`.
* `ProbabilityTheory.activeSubsetFull_conformal_coverage`,
  `ProbabilityTheory.activeSubsetSplit_conformal_coverage`: finite-sample coverage under
  conditional covariate shift `Z_test ~ P₀.weighted w`.
* `ProbabilityTheory.activeSubset_conformal_coverage_of_withDensity`: direct finite-sample
  coverage when `P.map Z_test = (μ_cal.restrict {a | sel a}).withDensity w`.
* `ProbabilityTheory.exists_activeSubsetSplit_coverage_witness`: concrete non-degenerate witness of
  active-subset weighted conformal coverage.

## References

* Yurui Zheng, Ying Jin, *Prediction Sets for Counterfactual Decisions: Coverage, Optimality,
  and Conformal Prediction*, arXiv:2607.02206 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace ProbabilityTheory

section ActiveSubsetDefs

variable {α : Type*}

/-- Active-subset full calibrated threshold: uses all calibration observations `i : Fin m`
satisfying `sel (Z_cal i)` together with the test observation `Z_test`. -/
noncomputable def activeSubsetFullThreshold {m : ℕ} (sel : α → Prop) (w : α → ℝ≥0)
    (R : α → ℝ≥0∞ → Prop) (α₀ : ℝ) (Z_cal : Fin m → α) (Z_test : α) : ℝ≥0∞ := by
  classical
  let denom : ℝ≥0∞ :=
    (∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞)
  exact sInf {b : ℝ≥0∞ | ENNReal.ofReal (1 - α₀) * denom ≤
    (∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0) +
      (if R Z_test b then (w Z_test : ℝ≥0∞) else 0)}

/-- Definitional equality for `ProbabilityTheory.activeSubsetFullThreshold`. -/
theorem activeSubsetFullThreshold_def {m : ℕ} (sel : α → Prop) (w : α → ℝ≥0)
    (R : α → ℝ≥0∞ → Prop) (α₀ : ℝ) (Z_cal : Fin m → α) (Z_test : α) :
    activeSubsetFullThreshold sel w R α₀ Z_cal Z_test =
      (by
        classical
        let denom : ℝ≥0∞ :=
          (∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞)
        exact sInf {b : ℝ≥0∞ | ENNReal.ofReal (1 - α₀) * denom ≤
          (∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0) +
            (if R Z_test b then (w Z_test : ℝ≥0∞) else 0)}) := by
  rfl

/-- Active-subset conservative split calibrated threshold: uses all calibration observations
`i : Fin m` satisfying `sel (Z_cal i)` in the numerator and adds `(w Z_test : ℝ≥0∞)` to the
denominator without evaluating `R Z_test b`. -/
noncomputable def activeSubsetSplitThreshold {m : ℕ} (sel : α → Prop) (w : α → ℝ≥0)
    (R : α → ℝ≥0∞ → Prop) (α₀ : ℝ) (Z_cal : Fin m → α) (Z_test : α) : ℝ≥0∞ := by
  classical
  let denom : ℝ≥0∞ :=
    (∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞)
  exact sInf {b : ℝ≥0∞ | ENNReal.ofReal (1 - α₀) * denom ≤
    ∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0}

/-- Definitional equality for `ProbabilityTheory.activeSubsetSplitThreshold`. -/
theorem activeSubsetSplitThreshold_def {m : ℕ} (sel : α → Prop) (w : α → ℝ≥0)
    (R : α → ℝ≥0∞ → Prop) (α₀ : ℝ) (Z_cal : Fin m → α) (Z_test : α) :
    activeSubsetSplitThreshold sel w R α₀ Z_cal Z_test =
      (by
        classical
        let denom : ℝ≥0∞ :=
          (∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞)
        exact sInf {b : ℝ≥0∞ | ENNReal.ofReal (1 - α₀) * denom ≤
          ∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0}) := by
  rfl

/-- `activeSubsetSplitThreshold` depends on `Z_test` only through `w Z_test`. -/
theorem activeSubsetSplitThreshold_congr_test {m : ℕ} (sel : α → Prop) (w : α → ℝ≥0)
    (R : α → ℝ≥0∞ → Prop) (α₀ : ℝ) (Z_cal : Fin m → α) {z₁ z₂ : α} (hw : w z₁ = w z₂) :
    activeSubsetSplitThreshold sel w R α₀ Z_cal z₁ =
      activeSubsetSplitThreshold sel w R α₀ Z_cal z₂ := by
  classical
  simp only [activeSubsetSplitThreshold_def, hw]

/-- `activeSubsetSplitThreshold` dominates `activeSubsetFullThreshold` pointwise. -/
theorem activeSubsetFullThreshold_le_split {m : ℕ} (sel : α → Prop) (w : α → ℝ≥0)
    (R : α → ℝ≥0∞ → Prop) (α₀ : ℝ) (Z_cal : Fin m → α) (Z_test : α) :
    activeSubsetFullThreshold sel w R α₀ Z_cal Z_test ≤
      activeSubsetSplitThreshold sel w R α₀ Z_cal Z_test := by
  classical
  refine sInf_le_sInf fun b hb ↦ ?_
  change ENNReal.ofReal (1 - α₀) *
      ((∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞)) ≤
      ∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0 at hb
  change ENNReal.ofReal (1 - α₀) *
      ((∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞)) ≤
      (∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0) +
        (if R Z_test b then (w Z_test : ℝ≥0∞) else 0)
  exact hb.trans le_self_add

private def compressedTuple {m : ℕ} (I : Finset (Fin m)) (Z_cal : Fin m → α) (Z_test : α) :
    Fin (I.card + 1) → α :=
  Fin.snoc (fun j : Fin I.card ↦ Z_cal ((I.orderEmbOfFin rfl) j)) Z_test

private lemma compressedTuple_last {m : ℕ} (I : Finset (Fin m)) (Z_cal : Fin m → α) (Z_test : α) :
    compressedTuple I Z_cal Z_test (Fin.last I.card) = Z_test := by
  simp [compressedTuple]

private lemma calibratedThreshold_compressedTuple_eq {m : ℕ} (sel : α → Prop) (w : α → ℝ≥0)
    (R : α → ℝ≥0∞ → Prop) (α₀ : ℝ) (Z_cal : Fin m → α) (Z_test : α) :
    let I : Finset (Fin m) := by
      classical
      exact Finset.univ.filter fun i ↦ sel (Z_cal i)
    activeSubsetFullThreshold sel w R α₀ Z_cal Z_test =
      calibratedThreshold w R α₀ (compressedTuple I Z_cal Z_test) := by
  classical
  intro I
  let e : Fin I.card ≃ I := I.orderIsoOfFin rfl
  have hsum_sel : ∀ (f : α → ℝ≥0∞),
      (∑ i : Fin m, if sel (Z_cal i) then f (Z_cal i) else 0) =
        ∑ j : Fin I.card, f (compressedTuple I Z_cal Z_test j.castSucc) := by
    intro f
    calc (∑ i : Fin m, if sel (Z_cal i) then f (Z_cal i) else 0)
        = ∑ i ∈ I, f (Z_cal i) := by
          rw [← Finset.sum_filter]
      _ = ∑ i : I, f (Z_cal i.val) := (Finset.sum_coe_sort I fun i ↦ f (Z_cal i)).symm
      _ = ∑ j : Fin I.card, f (compressedTuple I Z_cal Z_test j.castSucc) := by
          rw [← Equiv.sum_comp e fun i : I ↦ f (Z_cal i.val)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [compressedTuple, e]
  have htot :
      ((∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞)) =
        weightedTotalMass w (compressedTuple I Z_cal Z_test) := by
    rw [weightedTotalMass_def, Fin.sum_univ_castSucc, compressedTuple_last,
      hsum_sel fun x ↦ (w x : ℝ≥0∞)]
  have hnum : ∀ b : ℝ≥0∞,
      ((∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0) +
          (if R Z_test b then (w Z_test : ℝ≥0∞) else 0)) =
        ∑ j : Fin (I.card + 1),
          if R (compressedTuple I Z_cal Z_test j) b
          then (w (compressedTuple I Z_cal Z_test j) : ℝ≥0∞) else 0 := by
    intro b
    rw [Fin.sum_univ_castSucc, compressedTuple_last]
    congr 1
    have hsplit : ∀ i : Fin m,
        (if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0) =
          if sel (Z_cal i) then (if R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0) else 0 := by
      intro i
      by_cases hs : sel (Z_cal i) <;> by_cases hr : R (Z_cal i) b <;> simp [hs, hr]
    simp_rw [hsplit]
    exact hsum_sel fun a ↦ if R a b then (w a : ℝ≥0∞) else 0
  simp only [activeSubsetFullThreshold_def, calibratedThreshold_def, htot, hnum]

end ActiveSubsetDefs

section ActiveSubsetCoverage

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

private lemma measurable_compressedTuple {m : ℕ} (I : Finset (Fin m))
    {Z_cal : Fin m → Ω → α} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {Z_test : Ω → α} (hZ_test : Measurable Z_test) :
    Measurable (fun ω ↦ compressedTuple I (fun i ↦ Z_cal i ω) (Z_test ω)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  induction j using Fin.lastCases with
  | last => simpa [compressedTuple] using hZ_test
  | cast k => simpa [compressedTuple] using hZ_cal ((I.orderEmbOfFin rfl) k)

omit [MeasurableSpace Ω] [MeasurableSpace α] in
private lemma activeAtom_eq {m : ℕ} (sel : α → Prop) (Z_cal : Fin m → Ω → α) (I : Finset (Fin m)) :
    {ω : Ω | (by classical exact Finset.univ.filter fun i : Fin m ↦ sel (Z_cal i ω)) = I} =
      ⋂ i : Fin m, (Z_cal i) ⁻¹' (if i ∈ I then {a : α | sel a} else {a : α | sel a}ᶜ) := by
  classical
  ext ω
  simp only [mem_ofPred_eq, mem_iInter, Set.mem_preimage]
  constructor
  · intro h i
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]
      rw [← h] at hi
      exact (Finset.mem_filter.mp hi).2
    · simp only [hi, ↓reduceIte]
      rw [← h] at hi
      intro hsel_i
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsel_i⟩)
  · intro h
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hi := h i
    by_cases hiI : i ∈ I
    · simp only [hiI, ↓reduceIte] at hi
      exact iff_of_true hi hiI
    · simp only [hiI, ↓reduceIte] at hi
      exact iff_of_false hi hiI

private lemma measurableSet_activeAtom {m : ℕ} {sel : α → Prop}
    (hsel : MeasurableSet {a : α | sel a}) {Z_cal : Fin m → Ω → α}
    (hZ_cal : ∀ i, Measurable (Z_cal i)) (I : Finset (Fin m)) :
    MeasurableSet
      {ω : Ω | (by classical exact Finset.univ.filter fun i : Fin m ↦ sel (Z_cal i ω)) = I} := by
  rw [activeAtom_eq sel Z_cal I]
  refine MeasurableSet.iInter fun i ↦ ?_
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    exact hsel.preimage (hZ_cal i)
  · simp only [hi, ↓reduceIte]
    exact hsel.compl.preimage (hZ_cal i)

private lemma isWeightedExchangeable_compressedTuple_cond {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {sel : α → Prop} (hsel : MeasurableSet {a : α | sel a})
    {w : α → ℝ≥0} (hw : Measurable w)
    (hpos : 0 < ∫⁻ x, (w x : ℝ≥0∞) ∂P₀) (hfin : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ ≠ ∞)
    {Z_cal : Fin m → Ω → α} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {Z_test : Ω → α} (hZ_test : Measurable Z_test)
    (hindep : iIndepFun (fun k ω ↦ Fin.snoc (α := fun _ ↦ Ω → α) Z_cal Z_test k ω) P)
    (hcal_cond : ∀ i : Fin m, P₀ = (P.map (Z_cal i))[|{a : α | sel a}])
    (htest : HasLaw Z_test (P₀.weighted w) P)
    (I : Finset (Fin m))
    (hatom_pos :
      P {ω | (by classical exact Finset.univ.filter fun i : Fin m ↦ sel (Z_cal i ω)) = I} ≠ 0) :
    let atom : Set Ω :=
      {ω | (by classical exact Finset.univ.filter fun i : Fin m ↦ sel (Z_cal i ω)) = I}
    IsWeightedExchangeable
      (fun ω ↦ compressedTuple I (fun i ↦ Z_cal i ω) (Z_test ω)) w (P[|atom]) := by
  classical
  intro atom
  let P_I : Measure Ω := P[|atom]
  have hprob_PI : IsProbabilityMeasure P_I := cond_isProbabilityMeasure hatom_pos
  let Z_I : Ω → Fin (I.card + 1) → α :=
    fun ω ↦ compressedTuple I (fun i ↦ Z_cal i ω) (Z_test ω)
  have hZ_I : Measurable Z_I := measurable_compressedTuple I hZ_cal hZ_test
  have hatom_eq : atom =
      ⋂ i : Fin m, (Z_cal i) ⁻¹' (if i ∈ I then {a : α | sel a} else {a : α | sel a}ᶜ) :=
    activeAtom_eq sel Z_cal I
  have hatom_meas : MeasurableSet atom := measurableSet_activeAtom hsel hZ_cal I
  let Z_full : Fin (m + 1) → Ω → α := Fin.snoc (α := fun _ ↦ Ω → α) Z_cal Z_test
  have hindep_prod := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep
  let e : Fin I.card ≃ I := I.orderIsoOfFin rfl
  have h_atom_inter : ∀ (B : Fin (I.card + 1) → Set α), (∀ j, MeasurableSet (B j)) →
      P (atom ∩ ⋂ j : Fin (I.card + 1), (fun ω ↦ Z_I ω j) ⁻¹' B j) =
        P atom * ((∏ j : Fin I.card, P₀ (B j.castSucc)) *
          (P₀.weighted w) (B (Fin.last I.card))) := by
    intro B hB
    let C_cal : Fin m → Set α := fun i ↦
      if hi : i ∈ I then
        {a : α | sel a} ∩ B (e.symm ⟨i, hi⟩).castSucc
      else
        {a : α | sel a}ᶜ
    let C : Fin (m + 1) → Set α := Fin.snoc (α := fun _ ↦ Set α) C_cal (B (Fin.last I.card))
    have hC_meas : ∀ k : Fin (m + 1), MeasurableSet (C k) := by
      intro k
      induction k using Fin.lastCases with
      | last => simpa [C] using hB (Fin.last I.card)
      | cast i =>
        dsimp only [C]
        rw [Fin.snoc_castSucc]
        dsimp only [C_cal]
        split_ifs with hi
        · exact hsel.inter (hB _)
        · exact hsel.compl
    have hinter_eq : (atom ∩ ⋂ j : Fin (I.card + 1), (fun ω ↦ Z_I ω j) ⁻¹' B j) =
        ⋂ k ∈ (Finset.univ : Finset (Fin (m + 1))), (Z_full k) ⁻¹' C k := by
      ext ω
      rw [hatom_eq]
      simp only [mem_inter_iff, mem_iInter, Set.mem_preimage, Finset.mem_univ, true_implies]
      constructor
      · rintro ⟨h_at, h_j⟩ k
        induction k using Fin.lastCases with
        | last =>
          simpa [Z_full, C, Z_I, compressedTuple] using h_j (Fin.last I.card)
        | cast i =>
          dsimp only [Z_full, C]
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          dsimp only [C_cal]
          by_cases hi : i ∈ I
          · simp only [hi, ↓reduceDIte, mem_inter_iff]
            have hat_i := h_at i
            simp only [hi, ↓reduceIte] at hat_i
            let j : Fin I.card := e.symm ⟨i, hi⟩
            have hj_eq : (I.orderEmbOfFin rfl) j = i :=
              congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
            have h_cast : Z_cal ((I.orderEmbOfFin rfl) j) ω ∈ B j.castSucc := by
              simpa [Z_I, compressedTuple] using h_j j.castSucc
            refine ⟨hat_i, ?_⟩
            rw [hj_eq] at h_cast
            exact h_cast
          · simp only [hi, ↓reduceDIte]
            have hat_i := h_at i
            simpa [hi] using hat_i
      · intro hk
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · have hi_c := hk i.castSucc
          dsimp only [Z_full, C] at hi_c
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hi_c
          dsimp only [C_cal] at hi_c
          split_ifs at hi_c with hi
          · simp only [hi, ↓reduceIte]
            exact hi_c.1
          · simp only [hi, ↓reduceIte]
            exact hi_c
        · induction j using Fin.lastCases with
          | last =>
            simpa [Z_full, C, Z_I, compressedTuple] using hk (Fin.last m)
          | cast k =>
            let i : Fin m := (I.orderEmbOfFin rfl) k
            have hi : i ∈ I := I.orderEmbOfFin_mem rfl k
            have hk_eq : e.symm ⟨i, hi⟩ = k :=
              e.symm_apply_eq.mpr (Subtype.ext rfl)
            have hi_c := hk i.castSucc
            dsimp only [Z_full, C] at hi_c
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hi_c
            simp only [C_cal, hi, ↓reduceDIte, hk_eq, mem_inter_iff] at hi_c
            simpa [Z_I, compressedTuple, i] using hi_c.2
    let C0 : Fin (m + 1) → Set α := Fin.snoc (α := fun _ ↦ Set α)
      (fun i ↦ if i ∈ I then {a : α | sel a} else {a : α | sel a}ᶜ) Set.univ
    have hatom_univ_eq : atom =
        ⋂ k ∈ (Finset.univ : Finset (Fin (m + 1))), (Z_full k) ⁻¹' C0 k := by
      ext ω
      rw [hatom_eq]
      simp only [mem_iInter, Set.mem_preimage, Finset.mem_univ, true_implies]
      refine ⟨fun h k ↦ ?_, fun h i ↦ ?_⟩
      · induction k using Fin.lastCases with
        | last => simp [C0]
        | cast i => simpa [Z_full, C0] using h i
      · simpa [Z_full, C0] using h i.castSucc
    have hC0_meas : ∀ k : Fin (m + 1), MeasurableSet (C0 k) := by
      intro k
      induction k using Fin.lastCases with
      | last => simp [C0]
      | cast i =>
        by_cases hi : i ∈ I <;> simp [C0, hi, hsel, hsel.compl]
    have hP_atom : P atom =
        ∏ i : Fin m, P (Z_cal i ⁻¹' (if i ∈ I then {a : α | sel a} else {a : α | sel a}ᶜ)) := by
      rw [hatom_univ_eq, hindep_prod Finset.univ (fun k _ ↦ hC0_meas k), Fin.prod_univ_castSucc]
      simp [C0]
    have hP_inter : P (atom ∩ ⋂ j : Fin (I.card + 1), (fun ω ↦ Z_I ω j) ⁻¹' B j) =
        (∏ i : Fin m, P (Z_cal i ⁻¹' C_cal i)) * P (Z_test ⁻¹' B (Fin.last I.card)) := by
      rw [hinter_eq, hindep_prod Finset.univ (fun k _ ↦ hC_meas k), Fin.prod_univ_castSucc]
      simp [C]
    rw [hP_inter, hP_atom]
    have hP0_mul : ∀ i : Fin m,
        P (Z_cal i ⁻¹' C_cal i) =
          P (Z_cal i ⁻¹' (if i ∈ I then {a : α | sel a} else {a : α | sel a}ᶜ)) *
            (if hi : i ∈ I then P₀ (B (e.symm ⟨i, hi⟩).castSucc) else 1) := by
      intro i
      by_cases hi : i ∈ I
      · simp only [C_cal, hi, ↓reduceDIte, ↓reduceIte]
        have hP0_i := hcal_cond i
        have hcond_eq :
            ((P.map (Z_cal i))[|{a : α | sel a}]) (B (e.symm ⟨i, hi⟩).castSucc) =
              (P (Z_cal i ⁻¹' {a : α | sel a}))⁻¹ *
                P (Z_cal i ⁻¹' ({a : α | sel a} ∩ B (e.symm ⟨i, hi⟩).castSucc)) := by
          rw [cond_apply hsel, Measure.map_apply (hZ_cal i) hsel,
            Measure.map_apply (hZ_cal i) (hsel.inter (hB _))]
        have hsel_ne : P (Z_cal i ⁻¹' {a : α | sel a}) ≠ 0 := by
          intro hzero
          have hatom_le : atom ⊆ Z_cal i ⁻¹' {a : α | sel a} := by
            intro ω hω
            rw [hatom_eq, mem_iInter] at hω
            have hωi := hω i
            simpa [hi] using hωi
          exact hatom_pos (measure_mono_null hatom_le hzero)
        have hsel_top : P (Z_cal i ⁻¹' {a : α | sel a}) ≠ ⊤ := measure_ne_top _ _
        rw [← hP0_i] at hcond_eq
        calc P (Z_cal i ⁻¹' ({a : α | sel a} ∩ B (e.symm ⟨i, hi⟩).castSucc))
            = P (Z_cal i ⁻¹' {a : α | sel a}) *
                ((P (Z_cal i ⁻¹' {a : α | sel a}))⁻¹ *
                  P (Z_cal i ⁻¹' ({a : α | sel a} ∩ B (e.symm ⟨i, hi⟩).castSucc))) := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel hsel_ne hsel_top, one_mul]
          _ = P (Z_cal i ⁻¹' {a : α | sel a}) * P₀ (B (e.symm ⟨i, hi⟩).castSucc) := by
                rw [hcond_eq]
      · simp [C_cal, hi]
    have hprod_split :
        (∏ i : Fin m, P (Z_cal i ⁻¹' C_cal i)) =
          (∏ i : Fin m, P (Z_cal i ⁻¹' (if i ∈ I then {a : α | sel a} else {a : α | sel a}ᶜ))) *
            ∏ i : Fin m, (if hi : i ∈ I then P₀ (B (e.symm ⟨i, hi⟩).castSucc) else 1) := by
      simp_rw [hP0_mul]
      exact Finset.prod_mul_distrib
    have hprod_I :
        (∏ i : Fin m, (if hi : i ∈ I then P₀ (B (e.symm ⟨i, hi⟩).castSucc) else 1)) =
          ∏ j : Fin I.card, P₀ (B j.castSucc) := by
      calc (∏ i : Fin m, (if hi : i ∈ I then P₀ (B (e.symm ⟨i, hi⟩).castSucc) else 1))
          = ∏ i : Fin m, if i ∈ I then
              (if hi : i ∈ I then P₀ (B (e.symm ⟨i, hi⟩).castSucc) else 1) else 1 := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              by_cases hi : i ∈ I <;> simp [hi]
        _ = ∏ i ∈ I, (if hi : i ∈ I then P₀ (B (e.symm ⟨i, hi⟩).castSucc) else 1) := by
              rw [← Finset.prod_filter]
              congr 1
              ext i
              simp
        _ = ∏ i : I, P₀ (B (e.symm i).castSucc) := by
              rw [← Finset.prod_coe_sort I fun i ↦
                if hi : i ∈ I then P₀ (B (e.symm ⟨i, hi⟩).castSucc) else 1]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp [i.property]
        _ = ∏ j : Fin I.card, P₀ (B j.castSucc) := by
              rw [← Equiv.prod_comp e.symm fun j : Fin I.card ↦ P₀ (B j.castSucc)]
    have hlast_eq :
        P (Z_test ⁻¹' B (Fin.last I.card)) = (P₀.weighted w) (B (Fin.last I.card)) := by
      rw [← htest.map_eq, Measure.map_apply hZ_test (hB (Fin.last I.card))]
    rw [hprod_split, hprod_I, hlast_eq]
    ring
  have hindep_I : iIndepFun (fun j ω ↦ Z_I ω j) P_I := by
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S {sets} hsets ↦ ?_
    let B : Fin (I.card + 1) → Set α := fun j ↦ if j ∈ S then sets j else Set.univ
    have hB : ∀ j, MeasurableSet (B j) := fun j ↦ by
      by_cases hj : j ∈ S
      · simp [B, hj, hsets j hj]
      · simp [B, hj]
    have hinter_S : (atom ∩ ⋂ j ∈ S, (fun ω ↦ Z_I ω j) ⁻¹' sets j) =
        atom ∩ ⋂ j : Fin (I.card + 1), (fun ω ↦ Z_I ω j) ⁻¹' B j := by
      ext ω
      simp only [mem_inter_iff, mem_iInter, Set.mem_preimage, B]
      constructor
      · rintro ⟨ha, h⟩
        refine ⟨ha, fun j ↦ ?_⟩
        by_cases hj : j ∈ S
        · simp [hj, h j hj]
        · simp [hj]
      · rintro ⟨ha, h⟩
        refine ⟨ha, fun j hj ↦ by simpa [hj] using h j⟩
    have hatom_top : P atom ≠ ⊤ := measure_ne_top _ _
    have hPI_inter : ∀ E : Set Ω, P_I E = (P atom)⁻¹ * P (atom ∩ E) :=
      fun E ↦ cond_apply hatom_meas P E
    have hLHS : P_I (⋂ j ∈ S, (fun ω ↦ Z_I ω j) ⁻¹' sets j) =
        (P atom)⁻¹ * P (atom ∩ ⋂ j ∈ S, (fun ω ↦ Z_I ω j) ⁻¹' sets j) :=
      hPI_inter _
    have hprod_S :
        (∏ j ∈ S, P_I ((fun ω ↦ Z_I ω j) ⁻¹' sets j)) =
          (∏ j : Fin (I.card + 1), P_I ((fun ω ↦ Z_I ω j) ⁻¹' B j)) := by
      have hone : ∀ j : Fin (I.card + 1), j ∉ S →
          P_I ((fun ω ↦ Z_I ω j) ⁻¹' B j) = 1 := by
        intro j hj
        simp [B, hj, measure_univ]
      calc (∏ j ∈ S, P_I ((fun ω ↦ Z_I ω j) ⁻¹' sets j))
          = ∏ j ∈ S, P_I ((fun ω ↦ Z_I ω j) ⁻¹' B j) := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              simp [B, hj]
        _ = ∏ j : Fin (I.card + 1),
              if j ∈ S then P_I ((fun ω ↦ Z_I ω j) ⁻¹' B j) else 1 := by
              rw [← Finset.prod_filter]
              congr 1
              ext j
              simp
        _ = ∏ j : Fin (I.card + 1), P_I ((fun ω ↦ Z_I ω j) ⁻¹' B j) := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              by_cases hj : j ∈ S
              · simp [hj]
              · simp [hj, hone j hj]
    have hfactor : ∀ j : Fin (I.card + 1),
        P_I ((fun ω ↦ Z_I ω j) ⁻¹' B j) =
          Fin.snoc (α := fun _ ↦ ℝ≥0∞) (fun k : Fin I.card ↦ P₀ (B k.castSucc))
            ((P₀.weighted w) (B (Fin.last I.card))) j := by
      intro j
      let B' : Fin (I.card + 1) → Set α := fun j' ↦ if j' = j then B j else Set.univ
      have hB' : ∀ j', MeasurableSet (B' j') := fun j' ↦ by
        by_cases hj' : j' = j <;> simp [B', hj', hB j]
      have hpre_eq : ((fun ω ↦ Z_I ω j) ⁻¹' B j) =
          ⋂ j' : Fin (I.card + 1), (fun ω ↦ Z_I ω j') ⁻¹' B' j' := by
        ext ω
        simp only [Set.mem_preimage, mem_iInter, B']
        constructor
        · intro h j'
          by_cases hj' : j' = j
          · simp [hj', h]
          · simp [hj']
        · intro h
          simpa using h j
      rw [hpre_eq, hPI_inter _, h_atom_inter B' hB']
      rw [← mul_assoc, ENNReal.inv_mul_cancel hatom_pos hatom_top, one_mul]
      induction j using Fin.lastCases with
      | last =>
        have hcal_one : ∀ k : Fin I.card, P₀ (B' k.castSucc) = 1 := by
          intro k
          have hk : (k.castSucc : Fin (I.card + 1)) ≠ Fin.last I.card := Fin.castSucc_ne_last k
          simp [B', hk, measure_univ]
        rw [Fin.snoc_last, Finset.prod_eq_one fun k _ ↦ hcal_one k, one_mul]
        simp [B']
      | cast k =>
        have hlast_one : (P₀.weighted w) (B' (Fin.last I.card)) = 1 := by
          have hk : Fin.last I.card ≠ (k.castSucc : Fin (I.card + 1)) :=
            (Fin.castSucc_ne_last k).symm
          have hprob_w : IsProbabilityMeasure (P₀.weighted w) :=
            Measure.isProbabilityMeasure_weighted_iff.mpr ⟨hpos, hfin⟩
          simp [B', hk, measure_univ]
        have hcal_prod : (∏ k' : Fin I.card, P₀ (B' k'.castSucc)) = P₀ (B k.castSucc) := by
          calc (∏ k' : Fin I.card, P₀ (B' k'.castSucc))
              = ∏ k' : Fin I.card, if k' = k then P₀ (B k.castSucc) else 1 := by
                  refine Finset.prod_congr rfl fun k' _ ↦ ?_
                  by_cases hk' : k' = k
                  · simp [B', hk']
                  · have hk'' : (k'.castSucc : Fin (I.card + 1)) ≠ k.castSucc :=
                      Fin.castSucc_injective I.card |>.ne hk'
                    simp [B', hk', hk'', measure_univ]
            _ = P₀ (B k.castSucc) := by simp
        rw [Fin.snoc_castSucc, hcal_prod, hlast_one, mul_one]
    rw [hLHS, hinter_S, h_atom_inter B hB, ← mul_assoc,
      ENNReal.inv_mul_cancel hatom_pos hatom_top, one_mul, hprod_S]
    simp_rw [hfactor]
    rw [Fin.prod_univ_castSucc]
    simp
  have hcal_I : ∀ j : Fin I.card, HasLaw (fun ω ↦ Z_I ω j.castSucc) P₀ P_I := by
    intro j
    have hmeas_j : Measurable fun ω ↦ Z_I ω j.castSucc :=
      (measurable_pi_apply j.castSucc).comp hZ_I
    refine ⟨hmeas_j.aemeasurable, ?_⟩
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply hmeas_j hE]
    let B : Fin (I.card + 1) → Set α := fun j' ↦ if j' = j.castSucc then E else Set.univ
    have hB : ∀ j', MeasurableSet (B j') := fun j' ↦ by
      by_cases hj' : j' = j.castSucc <;> simp [B, hj', hE]
    have hpre_eq : ((fun ω ↦ Z_I ω j.castSucc) ⁻¹' E) =
        ⋂ j' : Fin (I.card + 1), (fun ω ↦ Z_I ω j') ⁻¹' B j' := by
      ext ω
      simp only [Set.mem_preimage, mem_iInter, B]
      constructor
      · intro h j'
        by_cases hj' : j' = j.castSucc <;> simp [hj', h]
      · intro h
        simpa using h j.castSucc
    have hatom_top : P atom ≠ ⊤ := measure_ne_top _ _
    rw [hpre_eq, cond_apply hatom_meas, h_atom_inter B hB, ← mul_assoc,
      ENNReal.inv_mul_cancel hatom_pos hatom_top, one_mul]
    have hlast_one : (P₀.weighted w) (B (Fin.last I.card)) = 1 := by
      have hk : Fin.last I.card ≠ (j.castSucc : Fin (I.card + 1)) :=
        (Fin.castSucc_ne_last j).symm
      have hprob_w : IsProbabilityMeasure (P₀.weighted w) :=
        Measure.isProbabilityMeasure_weighted_iff.mpr ⟨hpos, hfin⟩
      simp [B, hk, measure_univ]
    have hcal_prod : (∏ k' : Fin I.card, P₀ (B k'.castSucc)) = P₀ E := by
      calc (∏ k' : Fin I.card, P₀ (B k'.castSucc))
          = ∏ k' : Fin I.card, if k' = j then P₀ E else 1 := by
              refine Finset.prod_congr rfl fun k' _ ↦ ?_
              by_cases hk' : k' = j
              · simp [B, hk']
              · have hk'' : (k'.castSucc : Fin (I.card + 1)) ≠ j.castSucc :=
                  Fin.castSucc_injective I.card |>.ne hk'
                simp [B, hk', hk'', measure_univ]
        _ = P₀ E := by simp
    rw [hcal_prod, hlast_one, mul_one]
  have htest_I : HasLaw (fun ω ↦ Z_I ω (Fin.last I.card)) (P₀.weighted w) P_I := by
    have hmeas_last : Measurable fun ω ↦ Z_I ω (Fin.last I.card) :=
      (measurable_pi_apply (Fin.last I.card)).comp hZ_I
    refine ⟨hmeas_last.aemeasurable, ?_⟩
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply hmeas_last hE]
    let B : Fin (I.card + 1) → Set α := fun j' ↦ if j' = Fin.last I.card then E else Set.univ
    have hB : ∀ j', MeasurableSet (B j') := fun j' ↦ by
      by_cases hj' : j' = Fin.last I.card <;> simp [B, hj', hE]
    have hpre_eq : ((fun ω ↦ Z_I ω (Fin.last I.card)) ⁻¹' E) =
        ⋂ j' : Fin (I.card + 1), (fun ω ↦ Z_I ω j') ⁻¹' B j' := by
      ext ω
      simp only [Set.mem_preimage, mem_iInter, B]
      constructor
      · intro h j'
        by_cases hj' : j' = Fin.last I.card <;> simp [hj', h]
      · intro h
        simpa using h (Fin.last I.card)
    have hatom_top : P atom ≠ ⊤ := measure_ne_top _ _
    rw [hpre_eq, cond_apply hatom_meas, h_atom_inter B hB, ← mul_assoc,
      ENNReal.inv_mul_cancel hatom_pos hatom_top, one_mul]
    have hcal_one : ∀ k : Fin I.card, P₀ (B k.castSucc) = 1 := by
      intro k
      have hk : (k.castSucc : Fin (I.card + 1)) ≠ Fin.last I.card := Fin.castSucc_ne_last k
      simp [B, hk, measure_univ]
    rw [Finset.prod_eq_one fun k _ ↦ hcal_one k, one_mul]
    simp [B]
  exact isWeightedExchangeable_of_indepFun_weighted Z_I hw hpos hfin hindep_I hcal_I htest_I

/-- **Active-subset full weighted conformal coverage theorem**:
When calibration observations `Z_cal : Fin m → Ω → α` and test observation `Z_test : Ω → α`
are mutually independent, conditional on the selection event `sel (Z_cal i)` each `Z_cal i` has
law `P₀`, and `Z_test` has covariate-shifted law `P₀.weighted w`, the active-subset calibrated
threshold `activeSubsetFullThreshold sel w R α₀ (fun i ↦ Z_cal i ω) (Z_test ω)` achieves
finite-sample coverage `≥ ENNReal.ofReal (1 - α₀)`. -/
theorem activeSubsetFull_conformal_coverage {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {sel : α → Prop} (hsel : MeasurableSet {a : α | sel a})
    {w : α → ℝ≥0} (hw : Measurable w)
    (hpos : 0 < ∫⁻ x, (w x : ℝ≥0∞) ∂P₀) (hfin : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ ≠ ∞)
    {Z_cal : Fin m → Ω → α} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {Z_test : Ω → α} (hZ_test : Measurable Z_test)
    (hindep : iIndepFun (fun k ω ↦ Fin.snoc (α := fun _ ↦ Ω → α) Z_cal Z_test k ω) P)
    (hcal_cond : ∀ i : Fin m, P₀ = (P.map (Z_cal i))[|{a : α | sel a}])
    (htest : HasLaw Z_test (P₀.weighted w) P)
    {R : α → ℝ≥0∞ → Prop} (hR_meas : MeasurableSet {p : α × ℝ≥0∞ | R p.1 p.2})
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (hR_top : ∀ a, R a ⊤) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    ENNReal.ofReal (1 - α₀) ≤ P {ω | R (Z_test ω)
      (activeSubsetFullThreshold sel w R α₀ (fun i ↦ Z_cal i ω) (Z_test ω))} := by
  classical
  let E : Set Ω := {ω | R (Z_test ω)
    (activeSubsetFullThreshold sel w R α₀ (fun i ↦ Z_cal i ω) (Z_test ω))}
  let atom : Finset (Fin m) → Set Ω := fun I ↦
    {ω | (Finset.univ.filter fun i : Fin m ↦ sel (Z_cal i ω)) = I}
  have hatom_meas : ∀ I : Finset (Fin m), MeasurableSet (atom I) :=
    fun I ↦ measurableSet_activeAtom hsel hZ_cal I
  have hdisj : Pairwise fun I₁ I₂ : Finset (Fin m) ↦ Disjoint (atom I₁) (atom I₂) := by
    intro I₁ I₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have huniv_cov : (⋃ I ∈ (Finset.univ : Finset (Finset (Fin m))), atom I) = Set.univ := by
    ext ω
    simp [atom]
  have hsub_event : ∀ I : Finset (Fin m),
      let Z_I : Ω → Fin (I.card + 1) → α :=
        fun ω ↦ compressedTuple I (fun i ↦ Z_cal i ω) (Z_test ω)
      atom I ∩ {ω | R (Z_I ω (Fin.last I.card)) (calibratedThreshold w R α₀ (Z_I ω))} =
        atom I ∩ E := by
    intro I Z_I
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, E, atom]
    constructor
    · rintro ⟨rfl, hRω⟩
      refine ⟨rfl, ?_⟩
      dsimp only [Z_I] at hRω
      have heq := calibratedThreshold_compressedTuple_eq sel w R α₀
        (fun i ↦ Z_cal i ω) (Z_test ω)
      dsimp only at heq
      rwa [compressedTuple_last, ← heq] at hRω
    · rintro ⟨rfl, hRω⟩
      refine ⟨rfl, ?_⟩
      dsimp only [Z_I]
      have heq := calibratedThreshold_compressedTuple_eq sel w R α₀
        (fun i ↦ Z_cal i ω) (Z_test ω)
      dsimp only at heq
      rwa [compressedTuple_last, ← heq]
  have hinter_meas : ∀ I : Finset (Fin m), MeasurableSet (atom I ∩ E) := by
    intro I
    let Z_I : Ω → Fin (I.card + 1) → α :=
      fun ω ↦ compressedTuple I (fun i ↦ Z_cal i ω) (Z_test ω)
    have hcov_event_meas : MeasurableSet
        {ω | R (Z_I ω (Fin.last I.card)) (calibratedThreshold w R α₀ (Z_I ω))} := by
      have hZ_I := measurable_compressedTuple I hZ_cal hZ_test
      have hQ := (measurable_calibratedThreshold hw hR_meas hR_mono hR_rc hR_top hα₀).comp hZ_I
      exact hR_meas.preimage (((measurable_pi_apply (Fin.last I.card)).comp hZ_I).prodMk hQ)
    rw [← hsub_event I]
    exact (hatom_meas I).inter hcov_event_meas
  have hterm : ∀ I : Finset (Fin m),
      ENNReal.ofReal (1 - α₀) * P (atom I) ≤ P (atom I ∩ E) := by
    intro I
    by_cases hzero : P (atom I) = 0
    · calc ENNReal.ofReal (1 - α₀) * P (atom I)
          = 0 := by simp [hzero]
        _ ≤ P (atom I ∩ E) := zero_le
    · have hwe_I := isWeightedExchangeable_compressedTuple_cond hsel hw hpos hfin hZ_cal hZ_test
        hindep hcal_cond htest I hzero
      have hprob_I : IsProbabilityMeasure (P[|atom I]) := cond_isProbabilityMeasure hzero
      have hcov_I := monotoneThreshold_weightedConformal_coverage hw hwe_I hR_meas hR_mono hR_rc
        hR_top hα₀
      rw [cond_apply (hatom_meas I), hsub_event I] at hcov_I
      have hatom_top : P (atom I) ≠ ⊤ := measure_ne_top _ _
      calc ENNReal.ofReal (1 - α₀) * P (atom I)
          ≤ ((P (atom I))⁻¹ * P (atom I ∩ E)) * P (atom I) :=
            mul_le_mul' hcov_I le_rfl
        _ = P (atom I ∩ E) * ((P (atom I))⁻¹ * P (atom I)) := by ring
        _ = P (atom I ∩ E) := by
            rw [ENNReal.inv_mul_cancel hzero hatom_top, mul_one]
  have hE_decomp : (⋃ I ∈ (Finset.univ : Finset (Finset (Fin m))), atom I ∩ E) = E := by
    rw [← Set.iUnion₂_inter, huniv_cov, Set.univ_inter]
  have huniv_sum : (∑ I : Finset (Fin m), P (atom I)) = 1 := by
    have h1 := measure_biUnion_finset (μ := P)
      (s := (Finset.univ : Finset (Finset (Fin m))))
      (fun I₁ _ I₂ _ hne ↦ hdisj hne) (fun I _ ↦ hatom_meas I)
    rw [huniv_cov, measure_univ] at h1
    exact h1.symm
  have hE_sum : (∑ I : Finset (Fin m), P (atom I ∩ E)) = P E := by
    have h1 := measure_biUnion_finset (μ := P)
      (s := (Finset.univ : Finset (Finset (Fin m))))
      (f := fun I ↦ atom I ∩ E)
      (fun I₁ _ I₂ _ hne ↦ (hdisj hne).mono inter_subset_left inter_subset_left)
      (fun I _ ↦ hinter_meas I)
    rw [hE_decomp] at h1
    exact h1.symm
  calc ENNReal.ofReal (1 - α₀)
      = ENNReal.ofReal (1 - α₀) * 1 := (mul_one _).symm
    _ = ENNReal.ofReal (1 - α₀) * ∑ I : Finset (Fin m), P (atom I) := by rw [huniv_sum]
    _ = ∑ I : Finset (Fin m), ENNReal.ofReal (1 - α₀) * P (atom I) := Finset.mul_sum _ _ _
    _ ≤ ∑ I : Finset (Fin m), P (atom I ∩ E) := Finset.sum_le_sum fun I _ ↦ hterm I
    _ = P E := hE_sum

/-- **Active-subset conservative split weighted conformal coverage theorem**:
Omitting the test weight from the numerator of `activeSubsetFullThreshold` yields the test-free
threshold `activeSubsetSplitThreshold`, which achieves finite-sample coverage
`≥ ENNReal.ofReal (1 - α₀)` under selective covariate shift. -/
theorem activeSubsetSplit_conformal_coverage {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {sel : α → Prop} (hsel : MeasurableSet {a : α | sel a})
    {w : α → ℝ≥0} (hw : Measurable w)
    (hpos : 0 < ∫⁻ x, (w x : ℝ≥0∞) ∂P₀) (hfin : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ ≠ ∞)
    {Z_cal : Fin m → Ω → α} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {Z_test : Ω → α} (hZ_test : Measurable Z_test)
    (hindep : iIndepFun (fun k ω ↦ Fin.snoc (α := fun _ ↦ Ω → α) Z_cal Z_test k ω) P)
    (hcal_cond : ∀ i : Fin m, P₀ = (P.map (Z_cal i))[|{a : α | sel a}])
    (htest : HasLaw Z_test (P₀.weighted w) P)
    {R : α → ℝ≥0∞ → Prop} (hR_meas : MeasurableSet {p : α × ℝ≥0∞ | R p.1 p.2})
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (hR_top : ∀ a, R a ⊤) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    ENNReal.ofReal (1 - α₀) ≤ P {ω | R (Z_test ω)
      (activeSubsetSplitThreshold sel w R α₀ (fun i ↦ Z_cal i ω) (Z_test ω))} := by
  refine (activeSubsetFull_conformal_coverage hsel hw hpos hfin hZ_cal hZ_test hindep hcal_cond
    htest hR_meas hR_mono hR_rc hR_top hα₀).trans (measure_mono fun ω hω ↦ ?_)
  exact hR_mono (Z_test ω)
    (activeSubsetFullThreshold_le_split sel w R α₀ (fun i ↦ Z_cal i ω) (Z_test ω)) hω

/-- **Active-subset weighted conformal coverage from direct covariate-shift density**:
When `Z_cal : Fin m → Ω → α` and `Z_test : Ω → α` are mutually independent under `P`, the
calibration marginals are identically distributed with positive selection probability
`μ_cal {a | sel a} ≠ 0`, and the test law `P.map Z_test` equals the restricted calibration law
with density `w` (`(μ_cal.restrict {a | sel a}).withDensity w`), both
`activeSubsetFullThreshold` and `activeSubsetSplitThreshold` achieve finite-sample coverage
`≥ ENNReal.ofReal (1 - α₀)` for every `m ≥ 0`. -/
theorem activeSubset_conformal_coverage_of_withDensity {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (μ_cal : Measure α) [IsProbabilityMeasure μ_cal]
    {sel : α → Prop} (hsel : MeasurableSet {a : α | sel a})
    {w : α → ℝ≥0} (hw : Measurable w)
    {Z_cal : Fin m → Ω → α} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {Z_test : Ω → α} (hZ_test : Measurable Z_test)
    (hindep : iIndepFun (fun k ω ↦ Fin.snoc (α := fun _ ↦ Ω → α) Z_cal Z_test k ω) P)
    (hcal_law : ∀ i : Fin m, HasLaw (Z_cal i) μ_cal P)
    (hsel_pos : μ_cal {a : α | sel a} ≠ 0)
    (htest_dens :
      P.map Z_test = (μ_cal.restrict {a : α | sel a}).withDensity fun a ↦ (w a : ℝ≥0∞))
    {R : α → ℝ≥0∞ → Prop} (hR_meas : MeasurableSet {p : α × ℝ≥0∞ | R p.1 p.2})
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (hR_top : ∀ a, R a ⊤) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    ENNReal.ofReal (1 - α₀) ≤ P {ω | R (Z_test ω)
      (activeSubsetFullThreshold sel w R α₀ (fun i ↦ Z_cal i ω) (Z_test ω))} ∧
    ENNReal.ofReal (1 - α₀) ≤ P {ω | R (Z_test ω)
      (activeSubsetSplitThreshold sel w R α₀ (fun i ↦ Z_cal i ω) (Z_test ω))} := by
  let P₀ : Measure α := μ_cal[|{a : α | sel a}]
  have hprob_P₀ : IsProbabilityMeasure P₀ := cond_isProbabilityMeasure hsel_pos
  have hμ_top : μ_cal {a : α | sel a} ≠ ⊤ := measure_ne_top _ _
  have hint_eq : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ = (μ_cal {a : α | sel a})⁻¹ := by
    have h1 :
        ((μ_cal.restrict {a : α | sel a}).withDensity (fun a ↦ (w a : ℝ≥0∞))) Set.univ = 1 := by
      rw [← htest_dens, Measure.map_apply hZ_test MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    calc ∫⁻ x, (w x : ℝ≥0∞) ∂P₀
        = (μ_cal {a : α | sel a})⁻¹ *
            ∫⁻ x, (w x : ℝ≥0∞) ∂(μ_cal.restrict {a : α | sel a}) := by
          dsimp only [P₀]
          unfold ProbabilityTheory.cond
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = (μ_cal {a : α | sel a})⁻¹ * 1 := by rw [h1]
      _ = (μ_cal {a : α | sel a})⁻¹ := mul_one _
  have hpos : 0 < ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ := by
    rw [hint_eq, ENNReal.inv_pos]
    exact hμ_top
  have hfin : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ ≠ ∞ := by
    rw [hint_eq, ENNReal.inv_ne_top]
    exact hsel_pos
  have hcal_cond : ∀ i : Fin m, P₀ = (P.map (Z_cal i))[|{a : α | sel a}] := fun i ↦ by
    rw [(hcal_law i).map_eq]
  have htest : HasLaw Z_test (P₀.weighted w) P := by
    refine ⟨hZ_test.aemeasurable, ?_⟩
    rw [htest_dens, Measure.weighted_def, hint_eq]
    dsimp only [P₀]
    unfold ProbabilityTheory.cond
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, Measure.restrict_smul,
      lintegral_smul_measure, smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_inv,
      ENNReal.mul_inv_cancel hsel_pos hμ_top, one_mul]
  exact ⟨
    activeSubsetFull_conformal_coverage hsel hw hpos hfin hZ_cal hZ_test hindep hcal_cond htest
      hR_meas hR_mono hR_rc hR_top hα₀,
    activeSubsetSplit_conformal_coverage hsel hw hpos hfin hZ_cal hZ_test hindep hcal_cond htest
      hR_meas hR_mono hR_rc hR_top hα₀⟩

/-- Non-degenerate witness of selective covariate-shift conformal coverage on `Bool × Bool`,
where the first coordinate encodes regime selection (`sel p ↔ p.1 = true`, probability `1/2`)
and the second coordinate carries the score `0` or `1`. -/
theorem exists_activeSubsetSplit_coverage_witness :
    ∃ (P : Measure (Fin 2 → Bool × Bool)) (_ : IsProbabilityMeasure P)
      (sel : Bool × Bool → Prop) (w : Bool × Bool → ℝ≥0) (R : Bool × Bool → ℝ≥0∞ → Prop),
      (∃ a, sel a) ∧ (∃ a, ¬ sel a) ∧
      ENNReal.ofReal (4 / 5 : ℝ) ≤ P {ω | R (ω 1)
        (activeSubsetSplitThreshold sel w R (1 / 5 : ℝ) (fun _ : Fin 1 ↦ ω 0) (ω 1))} := by
  let μ_cal : Measure (Bool × Bool) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (true, false) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (false, true)
  have hμ_prob : IsProbabilityMeasure μ_cal := by
    refine ⟨?_⟩
    simp [μ_cal, ENNReal.inv_two_add_inv_two]
  let μ_test : Measure (Bool × Bool) := Measure.dirac (true, false)
  let sel : Bool × Bool → Prop := fun p ↦ p.1 = true
  let w : Bool × Bool → ℝ≥0 := fun _ ↦ 2
  let R : Bool × Bool → ℝ≥0∞ → Prop := fun p b ↦ (if p.2 then (1 : ℝ≥0∞) else 0) ≤ b
  let ν : Fin 2 → Measure (Bool × Bool) := fun k ↦ if k = 0 then μ_cal else μ_test
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ by
    dsimp [ν]; split_ifs <;> infer_instance
  let P : Measure (Fin 2 → Bool × Bool) := Measure.pi ν
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure ν
  have hindep : iIndepFun (fun (k : Fin 2) (ω : Fin 2 → Bool × Bool) ↦
      Fin.snoc (n := 1) (α := fun _ ↦ (Fin 2 → Bool × Bool) → Bool × Bool)
        (fun _ ω' ↦ ω' 0) (fun ω' ↦ ω' 1) k ω) P := by
    have hsnoc : (fun (k : Fin 2) (ω : Fin 2 → Bool × Bool) ↦
        Fin.snoc (n := 1) (α := fun _ ↦ (Fin 2 → Bool × Bool) → Bool × Bool)
          (fun _ ω' ↦ ω' 0) (fun ω' ↦ ω' 1) k ω) = fun k ω ↦ ω k :=
      funext fun k ↦ funext fun ω ↦ by fin_cases k <;> rfl
    rw [hsnoc, iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (measurable_pi_apply k).aemeasurable)]
    have hid : (fun (ω : Fin 2 → Bool × Bool) k ↦ ω k) = id := rfl
    rw [hid, Measure.map_id]
    exact congrArg Measure.pi (funext fun k ↦ (measurePreserving_eval ν k).map_eq.symm)
  have hcal_law : ∀ _ : Fin 1, HasLaw (fun ω : Fin 2 → Bool × Bool ↦ ω 0) μ_cal P := fun _ ↦
    ⟨(measurable_pi_apply 0).aemeasurable,
      by simpa [P, ν] using (measurePreserving_eval ν 0).map_eq⟩
  have hsel_pos : μ_cal {a : Bool × Bool | sel a} ≠ 0 := by
    have hval : μ_cal {a : Bool × Bool | sel a} = (2 : ℝ≥0∞)⁻¹ := by
      simp [μ_cal, sel]
    rw [hval]
    exact ENNReal.inv_ne_zero.mpr (by norm_num)
  have htest_dens : P.map (fun ω : Fin 2 → Bool × Bool ↦ ω 1) =
      (μ_cal.restrict {a : Bool × Bool | sel a}).withDensity fun a ↦ (w a : ℝ≥0∞) := by
    have hmap : P.map (fun ω : Fin 2 → Bool × Bool ↦ ω 1) = μ_test := by
      simpa [P, ν] using (measurePreserving_eval ν 1).map_eq
    rw [hmap]
    ext E hE
    rw [withDensity_apply _ hE, Measure.restrict_restrict hE]
    by_cases htf : (true, false) ∈ E
    · have htf_inter : (true, false) ∈ E ∩ {a : Bool × Bool | sel a} := ⟨htf, rfl⟩
      have hft_not : (false, true) ∉ E ∩ {a : Bool × Bool | sel a} := fun h ↦ Bool.false_ne_true h.2
      calc μ_test E
          = 1 := by simp [μ_test, Measure.dirac_apply' _ hE, htf]
        _ = 2 * (2 : ℝ≥0∞)⁻¹ := (ENNReal.mul_inv_cancel (by norm_num) (by simp)).symm
        _ = ∫⁻ a in E ∩ {a : Bool × Bool | sel a}, (w a : ℝ≥0∞) ∂μ_cal := by
              simp [μ_cal, w, htf_inter, hft_not]
    · have htf_not : (true, false) ∉ E ∩ {a : Bool × Bool | sel a} := fun h ↦ htf h.1
      have hft_not : (false, true) ∉ E ∩ {a : Bool × Bool | sel a} := fun h ↦ Bool.false_ne_true h.2
      simp [μ_test, μ_cal, w, Measure.dirac_apply' _ hE, htf, htf_not, hft_not]
  have hR_meas : MeasurableSet {p : (Bool × Bool) × ℝ≥0∞ | R p.1 p.2} := by
    refine measurableSet_le ?_ measurable_snd
    exact (measurable_of_finite fun q : Bool × Bool ↦ if q.2 then (1 : ℝ≥0∞) else 0).comp
      measurable_fst
  have hrc : ∀ (a : Bool × Bool) {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b := by
    intro a b hall
    by_contra hnot
    have hlt : b < (if a.2 then (1 : ℝ≥0∞) else 0) := lt_of_not_ge hnot
    obtain ⟨r, hbr, hrx⟩ := exists_between hlt
    exact not_le_of_gt hrx (hall r hbr)
  have hcov := (activeSubset_conformal_coverage_of_withDensity μ_cal
    (DiscreteMeasurableSpace.forall_measurableSet _)
    (measurable_of_finite w) (fun _ : Fin 1 ↦ measurable_pi_apply 0) (measurable_pi_apply 1)
    hindep hcal_law hsel_pos htest_dens hR_meas
    (fun _ _ _ hle h ↦ h.trans hle) hrc
    (fun _ ↦ le_top) (α₀ := (1 / 5 : ℝ)) (by norm_num)).2
  refine ⟨P, hP_prob, sel, w, R, ⟨(true, false), rfl⟩, ⟨(false, true), Bool.false_ne_true⟩, ?_⟩
  convert hcov using 2
  norm_num

end ActiveSubsetCoverage

end ProbabilityTheory
