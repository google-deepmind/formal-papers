module

public import PaperLib.Statistics.Classification.ConfusionMatrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Binary Confusion Matrices, Classification Accuracy, and Matthews Correlation Coefficient

Finite-sample binary confusion-matrix counts, classification accuracy, and Matthews correlation
coefficient (Yule's $\phi$-coefficient) over arbitrary finite index types `[Fintype ι]`, factored
through the canonical `ProbabilityTheory.ConfusionMatrix` and
`ProbabilityTheory.confusionMatrixOfClassifier` API:

1. **Binary confusion-matrix counts** (`ProbabilityTheory.truePosCount`,
   `ProbabilityTheory.trueNegCount`, `ProbabilityTheory.falsePosCount`,
   `ProbabilityTheory.falseNegCount`): projections of `confusionMatrixOfClassifier obs pred`,
   four-way sample partition, marginal and agreement decompositions, swap duality, label-negation
   symmetries, and bijection invariance.
2. **Classification accuracy** (`ProbabilityTheory.accuracyCounts`,
   `ProbabilityTheory.accuracy`): contingency-table and finite-sample accuracy, `[0, 1]` bounds,
   agreement-rate representation, swap and simultaneous-negation invariance, bijection invariance,
   nonempty complement under label negation, and exact `= 1` / `= 0` boundary characterizations.
3. **Matthews correlation coefficient** (`ProbabilityTheory.matthewsDenomSq`,
   `ProbabilityTheory.matthewsCorrCounts`, `ProbabilityTheory.matthewsCorr`): squared marginal
   product, Lagrange-type polynomial identity (`ProbabilityTheory.matthewsDenomSq_sub_sq`),
   determinant bound (`ProbabilityTheory.abs_sub_le_sqrt_matthewsDenomSq`), `[-1, 1]` bounds,
   symmetries and anti-symmetries under label negation, non-degeneracy characterization
   (`ProbabilityTheory.matthewsDenomSq_pos_iff`), and exact `= 1` / `= -1` boundary
   characterizations.
4. **Concrete four-point witnesses**: exact evaluations on `Fin 4` for perfect agreement, complete
   reversal, and an asymmetric contingency table (`AC = 3 / 4`, `MCC = 1 / Real.sqrt 3`).

## Main declarations

- `ProbabilityTheory.truePosCount`, `ProbabilityTheory.trueNegCount`,
  `ProbabilityTheory.falsePosCount`, `ProbabilityTheory.falseNegCount`,
  `ProbabilityTheory.truePosCount_add_trueNegCount_add_falsePosCount_add_falseNegCount`.
- `ProbabilityTheory.accuracyCounts`, `ProbabilityTheory.accuracy`,
  `ProbabilityTheory.accuracy_eq_card_filter_div`, `ProbabilityTheory.accuracyCounts_mem_Icc`,
  `ProbabilityTheory.accuracy_nonneg`, `ProbabilityTheory.accuracy_le_one`,
  `ProbabilityTheory.accuracy_mem_Icc`, `ProbabilityTheory.accuracy_symm`,
  `ProbabilityTheory.accuracy_self`, `ProbabilityTheory.accuracy_neg_right`,
  `ProbabilityTheory.accuracy_neg_both`, `ProbabilityTheory.accuracy_comp_equiv`,
  `ProbabilityTheory.accuracy_eq_one_iff`, `ProbabilityTheory.accuracy_eq_zero_iff`.
- `ProbabilityTheory.matthewsDenomSq`, `ProbabilityTheory.matthewsCorrCounts`,
  `ProbabilityTheory.matthewsCorr`, `ProbabilityTheory.matthewsDenomSq_sub_sq`,
  `ProbabilityTheory.abs_sub_le_sqrt_matthewsDenomSq`,
  `ProbabilityTheory.matthewsCorrCounts_mem_Icc`,
  `ProbabilityTheory.matthewsCorrCounts_eq_one_iff`,
  `ProbabilityTheory.matthewsCorrCounts_eq_neg_one_iff`, `ProbabilityTheory.matthewsCorr_mem_Icc`,
  `ProbabilityTheory.matthewsCorr_symm`, `ProbabilityTheory.matthewsCorr_neg_both`,
  `ProbabilityTheory.matthewsCorr_neg_right`, `ProbabilityTheory.matthewsCorr_neg_left`,
  `ProbabilityTheory.matthewsCorr_comp_equiv`, `ProbabilityTheory.matthewsDenomSq_pos_iff`,
  `ProbabilityTheory.matthewsCorr_eq_one_iff`, `ProbabilityTheory.matthewsCorr_eq_neg_one_iff`.

## References

* Jan Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt, *Mixed-Integer Linear Optimization
  for Cardinality-Constrained Random Forests*, arXiv:2405.09832 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace ProbabilityTheory

/-! ### Binary confusion-matrix counts -/

section ConfusionCounts

variable {ι : Type*} [Fintype ι]

/-- Number of true positives (`obs i = true` and `pred i = true`) for binary labelings
`obs, pred : ι → Bool`. -/
@[expose] def truePosCount (obs pred : ι → Bool) : ℕ :=
  (confusionMatrixOfClassifier obs pred).tp

/-- Unfolding formula for `truePosCount`. -/
theorem truePosCount_def (obs pred : ι → Bool) :
    truePosCount obs pred = (Finset.univ.filter fun i ↦ obs i = true ∧ pred i = true).card :=
  rfl

/-- Number of true negatives (`obs i = false` and `pred i = false`) for binary labelings
`obs, pred : ι → Bool`. -/
@[expose] def trueNegCount (obs pred : ι → Bool) : ℕ :=
  (confusionMatrixOfClassifier obs pred).tn

/-- Unfolding formula for `trueNegCount`. -/
theorem trueNegCount_def (obs pred : ι → Bool) :
    trueNegCount obs pred = (Finset.univ.filter fun i ↦ obs i = false ∧ pred i = false).card :=
  rfl

/-- Number of false positives (`obs i = false` and `pred i = true`) for binary labelings
`obs, pred : ι → Bool`. -/
@[expose] def falsePosCount (obs pred : ι → Bool) : ℕ :=
  (confusionMatrixOfClassifier obs pred).fp

/-- Unfolding formula for `falsePosCount`. -/
theorem falsePosCount_def (obs pred : ι → Bool) :
    falsePosCount obs pred = (Finset.univ.filter fun i ↦ obs i = false ∧ pred i = true).card :=
  rfl

/-- Number of false negatives (`obs i = true` and `pred i = false`) for binary labelings
`obs, pred : ι → Bool`. -/
@[expose] def falseNegCount (obs pred : ι → Bool) : ℕ :=
  (confusionMatrixOfClassifier obs pred).fn

/-- Unfolding formula for `falseNegCount`. -/
theorem falseNegCount_def (obs pred : ι → Bool) :
    falseNegCount obs pred = (Finset.univ.filter fun i ↦ obs i = true ∧ pred i = false).card :=
  rfl

@[simp, grind =]
theorem truePosCount_self (obs : ι → Bool) :
    truePosCount obs obs = (Finset.univ.filter fun i ↦ obs i = true).card := by
  simp [truePosCount, confusionMatrixOfClassifier_self]

@[simp, grind =]
theorem trueNegCount_self (obs : ι → Bool) :
    trueNegCount obs obs = (Finset.univ.filter fun i ↦ obs i = false).card := by
  simp [trueNegCount, confusionMatrixOfClassifier_self]

@[simp, grind =]
theorem falsePosCount_self (obs : ι → Bool) : falsePosCount obs obs = 0 := by
  simp [falsePosCount, confusionMatrixOfClassifier_self]

@[simp, grind =]
theorem falseNegCount_self (obs : ι → Bool) : falseNegCount obs obs = 0 := by
  simp [falseNegCount, confusionMatrixOfClassifier_self]

@[simp, grind =]
theorem truePosCount_of_isEmpty [IsEmpty ι] (obs pred : ι → Bool) :
    truePosCount obs pred = 0 := by
  simp [truePosCount, confusionMatrixOfClassifier_of_isEmpty]

@[simp, grind =]
theorem trueNegCount_of_isEmpty [IsEmpty ι] (obs pred : ι → Bool) :
    trueNegCount obs pred = 0 := by
  simp [trueNegCount, confusionMatrixOfClassifier_of_isEmpty]

@[simp, grind =]
theorem falsePosCount_of_isEmpty [IsEmpty ι] (obs pred : ι → Bool) :
    falsePosCount obs pred = 0 := by
  simp [falsePosCount, confusionMatrixOfClassifier_of_isEmpty]

@[simp, grind =]
theorem falseNegCount_of_isEmpty [IsEmpty ι] (obs pred : ι → Bool) :
    falseNegCount obs pred = 0 := by
  simp [falseNegCount, confusionMatrixOfClassifier_of_isEmpty]

/-- Swapping `obs` and `pred` leaves `truePosCount` unchanged. -/
theorem truePosCount_swap (obs pred : ι → Bool) :
    truePosCount pred obs = truePosCount obs pred := by
  rw [truePosCount, confusionMatrixOfClassifier_swap]; rfl

/-- Swapping `obs` and `pred` leaves `trueNegCount` unchanged. -/
theorem trueNegCount_swap (obs pred : ι → Bool) :
    trueNegCount pred obs = trueNegCount obs pred := by
  rw [trueNegCount, confusionMatrixOfClassifier_swap]; rfl

/-- Swapping `obs` and `pred` turns `falsePosCount` into `falseNegCount`. -/
theorem falsePosCount_swap (obs pred : ι → Bool) :
    falsePosCount pred obs = falseNegCount obs pred := by
  rw [falsePosCount, falseNegCount, confusionMatrixOfClassifier_swap]

/-- Swapping `obs` and `pred` turns `falseNegCount` into `falsePosCount`. -/
theorem falseNegCount_swap (obs pred : ι → Bool) :
    falseNegCount pred obs = falsePosCount obs pred := by
  rw [falseNegCount, falsePosCount, confusionMatrixOfClassifier_swap]

@[simp]
theorem truePosCount_neg_right (obs pred : ι → Bool) :
    truePosCount obs (fun i ↦ !pred i) = falseNegCount obs pred := by
  simp [truePosCount, falseNegCount, confusionMatrixOfClassifier_neg_right]

@[simp]
theorem trueNegCount_neg_right (obs pred : ι → Bool) :
    trueNegCount obs (fun i ↦ !pred i) = falsePosCount obs pred := by
  simp [trueNegCount, falsePosCount, confusionMatrixOfClassifier_neg_right]

@[simp]
theorem falsePosCount_neg_right (obs pred : ι → Bool) :
    falsePosCount obs (fun i ↦ !pred i) = trueNegCount obs pred := by
  simp [falsePosCount, trueNegCount, confusionMatrixOfClassifier_neg_right]

@[simp]
theorem falseNegCount_neg_right (obs pred : ι → Bool) :
    falseNegCount obs (fun i ↦ !pred i) = truePosCount obs pred := by
  simp [falseNegCount, truePosCount, confusionMatrixOfClassifier_neg_right]

@[simp]
theorem truePosCount_neg_left (obs pred : ι → Bool) :
    truePosCount (fun i ↦ !obs i) pred = falsePosCount obs pred := by
  simp [truePosCount, falsePosCount, confusionMatrixOfClassifier_neg_left]

@[simp]
theorem trueNegCount_neg_left (obs pred : ι → Bool) :
    trueNegCount (fun i ↦ !obs i) pred = falseNegCount obs pred := by
  simp [trueNegCount, falseNegCount, confusionMatrixOfClassifier_neg_left]

@[simp]
theorem falsePosCount_neg_left (obs pred : ι → Bool) :
    falsePosCount (fun i ↦ !obs i) pred = truePosCount obs pred := by
  simp [falsePosCount, truePosCount, confusionMatrixOfClassifier_neg_left]

@[simp]
theorem falseNegCount_neg_left (obs pred : ι → Bool) :
    falseNegCount (fun i ↦ !obs i) pred = trueNegCount obs pred := by
  simp [falseNegCount, trueNegCount, confusionMatrixOfClassifier_neg_left]

/-- Simultaneously negating `obs` and `pred` turns `truePosCount` into `trueNegCount`. -/
theorem truePosCount_neg_both (obs pred : ι → Bool) :
    truePosCount (fun i ↦ !obs i) (fun i ↦ !pred i) = trueNegCount obs pred := by
  simp

/-- Simultaneously negating `obs` and `pred` turns `trueNegCount` into `truePosCount`. -/
theorem trueNegCount_neg_both (obs pred : ι → Bool) :
    trueNegCount (fun i ↦ !obs i) (fun i ↦ !pred i) = truePosCount obs pred := by
  simp

/-- Simultaneously negating `obs` and `pred` turns `falsePosCount` into `falseNegCount`. -/
theorem falsePosCount_neg_both (obs pred : ι → Bool) :
    falsePosCount (fun i ↦ !obs i) (fun i ↦ !pred i) = falseNegCount obs pred := by
  simp

/-- Simultaneously negating `obs` and `pred` turns `falseNegCount` into `falsePosCount`. -/
theorem falseNegCount_neg_both (obs pred : ι → Bool) :
    falseNegCount (fun i ↦ !obs i) (fun i ↦ !pred i) = falsePosCount obs pred := by
  simp

/-- Reindexing by an equivalence preserves `truePosCount`. -/
theorem truePosCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (obs pred : ι → Bool) :
    truePosCount (obs ∘ e) (pred ∘ e) = truePosCount obs pred := by
  simp [truePosCount, confusionMatrixOfClassifier_comp_equiv]

/-- Reindexing by an equivalence preserves `trueNegCount`. -/
theorem trueNegCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (obs pred : ι → Bool) :
    trueNegCount (obs ∘ e) (pred ∘ e) = trueNegCount obs pred := by
  simp [trueNegCount, confusionMatrixOfClassifier_comp_equiv]

/-- Reindexing by an equivalence preserves `falsePosCount`. -/
theorem falsePosCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (obs pred : ι → Bool) :
    falsePosCount (obs ∘ e) (pred ∘ e) = falsePosCount obs pred := by
  simp [falsePosCount, confusionMatrixOfClassifier_comp_equiv]

/-- Reindexing by an equivalence preserves `falseNegCount`. -/
theorem falseNegCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (obs pred : ι → Bool) :
    falseNegCount (obs ∘ e) (pred ∘ e) = falseNegCount obs pred := by
  simp [falseNegCount, confusionMatrixOfClassifier_comp_equiv]

/-- Sum of true positives and false negatives equals the number of positive observations. -/
theorem truePosCount_add_falseNegCount (obs pred : ι → Bool) :
    truePosCount obs pred + falseNegCount obs pred =
      (Finset.univ.filter fun i ↦ obs i = true).card :=
  posTotal_confusionMatrixOfClassifier obs pred

/-- Sum of true negatives and false positives equals the number of negative observations. -/
theorem trueNegCount_add_falsePosCount (obs pred : ι → Bool) :
    trueNegCount obs pred + falsePosCount obs pred =
      (Finset.univ.filter fun i ↦ obs i = false).card := by
  simpa only [trueNegCount, falsePosCount, ConfusionMatrix.negTotal_def, add_comm] using
    negTotal_confusionMatrixOfClassifier obs pred

/-- Sum of true positives and false positives equals the number of positive predictions. -/
theorem truePosCount_add_falsePosCount (obs pred : ι → Bool) :
    truePosCount obs pred + falsePosCount obs pred =
      (Finset.univ.filter fun i ↦ pred i = true).card :=
  predPosTotal_confusionMatrixOfClassifier obs pred

/-- Sum of true negatives and false negatives equals the number of negative predictions. -/
theorem trueNegCount_add_falseNegCount (obs pred : ι → Bool) :
    trueNegCount obs pred + falseNegCount obs pred =
      (Finset.univ.filter fun i ↦ pred i = false).card := by
  simpa only [trueNegCount, falseNegCount, ConfusionMatrix.predNegTotal_def, add_comm] using
    predNegTotal_confusionMatrixOfClassifier obs pred

/-- Sum of true positives and true negatives equals the number of exact agreements
`pred i = obs i`. -/
theorem truePosCount_add_trueNegCount (obs pred : ι → Bool) :
    truePosCount obs pred + trueNegCount obs pred =
      (Finset.univ.filter fun i ↦ pred i = obs i).card := by
  simpa only [truePosCount, trueNegCount, eq_comm] using
    tp_add_tn_confusionMatrixOfClassifier obs pred

/-- Sum of false positives and false negatives equals the number of disagreements
`pred i = !obs i`. -/
theorem falsePosCount_add_falseNegCount (obs pred : ι → Bool) :
    falsePosCount obs pred + falseNegCount obs pred =
      (Finset.univ.filter fun i ↦ pred i = !obs i).card := by
  simpa [add_comm] using truePosCount_add_trueNegCount obs (fun i ↦ !pred i)

/-- **Four-way sample partition**: the four confusion-matrix counts sum to `Fintype.card ι`. -/
theorem truePosCount_add_trueNegCount_add_falsePosCount_add_falseNegCount (obs pred : ι → Bool) :
    truePosCount obs pred + trueNegCount obs pred + falsePosCount obs pred +
      falseNegCount obs pred = Fintype.card ι := by
  have htot := total_confusionMatrixOfClassifier obs pred
  rw [ConfusionMatrix.total_def] at htot
  rw [truePosCount, trueNegCount, falsePosCount, falseNegCount]
  omega

end ConfusionCounts

/-! ### Classification accuracy -/

section Accuracy

/-- Contingency-table classification accuracy `(tp + tn) / (tp + tn + fp + fn)`, evaluating to
`0` when the total count vanishes by totalized division. -/
@[expose] noncomputable def accuracyCounts (tp tn fp fn : ℝ) : ℝ :=
  (tp + tn) / (tp + tn + fp + fn)

/-- Function-level unfolding formula for `accuracyCounts`. -/
theorem accuracyCounts_def :
    accuracyCounts = fun tp tn fp fn : ℝ ↦ (tp + tn) / (tp + tn + fp + fn) :=
  rfl

/-- Evaluation formula for `accuracyCounts`. -/
@[simp, grind =]
theorem accuracyCounts_apply (tp tn fp fn : ℝ) :
    accuracyCounts tp tn fp fn = (tp + tn) / (tp + tn + fp + fn) :=
  rfl

/-- `accuracyCounts` is nonnegative for nonnegative contingency-table counts. -/
theorem accuracyCounts_nonneg {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    0 ≤ accuracyCounts tp tn fp fn := by
  rw [accuracyCounts_apply]
  positivity

/-- `accuracyCounts` is at most `1` for nonnegative contingency-table counts. -/
theorem accuracyCounts_le_one {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    accuracyCounts tp tn fp fn ≤ 1 := by
  rw [accuracyCounts_apply]
  rcases eq_or_lt_of_le (by linarith : 0 ≤ tp + tn + fp + fn) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_one hpos]; linarith

/-- `accuracyCounts` lies in `[0, 1]` for nonnegative contingency-table counts. -/
theorem accuracyCounts_mem_Icc {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    accuracyCounts tp tn fp fn ∈ Set.Icc 0 1 :=
  ⟨accuracyCounts_nonneg htp htn hfp hfn, accuracyCounts_le_one htp htn hfp hfn⟩

/-- For nonnegative contingency-table counts with positive total, `accuracyCounts = 1` if and only
if both off-diagonal error counts vanish (`fp = 0 ∧ fn = 0`). -/
theorem accuracyCounts_eq_one_iff {tp tn fp fn : ℝ} (_htp : 0 ≤ tp) (_htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (htot : 0 < tp + tn + fp + fn) :
    accuracyCounts tp tn fp fn = 1 ↔ fp = 0 ∧ fn = 0 := by
  rw [accuracyCounts_apply, div_eq_one_iff_eq htot.ne']
  constructor
  · intro h
    have hsum : fp + fn = 0 := by linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- For nonnegative contingency-table counts with positive total, `accuracyCounts = 0` if and only
if both diagonal agreement counts vanish (`tp = 0 ∧ tn = 0`). -/
theorem accuracyCounts_eq_zero_iff {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (_hfp : 0 ≤ fp) (_hfn : 0 ≤ fn) (htot : 0 < tp + tn + fp + fn) :
    accuracyCounts tp tn fp fn = 0 ↔ tp = 0 ∧ tn = 0 := by
  rw [accuracyCounts_apply, div_eq_zero_iff, or_iff_left htot.ne']
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

variable {ι : Type*} [Fintype ι]

/-- Finite-sample classification accuracy of binary predictions `pred` against observations `obs`:
the proportion `(TP + TN) / (TP + TN + FP + FN)`. -/
@[expose] noncomputable def accuracy (obs pred : ι → Bool) : ℝ :=
  (confusionMatrixOfClassifier obs pred).accuracy

/-- Unfolding formula for `accuracy`. -/
theorem accuracy_def (obs pred : ι → Bool) :
    accuracy obs pred =
      accuracyCounts (truePosCount obs pred) (trueNegCount obs pred)
        (falsePosCount obs pred) (falseNegCount obs pred) := by
  rw [accuracy, ConfusionMatrix.accuracy_def, accuracyCounts_apply, ConfusionMatrix.total_def,
    truePosCount, trueNegCount, falsePosCount, falseNegCount]
  push_cast
  ring

/-- Finite-sample classification accuracy equals the empirical agreement rate
`#{i | pred i = obs i} / Fintype.card ι`. -/
theorem accuracy_eq_card_filter_div (obs pred : ι → Bool) :
    accuracy obs pred =
      ((Finset.univ.filter fun i ↦ pred i = obs i).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [accuracy, accuracy_confusionMatrixOfClassifier_eq, classificationAccuracy_apply,
    Finset.card_univ]
  have hflt : (Finset.univ.filter fun i ↦ pred i = obs i) =
      Finset.univ.filter fun i ↦ obs i = pred i := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  rw [hflt]

/-- `accuracy` is nonnegative. -/
theorem accuracy_nonneg (obs pred : ι → Bool) : 0 ≤ accuracy obs pred :=
  ConfusionMatrix.accuracy_nonneg _

/-- `accuracy` is bounded above by `1`. -/
theorem accuracy_le_one (obs pred : ι → Bool) : accuracy obs pred ≤ 1 :=
  ConfusionMatrix.accuracy_le_one _

/-- `accuracy` takes values in `[0, 1]`. -/
theorem accuracy_mem_Icc (obs pred : ι → Bool) : accuracy obs pred ∈ Set.Icc 0 1 :=
  ConfusionMatrix.accuracy_mem_Icc _

/-- Classification accuracy is symmetric between observed and predicted labels. -/
theorem accuracy_symm (obs pred : ι → Bool) : accuracy pred obs = accuracy obs pred :=
  accuracy_confusionMatrixOfClassifier_symm obs pred

/-- On a nonempty sample, any classifier agrees with itself with accuracy `1`. -/
theorem accuracy_self [Nonempty ι] (obs : ι → Bool) : accuracy obs obs = 1 :=
  accuracy_confusionMatrixOfClassifier_self obs

/-- On a nonempty sample, negating the predicted labels complements accuracy:
`accuracy obs (fun i ↦ !pred i) = 1 - accuracy obs pred`. -/
theorem accuracy_neg_right [Nonempty ι] (obs pred : ι → Bool) :
    accuracy obs (fun i ↦ !pred i) = 1 - accuracy obs pred :=
  accuracy_confusionMatrixOfClassifier_neg_right obs pred

/-- On a nonempty sample, negating the observed labels complements accuracy:
`accuracy (fun i ↦ !obs i) pred = 1 - accuracy obs pred`. -/
theorem accuracy_neg_left [Nonempty ι] (obs pred : ι → Bool) :
    accuracy (fun i ↦ !obs i) pred = 1 - accuracy obs pred :=
  accuracy_confusionMatrixOfClassifier_neg_left obs pred

/-- Simultaneously negating both `obs` and `pred` leaves `accuracy` invariant. -/
theorem accuracy_neg_both (obs pred : ι → Bool) :
    accuracy (fun i ↦ !obs i) (fun i ↦ !pred i) = accuracy obs pred :=
  accuracy_confusionMatrixOfClassifier_neg_both obs pred

/-- Reindexing by an equivalence leaves `accuracy` invariant. -/
theorem accuracy_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (obs pred : ι → Bool) :
    accuracy (obs ∘ e) (pred ∘ e) = accuracy obs pred :=
  accuracy_confusionMatrixOfClassifier_comp_equiv e obs pred

/-- On a nonempty sample, `accuracy obs pred = 1` if and only if `pred = obs`. -/
theorem accuracy_eq_one_iff [Nonempty ι] (obs pred : ι → Bool) :
    accuracy obs pred = 1 ↔ pred = obs :=
  accuracy_confusionMatrixOfClassifier_eq_one_iff obs pred

/-- On a nonempty sample, `accuracy obs pred = 0` if and only if `pred i = !obs i` for every
`i`. -/
theorem accuracy_eq_zero_iff [Nonempty ι] (obs pred : ι → Bool) :
    accuracy obs pred = 0 ↔ ∀ i, pred i = !obs i :=
  accuracy_confusionMatrixOfClassifier_eq_zero_iff obs pred

end Accuracy

/-! ### Matthews correlation coefficient (Yule's phi-coefficient) -/

section MatthewsCorrelation

/-- Squared denominator `(tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)` in the Matthews
correlation coefficient formula. -/
@[expose] noncomputable def matthewsDenomSq (tp tn fp fn : ℝ) : ℝ :=
  (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)

/-- Function-level unfolding formula for `matthewsDenomSq`. -/
theorem matthewsDenomSq_def :
    matthewsDenomSq = fun tp tn fp fn : ℝ ↦ (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) :=
  rfl

/-- Evaluation formula for `matthewsDenomSq`. -/
@[simp, grind =]
theorem matthewsDenomSq_apply (tp tn fp fn : ℝ) :
    matthewsDenomSq tp tn fp fn = (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) :=
  rfl

/-- `matthewsDenomSq` is nonnegative for nonnegative contingency-table counts. -/
theorem matthewsDenomSq_nonneg {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    0 ≤ matthewsDenomSq tp tn fp fn := by
  rw [matthewsDenomSq_apply]
  positivity

/-- Contingency-table Matthews correlation coefficient (Yule's $\phi$-coefficient):
`(tp * tn - fp * fn) / Real.sqrt (matthewsDenomSq tp tn fp fn)`, evaluating to `0` when the
denominator vanishes. -/
@[expose] noncomputable def matthewsCorrCounts (tp tn fp fn : ℝ) : ℝ :=
  (tp * tn - fp * fn) / Real.sqrt (matthewsDenomSq tp tn fp fn)

/-- Function-level unfolding formula for `matthewsCorrCounts`. -/
theorem matthewsCorrCounts_def :
    matthewsCorrCounts =
      fun tp tn fp fn : ℝ ↦ (tp * tn - fp * fn) / Real.sqrt (matthewsDenomSq tp tn fp fn) :=
  rfl

/-- Evaluation formula for `matthewsCorrCounts`. -/
@[simp, grind =]
theorem matthewsCorrCounts_apply (tp tn fp fn : ℝ) :
    matthewsCorrCounts tp tn fp fn =
      (tp * tn - fp * fn) / Real.sqrt (matthewsDenomSq tp tn fp fn) :=
  rfl

/-- **Matthews Lagrange-type polynomial identity**: exact decomposition of
`matthewsDenomSq tp tn fp fn - (tp * tn - fp * fn) ^ 2` into a product of nonnegative sums for
nonnegative counts. -/
theorem matthewsDenomSq_sub_sq (tp tn fp fn : ℝ) :
    matthewsDenomSq tp tn fp fn - (tp * tn - fp * fn) ^ 2 =
      (tp + tn + fp + fn) *
        (tp * fp * fn + tp * tn * fp + tp * tn * fn + tn * fp * fn) := by
  rw [matthewsDenomSq_apply]
  ring

/-- For nonnegative contingency-table counts, `|tp * tn - fp * fn|` is bounded above by
`Real.sqrt (matthewsDenomSq tp tn fp fn)`. -/
theorem abs_sub_le_sqrt_matthewsDenomSq {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    |tp * tn - fp * fn| ≤ Real.sqrt (matthewsDenomSq tp tn fp fn) := by
  have hdiff : 0 ≤ matthewsDenomSq tp tn fp fn - (tp * tn - fp * fn) ^ 2 := by
    rw [matthewsDenomSq_sub_sq]
    positivity
  exact Real.abs_le_sqrt (by linarith)

/-- For all nonnegative contingency-table counts (including degenerate tables with zero
denominator), `matthewsCorrCounts tp tn fp fn ∈ [-1, 1]`. -/
theorem matthewsCorrCounts_mem_Icc {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    matthewsCorrCounts tp tn fp fn ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [matthewsCorrCounts_apply]
  have habs := abs_sub_le_sqrt_matthewsDenomSq htp htn hfp hfn
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (matthewsDenomSq tp tn fp fn)) with h0 | hpos
  · rw [← h0, div_zero]
    exact ⟨by norm_num, by norm_num⟩
  · have hdiv : |tp * tn - fp * fn| / Real.sqrt (matthewsDenomSq tp tn fp fn) ≤ 1 :=
      (div_le_one hpos).mpr habs
    rw [← abs_of_pos hpos, ← abs_div] at hdiv
    exact abs_le.mp hdiv

/-- For nonnegative contingency-table counts with `0 < matthewsDenomSq tp tn fp fn`,
`matthewsCorrCounts tp tn fp fn = 1` if and only if `fp = 0 ∧ fn = 0`. -/
theorem matthewsCorrCounts_eq_one_iff {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (hD : 0 < matthewsDenomSq tp tn fp fn) :
    matthewsCorrCounts tp tn fp fn = 1 ↔ fp = 0 ∧ fn = 0 := by
  have hsqrt : 0 < Real.sqrt (matthewsDenomSq tp tn fp fn) := Real.sqrt_pos.mpr hD
  rw [matthewsCorrCounts_apply, div_eq_one_iff_eq hsqrt.ne']
  constructor
  · intro h
    have hsq : (tp * tn - fp * fn) ^ 2 = matthewsDenomSq tp tn fp fn := by
      rw [h, Real.sq_sqrt hD.le]
    have hzero : (tp + tn + fp + fn) *
        (tp * fp * fn + tp * tn * fp + tp * tn * fn + tn * fp * fn) = 0 := by
      linarith [matthewsDenomSq_sub_sq tp tn fp fn]
    have htot : 0 < tp + tn + fp + fn := by
      rw [matthewsDenomSq_apply] at hD
      by_contra hle
      push Not at hle
      have htp_fp : tp + fp = 0 := by linarith
      rw [htp_fp, zero_mul, zero_mul, zero_mul] at hD
      exact lt_irrefl 0 hD
    have hcub : tp * fp * fn + tp * tn * fp + tp * tn * fn + tn * fp * fn = 0 :=
      (mul_eq_zero.mp hzero).resolve_left htot.ne'
    have hprod_pos : 0 < tp * tn := by
      have hnum_pos : 0 < tp * tn - fp * fn := h ▸ hsqrt
      have hfpfn : 0 ≤ fp * fn := mul_nonneg hfp hfn
      linarith
    have h1 : tp * tn * fp = 0 := by
      have ha : 0 ≤ tp * fp * fn := by positivity
      have hb : 0 ≤ tp * tn * fp := by positivity
      have hc : 0 ≤ tp * tn * fn := by positivity
      have hd : 0 ≤ tn * fp * fn := by positivity
      linarith
    have h2 : tp * tn * fn = 0 := by
      have ha : 0 ≤ tp * fp * fn := by positivity
      have hb : 0 ≤ tp * tn * fp := by positivity
      have hc : 0 ≤ tp * tn * fn := by positivity
      have hd : 0 ≤ tn * fp * fn := by positivity
      linarith
    exact ⟨(mul_eq_zero.mp h1).resolve_left hprod_pos.ne',
      (mul_eq_zero.mp h2).resolve_left hprod_pos.ne'⟩
  · rintro ⟨rfl, rfl⟩
    have hD' : matthewsDenomSq tp tn 0 0 = (tp * tn) ^ 2 := by
      rw [matthewsDenomSq_apply]; ring
    rw [hD', Real.sqrt_sq (mul_nonneg htp htn)]
    ring

/-- For nonnegative contingency-table counts with `0 < matthewsDenomSq tp tn fp fn`,
`matthewsCorrCounts tp tn fp fn = -1` if and only if `tp = 0 ∧ tn = 0`. -/
theorem matthewsCorrCounts_eq_neg_one_iff {tp tn fp fn : ℝ} (htp : 0 ≤ tp) (htn : 0 ≤ tn)
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (hD : 0 < matthewsDenomSq tp tn fp fn) :
    matthewsCorrCounts tp tn fp fn = -1 ↔ tp = 0 ∧ tn = 0 := by
  have hDswap : matthewsDenomSq fp fn tp tn = matthewsDenomSq tp tn fp fn := by
    simp only [matthewsDenomSq_apply]; ring
  have hneg : matthewsCorrCounts tp tn fp fn = -matthewsCorrCounts fp fn tp tn := by
    simp only [matthewsCorrCounts_apply, hDswap]; ring
  have heq : matthewsCorrCounts tp tn fp fn = -1 ↔ matthewsCorrCounts fp fn tp tn = 1 := by
    rw [hneg]; constructor <;> intro h <;> linarith
  rw [heq]
  exact matthewsCorrCounts_eq_one_iff hfp hfn htp htn (hDswap ▸ hD)

variable {ι : Type*} [Fintype ι]

/-- Finite-sample Matthews correlation coefficient (Yule's $\phi$-coefficient) of binary
predictions `pred` against observations `obs`. -/
@[expose] noncomputable def matthewsCorr (obs pred : ι → Bool) : ℝ :=
  (confusionMatrixOfClassifier obs pred).matthewsCorr

/-- Unfolding formula for `matthewsCorr`. -/
theorem matthewsCorr_def (obs pred : ι → Bool) :
    matthewsCorr obs pred =
      matthewsCorrCounts (truePosCount obs pred) (trueNegCount obs pred)
        (falsePosCount obs pred) (falseNegCount obs pred) := by
  rw [matthewsCorr, ConfusionMatrix.matthewsCorr_def, ConfusionMatrix.matthewsDenomSq_def,
    ConfusionMatrix.posTotal_def, ConfusionMatrix.negTotal_def,
    ConfusionMatrix.predPosTotal_def, ConfusionMatrix.predNegTotal_def,
    matthewsCorrCounts_apply, matthewsDenomSq_apply,
    truePosCount, trueNegCount, falsePosCount, falseNegCount]
  push_cast
  ring_nf

/-- `matthewsCorr` takes values in `[-1, 1]`. -/
theorem matthewsCorr_mem_Icc (obs pred : ι → Bool) :
    matthewsCorr obs pred ∈ Set.Icc (-1 : ℝ) 1 :=
  ConfusionMatrix.matthewsCorr_mem_Icc _

/-- Matthews correlation coefficient is symmetric between observed and predicted labels. -/
theorem matthewsCorr_symm (obs pred : ι → Bool) :
    matthewsCorr pred obs = matthewsCorr obs pred :=
  matthewsCorr_confusionMatrixOfClassifier_symm obs pred

/-- Simultaneously flipping both observed and predicted class labels leaves `matthewsCorr`
invariant. -/
theorem matthewsCorr_neg_both (obs pred : ι → Bool) :
    matthewsCorr (fun i ↦ !obs i) (fun i ↦ !pred i) = matthewsCorr obs pred :=
  matthewsCorr_confusionMatrixOfClassifier_neg_both obs pred

/-- Negating the predicted labels negates `matthewsCorr`. -/
theorem matthewsCorr_neg_right (obs pred : ι → Bool) :
    matthewsCorr obs (fun i ↦ !pred i) = -matthewsCorr obs pred :=
  matthewsCorr_confusionMatrixOfClassifier_neg_right obs pred

/-- Negating the observed labels negates `matthewsCorr`. -/
theorem matthewsCorr_neg_left (obs pred : ι → Bool) :
    matthewsCorr (fun i ↦ !obs i) pred = -matthewsCorr obs pred :=
  matthewsCorr_confusionMatrixOfClassifier_neg_left obs pred

/-- Reindexing by an equivalence leaves `matthewsCorr` invariant. -/
theorem matthewsCorr_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (obs pred : ι → Bool) :
    matthewsCorr (obs ∘ e) (pred ∘ e) = matthewsCorr obs pred :=
  matthewsCorr_confusionMatrixOfClassifier_comp_equiv e obs pred

/-- Characterization of non-degenerate contingency denominators: `0 < matthewsDenomSq` on
`(obs, pred)` if and only if both `obs` and `pred` attain both `true` and `false`. -/
theorem matthewsDenomSq_pos_iff (obs pred : ι → Bool) :
    0 < matthewsDenomSq (truePosCount obs pred) (trueNegCount obs pred)
        (falsePosCount obs pred) (falseNegCount obs pred) ↔
      (∃ i, obs i = true) ∧ (∃ i, obs i = false) ∧
        (∃ i, pred i = true) ∧ (∃ i, pred i = false) := by
  have heq :
      matthewsDenomSq (truePosCount obs pred) (trueNegCount obs pred)
          (falsePosCount obs pred) (falseNegCount obs pred) =
        ((confusionMatrixOfClassifier obs pred).matthewsDenomSq : ℝ) := by
    rw [matthewsDenomSq_apply, ConfusionMatrix.matthewsDenomSq_def,
      ConfusionMatrix.posTotal_def, ConfusionMatrix.negTotal_def,
      ConfusionMatrix.predPosTotal_def, ConfusionMatrix.predNegTotal_def,
      truePosCount, trueNegCount, falsePosCount, falseNegCount]
    push_cast
    ring
  rw [heq, Nat.cast_pos]
  exact matthewsDenomSq_confusionMatrixOfClassifier_pos_iff obs pred

/-- For non-constant observed and predicted labelings, `matthewsCorr obs pred = 1` if and only if
`pred = obs`. -/
theorem matthewsCorr_eq_one_iff (obs pred : ι → Bool)
    (hobsT : ∃ i, obs i = true) (hobsF : ∃ i, obs i = false)
    (hpredT : ∃ i, pred i = true) (hpredF : ∃ i, pred i = false) :
    matthewsCorr obs pred = 1 ↔ pred = obs :=
  matthewsCorr_confusionMatrixOfClassifier_eq_one_iff obs pred hobsT hobsF hpredT hpredF

/-- For non-constant observed and predicted labelings, `matthewsCorr obs pred = -1` if and only if
`pred i = !obs i` for every `i`. -/
theorem matthewsCorr_eq_neg_one_iff (obs pred : ι → Bool)
    (hobsT : ∃ i, obs i = true) (hobsF : ∃ i, obs i = false)
    (hpredT : ∃ i, pred i = true) (hpredF : ∃ i, pred i = false) :
    matthewsCorr obs pred = -1 ↔ ∀ i, pred i = !obs i :=
  matthewsCorr_confusionMatrixOfClassifier_eq_neg_one_iff obs pred hobsT hobsF hpredT hpredF

end MatthewsCorrelation

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Perfect agreement on `Fin 4` (`![true, true, false, false]` vs itself) achieves
`accuracy = 1`. -/
theorem accuracy_fin4_perfect :
    accuracy (![true, true, false, false] : Fin 4 → Bool) ![true, true, false, false] = 1 :=
  accuracy_self _

/-- Perfect agreement on `Fin 4` (`![true, true, false, false]` vs itself) achieves
`matthewsCorr = 1`. -/
theorem matthewsCorr_fin4_perfect :
    matthewsCorr (![true, true, false, false] : Fin 4 → Bool) ![true, true, false, false] = 1 :=
  (matthewsCorr_eq_one_iff _ _ ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨0, rfl⟩ ⟨2, rfl⟩).mpr rfl

/-- Complete reversal on `Fin 4` (`![true, true, false, false]` vs `![false, false, true, true]`)
achieves `accuracy = 0`. -/
theorem accuracy_fin4_reversed :
    accuracy (![true, true, false, false] : Fin 4 → Bool) ![false, false, true, true] = 0 := by
  rw [accuracy_eq_zero_iff]
  intro i
  fin_cases i <;> rfl

/-- Complete reversal on `Fin 4` (`![true, true, false, false]` vs `![false, false, true, true]`)
achieves `matthewsCorr = -1`. -/
theorem matthewsCorr_fin4_reversed :
    matthewsCorr (![true, true, false, false] : Fin 4 → Bool)
      ![false, false, true, true] = -1 := by
  rw [matthewsCorr_eq_neg_one_iff _ _ ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨2, rfl⟩ ⟨0, rfl⟩]
  intro i
  fin_cases i <;> rfl

/-- Asymmetric classification on `Fin 4` (`![true, true, false, false]` vs
`![true, true, true, false]`) has `TP = 2`, `TN = 1`, `FP = 1`, `FN = 0` and achieves
`accuracy = 3 / 4`. -/
theorem accuracy_fin4_asymmetric :
    accuracy (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 3 / 4 := by
  have htp : truePosCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 2 := by decide
  have htn : trueNegCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 1 := by decide
  have hfp : falsePosCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 1 := by decide
  have hfn : falseNegCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 0 := by decide
  rw [accuracy_def, htp, htn, hfp, hfn, accuracyCounts_apply]
  norm_num

/-- Asymmetric classification on `Fin 4` (`![true, true, false, false]` vs
`![true, true, true, false]`) achieves `matthewsCorr = 1 / Real.sqrt 3`. -/
theorem matthewsCorr_fin4_asymmetric :
    matthewsCorr (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 1 / Real.sqrt 3 := by
  have htp : truePosCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 2 := by decide
  have htn : trueNegCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 1 := by decide
  have hfp : falsePosCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 1 := by decide
  have hfn : falseNegCount (![true, true, false, false] : Fin 4 → Bool)
      ![true, true, true, false] = 0 := by decide
  rw [matthewsCorr_def, htp, htn, hfp, hfn, matthewsCorrCounts_apply, matthewsDenomSq_apply]
  have h12 : Real.sqrt (((↑(2 : ℕ) : ℝ) + ↑(1 : ℕ)) * (↑(2 : ℕ) + ↑(0 : ℕ)) *
      (↑(1 : ℕ) + ↑(1 : ℕ)) * (↑(1 : ℕ) + ↑(0 : ℕ))) = 2 * Real.sqrt 3 := by
    have hmul : ((↑(2 : ℕ) : ℝ) + ↑(1 : ℕ)) * (↑(2 : ℕ) + ↑(0 : ℕ)) *
        (↑(1 : ℕ) + ↑(1 : ℕ)) * (↑(1 : ℕ) + ↑(0 : ℕ)) = 2 ^ 2 * 3 := by norm_num
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h12]
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsq]
  norm_num

end Witnesses

end ProbabilityTheory
