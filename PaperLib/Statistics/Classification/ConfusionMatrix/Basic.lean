module

public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.Statistics.Clustering.KMeans

import Mathlib.Tactic.Positivity

/-!
# Binary Confusion Matrices and Classification Metrics

Finite-sample binary confusion matrices (`ProbabilityTheory.ConfusionMatrix`) parameterized by
nonnegative integer cell counts $(\mathrm{TP}, \mathrm{FN}, \mathrm{FP}, \mathrm{TN}) \in
\mathbb{N}^4$, marginal and total counts, real-valued binary classification metrics (including the
Matthews correlation coefficient), exact identities and boundary characterizations under positivity
guards, an empirical classifier bridge (`ProbabilityTheory.confusionMatrixOfClassifier`) linking
directly to `ProbabilityTheory.classificationAccuracy`, and concrete balanced, imbalanced, and
sharpness witnesses.

## Main declarations

- `ProbabilityTheory.matthewsDenomSq`, `ProbabilityTheory.matthewsCorrCounts`,
  `ProbabilityTheory.matthewsDenomSq_sub_sq`, `ProbabilityTheory.abs_sub_le_sqrt_matthewsDenomSq`,
  `ProbabilityTheory.matthewsCorrCounts_mem_Icc`, `ProbabilityTheory.matthewsCorrCounts_eq_one_iff`,
  `ProbabilityTheory.matthewsCorrCounts_eq_neg_one_iff`: determinant identity, bounds and endpoint
  criteria for nonnegative real weights, specialized below to natural counts.
- `ProbabilityTheory.ConfusionMatrix`, `ProbabilityTheory.ConfusionMatrix.eta`: extensional
  four-entry binary confusion matrix structure $(\mathrm{TP}, \mathrm{FN}, \mathrm{FP},
  \mathrm{TN})$.
- `ProbabilityTheory.ConfusionMatrix.posTotal`, `ProbabilityTheory.ConfusionMatrix.negTotal`,
  `ProbabilityTheory.ConfusionMatrix.predPosTotal`,
  `ProbabilityTheory.ConfusionMatrix.predNegTotal`, `ProbabilityTheory.ConfusionMatrix.total`,
  `ProbabilityTheory.ConfusionMatrix.total_eq_posTotal_add_negTotal`,
  `ProbabilityTheory.ConfusionMatrix.total_eq_predPosTotal_add_predNegTotal`: actual and predicted
  marginal counts and total sample count decompositions.
- `ProbabilityTheory.ConfusionMatrix.accuracy`,
  `ProbabilityTheory.ConfusionMatrix.truePositiveRate`,
  `ProbabilityTheory.ConfusionMatrix.trueNegativeRate`,
  `ProbabilityTheory.ConfusionMatrix.falsePositiveRate`,
  `ProbabilityTheory.ConfusionMatrix.falseNegativeRate`,
  `ProbabilityTheory.ConfusionMatrix.balancedAccuracy`,
  `ProbabilityTheory.ConfusionMatrix.precision`, `ProbabilityTheory.ConfusionMatrix.f1Score`,
  `ProbabilityTheory.ConfusionMatrix.matthewsDenomSq`,
  `ProbabilityTheory.ConfusionMatrix.matthewsCorr`: real-valued classification metrics with
  unconditional $[0, 1]$ / $[-1, 1]$ bounds (`*_nonneg`, `*_le_one`, `*_mem_Icc`).
- `ProbabilityTheory.ConfusionMatrix.truePositiveRate_add_falseNegativeRate`,
  `ProbabilityTheory.ConfusionMatrix.trueNegativeRate_add_falsePositiveRate`,
  `ProbabilityTheory.ConfusionMatrix.accuracy_eq_weighted_tpr_tnr`,
  `ProbabilityTheory.ConfusionMatrix.accuracy_eq_balancedAccuracy_of_balanced`,
  `ProbabilityTheory.ConfusionMatrix.accuracy_eq_one_iff`,
  `ProbabilityTheory.ConfusionMatrix.balancedAccuracy_eq_one_iff`,
  `ProbabilityTheory.ConfusionMatrix.f1Score_eq_two_mul_precision_mul_tpr_div`,
  `ProbabilityTheory.ConfusionMatrix.matthewsDenomSq_sub_sq`,
  `ProbabilityTheory.ConfusionMatrix.abs_sub_le_sqrt_matthewsDenomSq`,
  `ProbabilityTheory.ConfusionMatrix.matthewsCorr_eq_one_iff`,
  `ProbabilityTheory.ConfusionMatrix.matthewsCorr_eq_neg_one_iff`: exact rate-complement laws,
  class-prior decomposition of accuracy, balanced-class coincidence, unit-score characterizations,
  $F_1$ harmonic-mean identity, and Matthews Lagrange identity and correlation characterizations.
- `ProbabilityTheory.confusionMatrixOfClassifier`,
  `ProbabilityTheory.total_confusionMatrixOfClassifier`,
  `ProbabilityTheory.posTotal_confusionMatrixOfClassifier`,
  `ProbabilityTheory.negTotal_confusionMatrixOfClassifier`,
  `ProbabilityTheory.accuracy_confusionMatrixOfClassifier_eq`,
  `ProbabilityTheory.confusionMatrixOfClassifier_swap`,
  `ProbabilityTheory.confusionMatrixOfClassifier_neg_right`,
  `ProbabilityTheory.confusionMatrixOfClassifier_neg_left`,
  `ProbabilityTheory.confusionMatrixOfClassifier_neg_both`,
  `ProbabilityTheory.confusionMatrixOfClassifier_comp_equiv`: empirical confusion matrix of a
  Boolean classifier on a finite sample, symmetries, and exact accuracy/MCC bridges.
- `ProbabilityTheory.exists_nontrivial_balanced_confusionMatrix`,
  `ProbabilityTheory.exists_nontrivial_imbalanced_confusionMatrix`,
  `ProbabilityTheory.exists_nontrivial_confusionMatrixOfClassifier`,
  `ProbabilityTheory.exists_confusionMatrix_guard_sharpness`: concrete balanced, imbalanced
  ($\mathrm{BalancedAccuracy} \ne \mathrm{Accuracy}$), empirical, and denominator-guard
  witnesses.

## References

* Andrés Corrada-Emmanuel, *Streaming algorithms for evaluating noisy judges on unlabeled data
  -- binary classification*, arXiv:2306.01726 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

/-! ### Matthews correlation for real weights -/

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
  exact Real.abs_le_sqrt (sub_nonneg.mp hdiff)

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
    have hdet : 0 < tp * tn - fp * fn := h ▸ hsqrt
    have hp := lt_of_le_of_lt (mul_nonneg hfp hfn) (sub_pos.mp hdet)
    have ht : 0 < tp + tn + fp + fn := by
      have : 0 < tp := pos_of_mul_pos_left hp htn
      positivity
    have hz := (matthewsDenomSq_sub_sq tp tn fp fn).symm.trans (sub_eq_zero.mpr hsq.symm)
    have hcub := (mul_eq_zero.mp hz).resolve_left ht.ne'
    have hsum : tp * tn * (fp + fn) + fp * fn * (tp + tn) = 0 := by
      convert hcub using 1
      ring
    have hdiag := (add_eq_zero_iff_of_nonneg
      (mul_nonneg hp.le (add_nonneg hfp hfn)) (mul_nonneg (mul_nonneg hfp hfn)
        (add_nonneg htp htn))).mp hsum
    exact (add_eq_zero_iff_of_nonneg hfp hfn).mp ((mul_eq_zero.mp hdiag.1).resolve_left hp.ne')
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

/-! ### Natural-count confusion matrices -/

/-- Four-entry binary confusion matrix recording true positives (`tp`), false negatives (`fn`),
false positives (`fp`), and true negatives (`tn`). -/
@[ext]
structure ConfusionMatrix where
  /-- True positive count $\mathrm{TP}$. -/
  tp : ℕ
  /-- False negative count $\mathrm{FN}$. -/
  fn : ℕ
  /-- False positive count $\mathrm{FP}$. -/
  fp : ℕ
  /-- True negative count $\mathrm{TN}$. -/
  tn : ℕ
  deriving DecidableEq, Repr

namespace ConfusionMatrix

/-- Eta expansion identity for `ProbabilityTheory.ConfusionMatrix`. -/
@[simp]
lemma eta (cm : ConfusionMatrix) : ConfusionMatrix.mk cm.tp cm.fn cm.fp cm.tn = cm := rfl

/-! ### Marginal Counts and Total Sample Size -/

section Counts

/-- Total actual positive count $\mathrm{P} = \mathrm{TP} + \mathrm{FN}$. -/
@[expose] def posTotal (cm : ConfusionMatrix) : ℕ := cm.tp + cm.fn

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.posTotal`. -/
lemma posTotal_def (cm : ConfusionMatrix) : cm.posTotal = cm.tp + cm.fn := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.posTotal`. -/
@[simp, grind =]
lemma posTotal_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).posTotal = tp + fn := rfl

/-- Total actual negative count $\mathrm{N} = \mathrm{FP} + \mathrm{TN}$. -/
@[expose] def negTotal (cm : ConfusionMatrix) : ℕ := cm.fp + cm.tn

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.negTotal`. -/
lemma negTotal_def (cm : ConfusionMatrix) : cm.negTotal = cm.fp + cm.tn := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.negTotal`. -/
@[simp, grind =]
lemma negTotal_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).negTotal = fp + tn := rfl

/-- Total predicted positive count $\widehat{\mathrm{P}} = \mathrm{TP} + \mathrm{FP}$. -/
@[expose] def predPosTotal (cm : ConfusionMatrix) : ℕ := cm.tp + cm.fp

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.predPosTotal`. -/
lemma predPosTotal_def (cm : ConfusionMatrix) : cm.predPosTotal = cm.tp + cm.fp := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.predPosTotal`. -/
@[simp, grind =]
lemma predPosTotal_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).predPosTotal = tp + fp := rfl

/-- Total predicted negative count $\widehat{\mathrm{N}} = \mathrm{FN} + \mathrm{TN}$. -/
@[expose] def predNegTotal (cm : ConfusionMatrix) : ℕ := cm.fn + cm.tn

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.predNegTotal`. -/
lemma predNegTotal_def (cm : ConfusionMatrix) : cm.predNegTotal = cm.fn + cm.tn := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.predNegTotal`. -/
@[simp, grind =]
lemma predNegTotal_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).predNegTotal = fn + tn := rfl

/-- Total sample count $\mathrm{Total} = \mathrm{TP} + \mathrm{FN} + \mathrm{FP} + \mathrm{TN}$. -/
@[expose] def total (cm : ConfusionMatrix) : ℕ := cm.tp + cm.fn + cm.fp + cm.tn

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.total`. -/
lemma total_def (cm : ConfusionMatrix) : cm.total = cm.tp + cm.fn + cm.fp + cm.tn := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.total`. -/
@[simp, grind =]
lemma total_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).total = tp + fn + fp + tn := rfl

/-- Sum of actual positive and actual negative counts equals `total`. -/
@[simp, grind =]
theorem posTotal_add_negTotal_eq_total (cm : ConfusionMatrix) :
    cm.posTotal + cm.negTotal = cm.total := by
  rw [posTotal_def, negTotal_def, total_def]; omega

/-- Sum of predicted positive and predicted negative counts equals `total`. -/
@[simp, grind =]
theorem predPosTotal_add_predNegTotal_eq_total (cm : ConfusionMatrix) :
    cm.predPosTotal + cm.predNegTotal = cm.total := by
  rw [predPosTotal_def, predNegTotal_def, total_def]; omega

/-- Decomposition of `total` into actual positive and actual negative totals. -/
theorem total_eq_posTotal_add_negTotal (cm : ConfusionMatrix) :
    cm.total = cm.posTotal + cm.negTotal :=
  cm.posTotal_add_negTotal_eq_total.symm

/-- Decomposition of `total` into predicted positive and predicted negative totals. -/
theorem total_eq_predPosTotal_add_predNegTotal (cm : ConfusionMatrix) :
    cm.total = cm.predPosTotal + cm.predNegTotal :=
  cm.predPosTotal_add_predNegTotal_eq_total.symm

/-- True positives are bounded above by `posTotal`. -/
lemma tp_le_posTotal (cm : ConfusionMatrix) : cm.tp ≤ cm.posTotal := by
  rw [posTotal_def]; omega

/-- False negatives are bounded above by `posTotal`. -/
lemma fn_le_posTotal (cm : ConfusionMatrix) : cm.fn ≤ cm.posTotal := by
  rw [posTotal_def]; omega

/-- False positives are bounded above by `negTotal`. -/
lemma fp_le_negTotal (cm : ConfusionMatrix) : cm.fp ≤ cm.negTotal := by
  rw [negTotal_def]; omega

/-- True negatives are bounded above by `negTotal`. -/
lemma tn_le_negTotal (cm : ConfusionMatrix) : cm.tn ≤ cm.negTotal := by
  rw [negTotal_def]; omega

/-- True positives are bounded above by `predPosTotal`. -/
lemma tp_le_predPosTotal (cm : ConfusionMatrix) : cm.tp ≤ cm.predPosTotal := by
  rw [predPosTotal_def]; omega

/-- False positives are bounded above by `predPosTotal`. -/
lemma fp_le_predPosTotal (cm : ConfusionMatrix) : cm.fp ≤ cm.predPosTotal := by
  rw [predPosTotal_def]; omega

/-- False negatives are bounded above by `predNegTotal`. -/
lemma fn_le_predNegTotal (cm : ConfusionMatrix) : cm.fn ≤ cm.predNegTotal := by
  rw [predNegTotal_def]; omega

/-- True negatives are bounded above by `predNegTotal`. -/
lemma tn_le_predNegTotal (cm : ConfusionMatrix) : cm.tn ≤ cm.predNegTotal := by
  rw [predNegTotal_def]; omega

/-- Correct classifications `tp + tn` are bounded above by `total`. -/
lemma tp_add_tn_le_total (cm : ConfusionMatrix) : cm.tp + cm.tn ≤ cm.total := by
  rw [total_def]; omega

/-- Misclassifications `fp + fn` are bounded above by `total`. -/
lemma fp_add_fn_le_total (cm : ConfusionMatrix) : cm.fp + cm.fn ≤ cm.total := by
  rw [total_def]; omega

/-- Actual positive count `posTotal` is bounded above by `total`. -/
lemma posTotal_le_total (cm : ConfusionMatrix) : cm.posTotal ≤ cm.total := by
  rw [total_eq_posTotal_add_negTotal]; omega

/-- Actual negative count `negTotal` is bounded above by `total`. -/
lemma negTotal_le_total (cm : ConfusionMatrix) : cm.negTotal ≤ cm.total := by
  rw [total_eq_posTotal_add_negTotal]; omega

/-- Predicted positive count `predPosTotal` is bounded above by `total`. -/
lemma predPosTotal_le_total (cm : ConfusionMatrix) : cm.predPosTotal ≤ cm.total := by
  rw [total_eq_predPosTotal_add_predNegTotal]; omega

/-- Predicted negative count `predNegTotal` is bounded above by `total`. -/
lemma predNegTotal_le_total (cm : ConfusionMatrix) : cm.predNegTotal ≤ cm.total := by
  rw [total_eq_predPosTotal_add_predNegTotal]; omega

/-- Positivity of `posTotal` implies positivity of `total`. -/
lemma total_pos_of_posTotal_pos (cm : ConfusionMatrix) (h : 0 < cm.posTotal) : 0 < cm.total :=
  lt_of_lt_of_le h cm.posTotal_le_total

/-- Positivity of `negTotal` implies positivity of `total`. -/
lemma total_pos_of_negTotal_pos (cm : ConfusionMatrix) (h : 0 < cm.negTotal) : 0 < cm.total :=
  lt_of_lt_of_le h cm.negTotal_le_total

/-- Positivity of `predPosTotal` implies positivity of `total`. -/
lemma total_pos_of_predPosTotal_pos (cm : ConfusionMatrix) (h : 0 < cm.predPosTotal) :
    0 < cm.total :=
  lt_of_lt_of_le h cm.predPosTotal_le_total

/-- Positivity of `predNegTotal` implies positivity of `total`. -/
lemma total_pos_of_predNegTotal_pos (cm : ConfusionMatrix) (h : 0 < cm.predNegTotal) :
    0 < cm.total :=
  lt_of_lt_of_le h cm.predNegTotal_le_total

end Counts

/-! ### Real-Valued Binary Classification Metrics -/

section Metrics

/-- Overall classification accuracy $(\mathrm{TP} + \mathrm{TN}) / \mathrm{Total}$ (returning $0$
when $\mathrm{Total} = 0$ by totalized division). -/
@[expose] noncomputable def accuracy (cm : ConfusionMatrix) : ℝ :=
  (cm.tp + cm.tn : ℝ) / (cm.total : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.accuracy`. -/
lemma accuracy_def (cm : ConfusionMatrix) :
    cm.accuracy = (cm.tp + cm.tn : ℝ) / (cm.total : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.accuracy`. -/
@[simp, grind =]
lemma accuracy_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).accuracy = (tp + tn : ℝ) / (tp + fn + fp + tn : ℝ) := by
  simp [accuracy_def]

/-- True positive rate (sensitivity / recall) $\mathrm{TPR} = \mathrm{TP} / \mathrm{P}$
(returning $0$ when $\mathrm{P} = 0$). -/
@[expose] noncomputable def truePositiveRate (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / (cm.posTotal : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.truePositiveRate`. -/
lemma truePositiveRate_def (cm : ConfusionMatrix) :
    cm.truePositiveRate = (cm.tp : ℝ) / (cm.posTotal : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.truePositiveRate`. -/
@[simp, grind =]
lemma truePositiveRate_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).truePositiveRate = (tp : ℝ) / (tp + fn : ℝ) := by
  simp [truePositiveRate_def]

/-- True negative rate (specificity) $\mathrm{TNR} = \mathrm{TN} / \mathrm{N}$ (returning $0$ when
$\mathrm{N} = 0$). -/
@[expose] noncomputable def trueNegativeRate (cm : ConfusionMatrix) : ℝ :=
  (cm.tn : ℝ) / (cm.negTotal : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.trueNegativeRate`. -/
lemma trueNegativeRate_def (cm : ConfusionMatrix) :
    cm.trueNegativeRate = (cm.tn : ℝ) / (cm.negTotal : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.trueNegativeRate`. -/
@[simp, grind =]
lemma trueNegativeRate_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).trueNegativeRate = (tn : ℝ) / (fp + tn : ℝ) := by
  simp [trueNegativeRate_def]

/-- False positive rate (fall-out) $\mathrm{FPR} = \mathrm{FP} / \mathrm{N}$ (returning $0$ when
$\mathrm{N} = 0$). -/
@[expose] noncomputable def falsePositiveRate (cm : ConfusionMatrix) : ℝ :=
  (cm.fp : ℝ) / (cm.negTotal : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.falsePositiveRate`. -/
lemma falsePositiveRate_def (cm : ConfusionMatrix) :
    cm.falsePositiveRate = (cm.fp : ℝ) / (cm.negTotal : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.falsePositiveRate`. -/
@[simp, grind =]
lemma falsePositiveRate_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).falsePositiveRate = (fp : ℝ) / (fp + tn : ℝ) := by
  simp [falsePositiveRate_def]

/-- False negative rate (miss rate) $\mathrm{FNR} = \mathrm{FN} / \mathrm{P}$ (returning $0$ when
$\mathrm{P} = 0$). -/
@[expose] noncomputable def falseNegativeRate (cm : ConfusionMatrix) : ℝ :=
  (cm.fn : ℝ) / (cm.posTotal : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.falseNegativeRate`. -/
lemma falseNegativeRate_def (cm : ConfusionMatrix) :
    cm.falseNegativeRate = (cm.fn : ℝ) / (cm.posTotal : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.falseNegativeRate`. -/
@[simp, grind =]
lemma falseNegativeRate_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).falseNegativeRate = (fn : ℝ) / (tp + fn : ℝ) := by
  simp [falseNegativeRate_def]

/-- Balanced accuracy $(\mathrm{TPR} + \mathrm{TNR}) / 2$. -/
@[expose] noncomputable def balancedAccuracy (cm : ConfusionMatrix) : ℝ :=
  (cm.truePositiveRate + cm.trueNegativeRate) / 2

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.balancedAccuracy`. -/
lemma balancedAccuracy_def (cm : ConfusionMatrix) :
    cm.balancedAccuracy = (cm.truePositiveRate + cm.trueNegativeRate) / 2 := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.balancedAccuracy`. -/
@[simp, grind =]
lemma balancedAccuracy_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).balancedAccuracy =
      ((tp : ℝ) / (tp + fn : ℝ) + (tn : ℝ) / (fp + tn : ℝ)) / 2 := by
  simp [balancedAccuracy_def]

/-- Positive predictive value (precision) $\mathrm{PPV} = \mathrm{TP} / \widehat{\mathrm{P}}$
(returning $0$ when $\widehat{\mathrm{P}} = 0$). -/
@[expose] noncomputable def precision (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / (cm.predPosTotal : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.precision`. -/
lemma precision_def (cm : ConfusionMatrix) :
    cm.precision = (cm.tp : ℝ) / (cm.predPosTotal : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.precision`. -/
@[simp, grind =]
lemma precision_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).precision = (tp : ℝ) / (tp + fp : ℝ) := by
  simp [precision_def]

/-- Sorensen--Dice / $F_1$ score $2 \mathrm{TP} / (2 \mathrm{TP} + \mathrm{FP} + \mathrm{FN})$
(returning $0$ when $2 \mathrm{TP} + \mathrm{FP} + \mathrm{FN} = 0$). -/
@[expose] noncomputable def f1Score (cm : ConfusionMatrix) : ℝ :=
  (2 * cm.tp : ℝ) / (2 * cm.tp + cm.fp + cm.fn : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.f1Score`. -/
lemma f1Score_def (cm : ConfusionMatrix) :
    cm.f1Score = (2 * cm.tp : ℝ) / (2 * cm.tp + cm.fp + cm.fn : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.f1Score`. -/
@[simp, grind =]
lemma f1Score_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).f1Score = (2 * tp : ℝ) / (2 * tp + fp + fn : ℝ) := by
  simp [f1Score_def]

/-- Squared marginal product
$\widehat{\mathrm{P}} \cdot \mathrm{P} \cdot \mathrm{N} \cdot \widehat{\mathrm{N}}$
in the denominator of `matthewsCorr`. -/
@[expose] def matthewsDenomSq (cm : ConfusionMatrix) : ℕ :=
  cm.predPosTotal * cm.posTotal * cm.negTotal * cm.predNegTotal

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.matthewsDenomSq`. -/
lemma matthewsDenomSq_def (cm : ConfusionMatrix) :
    cm.matthewsDenomSq = cm.predPosTotal * cm.posTotal * cm.negTotal * cm.predNegTotal := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.matthewsDenomSq`. -/
@[simp, grind =]
lemma matthewsDenomSq_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).matthewsDenomSq =
      (tp + fp) * (tp + fn) * (fp + tn) * (fn + tn) := rfl

/-- Positivity of `matthewsDenomSq` holds iff all four marginal totals are positive. -/
lemma matthewsDenomSq_pos_iff (cm : ConfusionMatrix) :
    0 < cm.matthewsDenomSq ↔
      0 < cm.predPosTotal ∧ 0 < cm.posTotal ∧ 0 < cm.negTotal ∧ 0 < cm.predNegTotal := by
  rw [matthewsDenomSq_def]
  simp only [mul_eq_zero, Nat.pos_iff_ne_zero, ne_eq, not_or]
  tauto

/-- Matthews correlation coefficient (Yule's $\phi$-coefficient)
$(\mathrm{TP}\cdot\mathrm{TN} - \mathrm{FP}\cdot\mathrm{FN}) /
\sqrt{\widehat{\mathrm{P}}\,\mathrm{P}\,\mathrm{N}\,\widehat{\mathrm{N}}}$
(returning $0$ when `matthewsDenomSq = 0` by totalized division). -/
@[expose] noncomputable def matthewsCorr (cm : ConfusionMatrix) : ℝ :=
  ((cm.tp : ℝ) * (cm.tn : ℝ) - (cm.fp : ℝ) * (cm.fn : ℝ)) /
    Real.sqrt (cm.matthewsDenomSq : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.ConfusionMatrix.matthewsCorr`. -/
lemma matthewsCorr_def (cm : ConfusionMatrix) :
    cm.matthewsCorr =
      ((cm.tp : ℝ) * (cm.tn : ℝ) - (cm.fp : ℝ) * (cm.fn : ℝ)) /
        Real.sqrt (cm.matthewsDenomSq : ℝ) := rfl

/-- Constructor evaluation of `ProbabilityTheory.ConfusionMatrix.matthewsCorr`. -/
@[simp, grind =]
lemma matthewsCorr_mk (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fn fp tn).matthewsCorr =
      ((tp : ℝ) * (tn : ℝ) - (fp : ℝ) * (fn : ℝ)) /
        Real.sqrt (((tp + fp : ℝ) * (tp + fn : ℝ) * (fp + tn : ℝ) * (fn + tn : ℝ))) := by
  simp only [matthewsCorr_def, matthewsDenomSq_mk]
  push_cast
  rfl

end Metrics

/-! ### Unconditional `[0, 1]` Bounds -/

section Bounds

private lemma nat_div_le_one {a b : ℕ} (hab : a ≤ b) : (a : ℝ) / (b : ℝ) ≤ 1 := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))]
    exact Nat.cast_le.mpr hab

/-- Unconditional nonnegativity of `accuracy`. -/
theorem accuracy_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.accuracy := by
  rw [accuracy_def]; positivity

/-- Unconditional upper bound `accuracy ≤ 1`. -/
theorem accuracy_le_one (cm : ConfusionMatrix) : cm.accuracy ≤ 1 := by
  rw [accuracy_def, ← Nat.cast_add]
  exact nat_div_le_one cm.tp_add_tn_le_total

/-- Unconditional unit-interval membership `accuracy ∈ [0, 1]`. -/
theorem accuracy_mem_Icc (cm : ConfusionMatrix) : cm.accuracy ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.accuracy_nonneg, cm.accuracy_le_one⟩

/-- Unconditional nonnegativity of `truePositiveRate`. -/
theorem truePositiveRate_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.truePositiveRate := by
  rw [truePositiveRate_def]; positivity

/-- Unconditional upper bound `truePositiveRate ≤ 1`. -/
theorem truePositiveRate_le_one (cm : ConfusionMatrix) : cm.truePositiveRate ≤ 1 := by
  rw [truePositiveRate_def]
  exact nat_div_le_one cm.tp_le_posTotal

/-- Unconditional unit-interval membership `truePositiveRate ∈ [0, 1]`. -/
theorem truePositiveRate_mem_Icc (cm : ConfusionMatrix) :
    cm.truePositiveRate ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.truePositiveRate_nonneg, cm.truePositiveRate_le_one⟩

/-- Unconditional nonnegativity of `trueNegativeRate`. -/
theorem trueNegativeRate_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.trueNegativeRate := by
  rw [trueNegativeRate_def]; positivity

/-- Unconditional upper bound `trueNegativeRate ≤ 1`. -/
theorem trueNegativeRate_le_one (cm : ConfusionMatrix) : cm.trueNegativeRate ≤ 1 := by
  rw [trueNegativeRate_def]
  exact nat_div_le_one cm.tn_le_negTotal

/-- Unconditional unit-interval membership `trueNegativeRate ∈ [0, 1]`. -/
theorem trueNegativeRate_mem_Icc (cm : ConfusionMatrix) :
    cm.trueNegativeRate ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.trueNegativeRate_nonneg, cm.trueNegativeRate_le_one⟩

/-- Unconditional nonnegativity of `falsePositiveRate`. -/
theorem falsePositiveRate_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.falsePositiveRate := by
  rw [falsePositiveRate_def]; positivity

/-- Unconditional upper bound `falsePositiveRate ≤ 1`. -/
theorem falsePositiveRate_le_one (cm : ConfusionMatrix) : cm.falsePositiveRate ≤ 1 := by
  rw [falsePositiveRate_def]
  exact nat_div_le_one cm.fp_le_negTotal

/-- Unconditional unit-interval membership `falsePositiveRate ∈ [0, 1]`. -/
theorem falsePositiveRate_mem_Icc (cm : ConfusionMatrix) :
    cm.falsePositiveRate ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.falsePositiveRate_nonneg, cm.falsePositiveRate_le_one⟩

/-- Unconditional nonnegativity of `falseNegativeRate`. -/
theorem falseNegativeRate_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.falseNegativeRate := by
  rw [falseNegativeRate_def]; positivity

/-- Unconditional upper bound `falseNegativeRate ≤ 1`. -/
theorem falseNegativeRate_le_one (cm : ConfusionMatrix) : cm.falseNegativeRate ≤ 1 := by
  rw [falseNegativeRate_def]
  exact nat_div_le_one cm.fn_le_posTotal

/-- Unconditional unit-interval membership `falseNegativeRate ∈ [0, 1]`. -/
theorem falseNegativeRate_mem_Icc (cm : ConfusionMatrix) :
    cm.falseNegativeRate ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.falseNegativeRate_nonneg, cm.falseNegativeRate_le_one⟩

/-- Unconditional nonnegativity of `balancedAccuracy`. -/
theorem balancedAccuracy_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.balancedAccuracy := by
  rw [balancedAccuracy_def]
  linarith [cm.truePositiveRate_nonneg, cm.trueNegativeRate_nonneg]

/-- Unconditional upper bound `balancedAccuracy ≤ 1`. -/
theorem balancedAccuracy_le_one (cm : ConfusionMatrix) : cm.balancedAccuracy ≤ 1 := by
  rw [balancedAccuracy_def]
  linarith [cm.truePositiveRate_le_one, cm.trueNegativeRate_le_one]

/-- Unconditional unit-interval membership `balancedAccuracy ∈ [0, 1]`. -/
theorem balancedAccuracy_mem_Icc (cm : ConfusionMatrix) :
    cm.balancedAccuracy ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.balancedAccuracy_nonneg, cm.balancedAccuracy_le_one⟩

/-- Unconditional nonnegativity of `precision`. -/
theorem precision_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.precision := by
  rw [precision_def]; positivity

/-- Unconditional upper bound `precision ≤ 1`. -/
theorem precision_le_one (cm : ConfusionMatrix) : cm.precision ≤ 1 := by
  rw [precision_def]
  exact nat_div_le_one cm.tp_le_predPosTotal

/-- Unconditional unit-interval membership `precision ∈ [0, 1]`. -/
theorem precision_mem_Icc (cm : ConfusionMatrix) : cm.precision ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.precision_nonneg, cm.precision_le_one⟩

/-- Unconditional nonnegativity of `f1Score`. -/
theorem f1Score_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.f1Score := by
  rw [f1Score_def]; positivity

/-- Unconditional upper bound `f1Score ≤ 1`. -/
theorem f1Score_le_one (cm : ConfusionMatrix) : cm.f1Score ≤ 1 := by
  rw [f1Score_def]
  have hle : 2 * cm.tp ≤ 2 * cm.tp + cm.fp + cm.fn := by omega
  have hcast := nat_div_le_one hle
  push_cast at hcast
  exact hcast

/-- Unconditional unit-interval membership `f1Score ∈ [0, 1]`. -/
theorem f1Score_mem_Icc (cm : ConfusionMatrix) : cm.f1Score ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cm.f1Score_nonneg, cm.f1Score_le_one⟩

end Bounds

/-! ### Guarded Identities and Boundary Characterizations -/

section Identities

/-- Complement law $\mathrm{TPR} + \mathrm{FNR} = 1$ whenever actual positives are nonempty
($0 < \mathrm{P}$). -/
theorem truePositiveRate_add_falseNegativeRate (cm : ConfusionMatrix) (h : 0 < cm.posTotal) :
    cm.truePositiveRate + cm.falseNegativeRate = 1 := by
  rw [truePositiveRate_def, falseNegativeRate_def, ← add_div, ← Nat.cast_add, ← posTotal_def]
  exact div_self (Nat.cast_ne_zero.mpr h.ne')

/-- Complement law $\mathrm{TNR} + \mathrm{FPR} = 1$ whenever actual negatives are nonempty
($0 < \mathrm{N}$). -/
theorem trueNegativeRate_add_falsePositiveRate (cm : ConfusionMatrix) (h : 0 < cm.negTotal) :
    cm.trueNegativeRate + cm.falsePositiveRate = 1 := by
  rw [trueNegativeRate_def, falsePositiveRate_def, ← add_div, ← Nat.cast_add,
    add_comm cm.tn cm.fp, ← negTotal_def]
  exact div_self (Nat.cast_ne_zero.mpr h.ne')

/-- Class-prior decomposition of accuracy into a convex combination of `truePositiveRate` and
`trueNegativeRate` whenever both actual classes are nonempty ($0 < \mathrm{P}$ and
$0 < \mathrm{N}$). -/
theorem accuracy_eq_weighted_tpr_tnr (cm : ConfusionMatrix)
    (hpos : 0 < cm.posTotal) (hneg : 0 < cm.negTotal) :
    cm.accuracy =
      (cm.posTotal : ℝ) / (cm.total : ℝ) * cm.truePositiveRate +
        (cm.negTotal : ℝ) / (cm.total : ℝ) * cm.trueNegativeRate := by
  have hposR : (cm.posTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hnegR : (cm.negTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hneg.ne'
  have htotR : (cm.total : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (cm.total_pos_of_posTotal_pos hpos).ne'
  rw [accuracy_def, truePositiveRate_def, trueNegativeRate_def]
  field_simp [hposR, hnegR, htotR]

/-- On balanced datasets ($0 < \mathrm{P}$ and $\mathrm{P} = \mathrm{N}$), `accuracy` equals
`balancedAccuracy`. -/
theorem accuracy_eq_balancedAccuracy_of_balanced (cm : ConfusionMatrix)
    (hpos : 0 < cm.posTotal) (hbal : cm.posTotal = cm.negTotal) :
    cm.accuracy = cm.balancedAccuracy := by
  have hneg : 0 < cm.negTotal := hbal ▸ hpos
  rw [cm.accuracy_eq_weighted_tpr_tnr hpos hneg, balancedAccuracy_def]
  have htot : (cm.total : ℝ) = 2 * (cm.posTotal : ℝ) := by
    rw [cm.total_eq_posTotal_add_negTotal, hbal, Nat.cast_add, two_mul]
  have hposR : (cm.posTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [← hbal, htot]
  field_simp [hposR]

/-- When $0 < \mathrm{Total}$, `accuracy = 1` if and only if there are zero false positives and zero
false negatives. -/
theorem accuracy_eq_one_iff (cm : ConfusionMatrix) (htot : 0 < cm.total) :
    cm.accuracy = 1 ↔ cm.fp = 0 ∧ cm.fn = 0 := by
  have htotR : (cm.total : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htot.ne'
  rw [accuracy_def, div_eq_one_iff_eq htotR, ← Nat.cast_add, Nat.cast_inj, total_def]
  omega

/-- When $0 < \mathrm{Total}$, `accuracy = 0` if and only if there are zero true positives and zero
true negatives. -/
theorem accuracy_eq_zero_iff (cm : ConfusionMatrix) (htot : 0 < cm.total) :
    cm.accuracy = 0 ↔ cm.tp = 0 ∧ cm.tn = 0 := by
  have htotR : (cm.total : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htot.ne'
  rw [accuracy_def, div_eq_zero_iff]
  simp only [htotR, or_false]
  rw [← Nat.cast_add, Nat.cast_eq_zero]
  omega

/-- When both actual classes are nonempty ($0 < \mathrm{P}$ and $0 < \mathrm{N}$),
`balancedAccuracy = 1` if and only if there are zero false positives and zero false negatives. -/
theorem balancedAccuracy_eq_one_iff (cm : ConfusionMatrix)
    (hpos : 0 < cm.posTotal) (hneg : 0 < cm.negTotal) :
    cm.balancedAccuracy = 1 ↔ cm.fp = 0 ∧ cm.fn = 0 := by
  have hposR : (cm.posTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hnegR : (cm.negTotal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hneg.ne'
  have htpr_le : cm.truePositiveRate ≤ 1 := cm.truePositiveRate_le_one
  have htnr_le : cm.trueNegativeRate ≤ 1 := cm.trueNegativeRate_le_one
  have hbal_iff : cm.balancedAccuracy = 1 ↔
      cm.truePositiveRate = 1 ∧ cm.trueNegativeRate = 1 := by
    rw [balancedAccuracy_def]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [hbal_iff, truePositiveRate_def, trueNegativeRate_def,
    div_eq_one_iff_eq hposR, div_eq_one_iff_eq hnegR,
    Nat.cast_inj, Nat.cast_inj, posTotal_def, negTotal_def]
  omega

/-- With a true positive, both marginal counts and the sum of precision and recall are
positive, so the harmonic-mean formula for `f1Score` has no zero denominators. -/
theorem f1Score_eq_two_mul_precision_mul_tpr_div (cm : ConfusionMatrix) (htp : 0 < cm.tp) :
    cm.f1Score =
      2 * cm.precision * cm.truePositiveRate / (cm.precision + cm.truePositiveRate) := by
  have hpred : 0 < (cm.predPosTotal : ℝ) := Nat.cast_pos.mpr (htp.trans_le cm.tp_le_predPosTotal)
  have hpos : 0 < (cm.posTotal : ℝ) := Nat.cast_pos.mpr (htp.trans_le cm.tp_le_posTotal)
  have ht : 0 < (cm.tp : ℝ) := Nat.cast_pos.mpr htp
  rw [f1Score_def, precision_def, truePositiveRate_def]
  have hsum : (cm.posTotal : ℝ) + cm.predPosTotal = 2 * cm.tp + cm.fp + cm.fn := by
    rw [posTotal_def, predPosTotal_def]
    push_cast
    ring
  rw [← hsum]
  field_simp

/-- When the actual and predicted positive counts have positive sum, `f1Score` vanishes
exactly when there are no true positives. -/
theorem f1Score_eq_zero_iff (cm : ConfusionMatrix) (h : 0 < cm.posTotal + cm.predPosTotal) :
    cm.f1Score = 0 ↔ cm.tp = 0 := by
  have hd : 0 < (2 * cm.tp + cm.fp + cm.fn : ℝ) := by
    rw [posTotal_def, predPosTotal_def] at h
    exact_mod_cast (show 0 < 2 * cm.tp + cm.fp + cm.fn by omega)
  rw [f1Score_def, div_eq_zero_iff]
  simp [hd.ne']

private theorem cast_matthewsDenomSq (cm : ConfusionMatrix) :
    (cm.matthewsDenomSq : ℝ) = ProbabilityTheory.matthewsDenomSq cm.tp cm.tn cm.fp cm.fn := by
  simp only [matthewsDenomSq_def, ProbabilityTheory.matthewsDenomSq_apply, predPosTotal_def,
    posTotal_def, negTotal_def, predNegTotal_def, Nat.cast_mul, Nat.cast_add,
    add_comm (cm.fp : ℝ) cm.tn, add_comm (cm.fn : ℝ) cm.tn]

private theorem matthewsCorr_eq_counts (cm : ConfusionMatrix) :
    cm.matthewsCorr = matthewsCorrCounts cm.tp cm.tn cm.fp cm.fn := by
  rw [matthewsCorr_def, cast_matthewsDenomSq, matthewsCorrCounts_apply]

/-- **Matthews Lagrange-type polynomial identity** for `ConfusionMatrix`:
exact decomposition of `(cm.matthewsDenomSq : ℝ) - (cm.tp * cm.tn - cm.fp * cm.fn) ^ 2`
into nonnegative products. -/
theorem matthewsDenomSq_sub_sq (cm : ConfusionMatrix) :
    (cm.matthewsDenomSq : ℝ) -
        ((cm.tp : ℝ) * (cm.tn : ℝ) - (cm.fp : ℝ) * (cm.fn : ℝ)) ^ 2 =
      (cm.total : ℝ) *
        ((cm.tp : ℝ) * cm.fp * cm.fn + cm.tp * cm.tn * cm.fp +
          cm.tp * cm.tn * cm.fn + cm.tn * cm.fp * cm.fn) := by
  rw [cast_matthewsDenomSq, ProbabilityTheory.matthewsDenomSq_sub_sq, total_def]
  push_cast
  ring

/-- Determinant bound `|(tp : ℝ) * tn - fp * fn| ≤ Real.sqrt cm.matthewsDenomSq`. -/
theorem abs_sub_le_sqrt_matthewsDenomSq (cm : ConfusionMatrix) :
    |(cm.tp : ℝ) * (cm.tn : ℝ) - (cm.fp : ℝ) * (cm.fn : ℝ)| ≤
      Real.sqrt (cm.matthewsDenomSq : ℝ) := by
  rw [cast_matthewsDenomSq]
  exact ProbabilityTheory.abs_sub_le_sqrt_matthewsDenomSq
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Unconditional correlation bound `cm.matthewsCorr ∈ [-1, 1]`. -/
theorem matthewsCorr_mem_Icc (cm : ConfusionMatrix) :
    cm.matthewsCorr ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [matthewsCorr_eq_counts]
  exact ProbabilityTheory.matthewsCorrCounts_mem_Icc
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- When `0 < cm.matthewsDenomSq`, `cm.matthewsCorr = 1 ↔ cm.fp = 0 ∧ cm.fn = 0`. -/
theorem matthewsCorr_eq_one_iff (cm : ConfusionMatrix) (hD : 0 < cm.matthewsDenomSq) :
    cm.matthewsCorr = 1 ↔ cm.fp = 0 ∧ cm.fn = 0 := by
  rw [matthewsCorr_eq_counts]
  have hd : 0 < ProbabilityTheory.matthewsDenomSq cm.tp cm.tn cm.fp cm.fn := by
    rw [← cast_matthewsDenomSq]
    exact Nat.cast_pos.mpr hD
  simpa only [Nat.cast_eq_zero] using ProbabilityTheory.matthewsCorrCounts_eq_one_iff
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd

/-- When `0 < cm.matthewsDenomSq`, `cm.matthewsCorr = -1 ↔ cm.tp = 0 ∧ cm.tn = 0`. -/
theorem matthewsCorr_eq_neg_one_iff (cm : ConfusionMatrix) (hD : 0 < cm.matthewsDenomSq) :
    cm.matthewsCorr = -1 ↔ cm.tp = 0 ∧ cm.tn = 0 := by
  rw [matthewsCorr_eq_counts]
  have hd : 0 < ProbabilityTheory.matthewsDenomSq cm.tp cm.tn cm.fp cm.fn := by
    rw [← cast_matthewsDenomSq]
    exact Nat.cast_pos.mpr hD
  simpa only [Nat.cast_eq_zero] using ProbabilityTheory.matthewsCorrCounts_eq_neg_one_iff
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd

/-- Swapping `fn` and `fp` preserves `matthewsCorr`. -/
theorem matthewsCorr_mk_swap (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tp fp fn tn).matthewsCorr =
      (ConfusionMatrix.mk tp fn fp tn).matthewsCorr := by
  simp only [matthewsCorr_mk]
  have hD :
      ((tp : ℝ) + fn) * ((tp : ℝ) + fp) * ((fn : ℝ) + tn) * ((fp : ℝ) + tn) =
        ((tp : ℝ) + fp) * ((tp : ℝ) + fn) * ((fp : ℝ) + tn) * ((fn : ℝ) + tn) := by
    ring
  rw [hD]
  ring

/-- Negating predicted labels (`(tp, fn, fp, tn) ↦ (fn, tp, tn, fp)`) negates `matthewsCorr`. -/
theorem matthewsCorr_mk_neg_right (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk fn tp tn fp).matthewsCorr =
      -(ConfusionMatrix.mk tp fn fp tn).matthewsCorr := by
  simp only [matthewsCorr_mk]
  have hD :
      ((fn : ℝ) + tn) * ((fn : ℝ) + tp) * ((tn : ℝ) + fp) * ((tp : ℝ) + fp) =
        ((tp : ℝ) + fp) * ((tp : ℝ) + fn) * ((fp : ℝ) + tn) * ((fn : ℝ) + tn) := by
    ring
  rw [hD]
  ring

/-- Negating truth labels (`(tp, fn, fp, tn) ↦ (fp, tn, tp, fn)`) negates `matthewsCorr`. -/
theorem matthewsCorr_mk_neg_left (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk fp tn tp fn).matthewsCorr =
      -(ConfusionMatrix.mk tp fn fp tn).matthewsCorr := by
  simp only [matthewsCorr_mk]
  have hD :
      ((fp : ℝ) + tp) * ((fp : ℝ) + tn) * ((tp : ℝ) + fn) * ((tn : ℝ) + fn) =
        ((tp : ℝ) + fp) * ((tp : ℝ) + fn) * ((fp : ℝ) + tn) * ((fn : ℝ) + tn) := by
    ring
  rw [hD]
  ring

/-- Simultaneously negating both labels (`(tp, fn, fp, tn) ↦ (tn, fp, fn, tp)`) preserves
`matthewsCorr`. -/
theorem matthewsCorr_mk_neg_both (tp fn fp tn : ℕ) :
    (ConfusionMatrix.mk tn fp fn tp).matthewsCorr =
      (ConfusionMatrix.mk tp fn fp tn).matthewsCorr := by
  simp only [matthewsCorr_mk]
  have hD :
      ((tn : ℝ) + fn) * ((tn : ℝ) + fp) * ((fn : ℝ) + tp) * ((fp : ℝ) + tp) =
        ((tp : ℝ) + fp) * ((tp : ℝ) + fn) * ((fp : ℝ) + tn) * ((fn : ℝ) + tn) := by
    ring
  rw [hD]
  ring

end Identities

end ConfusionMatrix

/-! ### Empirical Classifier Bridge -/

section EmpiricalClassifier

/-- Empirical binary confusion matrix induced by ground-truth labels `truth : ι → Bool` and
predicted labels `pred : ι → Bool` on a finite index type `ι`. -/
@[expose] def confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) : ConfusionMatrix where
  tp := (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = true).card
  fn := (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = false).card
  fp := (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = true).card
  tn := (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = false).card

/-- Unfolding lemma for `ProbabilityTheory.confusionMatrixOfClassifier`. -/
lemma confusionMatrixOfClassifier_def {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    confusionMatrixOfClassifier truth pred =
      { tp := (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = true).card
        fn := (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = false).card
        fp := (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = true).card
        tn := (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = false).card } := rfl

/-- True positive entry of `ProbabilityTheory.confusionMatrixOfClassifier`. -/
@[simp, grind =]
lemma tp_confusionMatrixOfClassifier {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).tp =
      (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = true).card := rfl

/-- False negative entry of `ProbabilityTheory.confusionMatrixOfClassifier`. -/
@[simp, grind =]
lemma fn_confusionMatrixOfClassifier {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).fn =
      (Finset.univ.filter fun i ↦ truth i = true ∧ pred i = false).card := rfl

/-- False positive entry of `ProbabilityTheory.confusionMatrixOfClassifier`. -/
@[simp, grind =]
lemma fp_confusionMatrixOfClassifier {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).fp =
      (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = true).card := rfl

/-- True negative entry of `ProbabilityTheory.confusionMatrixOfClassifier`. -/
@[simp, grind =]
lemma tn_confusionMatrixOfClassifier {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).tn =
      (Finset.univ.filter fun i ↦ truth i = false ∧ pred i = false).card := rfl

/-- Self-confusion matrix of a classifier `truth` against itself has zero off-diagonal counts. -/
theorem confusionMatrixOfClassifier_self {ι : Type*} [Fintype ι] (truth : ι → Bool) :
    confusionMatrixOfClassifier truth truth =
      ⟨(Finset.univ.filter fun i ↦ truth i = true).card, 0, 0,
        (Finset.univ.filter fun i ↦ truth i = false).card⟩ := by
  ext <;> simp [confusionMatrixOfClassifier_def]

/-- On an empty index type, `confusionMatrixOfClassifier` is the zero matrix. -/
theorem confusionMatrixOfClassifier_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (truth pred : ι → Bool) :
    confusionMatrixOfClassifier truth pred = ⟨0, 0, 0, 0⟩ := by
  ext <;> simp [confusionMatrixOfClassifier_def]

/-- Swapping `truth` and `pred` swaps `fn` and `fp` in `confusionMatrixOfClassifier`. -/
theorem confusionMatrixOfClassifier_swap {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    confusionMatrixOfClassifier pred truth =
      ⟨(confusionMatrixOfClassifier truth pred).tp,
        (confusionMatrixOfClassifier truth pred).fp,
        (confusionMatrixOfClassifier truth pred).fn,
        (confusionMatrixOfClassifier truth pred).tn⟩ := by
  ext <;> simp only [tp_confusionMatrixOfClassifier, fn_confusionMatrixOfClassifier,
    fp_confusionMatrixOfClassifier, tn_confusionMatrixOfClassifier, and_comm]

/-- Negating `pred` swaps `(tp, fn)` and `(fp, tn)` across rows in
`confusionMatrixOfClassifier`. -/
theorem confusionMatrixOfClassifier_neg_right {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    confusionMatrixOfClassifier truth (fun i ↦ !pred i) =
      ⟨(confusionMatrixOfClassifier truth pred).fn,
        (confusionMatrixOfClassifier truth pred).tp,
        (confusionMatrixOfClassifier truth pred).tn,
        (confusionMatrixOfClassifier truth pred).fp⟩ := by
  ext <;> simp [confusionMatrixOfClassifier_def]

/-- Negating `truth` swaps `(tp, fp)` and `(fn, tn)` across columns in
`confusionMatrixOfClassifier`. -/
theorem confusionMatrixOfClassifier_neg_left {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    confusionMatrixOfClassifier (fun i ↦ !truth i) pred =
      ⟨(confusionMatrixOfClassifier truth pred).fp,
        (confusionMatrixOfClassifier truth pred).tn,
        (confusionMatrixOfClassifier truth pred).tp,
        (confusionMatrixOfClassifier truth pred).fn⟩ := by
  ext <;> simp [confusionMatrixOfClassifier_def]

/-- Simultaneously negating both `truth` and `pred` reverses `tp ↔ tn` and `fn ↔ fp` in
`confusionMatrixOfClassifier`. -/
theorem confusionMatrixOfClassifier_neg_both {ι : Type*} [Fintype ι] (truth pred : ι → Bool) :
    confusionMatrixOfClassifier (fun i ↦ !truth i) (fun i ↦ !pred i) =
      ⟨(confusionMatrixOfClassifier truth pred).tn,
        (confusionMatrixOfClassifier truth pred).fp,
        (confusionMatrixOfClassifier truth pred).fn,
        (confusionMatrixOfClassifier truth pred).tp⟩ := by
  ext <;> simp [confusionMatrixOfClassifier_def]

private lemma card_filter_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i' ↦ p (e i')).card = (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun i' _ ↦ e i') ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i' hi'
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi'
  · intro i hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] using hi

/-- Reindexing by an equivalence preserves `confusionMatrixOfClassifier`. -/
theorem confusionMatrixOfClassifier_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (truth pred : ι → Bool) :
    confusionMatrixOfClassifier (truth ∘ e) (pred ∘ e) =
      confusionMatrixOfClassifier truth pred := by
  ext <;> simp only [tp_confusionMatrixOfClassifier, fn_confusionMatrixOfClassifier,
    fp_confusionMatrixOfClassifier, tn_confusionMatrixOfClassifier]
  · exact card_filter_comp_equiv e (fun i ↦ truth i = true ∧ pred i = true)
  · exact card_filter_comp_equiv e (fun i ↦ truth i = true ∧ pred i = false)
  · exact card_filter_comp_equiv e (fun i ↦ truth i = false ∧ pred i = true)
  · exact card_filter_comp_equiv e (fun i ↦ truth i = false ∧ pred i = false)

/-- Actual positive count of `confusionMatrixOfClassifier truth pred` equals the number of
ground-truth positives. -/
theorem posTotal_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).posTotal =
      (Finset.univ.filter fun i ↦ truth i = true).card := by
  let s := Finset.univ.filter fun i : ι ↦ truth i = true
  have htp : (confusionMatrixOfClassifier truth pred).tp =
      (s.filter fun i ↦ pred i = true).card := by
    rw [tp_confusionMatrixOfClassifier, Finset.filter_filter]
  have hfn : (confusionMatrixOfClassifier truth pred).fn =
      (s.filter fun i ↦ ¬ (pred i = true)).card := by
    rw [fn_confusionMatrixOfClassifier, Finset.filter_filter]
    simp only [Bool.not_eq_true]
  rw [ConfusionMatrix.posTotal_def, htp, hfn]
  exact s.card_filter_add_card_filter_not (fun i ↦ pred i = true)

/-- Actual negative count of `confusionMatrixOfClassifier truth pred` equals the number of
ground-truth negatives. -/
theorem negTotal_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).negTotal =
      (Finset.univ.filter fun i ↦ truth i = false).card := by
  let s := Finset.univ.filter fun i : ι ↦ truth i = false
  have hfp : (confusionMatrixOfClassifier truth pred).fp =
      (s.filter fun i ↦ pred i = true).card := by
    rw [fp_confusionMatrixOfClassifier, Finset.filter_filter]
  have htn : (confusionMatrixOfClassifier truth pred).tn =
      (s.filter fun i ↦ ¬ (pred i = true)).card := by
    rw [tn_confusionMatrixOfClassifier, Finset.filter_filter]
    simp only [Bool.not_eq_true]
  rw [ConfusionMatrix.negTotal_def, hfp, htn]
  exact s.card_filter_add_card_filter_not (fun i ↦ pred i = true)

/-- Predicted positive count of `confusionMatrixOfClassifier truth pred` equals the number of
predicted positives. -/
theorem predPosTotal_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).predPosTotal =
      (Finset.univ.filter fun i ↦ pred i = true).card := by
  let s := Finset.univ.filter fun i : ι ↦ pred i = true
  have htp : (confusionMatrixOfClassifier truth pred).tp =
      (s.filter fun i ↦ truth i = true).card := by
    rw [tp_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i; simp [and_comm]
  have hfp : (confusionMatrixOfClassifier truth pred).fp =
      (s.filter fun i ↦ ¬ (truth i = true)).card := by
    rw [fp_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i; simp [and_comm]
  rw [ConfusionMatrix.predPosTotal_def, htp, hfp]
  exact s.card_filter_add_card_filter_not (fun i ↦ truth i = true)

/-- Predicted negative count of `confusionMatrixOfClassifier truth pred` equals the number of
predicted negatives. -/
theorem predNegTotal_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).predNegTotal =
      (Finset.univ.filter fun i ↦ pred i = false).card := by
  let s := Finset.univ.filter fun i : ι ↦ pred i = false
  have hfn : (confusionMatrixOfClassifier truth pred).fn =
      (s.filter fun i ↦ truth i = true).card := by
    rw [fn_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i; simp [and_comm]
  have htn : (confusionMatrixOfClassifier truth pred).tn =
      (s.filter fun i ↦ ¬ (truth i = true)).card := by
    rw [tn_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i; simp [and_comm]
  rw [ConfusionMatrix.predNegTotal_def, hfn, htn]
  exact s.card_filter_add_card_filter_not (fun i ↦ truth i = true)

/-- Total count of `confusionMatrixOfClassifier truth pred` equals `Fintype.card ι`. -/
theorem total_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).total = Fintype.card ι := by
  rw [ConfusionMatrix.total_eq_posTotal_add_negTotal,
    posTotal_confusionMatrixOfClassifier, negTotal_confusionMatrixOfClassifier]
  have hneg : (Finset.univ.filter fun i : ι ↦ truth i = false) =
      Finset.univ.filter fun i : ι ↦ ¬ (truth i = true) := by
    ext i; simp [Bool.not_eq_true]
  rw [hneg, Finset.univ.card_filter_add_card_filter_not (fun i ↦ truth i = true),
    Finset.card_univ]

/-- Sum of true positives and true negatives of `confusionMatrixOfClassifier truth pred` equals
the number of exact agreements `truth i = pred i`. -/
theorem tp_add_tn_confusionMatrixOfClassifier {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).tp + (confusionMatrixOfClassifier truth pred).tn =
      (Finset.univ.filter fun i ↦ truth i = pred i).card := by
  let s := Finset.univ.filter fun i : ι ↦ truth i = pred i
  have htp : (confusionMatrixOfClassifier truth pred).tp =
      (s.filter fun i ↦ truth i = true).card := by
    rw [tp_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i
    cases h1 : truth i <;> cases h2 : pred i <;> simp [h1, h2]
  have htn : (confusionMatrixOfClassifier truth pred).tn =
      (s.filter fun i ↦ ¬ (truth i = true)).card := by
    rw [tn_confusionMatrixOfClassifier, Finset.filter_filter]
    congr 1; ext i
    cases h1 : truth i <;> cases h2 : pred i <;> simp [h1, h2]
  rw [htp, htn]
  exact s.card_filter_add_card_filter_not (fun i ↦ truth i = true)

/-- Accuracy of `confusionMatrixOfClassifier truth pred` coincides with
`ProbabilityTheory.classificationAccuracy Finset.univ truth pred`. -/
theorem accuracy_confusionMatrixOfClassifier_eq {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).accuracy =
      ProbabilityTheory.classificationAccuracy Finset.univ truth pred := by
  rw [ConfusionMatrix.accuracy_def, classificationAccuracy_apply,
    total_confusionMatrixOfClassifier, Finset.card_univ, ← Nat.cast_add,
    tp_add_tn_confusionMatrixOfClassifier]

/-- On a nonempty sample, `(confusionMatrixOfClassifier truth pred).accuracy = 1` iff
`pred = truth`. -/
theorem accuracy_confusionMatrixOfClassifier_eq_one_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).accuracy = 1 ↔ pred = truth := by
  have htot : 0 < (confusionMatrixOfClassifier truth pred).total := by
    rw [total_confusionMatrixOfClassifier]
    exact Fintype.card_pos
  rw [ConfusionMatrix.accuracy_eq_one_iff _ htot]
  simp only [fp_confusionMatrixOfClassifier, fn_confusionMatrixOfClassifier, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨hfp, hfn⟩
    ext i
    cases ht : truth i <;> cases hp : pred i
    · rfl
    · exact False.elim (hfp ht hp)
    · exact False.elim (hfn ht hp)
    · rfl
  · rintro rfl
    exact ⟨fun i ht hp ↦ by rw [ht] at hp; exact Bool.noConfusion hp,
      fun i ht hp ↦ by rw [ht] at hp; exact Bool.noConfusion hp⟩

/-- On a nonempty sample, `(confusionMatrixOfClassifier truth pred).accuracy = 0` iff
`pred i = !truth i` for all `i`. -/
theorem accuracy_confusionMatrixOfClassifier_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth pred).accuracy = 0 ↔ ∀ i, pred i = !truth i := by
  have htot : 0 < (confusionMatrixOfClassifier truth pred).total := by
    rw [total_confusionMatrixOfClassifier]
    exact Fintype.card_pos
  rw [ConfusionMatrix.accuracy_eq_zero_iff _ htot]
  simp only [tp_confusionMatrixOfClassifier, tn_confusionMatrixOfClassifier, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨htp, htn⟩ i
    cases ht : truth i <;> cases hp : pred i
    · exact False.elim (htn ht hp)
    · rfl
    · rfl
    · exact False.elim (htp ht hp)
  · intro h
    exact ⟨fun i ht hp ↦ by have := h i; simp_all,
      fun i ht hp ↦ by have := h i; simp_all⟩

/-- Non-degeneracy of `(confusionMatrixOfClassifier truth pred).matthewsDenomSq` holds iff both
`truth` and `pred` attain both `true` and `false`. -/
theorem matthewsDenomSq_confusionMatrixOfClassifier_pos_iff {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    0 < (confusionMatrixOfClassifier truth pred).matthewsDenomSq ↔
      (∃ i, truth i = true) ∧ (∃ i, truth i = false) ∧
        (∃ i, pred i = true) ∧ (∃ i, pred i = false) := by
  rw [ConfusionMatrix.matthewsDenomSq_pos_iff, predPosTotal_confusionMatrixOfClassifier,
    posTotal_confusionMatrixOfClassifier, negTotal_confusionMatrixOfClassifier,
    predNegTotal_confusionMatrixOfClassifier]
  have hpos_iff : ∀ p : ι → Bool, ∀ b : Bool,
      0 < (Finset.univ.filter fun i ↦ p i = b).card ↔ ∃ i, p i = b := by
    intro p b
    rw [Finset.card_pos]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  rw [hpos_iff pred true, hpos_iff truth true, hpos_iff truth false, hpos_iff pred false]
  tauto

/-- For non-constant `truth` and `pred`, `(confusionMatrixOfClassifier truth pred).matthewsCorr = 1`
if and only if `pred = truth`. -/
theorem matthewsCorr_confusionMatrixOfClassifier_eq_one_iff {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool)
    (htT : ∃ i, truth i = true) (htF : ∃ i, truth i = false)
    (hpT : ∃ i, pred i = true) (hpF : ∃ i, pred i = false) :
    (confusionMatrixOfClassifier truth pred).matthewsCorr = 1 ↔ pred = truth := by
  have hD : 0 < (confusionMatrixOfClassifier truth pred).matthewsDenomSq :=
    (matthewsDenomSq_confusionMatrixOfClassifier_pos_iff truth pred).mpr ⟨htT, htF, hpT, hpF⟩
  rw [ConfusionMatrix.matthewsCorr_eq_one_iff _ hD]
  simp only [fp_confusionMatrixOfClassifier, fn_confusionMatrixOfClassifier, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨hfp, hfn⟩
    ext i
    cases ht : truth i <;> cases hp : pred i
    · rfl
    · exact False.elim (hfp ht hp)
    · exact False.elim (hfn ht hp)
    · rfl
  · rintro rfl
    exact ⟨fun i ht hp ↦ by rw [ht] at hp; exact Bool.noConfusion hp,
      fun i ht hp ↦ by rw [ht] at hp; exact Bool.noConfusion hp⟩

/-- For non-constant `truth` and `pred`,
`(confusionMatrixOfClassifier truth pred).matthewsCorr = -1` iff `pred i = !truth i` for all `i`. -/
theorem matthewsCorr_confusionMatrixOfClassifier_eq_neg_one_iff {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool)
    (htT : ∃ i, truth i = true) (htF : ∃ i, truth i = false)
    (hpT : ∃ i, pred i = true) (hpF : ∃ i, pred i = false) :
    (confusionMatrixOfClassifier truth pred).matthewsCorr = -1 ↔ ∀ i, pred i = !truth i := by
  have hD : 0 < (confusionMatrixOfClassifier truth pred).matthewsDenomSq :=
    (matthewsDenomSq_confusionMatrixOfClassifier_pos_iff truth pred).mpr ⟨htT, htF, hpT, hpF⟩
  rw [ConfusionMatrix.matthewsCorr_eq_neg_one_iff _ hD]
  simp only [tp_confusionMatrixOfClassifier, tn_confusionMatrixOfClassifier, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨htp, htn⟩ i
    cases ht : truth i <;> cases hp : pred i
    · exact False.elim (htn ht hp)
    · rfl
    · rfl
    · exact False.elim (htp ht hp)
  · intro h
    exact ⟨fun i ht hp ↦ by have := h i; simp_all,
      fun i ht hp ↦ by have := h i; simp_all⟩

/-- Swapping `truth` and `pred` leaves `(confusionMatrixOfClassifier truth pred).accuracy`
invariant. -/
theorem accuracy_confusionMatrixOfClassifier_symm {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier pred truth).accuracy =
      (confusionMatrixOfClassifier truth pred).accuracy := by
  rw [confusionMatrixOfClassifier_swap, ConfusionMatrix.accuracy_mk,
    ConfusionMatrix.accuracy_def, ConfusionMatrix.total_def]
  push_cast
  ring

/-- On a nonempty sample, self-accuracy `(confusionMatrixOfClassifier truth truth).accuracy`
equals `1`. -/
theorem accuracy_confusionMatrixOfClassifier_self {ι : Type*} [Fintype ι] [Nonempty ι]
    (truth : ι → Bool) :
    (confusionMatrixOfClassifier truth truth).accuracy = 1 :=
  (accuracy_confusionMatrixOfClassifier_eq_one_iff truth truth).mpr rfl

/-- On a nonempty sample, negating `pred` complements
`(confusionMatrixOfClassifier truth pred).accuracy`. -/
theorem accuracy_confusionMatrixOfClassifier_neg_right {ι : Type*} [Fintype ι] [Nonempty ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth (fun i ↦ !pred i)).accuracy =
      1 - (confusionMatrixOfClassifier truth pred).accuracy := by
  have htot : (confusionMatrixOfClassifier truth pred).total = Fintype.card ι :=
    total_confusionMatrixOfClassifier truth pred
  have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [confusionMatrixOfClassifier_neg_right, ConfusionMatrix.accuracy_mk,
    ConfusionMatrix.accuracy_def, htot]
  have hsum : ((confusionMatrixOfClassifier truth pred).tp : ℝ) +
      (confusionMatrixOfClassifier truth pred).fn +
      (confusionMatrixOfClassifier truth pred).fp +
      (confusionMatrixOfClassifier truth pred).tn = (Fintype.card ι : ℝ) := by
    exact_mod_cast (ConfusionMatrix.total_def _).symm.trans htot
  have hsum' : ((confusionMatrixOfClassifier truth pred).fn : ℝ) +
      (confusionMatrixOfClassifier truth pred).tp +
      (confusionMatrixOfClassifier truth pred).tn +
      (confusionMatrixOfClassifier truth pred).fp = (Fintype.card ι : ℝ) := by
    linarith
  rw [hsum']
  field_simp [hpos]
  linarith

/-- On a nonempty sample, negating `truth` complements
`(confusionMatrixOfClassifier truth pred).accuracy`. -/
theorem accuracy_confusionMatrixOfClassifier_neg_left {ι : Type*} [Fintype ι] [Nonempty ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier (fun i ↦ !truth i) pred).accuracy =
      1 - (confusionMatrixOfClassifier truth pred).accuracy := by
  rw [accuracy_confusionMatrixOfClassifier_symm,
    accuracy_confusionMatrixOfClassifier_neg_right, accuracy_confusionMatrixOfClassifier_symm]

/-- Simultaneously negating `truth` and `pred` leaves
`(confusionMatrixOfClassifier truth pred).accuracy` invariant. -/
theorem accuracy_confusionMatrixOfClassifier_neg_both {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier (fun i ↦ !truth i) (fun i ↦ !pred i)).accuracy =
      (confusionMatrixOfClassifier truth pred).accuracy := by
  rw [confusionMatrixOfClassifier_neg_both, ConfusionMatrix.accuracy_mk,
    ConfusionMatrix.accuracy_def, ConfusionMatrix.total_def]
  push_cast
  ring

/-- Reindexing by an equivalence preserves `(confusionMatrixOfClassifier truth pred).accuracy`. -/
theorem accuracy_confusionMatrixOfClassifier_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier (truth ∘ e) (pred ∘ e)).accuracy =
      (confusionMatrixOfClassifier truth pred).accuracy := by
  rw [confusionMatrixOfClassifier_comp_equiv]

/-- Swapping `truth` and `pred` leaves `(confusionMatrixOfClassifier truth pred).matthewsCorr`
invariant. -/
theorem matthewsCorr_confusionMatrixOfClassifier_symm {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier pred truth).matthewsCorr =
      (confusionMatrixOfClassifier truth pred).matthewsCorr := by
  rw [confusionMatrixOfClassifier_swap, ConfusionMatrix.matthewsCorr_mk_swap, ConfusionMatrix.eta]

/-- Simultaneously negating `truth` and `pred` leaves
`(confusionMatrixOfClassifier truth pred).matthewsCorr` invariant. -/
theorem matthewsCorr_confusionMatrixOfClassifier_neg_both {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier (fun i ↦ !truth i) (fun i ↦ !pred i)).matthewsCorr =
      (confusionMatrixOfClassifier truth pred).matthewsCorr := by
  rw [confusionMatrixOfClassifier_neg_both, ConfusionMatrix.matthewsCorr_mk_neg_both,
    ConfusionMatrix.eta]

/-- Negating `pred` negates `(confusionMatrixOfClassifier truth pred).matthewsCorr`. -/
theorem matthewsCorr_confusionMatrixOfClassifier_neg_right {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier truth (fun i ↦ !pred i)).matthewsCorr =
      -(confusionMatrixOfClassifier truth pred).matthewsCorr := by
  rw [confusionMatrixOfClassifier_neg_right, ConfusionMatrix.matthewsCorr_mk_neg_right,
    ConfusionMatrix.eta]

/-- Negating `truth` negates `(confusionMatrixOfClassifier truth pred).matthewsCorr`. -/
theorem matthewsCorr_confusionMatrixOfClassifier_neg_left {ι : Type*} [Fintype ι]
    (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier (fun i ↦ !truth i) pred).matthewsCorr =
      -(confusionMatrixOfClassifier truth pred).matthewsCorr := by
  rw [confusionMatrixOfClassifier_neg_left, ConfusionMatrix.matthewsCorr_mk_neg_left,
    ConfusionMatrix.eta]

/-- Reindexing by an equivalence preserves
`(confusionMatrixOfClassifier truth pred).matthewsCorr`. -/
theorem matthewsCorr_confusionMatrixOfClassifier_comp_equiv {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (truth pred : ι → Bool) :
    (confusionMatrixOfClassifier (truth ∘ e) (pred ∘ e)).matthewsCorr =
      (confusionMatrixOfClassifier truth pred).matthewsCorr := by
  rw [confusionMatrixOfClassifier_comp_equiv]

end EmpiricalClassifier

/-! ### Concrete Balanced, Imbalanced, and Guard-Sharpness Witnesses -/

section Witnesses

/-- Nontrivial balanced confusion matrix witness `(4, 1, 2, 3)` verifying exact metric values and
coincidence `balancedAccuracy = accuracy`. -/
theorem exists_nontrivial_balanced_confusionMatrix :
    ∃ cm : ConfusionMatrix,
      0 < cm.posTotal ∧ cm.posTotal = cm.negTotal ∧
      cm.accuracy = 7 / 10 ∧ cm.truePositiveRate = 4 / 5 ∧
      cm.trueNegativeRate = 3 / 5 ∧ cm.falsePositiveRate = 2 / 5 ∧
      cm.falseNegativeRate = 1 / 5 ∧ cm.balancedAccuracy = 7 / 10 ∧
      cm.precision = 2 / 3 ∧ cm.f1Score = 8 / 11 ∧
      cm.balancedAccuracy = cm.accuracy := by
  refine ⟨⟨4, 1, 2, 3⟩, by decide, by decide, ?_⟩
  norm_num

/-- Nontrivial strictly positive imbalanced confusion matrix witness `(1, 1, 1, 7)` demonstrating
strict separation `balancedAccuracy ≠ accuracy` (`11 / 16 < 4 / 5`). -/
theorem exists_nontrivial_imbalanced_confusionMatrix :
    ∃ cm : ConfusionMatrix,
      0 < cm.tp ∧ 0 < cm.fn ∧ 0 < cm.fp ∧ 0 < cm.tn ∧
      cm.posTotal ≠ cm.negTotal ∧
      cm.accuracy = 4 / 5 ∧ cm.truePositiveRate = 1 / 2 ∧
      cm.trueNegativeRate = 7 / 8 ∧ cm.falsePositiveRate = 1 / 8 ∧
      cm.falseNegativeRate = 1 / 2 ∧ cm.balancedAccuracy = 11 / 16 ∧
      cm.precision = 1 / 2 ∧ cm.f1Score = 1 / 2 ∧
      cm.balancedAccuracy ≠ cm.accuracy ∧ cm.balancedAccuracy < cm.accuracy := by
  refine ⟨⟨1, 1, 1, 7⟩, by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num

/-- Concrete empirical classifier witness on `Fin 5` exhibiting `confusionMatrixOfClassifier` and
matching `ProbabilityTheory.classificationAccuracy`. -/
theorem exists_nontrivial_confusionMatrixOfClassifier :
    ∃ (truth pred : Fin 5 → Bool),
      confusionMatrixOfClassifier truth pred = ⟨1, 1, 1, 2⟩ ∧
      (confusionMatrixOfClassifier truth pred).accuracy = 3 / 5 ∧
      (confusionMatrixOfClassifier truth pred).balancedAccuracy = 7 / 12 ∧
      ProbabilityTheory.classificationAccuracy Finset.univ truth pred = 3 / 5 := by
  let truth : Fin 5 → Bool := ![true, true, false, false, false]
  let pred : Fin 5 → Bool := ![true, false, true, false, false]
  have hcm : confusionMatrixOfClassifier truth pred = ⟨1, 1, 1, 2⟩ := by
    ext <;> decide
  refine ⟨truth, pred, hcm, ?_, ?_, ?_⟩
  · rw [hcm]; norm_num
  · rw [hcm]; norm_num
  · rw [← accuracy_confusionMatrixOfClassifier_eq, hcm]; norm_num

/-- Sharpness witnesses showing that the positivity guards on `total`, `posTotal`, and `negTotal`
cannot be dropped from `accuracy_eq_one_iff`, `truePositiveRate_add_falseNegativeRate`, and
`balancedAccuracy_eq_one_iff`. -/
theorem exists_confusionMatrix_guard_sharpness :
    (∃ cm : ConfusionMatrix, cm.total = 0 ∧ cm.fp = 0 ∧ cm.fn = 0 ∧ cm.accuracy ≠ 1) ∧
    (∃ cm : ConfusionMatrix,
      cm.posTotal = 0 ∧ 0 < cm.negTotal ∧ cm.fp = 0 ∧ cm.fn = 0 ∧
      cm.truePositiveRate + cm.falseNegativeRate ≠ 1 ∧ cm.balancedAccuracy ≠ 1) := by
  refine ⟨⟨⟨0, 0, 0, 0⟩, by decide, by decide, by decide, by norm_num⟩,
    ⟨⟨0, 0, 0, 1⟩, by decide, by decide, by decide, by decide, by norm_num, by norm_num⟩⟩

end Witnesses

end ProbabilityTheory
