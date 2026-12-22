module

public import PaperLib.Statistics.Classification.ConfusionMatrix

import Mathlib.Tactic.Positivity

/-!
# Binary Confusion-Matrix Classification Metrics

Reusable statistical infrastructure for confusion-matrix binary classification metrics over `ℝ`:
accuracy ($\mathrm{AC}$), precision ($\mathrm{PR}$), recall ($\mathrm{RE}$), and Matthews
correlation coefficient ($\mathrm{MCC}$), together with exact range bounds ($\mathrm{AC},
\mathrm{PR}, \mathrm{RE} \in [0, 1]$ and $\mathrm{MCC} \in [-1, 1]$), boundary characterizations,
and label-swap symmetry, factored through `ProbabilityTheory.accuracyCounts` and
`ProbabilityTheory.matthewsCorrCounts`.

## Main declarations

- **Confusion-matrix metrics**: `Statistics.binaryAccuracy`, `Statistics.binaryPrecision`,
  `Statistics.binaryRecall`, `Statistics.matthewsCorrCoeff`.
- **Range bounds and characterizations**:
  `Statistics.binaryAccuracy_mem_Icc`, `Statistics.binaryAccuracy_eq_one_iff`,
  `Statistics.binaryAccuracy_eq_zero_iff`, `Statistics.binaryPrecision_mem_Icc`,
  `Statistics.binaryPrecision_eq_one_iff`, `Statistics.binaryRecall_mem_Icc`,
  `Statistics.binaryRecall_eq_one_iff`, `Statistics.abs_num_le_sqrt_matthews_denom`,
  `Statistics.matthewsCorrCoeff_mem_Icc`,
  `Statistics.matthewsCorrCoeff_eq_one_of_perfect`,
  `Statistics.matthewsCorrCoeff_eq_neg_one_of_inverted`,
  `Statistics.matthewsCorrCoeff_swap_classes`,
  `Statistics.matthewsCorrCoeff_flip_pred`.

## References

* Jan Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt, *Mixed-Integer Linear Optimization
  for Semi-Supervised Optimal Classification Trees*, arXiv:2401.09848 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace Statistics

/-! ### Confusion-matrix binary classification metrics -/

section Definitions

/-- Binary classification accuracy
$\mathrm{AC} = \frac{\mathrm{TP} + \mathrm{TN}}{\mathrm{TP} + \mathrm{TN} + \mathrm{FP} +
\mathrm{FN}}$. -/
@[expose] noncomputable def binaryAccuracy (tp tn fp fn : ℝ) : ℝ :=
  ProbabilityTheory.accuracyCounts tp tn fp fn

/-- Definitional equality for `binaryAccuracy`. -/
theorem binaryAccuracy_def (tp tn fp fn : ℝ) :
    binaryAccuracy tp tn fp fn = (tp + tn) / (tp + tn + fp + fn) := rfl

/-- Binary classification precision (positive predictive value)
$\mathrm{PR} = \frac{\mathrm{TP}}{\mathrm{TP} + \mathrm{FP}}$. -/
@[expose] noncomputable def binaryPrecision (tp fp : ℝ) : ℝ :=
  tp / (tp + fp)

/-- Definitional equality for `binaryPrecision`. -/
theorem binaryPrecision_def (tp fp : ℝ) :
    binaryPrecision tp fp = tp / (tp + fp) := rfl

/-- Binary classification recall (sensitivity / true positive rate)
$\mathrm{RE} = \frac{\mathrm{TP}}{\mathrm{TP} + \mathrm{FN}}$. -/
@[expose] noncomputable def binaryRecall (tp fn : ℝ) : ℝ :=
  tp / (tp + fn)

/-- Definitional equality for `binaryRecall`. -/
theorem binaryRecall_def (tp fn : ℝ) :
    binaryRecall tp fn = tp / (tp + fn) := rfl

/-- Matthews correlation coefficient (phi coefficient)
$\mathrm{MCC} = \frac{\mathrm{TP}\cdot\mathrm{TN} - \mathrm{FP}\cdot\mathrm{FN}}
{\sqrt{(\mathrm{TP}+\mathrm{FP})(\mathrm{TP}+\mathrm{FN})(\mathrm{TN}+\mathrm{FP})
(\mathrm{TN}+\mathrm{FN})}}$. -/
@[expose] noncomputable def matthewsCorrCoeff (tp tn fp fn : ℝ) : ℝ :=
  ProbabilityTheory.matthewsCorrCounts tp tn fp fn

/-- Definitional equality for `matthewsCorrCoeff`. -/
theorem matthewsCorrCoeff_def (tp tn fp fn : ℝ) :
    matthewsCorrCoeff tp tn fp fn =
      (tp * tn - fp * fn) /
        Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) := rfl

/-- Zero true and false positives give `binaryAccuracy 0 tn 0 fn = tn / (tn + fn)`. -/
@[simp]
theorem binaryAccuracy_zero_left (tn fn : ℝ) :
    binaryAccuracy 0 tn 0 fn = tn / (tn + fn) := by
  simp [binaryAccuracy_def]

/-- Zero true positives give `binaryPrecision 0 fp = 0`. -/
@[simp]
theorem binaryPrecision_zero_left (fp : ℝ) :
    binaryPrecision 0 fp = 0 := by
  simp [binaryPrecision_def]

/-- Zero true positives give `binaryRecall 0 fn = 0`. -/
@[simp]
theorem binaryRecall_zero_left (fn : ℝ) :
    binaryRecall 0 fn = 0 := by
  simp [binaryRecall_def]

/-- Zero true and false positives give `matthewsCorrCoeff 0 tn 0 fn = 0`. -/
@[simp]
theorem matthewsCorrCoeff_zero_tp_fp (tn fn : ℝ) :
    matthewsCorrCoeff 0 tn 0 fn = 0 := by
  simp [matthewsCorrCoeff_def]

end Definitions

/-! ### Range bounds and characterizations -/

section Bounds

/-- For nonnegative confusion counts, binary accuracy is nonnegative. -/
theorem binaryAccuracy_nonneg {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    0 ≤ binaryAccuracy tp tn fp fn :=
  ProbabilityTheory.accuracyCounts_nonneg htp htn hfp hfn

/-- For nonnegative confusion counts, binary accuracy is at most `1`. -/
theorem binaryAccuracy_le_one {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    binaryAccuracy tp tn fp fn ≤ 1 :=
  ProbabilityTheory.accuracyCounts_le_one htp htn hfp hfn

/-- For nonnegative confusion counts, binary accuracy lies in `[0, 1]`. -/
theorem binaryAccuracy_mem_Icc {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    binaryAccuracy tp tn fp fn ∈ Set.Icc (0 : ℝ) 1 :=
  ProbabilityTheory.accuracyCounts_mem_Icc htp htn hfp hfn

/-- When total sample count is positive, accuracy equals `1` if and only if both `fp = 0` and
`fn = 0`. -/
theorem binaryAccuracy_eq_one_iff {tp tn fp fn : ℝ}
    (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) (htot : 0 < tp + tn + fp + fn) :
    binaryAccuracy tp tn fp fn = 1 ↔ fp = 0 ∧ fn = 0 := by
  rw [binaryAccuracy_def]
  rw [div_eq_one_iff_eq (ne_of_gt htot)]
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- When total sample count is positive, accuracy equals `0` if and only if both `tp = 0` and
`tn = 0`. -/
theorem binaryAccuracy_eq_zero_iff {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (htot : 0 < tp + tn + fp + fn) :
    binaryAccuracy tp tn fp fn = 0 ↔ tp = 0 ∧ tn = 0 := by
  rw [binaryAccuracy_def, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    left
    ring

/-- For nonnegative `tp, fp`, binary precision lies in `[0, 1]`. -/
theorem binaryPrecision_mem_Icc {tp fp : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp) :
    binaryPrecision tp fp ∈ Set.Icc (0 : ℝ) 1 := by
  rw [binaryPrecision_def]
  refine ⟨div_nonneg htp (by linarith), ?_⟩
  by_cases hden : tp + fp = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < tp + fp := lt_of_le_of_ne (by linarith) (Ne.symm hden)
    exact (div_le_one hpos).mpr (by linarith)

/-- When `0 < tp + fp`, precision equals `1` if and only if `fp = 0`. -/
theorem binaryPrecision_eq_one_iff {tp fp : ℝ} (hpos : 0 < tp + fp) :
    binaryPrecision tp fp = 1 ↔ fp = 0 := by
  rw [binaryPrecision_def, div_eq_one_iff_eq (ne_of_gt hpos)]
  constructor <;> intro h <;> linarith

/-- For nonnegative `tp, fn`, binary recall lies in `[0, 1]`. -/
theorem binaryRecall_mem_Icc {tp fn : ℝ} (htp : 0 ≤ tp) (hfn : 0 ≤ fn) :
    binaryRecall tp fn ∈ Set.Icc (0 : ℝ) 1 := by
  simpa [binaryRecall_def, binaryPrecision_def] using binaryPrecision_mem_Icc htp hfn

/-- When `0 < tp + fn`, recall equals `1` if and only if `fn = 0`. -/
theorem binaryRecall_eq_one_iff {tp fn : ℝ} (hpos : 0 < tp + fn) :
    binaryRecall tp fn = 1 ↔ fn = 0 := by
  simpa [binaryRecall_def, binaryPrecision_def] using binaryPrecision_eq_one_iff hpos

/-- For nonnegative confusion counts, `|TP * TN - FP * FN|` is bounded above by
`√((TP + FP)(TP + FN)(TN + FP)(TN + FN))`. -/
theorem abs_num_le_sqrt_matthews_denom {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    |tp * tn - fp * fn| ≤ Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) :=
  ProbabilityTheory.abs_sub_le_sqrt_matthewsDenomSq htp htn hfp hfn

/-- For nonnegative confusion counts, `|MCC| ≤ 1`. -/
theorem abs_matthewsCorrCoeff_le_one {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    |matthewsCorrCoeff tp tn fp fn| ≤ 1 :=
  abs_le.mpr (ProbabilityTheory.matthewsCorrCounts_mem_Icc htp htn hfp hfn)

/-- For nonnegative confusion counts, the Matthews correlation coefficient lies in `[-1, 1]`. -/
theorem matthewsCorrCoeff_mem_Icc {tp tn fp fn : ℝ}
    (htp : 0 ≤ tp) (htn : 0 ≤ tn) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    matthewsCorrCoeff tp tn fp fn ∈ Set.Icc (-1 : ℝ) 1 :=
  ProbabilityTheory.matthewsCorrCounts_mem_Icc htp htn hfp hfn

/-- A perfect binary classifier (`fp = fn = 0` with `tp > 0` and `tn > 0`) has `MCC = 1`. -/
theorem matthewsCorrCoeff_eq_one_of_perfect {tp tn : ℝ} (htp : 0 < tp) (htn : 0 < tn) :
    matthewsCorrCoeff tp tn 0 0 = 1 := by
  have hD : 0 < ProbabilityTheory.matthewsDenomSq tp tn 0 0 := by
    rw [ProbabilityTheory.matthewsDenomSq_apply]; positivity
  exact (ProbabilityTheory.matthewsCorrCounts_eq_one_iff htp.le htn.le le_rfl le_rfl hD).mpr
    ⟨rfl, rfl⟩

/-- A completely inverted binary classifier (`tp = tn = 0` with `fp > 0` and `fn > 0`) has
`MCC = -1`. -/
theorem matthewsCorrCoeff_eq_neg_one_of_inverted {fp fn : ℝ} (hfp : 0 < fp) (hfn : 0 < fn) :
    matthewsCorrCoeff 0 0 fp fn = -1 := by
  have hD : 0 < ProbabilityTheory.matthewsDenomSq 0 0 fp fn := by
    rw [ProbabilityTheory.matthewsDenomSq_apply]; positivity
  exact (ProbabilityTheory.matthewsCorrCounts_eq_neg_one_iff le_rfl le_rfl hfp.le hfn.le hD).mpr
    ⟨rfl, rfl⟩

/-- Swapping positive and negative classes leaves `MCC` invariant. -/
theorem matthewsCorrCoeff_swap_classes (tp tn fp fn : ℝ) :
    matthewsCorrCoeff tn tp fn fp = matthewsCorrCoeff tp tn fp fn := by
  rw [matthewsCorrCoeff_def, matthewsCorrCoeff_def]
  congr 1
  · ring
  · congr 1
    ring

/-- Inverting all predicted labels negates `MCC`. -/
theorem matthewsCorrCoeff_flip_pred (tp tn fp fn : ℝ) :
    matthewsCorrCoeff fn fp tn tp = -matthewsCorrCoeff tp tn fp fn := by
  rw [matthewsCorrCoeff_def, matthewsCorrCoeff_def, ← neg_div]
  congr 1
  · ring
  · congr 1
    ring

end Bounds

/-! ### Concrete witnesses -/

section Witnesses

-- Concrete confusion-matrix witness with `(TP, TN, FP, FN) = (3, 3, 1, 1)`.
example :
    binaryAccuracy 3 3 1 1 = 3 / 4 ∧
      binaryPrecision 3 1 = 3 / 4 ∧
      binaryRecall 3 1 = 3 / 4 ∧
      matthewsCorrCoeff 3 3 1 1 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [binaryAccuracy_def]; norm_num
  · rw [binaryPrecision_def]; norm_num
  · rw [binaryRecall_def]; norm_num
  · rw [matthewsCorrCoeff_def]
    have h : ((3 : ℝ) + 1) * (3 + 1) * (3 + 1) * (3 + 1) = (16 : ℝ) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num

-- Concrete independence witness `(TP, TN, FP, FN) = (2, 2, 2, 2)`: `MCC = 0` and `AC = 1 / 2`.
example :
    binaryAccuracy 2 2 2 2 = 1 / 2 ∧ matthewsCorrCoeff 2 2 2 2 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [binaryAccuracy_def]; norm_num
  · rw [matthewsCorrCoeff_def]; norm_num

end Witnesses

end Statistics

end
