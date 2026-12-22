module

public import PaperLib.Statistics.LinearModel.SimpleOLS

/-!
# Finite-Sample Regression and Forecast Error Metrics

Finite-sample regression and forecast discrepancy metrics over arbitrary finite index sets
`s : Finset ι`, extending `ProbabilityTheory.sampleMAE` and `PaperLib.Statistics.sampleRMSE`:

1. **Subset MAE, MSE, MAXE, and RMSLE**: `PaperLib.Statistics.sampleMAEOn`,
   `PaperLib.Statistics.sampleMSE`, `PaperLib.Statistics.sampleMAXE`, and
   `PaperLib.Statistics.sampleRMSLE`, together with `_def`, `@[simp, grind =] _apply`,
   nonnegativity, self-vanishing, symmetry, nonempty zero characterizations (including the
   domain-guarded `PaperLib.Statistics.sampleRMSLE_eq_zero_iff` under `-1 < p i ∧ -1 < a i`), and
   exact bridges to `ProbabilityTheory.sampleMAE`, `PaperLib.Statistics.sampleRMSE`, and
   `Statistics.residualSumSquares`.
2. **Finite-sample $L^1$--$L^2$--$L^\infty$ inequality hierarchy**: unconditional Cauchy--Schwarz
   (`PaperLib.Statistics.sampleMAEOn_le_sampleRMSE`,
   `PaperLib.Statistics.sampleMAEOn_sq_le_sampleMSE`),
   supremum bounds (`PaperLib.Statistics.sampleRMSE_le_sampleMAXE`,
   `PaperLib.Statistics.sampleMSE_le_sampleMAXE_sq`), Hölder interpolation
   (`PaperLib.Statistics.sampleMSE_le_sampleMAEOn_mul_sampleMAXE`), and sharp cardinality reverse
   bounds (`PaperLib.Statistics.sampleMAXE_div_card_le_sampleMAEOn`,
   `PaperLib.Statistics.sampleRMSE_le_sqrt_card_mul_sampleMAEOn`).
3. **Scaling homogeneity and optimization equivalence**: degree-$1$ positive homogeneity of
   `sampleMAEOn`, `sampleMAXE`, and `sampleRMSE`, degree-$2$ homogeneity of `sampleMSE`, and the
   constrained/unconstrained minimizer equivalence
   `PaperLib.Statistics.isMinOn_sampleRMSE_iff_isMinOn_sampleMSE`.
4. **Logarithmic damping and asymptotic outlier dominance**: unit-shift logarithmic contraction
   `PaperLib.Statistics.abs_log_one_add_sub_log_one_add_le`, the global damping bound
   `PaperLib.Statistics.sampleRMSLE_le_sampleRMSE` on nonnegative inputs, and asymptotic separation
   under single-coordinate outlier growth
   (`PaperLib.Statistics.tendsto_sampleRMSLE_div_sampleRMSE_update`,
   `PaperLib.Statistics.tendsto_sampleMAEOn_div_sampleMSE_update`).
5. **Strict separation and sharpness witnesses**: concrete `Fin 2` and `Fin 3` separation witnesses
   together with domain-guard sharpness witnesses on $(-1, \infty)$.

## Main declarations

- `PaperLib.Statistics.sampleMAEOn`, `PaperLib.Statistics.sampleMAEOn_univ_eq_sampleMAE`,
  `PaperLib.Statistics.sampleMAEOn_eq_zero_iff`: finite-subset mean absolute error and bridge to
  `ProbabilityTheory.sampleMAE`.
- `PaperLib.Statistics.sampleMSE`, `PaperLib.Statistics.sampleMSE_eq_sampleRMSE_sq`,
  `PaperLib.Statistics.sampleMSE_univ_eq_residualSumSquares_div`,
  `PaperLib.Statistics.sampleMSE_eq_zero_iff`: finite-subset mean squared error and bridges to
  `PaperLib.Statistics.sampleRMSE` and `Statistics.residualSumSquares`.
- `PaperLib.Statistics.sampleMAXE`, `PaperLib.Statistics.abs_sub_le_sampleMAXE`,
  `PaperLib.Statistics.sampleMAXE_le_iff`, `PaperLib.Statistics.sampleMAXE_eq_zero_iff`:
  finite-subset maximum absolute error.
- `PaperLib.Statistics.sampleRMSLE`, `PaperLib.Statistics.sampleRMSLE_eq_zero_iff`,
  `PaperLib.Statistics.exists_sampleRMSLE_eq_zero_of_neg`: finite-subset root mean squared
  logarithmic error and guarded zero characterization.
- `PaperLib.Statistics.sampleMAEOn_le_sampleRMSE`,
  `PaperLib.Statistics.sampleMAEOn_sq_le_sampleMSE`,
  `PaperLib.Statistics.sampleRMSE_le_sampleMAXE`, `PaperLib.Statistics.sampleMSE_le_sampleMAXE_sq`,
  `PaperLib.Statistics.sampleMAEOn_le_sampleMAXE`,
  `PaperLib.Statistics.sampleMSE_le_sampleMAEOn_mul_sampleMAXE`,
  `PaperLib.Statistics.sampleMAXE_div_card_le_sampleMAEOn`,
  `PaperLib.Statistics.sampleRMSE_le_sqrt_card_mul_sampleMAEOn`: finite-sample inequality hierarchy.
- `PaperLib.Statistics.sampleMAEOn_const_mul`, `PaperLib.Statistics.sampleMAXE_const_mul`,
  `PaperLib.Statistics.sampleRMSE_const_mul`, `PaperLib.Statistics.sampleMSE_const_mul`,
  `PaperLib.Statistics.isMinOn_sampleRMSE_iff_isMinOn_sampleMSE`: positive scaling laws and
  RMSE/MSE minimizer equivalence.
- `PaperLib.Statistics.abs_log_one_add_sub_log_one_add_le`,
  `PaperLib.Statistics.sampleRMSLE_le_sampleRMSE`,
  `PaperLib.Statistics.tendsto_sampleRMSLE_div_sampleRMSE_update`,
  `PaperLib.Statistics.tendsto_sampleMAEOn_div_sampleMSE_update`: logarithmic contraction, damping
  bound, and single-outlier asymptotic scaling.
- `PaperLib.Statistics.exists_finTwo_strict_errorMetric_separation`,
  `PaperLib.Statistics.exists_finThree_strict_errorMetric_separation`,
  `PaperLib.Statistics.exists_finTwo_sampleRMSLE_gt_sampleRMSE_of_neg`: concrete strict separation
  and hypothesis-sharpness witnesses.

## References

* Gustavo E. O. Celis, Reza Arefidamghani, Hamidreza Anbarlooei, Daniel O. A. Cruz, *An
  optimization approach to study the phase changing behavior of multi-component mixtures*,
  arXiv:2306.16327 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Statistics

open ProbabilityTheory
open _root_.Statistics (residualSumSquares residualSumSquares_def)

/-! ### Finite-Sample Error Metric Definitions and Basic API -/

section ErrorMetricDefs

variable {ι : Type*}

/-- Finite-sample mean absolute error $|s|^{-1} \sum_{i \in s} |p_i - a_i|$ of predictions `p`
against actual targets `a` over a finite index set `s` (totalized to $0$ when $s = \emptyset$). -/
noncomputable def sampleMAEOn (s : Finset ι) (p a : ι → ℝ) : ℝ :=
  (∑ i ∈ s, |p i - a i|) / (s.card : ℝ)

lemma sampleMAEOn_def (s : Finset ι) (p a : ι → ℝ) :
    sampleMAEOn s p a = (∑ i ∈ s, |p i - a i|) / (s.card : ℝ) := by rfl

@[simp, grind =]
lemma sampleMAEOn_apply (s : Finset ι) (p a : ι → ℝ) :
    sampleMAEOn s p a = (∑ i ∈ s, |p i - a i|) / (s.card : ℝ) := by rfl

lemma sampleMAEOn_empty (p a : ι → ℝ) : sampleMAEOn (∅ : Finset ι) p a = 0 := by simp

/-- Nonnegativity of `sampleMAEOn`. -/
theorem sampleMAEOn_nonneg (s : Finset ι) (p a : ι → ℝ) : 0 ≤ sampleMAEOn s p a :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- Self-vanishing of `sampleMAEOn`. -/
theorem sampleMAEOn_self (s : Finset ι) (p : ι → ℝ) : sampleMAEOn s p p = 0 := by simp

/-- Symmetry of `sampleMAEOn` in predictions and targets. -/
theorem sampleMAEOn_symm (s : Finset ι) (p a : ι → ℝ) :
    sampleMAEOn s p a = sampleMAEOn s a p := by
  simp only [sampleMAEOn_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _

/-- On a nonempty finite sample `s`, `sampleMAEOn s p a = 0` iff `p` and `a` agree on `s`. -/
theorem sampleMAEOn_eq_zero_iff {s : Finset ι} (hs : s.Nonempty) (p a : ι → ℝ) :
    sampleMAEOn s p a = 0 ↔ ∀ i ∈ s, p i = a i := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [sampleMAEOn_apply, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [abs_eq_zero, sub_eq_zero]

/-- On `Finset.univ`, `sampleMAEOn` agrees identically with `sampleMAE`. -/
theorem sampleMAEOn_univ_eq_sampleMAE [Fintype ι] (p a : ι → ℝ) :
    sampleMAEOn Finset.univ p a = sampleMAE p a := by
  rw [sampleMAEOn_apply, sampleMAE_def, Finset.card_univ]

/-- Finite-sample mean squared error $|s|^{-1} \sum_{i \in s} (p_i - a_i)^2$ of predictions `p`
against actual targets `a` over a finite index set `s` (totalized to $0$ when $s = \emptyset$). -/
noncomputable def sampleMSE (s : Finset ι) (p a : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (p i - a i) ^ 2) / (s.card : ℝ)

lemma sampleMSE_def (s : Finset ι) (p a : ι → ℝ) :
    sampleMSE s p a = (∑ i ∈ s, (p i - a i) ^ 2) / (s.card : ℝ) := by rfl

@[simp, grind =]
lemma sampleMSE_apply (s : Finset ι) (p a : ι → ℝ) :
    sampleMSE s p a = (∑ i ∈ s, (p i - a i) ^ 2) / (s.card : ℝ) := by rfl

lemma sampleMSE_empty (p a : ι → ℝ) : sampleMSE (∅ : Finset ι) p a = 0 := by simp

/-- Nonnegativity of `sampleMSE`. -/
theorem sampleMSE_nonneg (s : Finset ι) (p a : ι → ℝ) : 0 ≤ sampleMSE s p a :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Self-vanishing of `sampleMSE`. -/
theorem sampleMSE_self (s : Finset ι) (p : ι → ℝ) : sampleMSE s p p = 0 := by simp

/-- Symmetry of `sampleMSE` in predictions and targets. -/
theorem sampleMSE_symm (s : Finset ι) (p a : ι → ℝ) :
    sampleMSE s p a = sampleMSE s a p := by
  simp only [sampleMSE_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm _ _

/-- On a nonempty finite sample `s`, `sampleMSE s p a = 0` iff `p` and `a` agree on `s`. -/
theorem sampleMSE_eq_zero_iff {s : Finset ι} (hs : s.Nonempty) (p a : ι → ℝ) :
    sampleMSE s p a = 0 ↔ ∀ i ∈ s, p i = a i := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [sampleMSE_apply, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [sq_eq_zero_iff, sub_eq_zero]

/-- Exact quadratic bridge: `sampleMSE s p a` equals `sampleRMSE s (fun i ↦ p i - a i) ^ 2`. -/
theorem sampleMSE_eq_sampleRMSE_sq (s : Finset ι) (p a : ι → ℝ) :
    sampleMSE s p a = sampleRMSE s (fun i ↦ p i - a i) ^ 2 :=
  (sampleRMSE_sq s (fun i ↦ p i - a i)).symm

/-- On `Finset.univ`, `sampleMSE` equals `Statistics.residualSumSquares` divided by cardinality. -/
theorem sampleMSE_univ_eq_residualSumSquares_div [Fintype ι] (p a : ι → ℝ) :
    sampleMSE Finset.univ p a = residualSumSquares p a / (Fintype.card ι : ℝ) := by
  rw [sampleMSE_apply, residualSumSquares_def, Finset.card_univ]

/-- Finite-sample maximum absolute error $\max_{i \in s} |p_i - a_i|$ of predictions `p` against
actual targets `a` over a finite index set `s` (totalized to $0$ when $s = \emptyset$). -/
noncomputable def sampleMAXE (s : Finset ι) (p a : ι → ℝ) : ℝ :=
  if hs : s.Nonempty then s.sup' hs (fun i ↦ |p i - a i|) else 0

lemma sampleMAXE_def (s : Finset ι) (p a : ι → ℝ) :
    sampleMAXE s p a = if hs : s.Nonempty then s.sup' hs (fun i ↦ |p i - a i|) else 0 := by rfl

@[simp]
lemma sampleMAXE_empty (p a : ι → ℝ) : sampleMAXE (∅ : Finset ι) p a = 0 := by
  simp [sampleMAXE_def]

/-- Evaluation of `sampleMAXE` on a nonempty finite index set `s`. -/
theorem sampleMAXE_apply_nonempty {s : Finset ι} (hs : s.Nonempty) (p a : ι → ℝ) :
    sampleMAXE s p a = s.sup' hs (fun i ↦ |p i - a i|) := by
  simp [sampleMAXE_def, hs]

/-- Nonnegativity of `sampleMAXE`. -/
theorem sampleMAXE_nonneg (s : Finset ι) (p a : ι → ℝ) : 0 ≤ sampleMAXE s p a := by
  by_cases hs : s.Nonempty
  · rcases hs with ⟨i, hi⟩
    rw [sampleMAXE_apply_nonempty ⟨i, hi⟩]
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |p j - a j|) hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sampleMAXE_empty]

/-- Pointwise dominance: every index `i ∈ s` satisfies `|p i - a i| ≤ sampleMAXE s p a`. -/
theorem abs_sub_le_sampleMAXE {s : Finset ι} {i : ι} (hi : i ∈ s) (p a : ι → ℝ) :
    |p i - a i| ≤ sampleMAXE s p a := by
  rw [sampleMAXE_apply_nonempty ⟨i, hi⟩]
  exact Finset.le_sup' (fun j ↦ |p j - a j|) hi

/-- On a nonempty finite index set `s`, `sampleMAXE s p a ≤ c` holds iff every index `i ∈ s`
satisfies `|p i - a i| ≤ c`. -/
theorem sampleMAXE_le_iff {s : Finset ι} (hs : s.Nonempty) {p a : ι → ℝ} {c : ℝ} :
    sampleMAXE s p a ≤ c ↔ ∀ i ∈ s, |p i - a i| ≤ c := by
  rw [sampleMAXE_apply_nonempty hs, Finset.sup'_le_iff]

/-- Self-vanishing of `sampleMAXE`. -/
theorem sampleMAXE_self (s : Finset ι) (p : ι → ℝ) : sampleMAXE s p p = 0 := by
  by_cases hs : s.Nonempty
  · exact le_antisymm ((sampleMAXE_le_iff hs).mpr fun _ _ ↦ by simp) (sampleMAXE_nonneg s p p)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sampleMAXE_empty]

/-- Symmetry of `sampleMAXE` in predictions and targets. -/
theorem sampleMAXE_symm (s : Finset ι) (p a : ι → ℝ) :
    sampleMAXE s p a = sampleMAXE s a p := by
  by_cases hs : s.Nonempty
  · simp only [sampleMAXE_apply_nonempty hs]
    exact Finset.sup'_congr hs rfl fun i _ ↦ abs_sub_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sampleMAXE_empty, sampleMAXE_empty]

/-- On a nonempty finite sample `s`, `sampleMAXE s p a = 0` iff `p` and `a` agree on `s`. -/
theorem sampleMAXE_eq_zero_iff {s : Finset ι} (hs : s.Nonempty) (p a : ι → ℝ) :
    sampleMAXE s p a = 0 ↔ ∀ i ∈ s, p i = a i := by
  rw [le_antisymm_iff, and_iff_left (sampleMAXE_nonneg s p a), sampleMAXE_le_iff hs]
  simp only [abs_nonpos_iff, sub_eq_zero]

/-- Finite-sample root mean squared logarithmic error
$\sqrt{|s|^{-1} \sum_{i \in s} (\log(1 + p_i) - \log(1 + a_i))^2}$ over a finite index set `s`
(totalized to $0$ when $s = \emptyset$). -/
noncomputable def sampleRMSLE (s : Finset ι) (p a : ι → ℝ) : ℝ :=
  √((∑ i ∈ s, (Real.log (1 + p i) - Real.log (1 + a i)) ^ 2) / (s.card : ℝ))

lemma sampleRMSLE_def (s : Finset ι) (p a : ι → ℝ) :
    sampleRMSLE s p a =
      √((∑ i ∈ s, (Real.log (1 + p i) - Real.log (1 + a i)) ^ 2) / (s.card : ℝ)) := by rfl

@[simp, grind =]
lemma sampleRMSLE_apply (s : Finset ι) (p a : ι → ℝ) :
    sampleRMSLE s p a =
      √((∑ i ∈ s, (Real.log (1 + p i) - Real.log (1 + a i)) ^ 2) / (s.card : ℝ)) := by rfl

lemma sampleRMSLE_empty (p a : ι → ℝ) : sampleRMSLE (∅ : Finset ι) p a = 0 := by simp

/-- Nonnegativity of `sampleRMSLE`. -/
theorem sampleRMSLE_nonneg (s : Finset ι) (p a : ι → ℝ) : 0 ≤ sampleRMSLE s p a :=
  Real.sqrt_nonneg _

/-- Self-vanishing of `sampleRMSLE`. -/
theorem sampleRMSLE_self (s : Finset ι) (p : ι → ℝ) : sampleRMSLE s p p = 0 := by simp

/-- Symmetry of `sampleRMSLE` in predictions and targets. -/
theorem sampleRMSLE_symm (s : Finset ι) (p a : ι → ℝ) :
    sampleRMSLE s p a = sampleRMSLE s a p := by
  simp only [sampleRMSLE_apply]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ sub_sq_comm _ _

/-- Squared `sampleRMSLE` equals the mean squared logarithmic difference. -/
theorem sampleRMSLE_sq (s : Finset ι) (p a : ι → ℝ) :
    sampleRMSLE s p a ^ 2 =
      (∑ i ∈ s, (Real.log (1 + p i) - Real.log (1 + a i)) ^ 2) / (s.card : ℝ) := by
  rw [sampleRMSLE_apply]
  exact Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))

/-- On a nonempty finite sample `s` with `-1 < p i` and `-1 < a i` for all `i ∈ s`,
`sampleRMSLE s p a = 0` holds iff `p` and `a` agree on `s`. -/
theorem sampleRMSLE_eq_zero_iff {s : Finset ι} (hs : s.Nonempty) {p a : ι → ℝ}
    (hpa : ∀ i ∈ s, -1 < p i ∧ -1 < a i) :
    sampleRMSLE s p a = 0 ↔ ∀ i ∈ s, p i = a i := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hnn : 0 ≤ (∑ i ∈ s, (Real.log (1 + p i) - Real.log (1 + a i)) ^ 2) / (s.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hpos.le
  rw [sampleRMSLE_apply, Real.sqrt_eq_zero hnn, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h i hi
    have hlog : Real.log (1 + p i) = Real.log (1 + a i) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h i hi))
    have h1p : (0 : ℝ) < 1 + p i := by linarith [(hpa i hi).1]
    have h1a : (0 : ℝ) < 1 + a i := by linarith [(hpa i hi).2]
    have hinj := Real.log_injOn_pos h1p h1a hlog
    linarith
  · intro h i hi
    rw [h i hi, sub_self, zero_pow two_ne_zero]

/-- Sharpness of the `-1 < p i ∧ -1 < a i` domain guard in `sampleRMSLE_eq_zero_iff`: without
positivity of `1 + p` and `1 + a`, `sampleRMSLE` can vanish for distinct vectors (`p = 0`, `a = -2`
under Mathlib's totalized `Real.log (-1) = 0`). -/
theorem exists_sampleRMSLE_eq_zero_of_neg :
    ∃ (s : Finset (Fin 1)) (p a : Fin 1 → ℝ),
      s.Nonempty ∧ sampleRMSLE s p a = 0 ∧ p ≠ a := by
  refine ⟨Finset.univ, fun _ ↦ 0, fun _ ↦ -2, Finset.univ_nonempty, ?_, ?_⟩
  · rw [sampleRMSLE_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num [Real.log_neg_eq_log]
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

end ErrorMetricDefs

/-! ### Finite-Sample Inequality Hierarchy -/

section MetricHierarchy

variable {ι : Type*}

/-- Cauchy--Schwarz inequality in squared form: `sampleMAEOn s p a ^ 2 ≤ sampleMSE s p a`. -/
theorem sampleMAEOn_sq_le_sampleMSE (s : Finset ι) (p a : ι → ℝ) :
    sampleMAEOn s p a ^ 2 ≤ sampleMSE s p a := by
  by_cases hs : s.Nonempty
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ |p i - a i|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
    rw [sampleMAEOn_apply, sampleMSE_apply, div_pow, div_le_div_iff₀ (pow_pos hpos 2) hpos]
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sampleMAEOn_empty, sampleMSE_empty]
    norm_num

/-- Cauchy--Schwarz inequality: `sampleMAEOn s p a ≤ sampleRMSE s (fun i ↦ p i - a i)`. -/
theorem sampleMAEOn_le_sampleRMSE (s : Finset ι) (p a : ι → ℝ) :
    sampleMAEOn s p a ≤ sampleRMSE s (fun i ↦ p i - a i) := by
  have hsq : sampleMAEOn s p a ^ 2 ≤ sampleRMSE s (fun i ↦ p i - a i) ^ 2 := by
    rw [← sampleMSE_eq_sampleRMSE_sq]
    exact sampleMAEOn_sq_le_sampleMSE s p a
  exact le_of_sq_le_sq hsq (sampleRMSE_nonneg _ _)

/-- Mean squared error is bounded above by squared maximum absolute error:
`sampleMSE s p a ≤ sampleMAXE s p a ^ 2`. -/
theorem sampleMSE_le_sampleMAXE_sq (s : Finset ι) (p a : ι → ℝ) :
    sampleMSE s p a ≤ sampleMAXE s p a ^ 2 := by
  by_cases hs : s.Nonempty
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    rw [sampleMSE_apply, div_le_iff₀ hpos]
    calc
      ∑ i ∈ s, (p i - a i) ^ 2
        ≤ ∑ _i ∈ s, sampleMAXE s p a ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← sq_abs (p i - a i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_sampleMAXE hi p a) 2
      _ = sampleMAXE s p a ^ 2 * (s.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sampleMSE_empty, sampleMAXE_empty]
    norm_num

/-- Root mean squared error never exceeds maximum absolute error:
`sampleRMSE s (fun i ↦ p i - a i) ≤ sampleMAXE s p a`. -/
theorem sampleRMSE_le_sampleMAXE (s : Finset ι) (p a : ι → ℝ) :
    sampleRMSE s (fun i ↦ p i - a i) ≤ sampleMAXE s p a := by
  have hsq : sampleRMSE s (fun i ↦ p i - a i) ^ 2 ≤ sampleMAXE s p a ^ 2 := by
    rw [← sampleMSE_eq_sampleRMSE_sq]
    exact sampleMSE_le_sampleMAXE_sq s p a
  exact le_of_sq_le_sq hsq (sampleMAXE_nonneg s p a)

/-- Mean absolute error never exceeds maximum absolute error:
`sampleMAEOn s p a ≤ sampleMAXE s p a`. -/
theorem sampleMAEOn_le_sampleMAXE (s : Finset ι) (p a : ι → ℝ) :
    sampleMAEOn s p a ≤ sampleMAXE s p a :=
  (sampleMAEOn_le_sampleRMSE s p a).trans (sampleRMSE_le_sampleMAXE s p a)

/-- Hölder $(L^1, L^\infty)$ interpolation bound:
`sampleMSE s p a ≤ sampleMAEOn s p a * sampleMAXE s p a`. -/
theorem sampleMSE_le_sampleMAEOn_mul_sampleMAXE (s : Finset ι) (p a : ι → ℝ) :
    sampleMSE s p a ≤ sampleMAEOn s p a * sampleMAXE s p a := by
  rw [sampleMSE_apply, sampleMAEOn_apply, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  calc
    (p i - a i) ^ 2 = |p i - a i| * |p i - a i| := by rw [← sq_abs, sq]
    _ ≤ |p i - a i| * sampleMAXE s p a :=
      mul_le_mul_of_nonneg_left (abs_sub_le_sampleMAXE hi p a) (abs_nonneg _)

/-- Reverse $L^\infty$--$L^1$ cardinality bound:
`sampleMAXE s p a / (s.card : ℝ) ≤ sampleMAEOn s p a`. -/
theorem sampleMAXE_div_card_le_sampleMAEOn (s : Finset ι) (p a : ι → ℝ) :
    sampleMAXE s p a / (s.card : ℝ) ≤ sampleMAEOn s p a := by
  by_cases hs : s.Nonempty
  · rw [sampleMAEOn_apply]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [sampleMAXE_le_iff hs]
    exact fun i hi ↦ Finset.single_le_sum (f := fun j ↦ |p j - a j|)
      (fun _ _ ↦ abs_nonneg _) hi
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sampleMAXE_empty, sampleMAEOn_empty, zero_div]

/-- Reverse $L^2$--$L^1$ cardinality bound:
`sampleRMSE s (fun i ↦ p i - a i) ≤ √(s.card : ℝ) * sampleMAEOn s p a`. -/
theorem sampleRMSE_le_sqrt_card_mul_sampleMAEOn (s : Finset ι) (p a : ι → ℝ) :
    sampleRMSE s (fun i ↦ p i - a i) ≤ √(s.card : ℝ) * sampleMAEOn s p a := by
  by_cases hs : s.Nonempty
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hmax : sampleMAXE s p a ≤ (s.card : ℝ) * sampleMAEOn s p a := by
      have hdiv := sampleMAXE_div_card_le_sampleMAEOn s p a
      exact (div_le_iff₀ hpos).mp hdiv |>.trans_eq (mul_comm _ _)
    have hsq : sampleRMSE s (fun i ↦ p i - a i) ^ 2 ≤
        (√(s.card : ℝ) * sampleMAEOn s p a) ^ 2 := by
      rw [← sampleMSE_eq_sampleRMSE_sq, mul_pow, Real.sq_sqrt hpos.le]
      calc
        sampleMSE s p a ≤ sampleMAEOn s p a * sampleMAXE s p a :=
          sampleMSE_le_sampleMAEOn_mul_sampleMAXE s p a
        _ ≤ sampleMAEOn s p a * ((s.card : ℝ) * sampleMAEOn s p a) :=
          mul_le_mul_of_nonneg_left hmax (sampleMAEOn_nonneg s p a)
        _ = (s.card : ℝ) * sampleMAEOn s p a ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (sampleMAEOn_nonneg s p a))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sampleRMSE_empty, sampleMAEOn_empty, mul_zero]

end MetricHierarchy

/-! ### Positive Scaling and Minimization Equivalence -/

section ScalingAndOptimization

variable {ι : Type*}

/-- Positive homogeneity of `sampleMAEOn` for `0 ≤ c`. -/
theorem sampleMAEOn_const_mul {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (p a : ι → ℝ) :
    sampleMAEOn s (fun i ↦ c * p i) (fun i ↦ c * a i) = c * sampleMAEOn s p a := by
  simp only [sampleMAEOn_apply]
  have hsum : ∑ i ∈ s, |c * p i - c * a i| = c * ∑ i ∈ s, |p i - a i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  rw [hsum, mul_div_assoc]

/-- Positive homogeneity of `sampleMAXE` for `0 ≤ c`. -/
theorem sampleMAXE_const_mul {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (p a : ι → ℝ) :
    sampleMAXE s (fun i ↦ c * p i) (fun i ↦ c * a i) = c * sampleMAXE s p a := by
  by_cases hs : s.Nonempty
  · refine le_antisymm ?_ ?_
    · rw [sampleMAXE_le_iff hs]
      intro i hi
      rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_sampleMAXE hi p a) hc
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ |p i - a i|)
      rw [← sampleMAXE_apply_nonempty hs] at hmax
      calc
        c * sampleMAXE s p a = |c| * |p i₀ - a i₀| := by rw [hmax, abs_of_nonneg hc]
        _ = |c * p i₀ - c * a i₀| := by rw [← abs_mul, mul_sub]
        _ ≤ sampleMAXE s (fun i ↦ c * p i) (fun i ↦ c * a i) :=
          abs_sub_le_sampleMAXE hi₀ (fun i ↦ c * p i) (fun i ↦ c * a i)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, sampleMAXE_empty, sampleMAXE_empty, mul_zero]

/-- Positive homogeneity of `sampleRMSE` for `0 ≤ c`. -/
theorem sampleRMSE_const_mul {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (e : ι → ℝ) :
    sampleRMSE s (fun i ↦ c * e i) = c * sampleRMSE s e := by
  rw [sampleRMSE_apply, sampleRMSE_apply]
  have hsum : (∑ i ∈ s, (c * e i) ^ 2) / (s.card : ℝ) =
      c ^ 2 * ((∑ i ∈ s, e i ^ 2) / (s.card : ℝ)) := by
    simp only [mul_pow, ← Finset.mul_sum, mul_div_assoc]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Quadratic homogeneity of `sampleMSE` for any scalar `c : ℝ`. -/
theorem sampleMSE_const_mul (c : ℝ) (s : Finset ι) (p a : ι → ℝ) :
    sampleMSE s (fun i ↦ c * p i) (fun i ↦ c * a i) = c ^ 2 * sampleMSE s p a := by
  rw [sampleMSE_apply, sampleMSE_apply, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Global and constrained minimizer equivalence: minimizing `sampleRMSE` over any feasible set
`S : Set α` is equivalent to minimizing `sampleMSE` over `S`. -/
theorem isMinOn_sampleRMSE_iff_isMinOn_sampleMSE {α : Type*} (s : Finset ι)
    (P : α → ι → ℝ) (a : ι → ℝ) (S : Set α) (θ₀ : α) :
    IsMinOn (fun θ ↦ sampleRMSE s (fun i ↦ P θ i - a i)) S θ₀ ↔
      IsMinOn (fun θ ↦ sampleMSE s (P θ) a) S θ₀ := by
  constructor
  · intro hmin θ hθ
    change sampleMSE s (P θ₀) a ≤ sampleMSE s (P θ) a
    rw [sampleMSE_eq_sampleRMSE_sq, sampleMSE_eq_sampleRMSE_sq]
    exact pow_le_pow_left₀ (sampleRMSE_nonneg _ _) (hmin hθ) 2
  · intro hmin θ hθ
    change sampleRMSE s (fun i ↦ P θ₀ i - a i) ≤ sampleRMSE s (fun i ↦ P θ i - a i)
    have hsq : sampleRMSE s (fun i ↦ P θ₀ i - a i) ^ 2 ≤
        sampleRMSE s (fun i ↦ P θ i - a i) ^ 2 := by
      rw [← sampleMSE_eq_sampleRMSE_sq, ← sampleMSE_eq_sampleRMSE_sq]
      exact hmin hθ
    exact le_of_sq_le_sq hsq (sampleRMSE_nonneg _ _)

end ScalingAndOptimization

/-! ### Logarithmic Damping and Asymptotic Outlier Dominance -/

section LogarithmicAndOutliers

variable {ι : Type*}

/-- Unit-shift logarithmic contraction: for `0 ≤ x` and `0 ≤ y`,
`|Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y|`. -/
theorem abs_log_one_add_sub_log_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y| := by
  wlog hyx : y ≤ x generalizing x y
  · rw [abs_sub_comm (Real.log (1 + x)), abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hyx)
  have h1y : (0 : ℝ) < 1 + y := by linarith
  have h1x : (0 : ℝ) < 1 + x := by linarith
  have hlog_le : Real.log (1 + y) ≤ Real.log (1 + x) :=
    Real.log_le_log h1y (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hlog_le), abs_of_nonneg (sub_nonneg.mpr hyx),
    ← Real.log_div h1x.ne' h1y.ne']
  have hdiv_pos : 0 < (1 + x) / (1 + y) := div_pos h1x h1y
  have hbound : Real.log ((1 + x) / (1 + y)) ≤ (1 + x) / (1 + y) - 1 :=
    Real.log_le_sub_one_of_pos hdiv_pos
  have hdiff : (1 + x) / (1 + y) - 1 = (x - y) / (1 + y) := by
    field_simp [h1y.ne']
    ring
  rw [hdiff] at hbound
  exact hbound.trans (div_le_self (sub_nonneg.mpr hyx) (by linarith))

/-- Logarithmic damping bound: whenever `0 ≤ p i` and `0 ≤ a i` for every `i ∈ s`,
`sampleRMSLE s p a ≤ sampleRMSE s (fun i ↦ p i - a i)`. -/
theorem sampleRMSLE_le_sampleRMSE {s : Finset ι} {p a : ι → ℝ}
    (hpa : ∀ i ∈ s, 0 ≤ p i ∧ 0 ≤ a i) :
    sampleRMSLE s p a ≤ sampleRMSE s (fun i ↦ p i - a i) := by
  rw [sampleRMSLE_apply, sampleRMSE_apply]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← sq_abs (Real.log (1 + p i) - Real.log (1 + a i)), ← sq_abs (p i - a i)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_log_one_add_sub_log_one_add_le (hpa i hi).1 (hpa i hi).2) 2

private lemma sq_log_le_four_mul {t : ℝ} (ht : 1 ≤ t) : Real.log t ^ 2 ≤ 4 * t := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hsqrt_pos : 0 < √t := Real.sqrt_pos.mpr ht_pos
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlog_eq : Real.log t = 2 * Real.log √t := by
    have hpow : (√t) ^ 2 = t := Real.sq_sqrt ht_pos.le
    calc
      Real.log t = Real.log ((√t) ^ 2) := by rw [hpow]
      _ = 2 * Real.log √t := by rw [Real.log_pow]; norm_num
  have hlog_le : Real.log t ≤ 2 * √t := by
    rw [hlog_eq]
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
  calc
    Real.log t ^ 2 ≤ (2 * √t) ^ 2 := hsq
    _ = 4 * (√t) ^ 2 := by ring
    _ = 4 * t := by rw [Real.sq_sqrt ht_pos.le]

/-- Single-outlier asymptotic damping of `sampleRMSLE` relative to `sampleRMSE`:
under a growing single-coordinate perturbation `Function.update a i₀ (a i₀ + M)` on nonnegative
data, the ratio `sampleRMSLE / sampleRMSE` converges to `0` as `M → +∞`. -/
theorem tendsto_sampleRMSLE_div_sampleRMSE_update [DecidableEq ι]
    {s : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ s) {p a : ι → ℝ}
    (hpa : ∀ i ∈ s, 0 ≤ p i ∧ 0 ≤ a i) :
    Filter.Tendsto
      (fun M ↦ sampleRMSLE s p (Function.update a i₀ (a i₀ + M)) /
        sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i))
      Filter.atTop (nhds 0) := by
  let C : ℝ := ∑ i ∈ s.erase i₀, (Real.log (1 + p i) - Real.log (1 + a i)) ^ 2
  let K : ℝ := 4 * (C + 2 * Real.log (1 + p i₀) ^ 2 + 8 * (1 + a i₀) + 8)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hK_nn : 0 ≤ K := by
    dsimp [K]
    linarith [(hpa i₀ hi₀).2, sq_nonneg (Real.log (1 + p i₀))]
  have hbound : ∀ᶠ M : ℝ in Filter.atTop,
      0 ≤ sampleRMSLE s p (Function.update a i₀ (a i₀ + M)) /
          sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i) ∧
        sampleRMSLE s p (Function.update a i₀ (a i₀ + M)) /
          sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i) ≤ √(K / M) := by
    rw [Filter.eventually_atTop]
    refine ⟨max (2 * (p i₀ - a i₀)) 1, fun M hM ↦ ?_⟩
    have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have hM2 : 2 * (p i₀ - a i₀) ≤ M := (le_max_left _ _).trans hM
    have hdiff : M / 2 ≤ M + a i₀ - p i₀ := by linarith
    have hnonneg :
        0 ≤ sampleRMSLE s p (Function.update a i₀ (a i₀ + M)) /
          sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i) :=
      div_nonneg (sampleRMSLE_nonneg _ _ _) (sampleRMSE_nonneg _ _)
    refine ⟨hnonneg, ?_⟩
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
    have hnum_split :
        ∑ i ∈ s, (Real.log (1 + p i) - Real.log (1 + Function.update a i₀ (a i₀ + M) i)) ^ 2 =
          (Real.log (1 + p i₀) - Real.log (1 + a i₀ + M)) ^ 2 + C := by
      rw [← Finset.add_sum_erase s _ hi₀, Function.update_self, add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have h1aM : 1 ≤ 1 + a i₀ + M := by linarith [(hpa i₀ hi₀).2]
    have hlogM : Real.log (1 + a i₀ + M) ^ 2 ≤ 4 * (1 + a i₀ + M) := sq_log_le_four_mul h1aM
    have hcross : (Real.log (1 + p i₀) - Real.log (1 + a i₀ + M)) ^ 2 ≤
        2 * Real.log (1 + p i₀) ^ 2 + 2 * Real.log (1 + a i₀ + M) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (1 + p i₀) + Real.log (1 + a i₀ + M))]
    have hnum_le :
        ∑ i ∈ s, (Real.log (1 + p i) - Real.log (1 + Function.update a i₀ (a i₀ + M) i)) ^ 2 ≤
          K / 4 * M := by
      calc
        ∑ i ∈ s, (Real.log (1 + p i) - Real.log (1 + Function.update a i₀ (a i₀ + M) i)) ^ 2
          ≤ 2 * Real.log (1 + p i₀) ^ 2 + 8 * (1 + a i₀ + M) + C := by linarith
        _ ≤ (C + 2 * Real.log (1 + p i₀) ^ 2 + 8 * (1 + a i₀)) * M + 8 * M := by
          have hC_mul : C + 2 * Real.log (1 + p i₀) ^ 2 + 8 * (1 + a i₀) ≤
              (C + 2 * Real.log (1 + p i₀) ^ 2 + 8 * (1 + a i₀)) * M :=
            le_mul_of_one_le_right (by linarith [(hpa i₀ hi₀).2, sq_nonneg (Real.log (1 + p i₀))])
              hM1
          linarith
        _ = K / 4 * M := by dsimp [K]; ring
    have hden_ge : M ^ 2 / 4 ≤
        ∑ i ∈ s, (p i - Function.update a i₀ (a i₀ + M) i) ^ 2 := by
      have hi₀_le : (p i₀ - Function.update a i₀ (a i₀ + M) i₀) ^ 2 ≤
          ∑ i ∈ s, (p i - Function.update a i₀ (a i₀ + M) i) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ (p i - Function.update a i₀ (a i₀ + M) i) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hi₀
      rw [Function.update_self] at hi₀_le
      have hsq_ge : M ^ 2 / 4 ≤ (p i₀ - (a i₀ + M)) ^ 2 := by
        have hstep := pow_le_pow_left₀ (half_pos hM_pos).le hdiff 2
        nlinarith
      exact hsq_ge.trans hi₀_le
    have hden_pos : 0 < ∑ i ∈ s, (p i - Function.update a i₀ (a i₀ + M) i) ^ 2 :=
      lt_of_lt_of_le (by positivity) hden_ge
    have hratio_sq :
        (sampleRMSLE s p (Function.update a i₀ (a i₀ + M)) /
          sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i)) ^ 2 ≤ K / M := by
      rw [div_pow, sampleRMSLE_sq, sampleRMSE_sq, div_div_div_cancel_right₀ hcard_pos.ne']
      rw [div_le_div_iff₀ hden_pos hM_pos]
      calc
        (∑ i ∈ s, (Real.log (1 + p i) - Real.log (1 + Function.update a i₀ (a i₀ + M) i)) ^ 2) * M
          ≤ (K / 4 * M) * M := mul_le_mul_of_nonneg_right hnum_le hM_pos.le
        _ = K * (M ^ 2 / 4) := by ring
        _ ≤ K * ∑ i ∈ s, (p i - Function.update a i₀ (a i₀ + M) i) ^ 2 :=
          mul_le_mul_of_nonneg_left hden_ge hK_nn
    exact le_of_sq_le_sq (hratio_sq.trans_eq (Real.sq_sqrt (div_nonneg hK_nn hM_pos.le)).symm)
      (Real.sqrt_nonneg _)
  have hsqrt_tend : Filter.Tendsto (fun M : ℝ ↦ √(K / M)) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun M : ℝ ↦ K / M) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Unconditional single-outlier dominance of `sampleMSE` over `sampleMAEOn`:
under a growing single-coordinate perturbation `Function.update a i₀ (a i₀ + M)`, the ratio
`sampleMAEOn / sampleMSE` converges to `0` as `M → +∞`. -/
theorem tendsto_sampleMAEOn_div_sampleMSE_update [DecidableEq ι]
    {s : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ s) (p a : ι → ℝ) :
    Filter.Tendsto
      (fun M ↦ sampleMAEOn s p (Function.update a i₀ (a i₀ + M)) /
        sampleMSE s p (Function.update a i₀ (a i₀ + M)))
      Filter.atTop (nhds 0) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  have hbound : ∀ᶠ M : ℝ in Filter.atTop,
      0 ≤ sampleMAEOn s p (Function.update a i₀ (a i₀ + M)) /
          sampleMSE s p (Function.update a i₀ (a i₀ + M)) ∧
        sampleMAEOn s p (Function.update a i₀ (a i₀ + M)) /
          sampleMSE s p (Function.update a i₀ (a i₀ + M)) ≤
            √(s.card : ℝ) / (M + a i₀ - p i₀) := by
    rw [Filter.eventually_atTop]
    refine ⟨p i₀ - a i₀ + 1, fun M hM ↦ ?_⟩
    have hdiff_pos : 0 < M + a i₀ - p i₀ := by linarith
    have hnonneg :
        0 ≤ sampleMAEOn s p (Function.update a i₀ (a i₀ + M)) /
          sampleMSE s p (Function.update a i₀ (a i₀ + M)) :=
      div_nonneg (sampleMAEOn_nonneg _ _ _) (sampleMSE_nonneg _ _ _)
    refine ⟨hnonneg, ?_⟩
    have hi₀_le : (p i₀ - Function.update a i₀ (a i₀ + M) i₀) ^ 2 ≤
        ∑ i ∈ s, (p i - Function.update a i₀ (a i₀ + M) i) ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ (p i - Function.update a i₀ (a i₀ + M) i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hi₀
    rw [Function.update_self] at hi₀_le
    have hmse_ge : (M + a i₀ - p i₀) ^ 2 / (s.card : ℝ) ≤
        sampleMSE s p (Function.update a i₀ (a i₀ + M)) := by
      rw [sampleMSE_apply]
      refine div_le_div_of_nonneg_right ?_ hcard_pos.le
      calc
        (M + a i₀ - p i₀) ^ 2 = (p i₀ - (a i₀ + M)) ^ 2 := by ring
        _ ≤ ∑ i ∈ s, (p i - Function.update a i₀ (a i₀ + M) i) ^ 2 := hi₀_le
    have hrmse_ge : (M + a i₀ - p i₀) / √(s.card : ℝ) ≤
        sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i) := by
      have hsq : ((M + a i₀ - p i₀) / √(s.card : ℝ)) ^ 2 ≤
          sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hcard_pos.le, ← sampleMSE_eq_sampleRMSE_sq]
        exact hmse_ge
      exact le_of_sq_le_sq hsq (sampleRMSE_nonneg _ _)
    have hrmse_pos : 0 < sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i) :=
      lt_of_lt_of_le (div_pos hdiff_pos (Real.sqrt_pos.mpr hcard_pos)) hrmse_ge
    calc
      sampleMAEOn s p (Function.update a i₀ (a i₀ + M)) /
          sampleMSE s p (Function.update a i₀ (a i₀ + M))
        ≤ sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i) /
            sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i) ^ 2 := by
          rw [← sampleMSE_eq_sampleRMSE_sq]
          exact div_le_div_of_nonneg_right (sampleMAEOn_le_sampleRMSE _ _ _)
            (sampleMSE_nonneg _ _ _)
      _ = (sampleRMSE s (fun i ↦ p i - Function.update a i₀ (a i₀ + M) i))⁻¹ := by
          rw [sq, div_mul_cancel_left₀ hrmse_pos.ne']
      _ ≤ ((M + a i₀ - p i₀) / √(s.card : ℝ))⁻¹ :=
          inv_anti₀ (div_pos hdiff_pos (Real.sqrt_pos.mpr hcard_pos)) hrmse_ge
      _ = √(s.card : ℝ) / (M + a i₀ - p i₀) := inv_div _ _
  have hden_tend : Filter.Tendsto (fun M : ℝ ↦ M + a i₀ - p i₀) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg, add_assoc] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (a i₀ - p i₀) Filter.tendsto_id
  have hupper_tend :
      Filter.Tendsto (fun M : ℝ ↦ √(s.card : ℝ) / (M + a i₀ - p i₀)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

end LogarithmicAndOutliers

/-! ### Concrete `[Nontrivial]` Witnesses -/

section ErrorMetricWitnesses

/-- Concrete `Fin 2` separation witness on nonnegative data (`p = ![0, 2]`, `a = ![0, 0]`):
`sampleMAEOn = 1 < √2 = sampleRMSE < 2 = sampleMAXE` and `sampleRMSLE < sampleRMSE`. -/
theorem exists_finTwo_strict_errorMetric_separation :
    ∃ (s : Finset (Fin 2)) (p a : Fin 2 → ℝ),
      s.Nonempty ∧ (∀ i ∈ s, 0 ≤ p i ∧ 0 ≤ a i) ∧
      sampleMAEOn s p a < sampleRMSE s (fun i ↦ p i - a i) ∧
      sampleRMSE s (fun i ↦ p i - a i) < sampleMAXE s p a ∧
      sampleRMSLE s p a < sampleRMSE s (fun i ↦ p i - a i) := by
  let s : Finset (Fin 2) := Finset.univ
  let p : Fin 2 → ℝ := ![0, 2]
  let a : Fin 2 → ℝ := ![0, 0]
  have hpa : ∀ i ∈ s, 0 ≤ p i ∧ 0 ≤ a i := fun i _ ↦ by
    fin_cases i <;> norm_num [p, a]
  have hmae : sampleMAEOn s p a = 1 := by
    rw [sampleMAEOn_apply, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
    norm_num [p, a]
  have hmse : sampleMSE s p a = 2 := by
    rw [sampleMSE_apply, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
    norm_num [p, a]
  have hrmse : sampleRMSE s (fun i ↦ p i - a i) = √2 := by
    rw [sampleRMSE_apply, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
    norm_num [p, a]
  have hmaxe : sampleMAXE s p a = 2 := by
    refine le_antisymm ((sampleMAXE_le_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [p, a]
    · have h1 := abs_sub_le_sampleMAXE (Finset.mem_univ (1 : Fin 2)) p a
      norm_num [p, a] at h1
      exact h1
  have hmae_lt_rmse : sampleMAEOn s p a < sampleRMSE s (fun i ↦ p i - a i) := by
    rw [hmae, hrmse]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hrmse_lt_maxe : sampleRMSE s (fun i ↦ p i - a i) < sampleMAXE s p a := by
    rw [hrmse, hmaxe]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrmsle_lt_rmse : sampleRMSLE s p a < sampleRMSE s (fun i ↦ p i - a i) := by
    have hlog3 : Real.log 3 < 2 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1)
      linarith
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hrmsle_sq : sampleRMSLE s p a ^ 2 = Real.log 3 ^ 2 / 2 := by
      rw [sampleRMSLE_sq, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
      norm_num [p, a]
    have hsq_lt : sampleRMSLE s p a ^ 2 < sampleRMSE s (fun i ↦ p i - a i) ^ 2 := by
      rw [hrmsle_sq, ← sampleMSE_eq_sampleRMSE_sq, hmse]
      have hpow : Real.log 3 ^ 2 < 2 ^ 2 := by nlinarith
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (sampleRMSE_nonneg _ _) hsq_lt
  exact ⟨s, p, a, Finset.univ_nonempty, hpa, hmae_lt_rmse, hrmse_lt_maxe, hrmsle_lt_rmse⟩

/-- Concrete `Fin 3` separation witness on strictly positive data (`p = ![1, 2, 5]`,
`a = ![1, 1, 2]`): `sampleMAEOn = 4 / 3 < √(10 / 3) = sampleRMSE < 3 = sampleMAXE` and
`sampleRMSLE < sampleRMSE`. -/
theorem exists_finThree_strict_errorMetric_separation :
    ∃ (s : Finset (Fin 3)) (p a : Fin 3 → ℝ),
      s.Nonempty ∧ (∀ i ∈ s, 0 < p i ∧ 0 < a i) ∧
      sampleMAEOn s p a < sampleRMSE s (fun i ↦ p i - a i) ∧
      sampleRMSE s (fun i ↦ p i - a i) < sampleMAXE s p a ∧
      sampleRMSLE s p a < sampleRMSE s (fun i ↦ p i - a i) := by
  let s : Finset (Fin 3) := Finset.univ
  let p : Fin 3 → ℝ := ![1, 2, 5]
  let a : Fin 3 → ℝ := ![1, 1, 2]
  have hpa : ∀ i ∈ s, 0 < p i ∧ 0 < a i := fun i _ ↦ by
    fin_cases i <;> norm_num [p, a]
  have hmae : sampleMAEOn s p a = 4 / 3 := by
    rw [sampleMAEOn_apply, Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin]
    norm_num [p, a]
  have hmse : sampleMSE s p a = 10 / 3 := by
    rw [sampleMSE_apply, Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin]
    norm_num [p, a]
  have hrmse : sampleRMSE s (fun i ↦ p i - a i) = √(10 / 3) := by
    rw [sampleRMSE_apply, Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin]
    norm_num [p, a]
  have hmaxe : sampleMAXE s p a = 3 := by
    refine le_antisymm ((sampleMAXE_le_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [p, a]
    · have h2 := abs_sub_le_sampleMAXE (Finset.mem_univ (2 : Fin 3)) p a
      norm_num [p, a] at h2
      exact h2
  have hmae_lt_rmse : sampleMAEOn s p a < sampleRMSE s (fun i ↦ p i - a i) := by
    rw [hmae, hrmse]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hrmse_lt_maxe : sampleRMSE s (fun i ↦ p i - a i) < sampleMAXE s p a := by
    rw [hrmse, hmaxe]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrmsle_lt_rmse : sampleRMSLE s p a < sampleRMSE s (fun i ↦ p i - a i) := by
    have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hlog32_lt : Real.log (3 / 2) < 1 / 2 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
        (by norm_num : (3 / 2 : ℝ) ≠ 1)
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      linarith
    have hrmsle_sq : sampleRMSLE s p a ^ 2 = (Real.log (3 / 2) ^ 2 + Real.log 2 ^ 2) / 3 := by
      rw [sampleRMSLE_sq, Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin]
      have hsub1 : Real.log (1 + p 1) - Real.log (1 + a 1) = Real.log (3 / 2) := by
        norm_num [p, a]
        rw [← Real.log_div (by norm_num) (by norm_num)]
      have hsub2 : Real.log (1 + p 2) - Real.log (1 + a 2) = Real.log 2 := by
        norm_num [p, a]
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      have hsub0 : Real.log (1 + p 0) - Real.log (1 + a 0) = 0 := by norm_num [p, a]
      rw [hsub0, hsub1, hsub2]
      norm_num
    have hsq_lt : sampleRMSLE s p a ^ 2 < sampleRMSE s (fun i ↦ p i - a i) ^ 2 := by
      rw [hrmsle_sq, ← sampleMSE_eq_sampleRMSE_sq, hmse]
      have h1 : Real.log (3 / 2) ^ 2 < (1 / 2) ^ 2 := by nlinarith
      have h2 : Real.log 2 ^ 2 < 1 ^ 2 := by nlinarith
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (sampleRMSE_nonneg _ _) hsq_lt
  exact ⟨s, p, a, Finset.univ_nonempty, hpa, hmae_lt_rmse, hrmse_lt_maxe, hrmsle_lt_rmse⟩

/-- Sharpness of the nonnegativity hypothesis `0 ≤ p i ∧ 0 ≤ a i` in `sampleRMSLE_le_sampleRMSE`:
on `(-1, 0)`, logarithmic differences can strictly exceed Euclidean differences. -/
theorem exists_finTwo_sampleRMSLE_gt_sampleRMSE_of_neg :
    ∃ (s : Finset (Fin 2)) (p a : Fin 2 → ℝ),
      s.Nonempty ∧ (∀ i ∈ s, -1 < p i ∧ -1 < a i) ∧
      sampleRMSE s (fun i ↦ p i - a i) < sampleRMSLE s p a := by
  let s : Finset (Fin 2) := Finset.univ
  let p : Fin 2 → ℝ := ![0, -1 / 2]
  let a : Fin 2 → ℝ := ![0, -3 / 4]
  have hpa : ∀ i ∈ s, -1 < p i ∧ -1 < a i := fun i _ ↦ by
    fin_cases i <;> norm_num [p, a]
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≠ 1)
    have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have hrmse_sq : sampleRMSE s (fun i ↦ p i - a i) ^ 2 = 1 / 32 := by
    rw [sampleRMSE_sq, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
    norm_num [p, a]
  have hrmsle_sq : sampleRMSLE s p a ^ 2 = Real.log 2 ^ 2 / 2 := by
    rw [sampleRMSLE_sq, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
    have hsub0 : Real.log (1 + p 0) - Real.log (1 + a 0) = 0 := by norm_num [p, a]
    have hsub1 : Real.log (1 + p 1) - Real.log (1 + a 1) = Real.log 2 := by
      norm_num [p, a]
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [hsub0, hsub1]
    norm_num
  have hsq_lt : sampleRMSE s (fun i ↦ p i - a i) ^ 2 < sampleRMSLE s p a ^ 2 := by
    rw [hrmse_sq, hrmsle_sq]
    have hpow : (1 / 2 : ℝ) ^ 2 < Real.log 2 ^ 2 := by nlinarith
    linarith
  exact ⟨s, p, a, Finset.univ_nonempty, hpa,
    lt_of_pow_lt_pow_left₀ 2 (sampleRMSLE_nonneg _ _ _) hsq_lt⟩

end ErrorMetricWitnesses

end PaperLib.Statistics
