module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Variance Accounted For, Weighted Composite VAF Objectives, and Relative Parameter Errors

Finite-sample goodness-of-fit metrics for scalar, vector-valued, and matrix-valued trajectories over
arbitrary finite index types `[Fintype ι]`, together with $\ell_1$-normalized weighted composite
objectives and direct versus scale-normalized relative parameter errors in `Statistics`.

## Main declarations

- `Statistics.sampleMean`, `Statistics.residualSumSquares`, `Statistics.totalSumSquares`,
  `Statistics.varianceAccountedFor`: finite-sample mean, residual sum of squares (RSS), total sum
  of squares (TSS), and Variance Accounted For ($\mathrm{VAF}$ / $R^2$), with nonnegativity,
  zero/positivity characterizations, constant-predictor Steiner decomposition, upper bound $\le 1$,
  exact equality-at-$1$ characterization on nonconstant references, and affine invariance.
- `Statistics.vecVAF`, `Statistics.matVAF`: componentwise vector and matrix VAF trajectories,
  reusing `Matrix.vec` (`Mathlib.LinearAlgebra.Matrix.Vec`) for matrix vectorization.
- `Statistics.l1Norm`, `Statistics.weightedVAFObjective`, `Statistics.matrixWeightedVAFObjective`:
  finite $\ell_1$ norm, $\ell_1$-normalized weighted composite VAF objective, positive-scale
  invariance, sharp upper bound $\le 1$ under nonnegative weights, exact attainment-at-$1$
  characterization, and the `[Nontrivial]` negative-weight counterexample
  `Statistics.exists_weightedVAFObjective_gt_one_of_neg_weight`.
- `Statistics.directRelError`, `Statistics.scaleNormRelError`: direct and scale-normalized relative
  parameter errors, exact bridge `Statistics.scaleNormRelError_eq_directRelError`, independent
  scaling invariances, vanishing characterizations, and `[Nontrivial]` witnesses on
  $\mathrm{Fin}\,2 \to \mathbb{R}$.

## References

* Eike Cramer, Leonard Paeleke, Alexander Mitsos, Manuel Dahmen, *Normalizing Flow-based
  Day-Ahead Wind Power Scenario Generation for Profitable and Reliable Delivery Commitments by
  Wind Farm Operators*, arXiv:2204.02242 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Statistics

/-! ### Sample Mean, Sums of Squares, and Variance Accounted For -/

section ScalarVAF

variable {ι : Type*} [Fintype ι]

/-- Finite-sample mean $|\iota|^{-1} \sum_{t \in \iota} y_t$ of a real-valued trajectory
$y : \iota \to \mathbb{R}$, evaluating to $0$ when $\iota$ is empty via totalized division. -/
noncomputable def sampleMean (y : ι → ℝ) : ℝ :=
  (∑ t : ι, y t) / (Fintype.card ι : ℝ)

lemma sampleMean_def (y : ι → ℝ) :
    sampleMean y = (∑ t : ι, y t) / (Fintype.card ι : ℝ) :=
  rfl

@[simp, grind =]
lemma sampleMean_zero : sampleMean (0 : ι → ℝ) = 0 := by
  simp [sampleMean_def]

/-- On any nonempty finite index type, `Statistics.sampleMean` preserves constant trajectories. -/
@[simp]
lemma sampleMean_const [Nonempty ι] (c : ℝ) : sampleMean (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [sampleMean_def, hcard]

/-- Centered deviations $y_t - \bar{y}$ sum unconditionally to zero over any finite index type. -/
theorem sum_sub_sampleMean_eq_zero (y : ι → ℝ) :
    ∑ t : ι, (y t - sampleMean y) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sampleMean_def]
    rw [mul_div_cancel₀ _ hcard, sub_self]

/-- Additivity of `Statistics.sampleMean`. -/
@[simp, grind =]
lemma sampleMean_add (y₁ y₂ : ι → ℝ) :
    sampleMean (y₁ + y₂) = sampleMean y₁ + sampleMean y₂ := by
  simp [sampleMean_def, Finset.sum_add_distrib, add_div]

/-- Constant-shift equivariance of `Statistics.sampleMean` on nonempty finite index types. -/
lemma sampleMean_add_const [Nonempty ι] (y : ι → ℝ) (c : ℝ) :
    sampleMean (fun t ↦ y t + c) = sampleMean y + c := by
  have h : (fun t ↦ y t + c) = y + fun _ ↦ c := rfl
  rw [h, sampleMean_add, sampleMean_const]

/-- Scalar homogeneity of `Statistics.sampleMean`. -/
@[simp, grind =]
lemma sampleMean_smul (c : ℝ) (y : ι → ℝ) :
    sampleMean (c • y) = c * sampleMean y := by
  simp [sampleMean_def, ← Finset.mul_sum, mul_div_assoc]

@[simp, grind =]
lemma sampleMean_neg (y : ι → ℝ) : sampleMean (-y) = -sampleMean y := by
  simpa using sampleMean_smul (-1) y

lemma sampleMean_sub (y₁ y₂ : ι → ℝ) :
    sampleMean (y₁ - y₂) = sampleMean y₁ - sampleMean y₂ := by
  rw [sub_eq_add_neg, sampleMean_add, sampleMean_neg, ← sub_eq_add_neg]

/-- Reindexing along a bijection preserves `Statistics.sampleMean`. -/
lemma sampleMean_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (y : ι → ℝ) :
    sampleMean (y ∘ e) = sampleMean y := by
  simp only [sampleMean_def, Function.comp_apply, Fintype.card_congr e]
  rw [e.sum_comp y]

/-- Residual sum of squares $\sum_{t \in \iota} (\hat{y}_t - y_t)^2$ between a predicted trajectory
`yPred` and a reference trajectory `yRef`. -/
noncomputable def residualSumSquares (yPred yRef : ι → ℝ) : ℝ :=
  ∑ t : ι, (yPred t - yRef t) ^ 2

lemma residualSumSquares_def (yPred yRef : ι → ℝ) :
    residualSumSquares yPred yRef = ∑ t : ι, (yPred t - yRef t) ^ 2 :=
  rfl

/-- Nonnegativity of `Statistics.residualSumSquares`. -/
lemma residualSumSquares_nonneg (yPred yRef : ι → ℝ) :
    0 ≤ residualSumSquares yPred yRef :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The residual sum of squares of a trajectory against itself vanishes. -/
@[simp, grind =]
lemma residualSumSquares_self (y : ι → ℝ) : residualSumSquares y y = 0 := by
  simp [residualSumSquares_def]

/-- Symmetry of `Statistics.residualSumSquares` in its two arguments. -/
lemma residualSumSquares_symm (yPred yRef : ι → ℝ) :
    residualSumSquares yPred yRef = residualSumSquares yRef yPred := by
  simp only [residualSumSquares_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- `Statistics.residualSumSquares yPred yRef = 0` holds if and only if `yPred = yRef`. -/
theorem residualSumSquares_eq_zero_iff (yPred yRef : ι → ℝ) :
    residualSumSquares yPred yRef = 0 ↔ yPred = yRef := by
  rw [residualSumSquares_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext t
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h t (Finset.mem_univ t)))
  · intro h t _
    rw [h, sub_self, zero_pow two_ne_zero]

/-- `0 < Statistics.residualSumSquares yPred yRef` holds if and only if `yPred ≠ yRef`. -/
theorem residualSumSquares_pos_iff (yPred yRef : ι → ℝ) :
    0 < residualSumSquares yPred yRef ↔ yPred ≠ yRef := by
  rw [ne_eq, ← residualSumSquares_eq_zero_iff]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (residualSumSquares_nonneg _ _) (Ne.symm h)⟩

/-- Shift invariance of `Statistics.residualSumSquares` under adding a common constant. -/
lemma residualSumSquares_add_const (yPred yRef : ι → ℝ) (c : ℝ) :
    residualSumSquares (fun t ↦ yPred t + c) (fun t ↦ yRef t + c) =
      residualSumSquares yPred yRef := by
  simp only [residualSumSquares_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Quadratic homogeneity of `Statistics.residualSumSquares` under scalar multiplication. -/
lemma residualSumSquares_smul (c : ℝ) (yPred yRef : ι → ℝ) :
    residualSumSquares (c • yPred) (c • yRef) = c ^ 2 * residualSumSquares yPred yRef := by
  simp only [residualSumSquares_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Reindexing along a bijection preserves `Statistics.residualSumSquares`. -/
lemma residualSumSquares_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (yPred yRef : ι → ℝ) :
    residualSumSquares (yPred ∘ e) (yRef ∘ e) = residualSumSquares yPred yRef := by
  simp only [residualSumSquares_def, Function.comp_apply]
  exact e.sum_comp fun t ↦ (yPred t - yRef t) ^ 2

/-- Total sum of squares $\sum_{t \in \iota} (y_t - \bar{y})^2$ of a real-valued trajectory
$y : \iota \to \mathbb{R}$ around its sample mean. -/
noncomputable def totalSumSquares (yRef : ι → ℝ) : ℝ :=
  ∑ t : ι, (yRef t - sampleMean yRef) ^ 2

lemma totalSumSquares_def (yRef : ι → ℝ) :
    totalSumSquares yRef = ∑ t : ι, (yRef t - sampleMean yRef) ^ 2 :=
  rfl

/-- `Statistics.totalSumSquares yRef` equals the residual sum of squares of `yRef` against its
constant sample-mean trajectory. -/
lemma totalSumSquares_eq_residualSumSquares (yRef : ι → ℝ) :
    totalSumSquares yRef = residualSumSquares yRef (fun _ ↦ sampleMean yRef) :=
  rfl

/-- Nonnegativity of `Statistics.totalSumSquares`. -/
lemma totalSumSquares_nonneg (yRef : ι → ℝ) : 0 ≤ totalSumSquares yRef :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Any constant trajectory has zero `Statistics.totalSumSquares`. -/
@[simp]
lemma totalSumSquares_const (c : ℝ) : totalSumSquares (fun _ : ι ↦ c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [totalSumSquares_def]
  · simp [totalSumSquares_def]

/-- `Statistics.totalSumSquares yRef = 0` holds if and only if all entries of `yRef` are pairwise
equal. -/
theorem totalSumSquares_eq_zero_iff (yRef : ι → ℝ) :
    totalSumSquares yRef = 0 ↔ ∀ s t : ι, yRef s = yRef t := by
  constructor
  · intro h s t
    rw [totalSumSquares_eq_residualSumSquares, residualSumSquares_eq_zero_iff] at h
    have hs := congrFun h s
    have ht := congrFun h t
    exact hs.trans ht.symm
  · intro hconst
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨t₀⟩⟩
    · simp [totalSumSquares_def]
    · rw [show yRef = fun _ ↦ yRef t₀ from funext fun t ↦ hconst t t₀]
      exact totalSumSquares_const (yRef t₀)

/-- `0 < Statistics.totalSumSquares yRef` holds if and only if `yRef` takes at least two distinct
values. -/
theorem totalSumSquares_pos_iff (yRef : ι → ℝ) :
    0 < totalSumSquares yRef ↔ ∃ s t : ι, yRef s ≠ yRef t := by
  have h : totalSumSquares yRef ≠ 0 ↔ ∃ s t : ι, yRef s ≠ yRef t := by
    have hnot := not_congr (totalSumSquares_eq_zero_iff yRef)
    push Not at hnot
    exact hnot
  rw [← h]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (totalSumSquares_nonneg yRef) hne.symm⟩

/-- Any two distinct sample values ensure strictly positive `Statistics.totalSumSquares`. -/
lemma totalSumSquares_pos_of_ne {yRef : ι → ℝ} {s t : ι} (hne : yRef s ≠ yRef t) :
    0 < totalSumSquares yRef :=
  (totalSumSquares_pos_iff yRef).mpr ⟨s, t, hne⟩

/-- Shift invariance of `Statistics.totalSumSquares` under adding a constant. -/
lemma totalSumSquares_add_const (yRef : ι → ℝ) (c : ℝ) :
    totalSumSquares (fun t ↦ yRef t + c) = totalSumSquares yRef := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [totalSumSquares_def]
  · simp only [totalSumSquares_def, sampleMean_add_const]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring

/-- Quadratic homogeneity of `Statistics.totalSumSquares` under scalar multiplication. -/
lemma totalSumSquares_smul (c : ℝ) (yRef : ι → ℝ) :
    totalSumSquares (c • yRef) = c ^ 2 * totalSumSquares yRef := by
  simp only [totalSumSquares_def, Pi.smul_apply, smul_eq_mul, sampleMean_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Reindexing along a bijection preserves `Statistics.totalSumSquares`. -/
lemma totalSumSquares_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (yRef : ι → ℝ) :
    totalSumSquares (yRef ∘ e) = totalSumSquares yRef := by
  simp only [totalSumSquares_def, Function.comp_apply, sampleMean_comp_equiv]
  exact e.sum_comp fun t ↦ (yRef t - sampleMean yRef) ^ 2

/-- Steiner / parallel-axis decomposition: the residual sum of squares of any constant predictor
`c` decomposes into `Statistics.totalSumSquares yRef` plus `|ι| * (c - sampleMean yRef) ^ 2`. -/
theorem residualSumSquares_const_eq_totalSumSquares_add (yRef : ι → ℝ) (c : ℝ) :
    residualSumSquares (fun _ ↦ c) yRef =
      totalSumSquares yRef + (Fintype.card ι : ℝ) * (c - sampleMean yRef) ^ 2 := by
  simp only [residualSumSquares_def, totalSumSquares_def]
  have hsplit : ∀ t : ι, (c - yRef t) ^ 2 =
      (yRef t - sampleMean yRef) ^ 2 + (c - sampleMean yRef) ^ 2 -
        2 * (c - sampleMean yRef) * (yRef t - sampleMean yRef) := fun t ↦ by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sub_sampleMean_eq_zero, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- Variance Accounted For ($\mathrm{VAF}$ / coefficient of determination $R^2$):
$1 - \mathrm{RSS}(\hat{y}, y) / \mathrm{TSS}(y)$. -/
noncomputable def varianceAccountedFor (yPred yRef : ι → ℝ) : ℝ :=
  1 - residualSumSquares yPred yRef / totalSumSquares yRef

lemma varianceAccountedFor_def (yPred yRef : ι → ℝ) :
    varianceAccountedFor yPred yRef = 1 - residualSumSquares yPred yRef / totalSumSquares yRef :=
  rfl

/-- `Statistics.varianceAccountedFor` is always bounded above by $1$. -/
theorem varianceAccountedFor_le_one (yPred yRef : ι → ℝ) :
    varianceAccountedFor yPred yRef ≤ 1 := by
  rw [varianceAccountedFor_def]
  have hdiv : 0 ≤ residualSumSquares yPred yRef / totalSumSquares yRef :=
    div_nonneg (residualSumSquares_nonneg _ _) (totalSumSquares_nonneg _)
  linarith

/-- For any nonconstant reference trajectory (`0 < totalSumSquares yRef`),
`Statistics.varianceAccountedFor yPred yRef = 1` holds if and only if `yPred = yRef`. -/
theorem varianceAccountedFor_eq_one_iff {yPred yRef : ι → ℝ}
    (htss : 0 < totalSumSquares yRef) :
    varianceAccountedFor yPred yRef = 1 ↔ yPred = yRef := by
  rw [varianceAccountedFor_def, sub_eq_self, div_eq_zero_iff]
  simp [htss.ne', residualSumSquares_eq_zero_iff]

/-- On any nonconstant reference trajectory, predicting the reference itself yields VAF equal
to $1$. -/
theorem varianceAccountedFor_self {yRef : ι → ℝ} (htss : 0 < totalSumSquares yRef) :
    varianceAccountedFor yRef yRef = 1 :=
  (varianceAccountedFor_eq_one_iff htss).mpr rfl

/-- On any nonconstant reference trajectory, any prediction differing from `yRef` has VAF strictly
less than $1$. -/
theorem varianceAccountedFor_lt_one_of_ne {yPred yRef : ι → ℝ}
    (htss : 0 < totalSumSquares yRef) (hne : yPred ≠ yRef) :
    varianceAccountedFor yPred yRef < 1 :=
  lt_of_le_of_ne (varianceAccountedFor_le_one yPred yRef)
    (mt (varianceAccountedFor_eq_one_iff htss).mp hne)

/-- On any nonconstant reference trajectory, predicting the constant sample mean achieves VAF equal
to $0$. -/
theorem varianceAccountedFor_const_sampleMean {yRef : ι → ℝ}
    (htss : 0 < totalSumSquares yRef) :
    varianceAccountedFor (fun _ ↦ sampleMean yRef) yRef = 0 := by
  rw [varianceAccountedFor_def, residualSumSquares_symm, ← totalSumSquares_eq_residualSumSquares,
    div_self htss.ne', sub_self]

/-- On any nonconstant reference trajectory, every constant predictor achieves nonpositive VAF. -/
theorem varianceAccountedFor_const_le_zero {yRef : ι → ℝ}
    (htss : 0 < totalSumSquares yRef) (c : ℝ) :
    varianceAccountedFor (fun _ ↦ c) yRef ≤ 0 := by
  rw [varianceAccountedFor_def, residualSumSquares_const_eq_totalSumSquares_add]
  have hge : totalSumSquares yRef ≤
      totalSumSquares yRef + (Fintype.card ι : ℝ) * (c - sampleMean yRef) ^ 2 := by
    have hnn : 0 ≤ (Fintype.card ι : ℝ) * (c - sampleMean yRef) ^ 2 := by positivity
    linarith
  have h1 : 1 ≤ (totalSumSquares yRef + (Fintype.card ι : ℝ) * (c - sampleMean yRef) ^ 2) /
      totalSumSquares yRef :=
    (one_le_div htss).mpr hge
  linarith

/-- Shift invariance of `Statistics.varianceAccountedFor` under adding a common constant. -/
theorem varianceAccountedFor_add_const (yPred yRef : ι → ℝ) (c : ℝ) :
    varianceAccountedFor (fun t ↦ yPred t + c) (fun t ↦ yRef t + c) =
      varianceAccountedFor yPred yRef := by
  rw [varianceAccountedFor_def, residualSumSquares_add_const, totalSumSquares_add_const,
    varianceAccountedFor_def]

/-- Nonzero scaling invariance of `Statistics.varianceAccountedFor`. -/
theorem varianceAccountedFor_smul {c : ℝ} (hc : c ≠ 0) (yPred yRef : ι → ℝ) :
    varianceAccountedFor (c • yPred) (c • yRef) = varianceAccountedFor yPred yRef := by
  rw [varianceAccountedFor_def, residualSumSquares_smul, totalSumSquares_smul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc), varianceAccountedFor_def]

/-- Reindexing along a bijection preserves `Statistics.varianceAccountedFor`. -/
lemma varianceAccountedFor_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (yPred yRef : ι → ℝ) :
    varianceAccountedFor (yPred ∘ e) (yRef ∘ e) = varianceAccountedFor yPred yRef := by
  rw [varianceAccountedFor_def, residualSumSquares_comp_equiv, totalSumSquares_comp_equiv,
    varianceAccountedFor_def]

end ScalarVAF

/-! ### Vector/Matrix VAF and $\ell_1$-Normalized Weighted Composite VAF Objectives -/

section VectorMatrixVAF

variable {ι κ κ' : Type*} [Fintype ι]

/-- Componentwise Variance Accounted For of a vector-valued trajectory `mPred` against `mRef`. -/
noncomputable def vecVAF (mPred mRef : ι → κ → ℝ) (k : κ) : ℝ :=
  varianceAccountedFor (fun t ↦ mPred t k) (fun t ↦ mRef t k)

lemma vecVAF_def (mPred mRef : ι → κ → ℝ) :
    vecVAF mPred mRef = fun k ↦ varianceAccountedFor (fun t ↦ mPred t k) (fun t ↦ mRef t k) :=
  rfl

@[simp, grind =]
lemma vecVAF_apply (mPred mRef : ι → κ → ℝ) (k : κ) :
    vecVAF mPred mRef k = varianceAccountedFor (fun t ↦ mPred t k) (fun t ↦ mRef t k) :=
  rfl

/-- Every coordinate of `Statistics.vecVAF` is bounded above by $1$. -/
lemma vecVAF_le_one (mPred mRef : ι → κ → ℝ) (k : κ) :
    vecVAF mPred mRef k ≤ 1 :=
  varianceAccountedFor_le_one _ _

/-- For a nonconstant reference coordinate `k`, `Statistics.vecVAF mPred mRef k = 1` holds if and
only if the predicted and reference trajectories agree identically at coordinate `k`. -/
theorem vecVAF_eq_one_iff (mPred mRef : ι → κ → ℝ) {k : κ}
    (htss : 0 < totalSumSquares (fun t ↦ mRef t k)) :
    vecVAF mPred mRef k = 1 ↔ ∀ t : ι, mPred t k = mRef t k := by
  rw [vecVAF_apply, varianceAccountedFor_eq_one_iff htss, funext_iff]

/-- Entrywise Variance Accounted For matrix of a matrix-valued trajectory `ΩPred` against
`ΩRef`. -/
noncomputable def matVAF (ΩPred ΩRef : ι → Matrix κ κ' ℝ) : Matrix κ κ' ℝ :=
  Matrix.of fun i j ↦ varianceAccountedFor (fun t ↦ ΩPred t i j) (fun t ↦ ΩRef t i j)

lemma matVAF_def (ΩPred ΩRef : ι → Matrix κ κ' ℝ) :
    matVAF ΩPred ΩRef =
      Matrix.of fun i j ↦ varianceAccountedFor (fun t ↦ ΩPred t i j) (fun t ↦ ΩRef t i j) :=
  rfl

@[simp, grind =]
lemma matVAF_apply (ΩPred ΩRef : ι → Matrix κ κ' ℝ) (i : κ) (j : κ') :
    matVAF ΩPred ΩRef i j = varianceAccountedFor (fun t ↦ ΩPred t i j) (fun t ↦ ΩRef t i j) :=
  rfl

/-- Every entry of `Statistics.matVAF` is bounded above by $1$. -/
lemma matVAF_le_one (ΩPred ΩRef : ι → Matrix κ κ' ℝ) (i : κ) (j : κ') :
    matVAF ΩPred ΩRef i j ≤ 1 :=
  varianceAccountedFor_le_one _ _

/-- For a nonconstant reference matrix entry `(i, j)`, `Statistics.matVAF ΩPred ΩRef i j = 1` holds
if and only if `ΩPred t i j = ΩRef t i j` for every time index `t`. -/
theorem matVAF_eq_one_iff (ΩPred ΩRef : ι → Matrix κ κ' ℝ) {i : κ} {j : κ'}
    (htss : 0 < totalSumSquares (fun t ↦ ΩRef t i j)) :
    matVAF ΩPred ΩRef i j = 1 ↔ ∀ t : ι, ΩPred t i j = ΩRef t i j := by
  rw [matVAF_apply, varianceAccountedFor_eq_one_iff htss, funext_iff]

lemma vec_matVAF_le_one (ΩPred ΩRef : ι → Matrix κ κ' ℝ) (p : κ' × κ) :
    (matVAF ΩPred ΩRef).vec p ≤ 1 :=
  matVAF_le_one ΩPred ΩRef p.2 p.1

end VectorMatrixVAF

section WeightedObjective

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Finite $\ell_1$ norm $\sum_{i \in \alpha} |w_i|$ of a real weight vector `w : α → ℝ`. -/
noncomputable def l1Norm (w : α → ℝ) : ℝ :=
  ∑ i : α, |w i|

lemma l1Norm_def (w : α → ℝ) : l1Norm w = ∑ i : α, |w i| :=
  rfl

/-- Nonnegativity of `Statistics.l1Norm`. -/
lemma l1Norm_nonneg (w : α → ℝ) : 0 ≤ l1Norm w :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
lemma l1Norm_zero : l1Norm (0 : α → ℝ) = 0 := by
  simp [l1Norm_def]

@[simp, grind =]
lemma l1Norm_neg (w : α → ℝ) : l1Norm (-w) = l1Norm w := by
  simp [l1Norm_def]

/-- For a nonnegative vector, `Statistics.l1Norm` coincides with the plain sum of coordinates. -/
lemma l1Norm_eq_sum_of_nonneg {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) :
    l1Norm w = ∑ i : α, w i := by
  simp only [l1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hw i)

/-- `Statistics.l1Norm w = 0` holds if and only if `w = 0`. -/
lemma l1Norm_eq_zero_iff (w : α → ℝ) : l1Norm w = 0 ↔ w = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  constructor
  · intro h
    ext i
    exact abs_eq_zero.mp (h i (Finset.mem_univ i))
  · intro h i _
    rw [h, Pi.zero_apply, abs_zero]

/-- `0 < Statistics.l1Norm w` holds if and only if `w` has at least one nonzero entry. -/
theorem l1Norm_pos_iff (w : α → ℝ) : 0 < l1Norm w ↔ ∃ i : α, w i ≠ 0 := by
  have h : l1Norm w ≠ 0 ↔ ∃ i : α, w i ≠ 0 := by
    have hnot := not_congr (l1Norm_eq_zero_iff w)
    simpa [funext_iff] using hnot
  rw [← h]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (l1Norm_nonneg w) hne.symm⟩

/-- Positive homogeneity of `Statistics.l1Norm`. -/
@[simp, grind =]
lemma l1Norm_smul (c : ℝ) (w : α → ℝ) : l1Norm (c • w) = |c| * l1Norm w := by
  simp [l1Norm_def, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `Statistics.l1Norm`. -/
lemma l1Norm_add_le (w₁ w₂ : α → ℝ) : l1Norm (w₁ + w₂) ≤ l1Norm w₁ + l1Norm w₂ := by
  simp only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (w₁ i) (w₂ i)

/-- $\ell_1$-normalized weighted composite VAF objective combining two finite blocks of scores
`v₁ : α → ℝ` and `v₂ : β → ℝ` with weights `w₁ : α → ℝ` and `w₂ : β → ℝ`:
$(\sum_i w_{1,i} v_{1,i} + \sum_j w_{2,j} v_{2,j}) / (\|w_1\|_1 + \|w_2\|_1)$. -/
noncomputable def weightedVAFObjective (w₁ : α → ℝ) (w₂ : β → ℝ)
    (v₁ : α → ℝ) (v₂ : β → ℝ) : ℝ :=
  (∑ i : α, w₁ i * v₁ i + ∑ j : β, w₂ j * v₂ j) / (l1Norm w₁ + l1Norm w₂)

lemma weightedVAFObjective_def (w₁ : α → ℝ) (w₂ : β → ℝ) (v₁ : α → ℝ) (v₂ : β → ℝ) :
    weightedVAFObjective w₁ w₂ v₁ v₂ =
      (∑ i : α, w₁ i * v₁ i + ∑ j : β, w₂ j * v₂ j) / (l1Norm w₁ + l1Norm w₂) :=
  rfl

/-- Dot-product formulation of `Statistics.weightedVAFObjective`. -/
lemma weightedVAFObjective_eq_dotProduct (w₁ : α → ℝ) (w₂ : β → ℝ)
    (v₁ : α → ℝ) (v₂ : β → ℝ) :
    weightedVAFObjective w₁ w₂ v₁ v₂ = (w₁ ⬝ᵥ v₁ + w₂ ⬝ᵥ v₂) / (l1Norm w₁ + l1Norm w₂) :=
  rfl

/-- Invariance of `Statistics.weightedVAFObjective` under positive rescaling of both weight
blocks. -/
theorem weightedVAFObjective_smul_weights {c : ℝ} (hc : 0 < c)
    (w₁ : α → ℝ) (w₂ : β → ℝ) (v₁ : α → ℝ) (v₂ : β → ℝ) :
    weightedVAFObjective (c • w₁) (c • w₂) v₁ v₂ = weightedVAFObjective w₁ w₂ v₁ v₂ := by
  simp only [weightedVAFObjective_def, Pi.smul_apply, smul_eq_mul, l1Norm_smul, abs_of_pos hc,
    mul_assoc, ← Finset.mul_sum, ← mul_add]
  exact mul_div_mul_left _ _ hc.ne'

/-- Under nonnegative weights and componentwise upper bounds $v_1 \le 1$, $v_2 \le 1$,
`Statistics.weightedVAFObjective` is bounded above by $1$. -/
theorem weightedVAFObjective_le_one {w₁ : α → ℝ} {w₂ : β → ℝ} {v₁ : α → ℝ} {v₂ : β → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (hv₁ : ∀ i, v₁ i ≤ 1) (hv₂ : ∀ j, v₂ j ≤ 1) :
    weightedVAFObjective w₁ w₂ v₁ v₂ ≤ 1 := by
  rw [weightedVAFObjective_def]
  have h₁ : ∑ i : α, w₁ i * v₁ i ≤ l1Norm w₁ := by
    rw [l1Norm_eq_sum_of_nonneg hw₁]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv₁ i) (hw₁ i)
  have h₂ : ∑ j : β, w₂ j * v₂ j ≤ l1Norm w₂ := by
    rw [l1Norm_eq_sum_of_nonneg hw₂]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv₂ j) (hw₂ j)
  exact div_le_one_of_le₀ (add_le_add h₁ h₂) (add_nonneg (l1Norm_nonneg w₁) (l1Norm_nonneg w₂))

private lemma sum_mul_one_sub_eq_zero_iff {γ : Type*} [Fintype γ] {w v : γ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ≤ 1) :
    ∑ i : γ, w i * (1 - v i) = 0 ↔ ∀ i, 0 < w i → v i = 1 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw i) (sub_nonneg.mpr (hv i))]
  constructor
  · intro h i hpos
    have hi : w i * (1 - v i) = 0 := h i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hw0 | hv1
    · exact absurd hw0 hpos.ne'
    · linarith
  · intro h i _
    rcases eq_or_lt_of_le (hw i) with hw0 | hpos
    · rw [← hw0, zero_mul]
    · rw [h i hpos, sub_self, mul_zero]

/-- Equality characterization for `Statistics.weightedVAFObjective`: under nonnegative weights with
positive total $\ell_1$ norm and componentwise bounds $v_1 \le 1$, $v_2 \le 1$, the composite
objective attains $1$ if and only if every positively weighted component equals $1$. -/
theorem weightedVAFObjective_eq_one_iff {w₁ : α → ℝ} {w₂ : β → ℝ} {v₁ : α → ℝ} {v₂ : β → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (hpos : 0 < l1Norm w₁ + l1Norm w₂)
    (hv₁ : ∀ i, v₁ i ≤ 1) (hv₂ : ∀ j, v₂ j ≤ 1) :
    weightedVAFObjective w₁ w₂ v₁ v₂ = 1 ↔
      (∀ i, 0 < w₁ i → v₁ i = 1) ∧ (∀ j, 0 < w₂ j → v₂ j = 1) := by
  rw [weightedVAFObjective_def, div_eq_one_iff_eq hpos.ne']
  have hgap : (∑ i : α, w₁ i * v₁ i + ∑ j : β, w₂ j * v₂ j = l1Norm w₁ + l1Norm w₂) ↔
      (∑ i : α, w₁ i * (1 - v₁ i)) + (∑ j : β, w₂ j * (1 - v₂ j)) = 0 := by
    have h₁ : ∑ i : α, w₁ i * (1 - v₁ i) = l1Norm w₁ - ∑ i : α, w₁ i * v₁ i := by
      rw [l1Norm_eq_sum_of_nonneg hw₁, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h₂ : ∑ j : β, w₂ j * (1 - v₂ j) = l1Norm w₂ - ∑ j : β, w₂ j * v₂ j := by
      rw [l1Norm_eq_sum_of_nonneg hw₂, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h₁, h₂]
    constructor <;> intro h <;> linarith
  have hnn₁ : 0 ≤ ∑ i : α, w₁ i * (1 - v₁ i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw₁ i) (sub_nonneg.mpr (hv₁ i))
  have hnn₂ : 0 ≤ ∑ j : β, w₂ j * (1 - v₂ j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw₂ j) (sub_nonneg.mpr (hv₂ j))
  rw [hgap, add_eq_zero_iff_of_nonneg hnn₁ hnn₂,
    sum_mul_one_sub_eq_zero_iff hw₁ hv₁, sum_mul_one_sub_eq_zero_iff hw₂ hv₂]

/-- Sharpness counterexample on the nontrivial domain `Fin 2 → ℝ`: dropping weight nonnegativity
allows `Statistics.weightedVAFObjective` to strictly exceed $1$ even when the total $\ell_1$ norm
is positive and every score satisfies $v \le 1$. -/
theorem exists_weightedVAFObjective_gt_one_of_neg_weight :
    ∃ (w₁ w₂ v₁ v₂ : Fin 2 → ℝ),
      0 < l1Norm w₁ + l1Norm w₂ ∧ (∃ i, w₁ i < 0) ∧
      (∀ i, v₁ i ≤ 1) ∧ (∀ j, v₂ j ≤ 1) ∧
      1 < weightedVAFObjective w₁ w₂ v₁ v₂ := by
  refine ⟨![-1, 0], ![0, 0], ![-2, 0], ![0, 0], ?_, ?_, ?_, ?_, ?_⟩
  · simp [l1Norm_def, Fin.sum_univ_two]
  · exact ⟨0, by norm_num⟩
  · intro i
    fin_cases i <;> norm_num
  · intro j
    fin_cases j <;> norm_num
  · simp [weightedVAFObjective_def, l1Norm_def, Fin.sum_univ_two]

end WeightedObjective

section MatrixWeightedObjective

variable {ι κ₁ κ₂ κ₃ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]

/-- Composite $\ell_1$-normalized weighted VAF objective combining a vector trajectory VAF
`Statistics.vecVAF mPred mRef` and a vectorized matrix trajectory VAF
`(Statistics.matVAF ΩPred ΩRef).vec` (using `Matrix.vec`). -/
noncomputable def matrixWeightedVAFObjective
    (wVec : κ₁ → ℝ) (wMat : κ₃ × κ₂ → ℝ)
    (mPred mRef : ι → κ₁ → ℝ) (ΩPred ΩRef : ι → Matrix κ₂ κ₃ ℝ) : ℝ :=
  weightedVAFObjective wVec wMat (vecVAF mPred mRef) (matVAF ΩPred ΩRef).vec

lemma matrixWeightedVAFObjective_def
    (wVec : κ₁ → ℝ) (wMat : κ₃ × κ₂ → ℝ)
    (mPred mRef : ι → κ₁ → ℝ) (ΩPred ΩRef : ι → Matrix κ₂ κ₃ ℝ) :
    matrixWeightedVAFObjective wVec wMat mPred mRef ΩPred ΩRef =
      weightedVAFObjective wVec wMat (vecVAF mPred mRef) (matVAF ΩPred ΩRef).vec :=
  rfl

/-- Positive weight-scaling invariance of `Statistics.matrixWeightedVAFObjective`. -/
lemma matrixWeightedVAFObjective_smul_weights {c : ℝ} (hc : 0 < c)
    (wVec : κ₁ → ℝ) (wMat : κ₃ × κ₂ → ℝ)
    (mPred mRef : ι → κ₁ → ℝ) (ΩPred ΩRef : ι → Matrix κ₂ κ₃ ℝ) :
    matrixWeightedVAFObjective (c • wVec) (c • wMat) mPred mRef ΩPred ΩRef =
      matrixWeightedVAFObjective wVec wMat mPred mRef ΩPred ΩRef :=
  weightedVAFObjective_smul_weights hc wVec wMat _ _

/-- Under nonnegative weights, `Statistics.matrixWeightedVAFObjective` is bounded above by $1$. -/
theorem matrixWeightedVAFObjective_le_one
    {wVec : κ₁ → ℝ} {wMat : κ₃ × κ₂ → ℝ}
    (hwVec : ∀ k, 0 ≤ wVec k) (hwMat : ∀ p, 0 ≤ wMat p)
    (mPred mRef : ι → κ₁ → ℝ) (ΩPred ΩRef : ι → Matrix κ₂ κ₃ ℝ) :
    matrixWeightedVAFObjective wVec wMat mPred mRef ΩPred ΩRef ≤ 1 :=
  weightedVAFObjective_le_one hwVec hwMat (vecVAF_le_one mPred mRef) (vec_matVAF_le_one ΩPred ΩRef)

/-- Exact attainment-at-$1$ characterization for `Statistics.matrixWeightedVAFObjective`: under
nonnegative weights with positive total $\ell_1$ norm and nonconstant reference trajectories on
every positively weighted entry, the objective equals $1$ if and only if the predicted and
reference trajectories coincide identically on all positively weighted vector coordinates and
matrix entries. -/
theorem matrixWeightedVAFObjective_eq_one_iff
    {wVec : κ₁ → ℝ} {wMat : κ₃ × κ₂ → ℝ}
    (hwVec : ∀ k, 0 ≤ wVec k) (hwMat : ∀ p, 0 ≤ wMat p)
    (hpos : 0 < l1Norm wVec + l1Norm wMat)
    {mPred mRef : ι → κ₁ → ℝ} {ΩPred ΩRef : ι → Matrix κ₂ κ₃ ℝ}
    (htssVec : ∀ k, 0 < wVec k → 0 < totalSumSquares (fun t ↦ mRef t k))
    (htssMat : ∀ i j, 0 < wMat (j, i) → 0 < totalSumSquares (fun t ↦ ΩRef t i j)) :
    matrixWeightedVAFObjective wVec wMat mPred mRef ΩPred ΩRef = 1 ↔
      (∀ k, 0 < wVec k → ∀ t : ι, mPred t k = mRef t k) ∧
      (∀ i j, 0 < wMat (j, i) → ∀ t : ι, ΩPred t i j = ΩRef t i j) := by
  rw [matrixWeightedVAFObjective_def,
    weightedVAFObjective_eq_one_iff hwVec hwMat hpos
      (vecVAF_le_one mPred mRef) (vec_matVAF_le_one ΩPred ΩRef)]
  constructor
  · rintro ⟨hVec, hMat⟩
    refine ⟨fun k hk ↦ (vecVAF_eq_one_iff mPred mRef (htssVec k hk)).mp (hVec k hk), ?_⟩
    intro i j hij
    have hentry : matVAF ΩPred ΩRef i j = 1 := hMat (j, i) hij
    exact (matVAF_eq_one_iff ΩPred ΩRef (htssMat i j hij)).mp hentry
  · rintro ⟨hVec, hMat⟩
    refine ⟨fun k hk ↦ (vecVAF_eq_one_iff mPred mRef (htssVec k hk)).mpr (hVec k hk), ?_⟩
    rintro ⟨j, i⟩ hij
    exact (matVAF_eq_one_iff ΩPred ΩRef (htssMat i j hij)).mpr (hMat i j hij)

/-- Exact trajectory recovery yields `Statistics.matrixWeightedVAFObjective = 1` whenever the
weights are nonnegative with positive total $\ell_1$ norm and every positively weighted reference
entry is nonconstant. -/
theorem matrixWeightedVAFObjective_self
    {wVec : κ₁ → ℝ} {wMat : κ₃ × κ₂ → ℝ}
    (hwVec : ∀ k, 0 ≤ wVec k) (hwMat : ∀ p, 0 ≤ wMat p)
    (hpos : 0 < l1Norm wVec + l1Norm wMat)
    {mRef : ι → κ₁ → ℝ} {ΩRef : ι → Matrix κ₂ κ₃ ℝ}
    (htssVec : ∀ k, 0 < wVec k → 0 < totalSumSquares (fun t ↦ mRef t k))
    (htssMat : ∀ i j, 0 < wMat (j, i) → 0 < totalSumSquares (fun t ↦ ΩRef t i j)) :
    matrixWeightedVAFObjective wVec wMat mRef mRef ΩRef ΩRef = 1 :=
  (matrixWeightedVAFObjective_eq_one_iff hwVec hwMat hpos htssVec htssMat).mpr
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

end MatrixWeightedObjective

/-! ### Direct and Scale-Normalized Relative Parameter Errors -/

section RelativeParameterError

/-- Direct relative error $|1 - \hat{\theta} / \theta|$ between an estimated parameter `est` and
a reference parameter `ref`. -/
noncomputable def directRelError (est ref : ℝ) : ℝ :=
  |1 - est / ref|

lemma directRelError_def (est ref : ℝ) : directRelError est ref = |1 - est / ref| :=
  rfl

/-- Nonnegativity of `Statistics.directRelError`. -/
lemma directRelError_nonneg (est ref : ℝ) : 0 ≤ directRelError est ref :=
  abs_nonneg _

/-- Exact recovery of a nonzero reference parameter gives zero `Statistics.directRelError`. -/
lemma directRelError_self {ref : ℝ} (href : ref ≠ 0) : directRelError ref ref = 0 := by
  rw [directRelError_def, div_self href, sub_self, abs_zero]

/-- For a nonzero reference parameter `ref`, `Statistics.directRelError est ref = 0` holds if and
only if `est = ref`. -/
theorem directRelError_eq_zero_iff (est : ℝ) {ref : ℝ} (href : ref ≠ 0) :
    directRelError est ref = 0 ↔ est = ref := by
  rw [directRelError_def, abs_eq_zero, sub_eq_zero, eq_comm, div_eq_one_iff_eq href]

/-- Equivalent ratio expression $|\theta - \hat{\theta}| / |\theta|$ for
`Statistics.directRelError` when `ref ≠ 0`. -/
lemma directRelError_eq_abs_sub_div (est : ℝ) {ref : ℝ} (href : ref ≠ 0) :
    directRelError est ref = |ref - est| / |ref| := by
  rw [directRelError_def, ← abs_div, sub_div, div_self href]

/-- Common nonzero rescaling of both estimate and reference leaves `Statistics.directRelError`
invariant. -/
lemma directRelError_smul_both {c : ℝ} (hc : c ≠ 0) (est ref : ℝ) :
    directRelError (c * est) (c * ref) = directRelError est ref := by
  rw [directRelError_def, mul_div_mul_left _ _ hc, directRelError_def]

/-- Scale-normalized relative error $|1 - (\hat{\theta} / \theta) (\theta_0 / \hat{\theta}_0)|$
comparing `est / estRef` against `ref / refRef` up to an arbitrary nonzero global scale factor. -/
noncomputable def scaleNormRelError (est ref estRef refRef : ℝ) : ℝ :=
  |1 - (est / ref) * (refRef / estRef)|

lemma scaleNormRelError_def (est ref estRef refRef : ℝ) :
    scaleNormRelError est ref estRef refRef = |1 - (est / ref) * (refRef / estRef)| :=
  rfl

/-- Nonnegativity of `Statistics.scaleNormRelError`. -/
lemma scaleNormRelError_nonneg (est ref estRef refRef : ℝ) :
    0 ≤ scaleNormRelError est ref estRef refRef :=
  abs_nonneg _

/-- Exact bridge expressing `Statistics.scaleNormRelError` as the `Statistics.directRelError` of
the normalized ratios `est / estRef` and `ref / refRef`. -/
lemma scaleNormRelError_eq_directRelError (est ref estRef refRef : ℝ) :
    scaleNormRelError est ref estRef refRef = directRelError (est / estRef) (ref / refRef) := by
  rw [scaleNormRelError_def, directRelError_def]
  congr 2
  rw [div_div_div_eq, div_mul_div_comm, mul_comm ref estRef]

/-- At the anchor parameter itself (`est = estRef`, `ref = refRef`), `Statistics.scaleNormRelError`
vanishes whenever both anchor values are nonzero. -/
lemma scaleNormRelError_ref {estRef refRef : ℝ} (hestRef : estRef ≠ 0) (hrefRef : refRef ≠ 0) :
    scaleNormRelError estRef refRef estRef refRef = 0 := by
  rw [scaleNormRelError_def]
  have h1 : (estRef / refRef) * (refRef / estRef) = 1 := by
    field_simp
  rw [h1, sub_self, abs_zero]

/-- Invariance of `Statistics.scaleNormRelError` under nonzero rescaling of the estimated
parameters `(est, estRef)`. -/
theorem scaleNormRelError_smul_est {α : ℝ} (hα : α ≠ 0) (est ref estRef refRef : ℝ) :
    scaleNormRelError (α * est) ref (α * estRef) refRef =
      scaleNormRelError est ref estRef refRef := by
  rw [scaleNormRelError_eq_directRelError, mul_div_mul_left _ _ hα,
    ← scaleNormRelError_eq_directRelError]

/-- Invariance of `Statistics.scaleNormRelError` under nonzero rescaling of the reference
parameters `(ref, refRef)`. -/
theorem scaleNormRelError_smul_ref {β : ℝ} (hβ : β ≠ 0) (est ref estRef refRef : ℝ) :
    scaleNormRelError est (β * ref) estRef (β * refRef) =
      scaleNormRelError est ref estRef refRef := by
  rw [scaleNormRelError_eq_directRelError, mul_div_mul_left _ _ hβ,
    ← scaleNormRelError_eq_directRelError]

/-- Vanishing characterization for `Statistics.scaleNormRelError`: when `ref`, `estRef`, and
`refRef` are nonzero, `Statistics.scaleNormRelError est ref estRef refRef = 0` holds if and only
if the normalized ratios agree (`est / estRef = ref / refRef`). -/
theorem scaleNormRelError_eq_zero_iff (est : ℝ) {ref estRef refRef : ℝ}
    (href : ref ≠ 0) (hestRef : estRef ≠ 0) (hrefRef : refRef ≠ 0) :
    scaleNormRelError est ref estRef refRef = 0 ↔ est / estRef = ref / refRef := by
  rw [scaleNormRelError_def, abs_eq_zero, sub_eq_zero, eq_comm, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero href hestRef), div_eq_div_iff hestRef hrefRef]

end RelativeParameterError

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2 → ℝ` exhibiting a nonconstant reference trajectory achieving
`Statistics.varianceAccountedFor = 1`. -/
theorem exists_nontrivial_varianceAccountedFor_eq_one :
    ∃ yPred yRef : Fin 2 → ℝ,
      0 < totalSumSquares yRef ∧ varianceAccountedFor yPred yRef = 1 := by
  have htss : 0 < totalSumSquares (![0, 2] : Fin 2 → ℝ) :=
    totalSumSquares_pos_of_ne (s := 0) (t := 1) (by norm_num)
  exact ⟨![0, 2], ![0, 2], htss, varianceAccountedFor_self htss⟩

/-- Non-tautology witness on `Fin 2 → ℝ` exhibiting a nonconstant reference trajectory and a
distinct prediction with `Statistics.varianceAccountedFor < 1`. -/
theorem exists_nontrivial_varianceAccountedFor_lt_one :
    ∃ yPred yRef : Fin 2 → ℝ,
      0 < totalSumSquares yRef ∧ varianceAccountedFor yPred yRef < 1 := by
  have htss : 0 < totalSumSquares (![0, 2] : Fin 2 → ℝ) :=
    totalSumSquares_pos_of_ne (s := 0) (t := 1) (by norm_num)
  have hne : (![0, 1] : Fin 2 → ℝ) ≠ ![0, 2] := fun h ↦ by
    have h1 := congrFun h 1
    norm_num at h1
  exact ⟨![0, 1], ![0, 2], htss, varianceAccountedFor_lt_one_of_ne htss hne⟩

/-- Separation witness demonstrating that `Statistics.scaleNormRelError` vanishes on proportionally
rescaled estimates even when `Statistics.directRelError` is strictly positive. -/
theorem exists_nontrivial_scaleNormRelError_zero_of_ne :
    ∃ est ref estRef refRef : ℝ,
      est ≠ ref ∧ 0 < directRelError est ref ∧ scaleNormRelError est ref estRef refRef = 0 := by
  refine ⟨6, 2, 3, 1, by norm_num, ?_, ?_⟩
  · rw [directRelError_def]
    norm_num
  · rw [scaleNormRelError_def]
    norm_num

end Witnesses

end Statistics
