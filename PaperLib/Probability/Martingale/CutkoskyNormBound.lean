module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Cutkosky–Mehta Signed Scalar Projection Reduction and Norm Bounds

This module develops the recursive signed scalar projection reduction of Cutkosky (2019) and
Cutkosky–Mehta (2020) for sequences in real inner product spaces, bounding vector partial sum
norms by absolute scalar partial sums while preserving the martingale-difference property:

1. **Signed scalar projection sequence**: `ProbabilityTheory.cutkoskySignedProjectionSum` and
   `ProbabilityTheory.cutkoskySignedProjectionSeq` using the binary sign
   `if 0 ≤ W then (1 : ℝ) else -1` (sending `0 ↦ 1`), with recurrence, summation, causality,
   sign invariance, and Cauchy–Schwarz bound
   `ProbabilityTheory.abs_cutkoskySignedProjectionSeq_le`.
2. **Deterministic norm bounds**: `ProbabilityTheory.norm_sum_sub_abs_sum_cutkosky_le`,
   `ProbabilityTheory.norm_sum_le_abs_sum_cutkosky`,
   `ProbabilityTheory.norm_sum_le_abs_sum_cutkosky_add_sup`, and
   `ProbabilityTheory.norm_sum_le_abs_sum_cutkosky_of_norm_le`.
3. **Martingale-difference preservation**:
   `MeasureTheory.IsMartingaleDifference.cutkoskySignedProjectionSeq` for any Hilbert-space
   martingale-difference sequence (without `[MeasurableSpace E]`, `L²`, or `σ`-finiteness), plus
   martingale sum and `L^p` corollaries.
4. **Sharpness and examples**: deterministic sharpness and `Real.sign` counterexample on
   `EuclideanSpace ℝ (Fin 2)` and a two-coin fair Bernoulli example on `Bool × Bool`.

## Main declarations

* `ProbabilityTheory.cutkoskySignedProjectionSum`,
  `ProbabilityTheory.cutkoskySignedProjectionSum_def`,
  `ProbabilityTheory.cutkoskySignedProjectionSum_zero`,
  `ProbabilityTheory.cutkoskySignedProjectionSum_succ`,
  `ProbabilityTheory.cutkoskySignedProjectionSum_congr`,
  `ProbabilityTheory.cutkoskySignedProjectionSum_neg`,
  `ProbabilityTheory.cutkoskySignedProjectionSeq`,
  `ProbabilityTheory.cutkoskySignedProjectionSeq_def`,
  `ProbabilityTheory.sum_cutkoskySignedProjectionSeq_eq`,
  `ProbabilityTheory.cutkoskySignedProjectionSeq_zero`,
  `ProbabilityTheory.cutkoskySignedProjectionSeq_eq_zero_of_sum_eq_zero`,
  `ProbabilityTheory.cutkoskySignedProjectionSeq_of_sum_ne_zero`,
  `ProbabilityTheory.cutkoskySignedProjectionSeq_congr`,
  `ProbabilityTheory.cutkoskySignedProjectionSeq_neg`,
  `ProbabilityTheory.abs_cutkoskySignedProjectionSeq_le`.
* `ProbabilityTheory.norm_sum_sub_abs_sum_cutkosky_le`,
  `ProbabilityTheory.norm_sum_le_abs_sum_cutkosky`,
  `ProbabilityTheory.norm_sum_le_abs_sum_cutkosky_add_sup`,
  `ProbabilityTheory.norm_sum_le_abs_sum_cutkosky_of_norm_le`.
* `MeasureTheory.IsMartingaleDifference.cutkoskySignedProjectionSeq`,
  `MeasureTheory.IsMartingaleDifference.martingale_cutkoskySignedProjectionSum`,
  `MeasureTheory.IsMartingaleDifference.memLp_cutkoskySignedProjectionSeq_of_memLp`,
  `MeasureTheory.IsMartingaleDifference.memLp_cutkoskySignedProjectionSeq`.
* `ProbabilityTheory.exists_nontrivial_cutkoskyNormBound_sharpness`,
  `ProbabilityTheory.exists_realSign_cutkoskyNormBound_fails`,
  `MeasureTheory.exists_nontrivial_isMartingaleDifference_cutkosky`.

## References

* Abdurakhmon Sadiev, Peter Richtárik, Ilyas Fatkhullin, *Second-order Optimization under
  Heavy-Tailed Noise: Hessian Clipping and Sample Complexity Limits*, arXiv:2510.10690 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Recursive signed scalar projection sequence and basic properties -/

section CutkoskyDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def cutkoskyBinarySign (w : ℝ) : ℝ := if 0 ≤ w then 1 else -1

private lemma cutkoskyBinarySign_sq (w : ℝ) : cutkoskyBinarySign w ^ 2 = 1 := by
  dsimp only [cutkoskyBinarySign]; split_ifs <;> norm_num

private lemma abs_cutkoskyBinarySign (w : ℝ) : |cutkoskyBinarySign w| = 1 := by
  dsimp only [cutkoskyBinarySign]; split_ifs <;> norm_num

private lemma cutkoskyBinarySign_mul_self (w : ℝ) : cutkoskyBinarySign w * w = |w| := by
  dsimp only [cutkoskyBinarySign]; split_ifs with hw <;>
    [rw [one_mul, abs_of_nonneg hw]; rw [neg_one_mul, abs_of_neg (not_le.mp hw)]]

private def cutkoskyStep (X : ℕ → E) (j : ℕ) (W : ℝ) : ℝ :=
  if ‖∑ i ∈ Finset.range j, X i‖ = 0 then 0
  else cutkoskyBinarySign W *
    (⟪∑ i ∈ Finset.range j, X i, X j⟫_ℝ / ‖∑ i ∈ Finset.range j, X i‖)

/-- Cumulative Cutkosky–Mehta signed scalar projection partial sum `W_n(X)` of a sequence
`X : ℕ → E` in a real inner product space, defined recursively by `W_0 = 0` and
`W_{j+1} = W_j + w_j`, using the binary sign `if 0 ≤ W_j then 1 else -1` (sending `0 ↦ 1`). -/
def cutkoskySignedProjectionSum (X : ℕ → E) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
      cutkoskySignedProjectionSum X j + cutkoskyStep X j (cutkoskySignedProjectionSum X j)

/-- Recursive Cutkosky–Mehta signed scalar projection weight `w_j(X)` of a sequence `X : ℕ → E`
in a real inner product space: `w_j = 0` when `‖∑ i ∈ Finset.range j, X i‖ = 0`, and otherwise
`w_j = (if 0 ≤ W_j then 1 else -1) *`
`(⟪∑ i ∈ Finset.range j, X i, X j⟫_ℝ / ‖∑ i ∈ Finset.range j, X i‖)` where
`W_j = cutkoskySignedProjectionSum X j`. -/
def cutkoskySignedProjectionSeq (X : ℕ → E) (j : ℕ) : ℝ :=
  cutkoskyStep X j (cutkoskySignedProjectionSum X j)

/-- At index `0`, `ProbabilityTheory.cutkoskySignedProjectionSum` vanishes. -/
@[simp, grind =]
theorem cutkoskySignedProjectionSum_zero (X : ℕ → E) :
    cutkoskySignedProjectionSum X 0 = 0 := by rfl

/-- One-step recurrence for `ProbabilityTheory.cutkoskySignedProjectionSum`. -/
@[simp, grind =]
theorem cutkoskySignedProjectionSum_succ (X : ℕ → E) (j : ℕ) :
    cutkoskySignedProjectionSum X (j + 1) =
      cutkoskySignedProjectionSum X j + cutkoskySignedProjectionSeq X j := by rfl

/-- Every partial sum of `ProbabilityTheory.cutkoskySignedProjectionSeq` equals
`ProbabilityTheory.cutkoskySignedProjectionSum`. -/
@[simp, grind =]
theorem sum_cutkoskySignedProjectionSeq_eq (X : ℕ → E) (n : ℕ) :
    ∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j = cutkoskySignedProjectionSum X n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, cutkoskySignedProjectionSum_succ]

/-- Definitional expansion of `ProbabilityTheory.cutkoskySignedProjectionSum` as the finite sum
of `ProbabilityTheory.cutkoskySignedProjectionSeq`. -/
theorem cutkoskySignedProjectionSum_def (X : ℕ → E) (n : ℕ) :
    cutkoskySignedProjectionSum X n = ∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j :=
  (sum_cutkoskySignedProjectionSeq_eq X n).symm

/-- Definitional expansion of `ProbabilityTheory.cutkoskySignedProjectionSeq`. -/
theorem cutkoskySignedProjectionSeq_def (X : ℕ → E) (j : ℕ) :
    cutkoskySignedProjectionSeq X j =
      if ‖∑ i ∈ Finset.range j, X i‖ = 0 then 0
      else (if 0 ≤ cutkoskySignedProjectionSum X j then (1 : ℝ) else -1) *
        (⟪∑ i ∈ Finset.range j, X i, X j⟫_ℝ / ‖∑ i ∈ Finset.range j, X i‖) := by rfl

/-- At index `0`, `ProbabilityTheory.cutkoskySignedProjectionSeq` vanishes. -/
@[simp, grind =]
theorem cutkoskySignedProjectionSeq_zero (X : ℕ → E) : cutkoskySignedProjectionSeq X 0 = 0 := by
  simp [cutkoskySignedProjectionSeq_def]

/-- Whenever `∑ i ∈ Finset.range j, X i = 0`, `cutkoskySignedProjectionSeq X j = 0`. -/
theorem cutkoskySignedProjectionSeq_eq_zero_of_sum_eq_zero {X : ℕ → E} {j : ℕ}
    (hS : ∑ i ∈ Finset.range j, X i = 0) : cutkoskySignedProjectionSeq X j = 0 := by
  rw [cutkoskySignedProjectionSeq_def, norm_eq_zero.mpr hS]; simp

/-- Evaluation of `ProbabilityTheory.cutkoskySignedProjectionSeq` when the preceding partial
vector sum is nonzero. -/
theorem cutkoskySignedProjectionSeq_of_sum_ne_zero {X : ℕ → E} {j : ℕ}
    (hS : ∑ i ∈ Finset.range j, X i ≠ 0) :
    cutkoskySignedProjectionSeq X j =
      (if 0 ≤ cutkoskySignedProjectionSum X j then (1 : ℝ) else -1) *
        (⟪∑ i ∈ Finset.range j, X i, X j⟫_ℝ / ‖∑ i ∈ Finset.range j, X i‖) := by
  rw [cutkoskySignedProjectionSeq_def]; simp [norm_ne_zero_iff.mpr hS]

/-- Causal congruence: `ProbabilityTheory.cutkoskySignedProjectionSum X n` depends only on
`X i` for `i < n`. -/
theorem cutkoskySignedProjectionSum_congr {X Y : ℕ → E} {n : ℕ}
    (hXY : ∀ i < n, X i = Y i) :
    cutkoskySignedProjectionSum X n = cutkoskySignedProjectionSum Y n := by
  induction n with
  | zero => simp
  | succ k ih =>
      simp only [cutkoskySignedProjectionSum_succ, cutkoskySignedProjectionSeq_def,
        ih fun i hi ↦ hXY i (Nat.lt_succ_of_lt hi),
        Finset.sum_congr rfl fun i hi ↦ hXY i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)),
        hXY k (Nat.lt_succ_self k)]

/-- Causal congruence: `cutkoskySignedProjectionSeq X j` depends only on `X i` for `i ≤ j`. -/
theorem cutkoskySignedProjectionSeq_congr {X Y : ℕ → E} {j : ℕ} (hXY : ∀ i ≤ j, X i = Y i) :
    cutkoskySignedProjectionSeq X j = cutkoskySignedProjectionSeq Y j := by
  simp only [cutkoskySignedProjectionSeq_def,
    Finset.sum_congr rfl fun i hi ↦ hXY i (Nat.le_of_lt (Finset.mem_range.mp hi)),
    cutkoskySignedProjectionSum_congr fun i hi ↦ hXY i hi.le, hXY j le_rfl]

/-- Negating the vector sequence leaves `ProbabilityTheory.cutkoskySignedProjectionSum`
unchanged. -/
theorem cutkoskySignedProjectionSum_neg (X : ℕ → E) (n : ℕ) :
    cutkoskySignedProjectionSum (-X) n = cutkoskySignedProjectionSum X n := by
  induction n with
  | zero => simp
  | succ k ih =>
      simp only [cutkoskySignedProjectionSum_succ, cutkoskySignedProjectionSeq_def,
        Finset.sum_neg_distrib, ih, Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg,
        norm_neg]

/-- Negating the vector sequence leaves `ProbabilityTheory.cutkoskySignedProjectionSeq`
unchanged. -/
theorem cutkoskySignedProjectionSeq_neg (X : ℕ → E) (j : ℕ) :
    cutkoskySignedProjectionSeq (-X) j = cutkoskySignedProjectionSeq X j := by
  simp only [cutkoskySignedProjectionSeq_def, Finset.sum_neg_distrib,
    cutkoskySignedProjectionSum_neg, Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg,
    norm_neg]

/-- Pointwise Cauchy–Schwarz bound: `|cutkoskySignedProjectionSeq X j| ≤ ‖X j‖` for all `j`. -/
theorem abs_cutkoskySignedProjectionSeq_le (X : ℕ → E) (j : ℕ) :
    |cutkoskySignedProjectionSeq X j| ≤ ‖X j‖ := by
  rw [cutkoskySignedProjectionSeq_def]
  split_ifs with hS hW
  · simp [norm_nonneg]
  · have hSn : 0 < ‖∑ i ∈ Finset.range j, X i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS)
    rw [one_mul, abs_div, abs_of_pos hSn, div_le_iff₀ hSn]
    simpa only [mul_comm] using abs_real_inner_le_norm (∑ i ∈ Finset.range j, X i) (X j)
  · have hSn : 0 < ‖∑ i ∈ Finset.range j, X i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS)
    rw [abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul, abs_div, abs_of_pos hSn,
      div_le_iff₀ hSn]
    simpa only [mul_comm] using abs_real_inner_le_norm (∑ i ∈ Finset.range j, X i) (X j)

end CutkoskyDefs

/-! ### Deterministic Cutkosky–Mehta norm bounds -/

section DeterministicBounds

private lemma cutkosky_step_algebra {a b c r R : ℝ}
    (ha : 0 < a) (hcr : |c| ≤ r) (hR0 : 0 ≤ R) (hRab : a - b ≤ R) :
    Real.sqrt (a ^ 2 + 2 * a * c + r ^ 2) - |b + c| ≤ Real.sqrt (R ^ 2 + r ^ 2) := by
  have hcsq : c ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg c).trans hcr)])
  have hR_le_sqrt : R ≤ Real.sqrt (R ^ 2 + r ^ 2) :=
    (Real.sqrt_sq hR0).symm.trans_le (Real.sqrt_le_sqrt (by linarith only [sq_nonneg r]))
  rw [sub_le_iff_le_add']; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hrhs : (|b + c| + Real.sqrt (R ^ 2 + r ^ 2)) ^ 2 =
      (b + c) ^ 2 + R ^ 2 + 2 * |b + c| * Real.sqrt (R ^ 2 + r ^ 2) + r ^ 2 := by
    rw [add_sq, sq_abs, Real.sq_sqrt (by positivity)]; ring
  suffices hgoal : a ^ 2 + 2 * a * c ≤
      (b + c) ^ 2 + R ^ 2 + 2 * |b + c| * Real.sqrt (R ^ 2 + r ^ 2) by
    linarith only [hrhs, hcsq, hgoal]
  rcases le_total b a with hba | hab
  · have hRsq : (a - b) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hba) hRab 2
    rcases le_or_gt 0 (b + c) with hbc | hbc
    · rw [abs_of_nonneg hbc]
      have hcross : 2 * (b + c) * (a - b) ≤ 2 * (b + c) * Real.sqrt (R ^ 2 + r ^ 2) :=
        mul_le_mul_of_nonneg_left (hRab.trans hR_le_sqrt) (by linarith only [hbc])
      linarith only [hRsq, hcross, sq_nonneg c,
        show a ^ 2 + 2 * a * c + c ^ 2 =
          (b + c) ^ 2 + (a - b) ^ 2 + 2 * (b + c) * (a - b) by ring]
    · have hnegprod : 0 ≤ (a - b) * (-(b + c)) :=
        mul_nonneg (sub_nonneg.mpr hba) (by linarith only [hbc])
      linarith only [hRsq, hnegprod, sq_nonneg c,
        mul_nonneg (by positivity : 0 ≤ 2 * |b + c|) (Real.sqrt_nonneg (R ^ 2 + r ^ 2)),
        show (b + c) ^ 2 + (a - b) ^ 2 - (a ^ 2 + 2 * a * c) =
          2 * ((a - b) * (-(b + c))) + c ^ 2 by ring]
  · rcases le_or_gt 0 (a + c) with hac | hac
    · have hsq : (a + c) ^ 2 ≤ (b + c) ^ 2 := pow_le_pow_left₀ hac (by linarith only [hab]) 2
      linarith only [hsq, sq_nonneg R, sq_nonneg c,
        mul_nonneg (by positivity : 0 ≤ 2 * |b + c|) (Real.sqrt_nonneg (R ^ 2 + r ^ 2)),
        show (a + c) ^ 2 = a ^ 2 + 2 * a * c + c ^ 2 by ring]
    · have hlt : a * (a + 2 * c) < 0 := mul_neg_of_pos_of_neg ha (by linarith only [ha, hac])
      linarith only [hlt, sq_nonneg (b + c), sq_nonneg R,
        mul_nonneg (by positivity : 0 ≤ 2 * |b + c|) (Real.sqrt_nonneg (R ^ 2 + r ^ 2)),
        show a ^ 2 + 2 * a * c = a * (a + 2 * c) by ring]

private lemma cutkosky_potential_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → E) (n : ℕ) :
    max (‖∑ j ∈ Finset.range n, X j‖ - |cutkoskySignedProjectionSum X n|) 0 ≤
      Real.sqrt (∑ j ∈ Finset.range n, ‖X j‖ ^ 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
      set S : E := ∑ j ∈ Finset.range k, X j
      set W : ℝ := cutkoskySignedProjectionSum X k
      set R : ℝ := Real.sqrt (∑ j ∈ Finset.range k, ‖X j‖ ^ 2)
      have hR0 : 0 ≤ R := Real.sqrt_nonneg _
      have hRab : ‖S‖ - |W| ≤ R := (le_max_left _ _).trans ih
      have hsum_sq : ∑ j ∈ Finset.range (k + 1), ‖X j‖ ^ 2 = R ^ 2 + ‖X k‖ ^ 2 := by
        rw [Finset.sum_range_succ, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [Finset.sum_range_succ, cutkoskySignedProjectionSum_succ, hsum_sq]
      refine max_le ?_ (Real.sqrt_nonneg _)
      change ‖S + X k‖ - |W + cutkoskySignedProjectionSeq X k| ≤ Real.sqrt (R ^ 2 + ‖X k‖ ^ 2)
      by_cases hS : S = 0
      · rw [hS, zero_add, cutkoskySignedProjectionSeq_eq_zero_of_sum_eq_zero hS, add_zero]
        exact (sub_le_self _ (abs_nonneg W)).trans ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg R])))
      · set a : ℝ := ‖S‖
        set b : ℝ := |W|
        set s : ℝ := cutkoskyBinarySign W
        set c : ℝ := ⟪S, X k⟫_ℝ / a
        have ha : 0 < a := norm_pos_iff.mpr hS
        have hcr : |c| ≤ ‖X k‖ := by
          rw [show c = ⟪S, X k⟫_ℝ / a from rfl, abs_div, abs_of_pos ha, div_le_iff₀ ha]
          simpa only [mul_comm] using abs_real_inner_le_norm S (X k)
        have hnorm_step : ‖S + X k‖ = Real.sqrt (a ^ 2 + 2 * a * c + ‖X k‖ ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg (S + X k)), norm_add_sq_real]
          congr 1; change a ^ 2 + 2 * ⟪S, X k⟫_ℝ + ‖X k‖ ^ 2 = _
          rw [mul_assoc 2 a c, mul_div_cancel₀ _ ha.ne']
        have hW_step : |W + cutkoskySignedProjectionSeq X k| = |b + c| := by
          have hW_eq : W = s * b := by
            dsimp only [s, b]
            rw [← cutkoskyBinarySign_mul_self W, ← mul_assoc, ← sq, cutkoskyBinarySign_sq W,
              one_mul]
          rw [hW_eq, cutkoskySignedProjectionSeq_of_sum_ne_zero hS,
            show (if 0 ≤ W then (1 : ℝ) else -1) * (⟪S, X k⟫_ℝ / ‖S‖) = s * c from rfl,
            ← mul_add, abs_mul, abs_cutkoskyBinarySign W, one_mul]
        rw [hnorm_step, hW_step]
        exact cutkosky_step_algebra ha hcr hR0 hRab

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Sharp Cutkosky–Mehta deterministic norm bound**: for any sequence `X : ℕ → E` in a real
inner product space and any `n : ℕ`,
`‖∑ j ∈ Finset.range n, X j‖ - |∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j|` is at
most `Real.sqrt (∑ j ∈ Finset.range n, ‖X j‖ ^ 2)`. -/
theorem norm_sum_sub_abs_sum_cutkosky_le (X : ℕ → E) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, X j‖ - |∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j| ≤
      Real.sqrt (∑ j ∈ Finset.range n, ‖X j‖ ^ 2) := by
  rw [sum_cutkoskySignedProjectionSeq_eq]
  exact (le_max_left _ _).trans (cutkosky_potential_le X n)

/-- **Cutkosky–Mehta deterministic norm bound**:
`‖∑ j ∈ Finset.range n, X j‖` is bounded by
`|∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j| + Real.sqrt (∑ j < n, ‖X j‖ ^ 2)`. -/
theorem norm_sum_le_abs_sum_cutkosky (X : ℕ → E) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, X j‖ ≤
      |∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j| +
        Real.sqrt (∑ j ∈ Finset.range n, ‖X j‖ ^ 2) :=
  sub_le_iff_le_add'.mp (norm_sum_sub_abs_sum_cutkosky_le X n)

/-- **Supremum-augmented Cutkosky–Mehta deterministic norm bound**:
`‖∑ j ∈ Finset.range n, X j‖` is at most
`|∑ j < n, cutkoskySignedProjectionSeq X j| + Real.sqrt (sup_{j < n} ‖X j‖^2 + ∑ j < n, ‖X j‖^2)`.
-/
theorem norm_sum_le_abs_sum_cutkosky_add_sup (X : ℕ → E) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, X j‖ ≤
      |∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j| +
        Real.sqrt ((((Finset.range n).sup (fun j ↦ (‖X j‖₊ : ℝ≥0) ^ 2) : ℝ≥0) : ℝ) +
          ∑ j ∈ Finset.range n, ‖X j‖ ^ 2) := by
  refine (norm_sum_le_abs_sum_cutkosky X n).trans ?_
  gcongr; exact le_add_of_nonneg_left (NNReal.coe_nonneg _)

/-- **Uniformly bounded Cutkosky–Mehta norm bound**: if `0 ≤ B` and `‖X j‖ ≤ B` for all `j < n`,
then `‖∑ j < n, X j‖ ≤ |∑ j < n, cutkoskySignedProjectionSeq X j| + B * Real.sqrt n`. -/
theorem norm_sum_le_abs_sum_cutkosky_of_norm_le {X : ℕ → E} {n : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ j < n, ‖X j‖ ≤ B) :
    ‖∑ j ∈ Finset.range n, X j‖ ≤
      |∑ j ∈ Finset.range n, cutkoskySignedProjectionSeq X j| + B * Real.sqrt n := by
  refine (norm_sum_le_abs_sum_cutkosky X n).trans ?_
  gcongr; rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg B)]
  exact Real.sqrt_le_sqrt ((show ∑ j ∈ Finset.range n, ‖X j‖ ^ 2 ≤ ∑ _j ∈ Finset.range n, B ^ 2
    from Finset.sum_le_sum fun j hj ↦
      pow_le_pow_left₀ (norm_nonneg _) (hbound j (Finset.mem_range.mp hj)) 2).trans_eq
    (by simp [mul_comm]))

end DeterministicBounds

end ProbabilityTheory

/-! ### Probabilistic martingale-difference preservation -/

namespace MeasureTheory

section MartingalePreservation

open ProbabilityTheory

private def cutkoskyUnitDir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ℕ → E) (j : ℕ) : E :=
  if ‖∑ i ∈ Finset.range j, X i‖ = 0 then 0
  else ((if 0 ≤ cutkoskySignedProjectionSum X j then (1 : ℝ) else -1) /
    ‖∑ i ∈ Finset.range j, X i‖) • ∑ i ∈ Finset.range j, X i

private lemma inner_cutkoskyUnitDir_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : ℕ → E) (j : ℕ) :
    ⟪cutkoskyUnitDir X j, X j⟫_ℝ = cutkoskySignedProjectionSeq X j := by
  dsimp only [cutkoskyUnitDir]; rw [cutkoskySignedProjectionSeq_def]
  split_ifs <;> [exact inner_zero_left _; (rw [real_inner_smul_left]; ring);
    (rw [real_inner_smul_left]; ring)]

private lemma stronglyMeasurable_cutkosky_aux
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E}
    (hmeas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) :
    ∀ j,
      StronglyMeasurable[ℱ j] (fun ω ↦ cutkoskySignedProjectionSum (fun i ↦ X i ω) j) ∧
      StronglyMeasurable[ℱ j] (fun ω ↦ cutkoskyUnitDir (fun i ↦ X i ω) j) := by
  have hS : ∀ j, StronglyMeasurable[ℱ j] (fun ω ↦ ∑ i ∈ Finset.range j, X i ω) := fun j ↦ by
    rw [show (fun ω ↦ ∑ i ∈ Finset.range j, X i ω) = ∑ i ∈ Finset.range j, X i from
      funext fun ω ↦ (Finset.sum_apply _ _ _).symm]
    exact Finset.stronglyMeasurable_sum _ fun i hi ↦
      (hmeas i).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
  have hU_of_hW : ∀ j,
      StronglyMeasurable[ℱ j] (fun ω ↦ cutkoskySignedProjectionSum (fun i ↦ X i ω) j) →
      StronglyMeasurable[ℱ j] (fun ω ↦ cutkoskyUnitDir (fun i ↦ X i ω) j) := by
    intro j hWj
    have hSj := hS j
    have hSn := continuous_norm.comp_stronglyMeasurable hSj
    have hS0 : MeasurableSet[ℱ j] {ω | ‖∑ i ∈ Finset.range j, X i ω‖ = 0} :=
      (MeasurableSet.singleton 0).preimage hSn.measurable
    have hW0 : MeasurableSet[ℱ j] {ω | 0 ≤ cutkoskySignedProjectionSum (fun i ↦ X i ω) j} :=
      measurableSet_Ici.preimage hWj.measurable
    have hsign : StronglyMeasurable[ℱ j] (fun ω ↦
        if 0 ≤ cutkoskySignedProjectionSum (fun i ↦ X i ω) j then (1 : ℝ) else -1) :=
      StronglyMeasurable.ite hW0 stronglyMeasurable_const stronglyMeasurable_const
    exact StronglyMeasurable.ite hS0 stronglyMeasurable_const ((hsign.div hSn).smul hSj)
  intro j; induction j with
  | zero =>
      have hW0 : StronglyMeasurable[ℱ 0]
          (fun ω ↦ cutkoskySignedProjectionSum (fun i ↦ X i ω) 0) := by
        simpa only [cutkoskySignedProjectionSum_zero] using stronglyMeasurable_const
      exact ⟨hW0, hU_of_hW 0 hW0⟩
  | succ k ih =>
      have hstep : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ cutkoskySignedProjectionSeq (fun i ↦ X i ω) k) := by
        simpa only [inner_cutkoskyUnitDir_eq] using
          (ih.2.mono (ℱ.mono (Nat.le_succ k))).inner (𝕜 := ℝ) (hmeas k)
      have hWk1 : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ cutkoskySignedProjectionSum (fun i ↦ X i ω) (k + 1)) := by
        rw [show (fun ω ↦ cutkoskySignedProjectionSum (fun i ↦ X i ω) (k + 1)) =
            (fun ω ↦ cutkoskySignedProjectionSum (fun i ↦ X i ω) k) +
              (fun ω ↦ cutkoskySignedProjectionSeq (fun i ↦ X i ω) k) from
          funext fun ω ↦ cutkoskySignedProjectionSum_succ _ _]
        exact (ih.1.mono (ℱ.mono (Nat.le_succ k))).add hstep
      exact ⟨hWk1, hU_of_hW (k + 1) hWk1⟩

/-- **Martingale-difference preservation under Cutkosky–Mehta projection**: for any
martingale-difference sequence `X` in a real Hilbert space `[CompleteSpace E]`, the recursive
scalar sequence `cutkoskySignedProjectionSeq (fun i ↦ X i ω) j` forms a real-valued
martingale-difference sequence with respect to `(ℱ, μ)`. -/
theorem IsMartingaleDifference.cutkoskySignedProjectionSeq
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {X : ℕ → Ω → E}
    (hX : IsMartingaleDifference X ℱ μ) :
    IsMartingaleDifference
      (fun j ω ↦ ProbabilityTheory.cutkoskySignedProjectionSeq (fun i ↦ X i ω) j) ℱ μ := by
  have haux := stronglyMeasurable_cutkosky_aux hX.stronglyMeasurable_succ
  have hw_meas : ∀ j, StronglyMeasurable[ℱ (j + 1)]
      (fun ω ↦ ProbabilityTheory.cutkoskySignedProjectionSeq (fun i ↦ X i ω) j) := fun j ↦ by
    simpa only [inner_cutkoskyUnitDir_eq] using
      ((haux j).2.mono (ℱ.mono (Nat.le_succ j))).inner (𝕜 := ℝ) (hX.stronglyMeasurable_succ j)
  have hw_int : ∀ j, Integrable
      (fun ω ↦ ProbabilityTheory.cutkoskySignedProjectionSeq (fun i ↦ X i ω) j) μ := fun j ↦ by
    refine (hX.integrable j).norm.mono'
      ((hw_meas j).mono (ℱ.le (j + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_cutkoskySignedProjectionSeq_le (fun i ↦ X i ω) j
  refine isMartingaleDifference_iff.mpr ⟨hw_meas, hw_int, fun j ↦ ?_⟩
  have hfn : (fun ω ↦ ProbabilityTheory.cutkoskySignedProjectionSeq (fun i ↦ X i ω) j) =
      fun ω ↦ (innerSL ℝ) (cutkoskyUnitDir (fun i ↦ X i ω) j) (X j ω) := by
    ext ω; rw [innerSL_apply_apply, inner_cutkoskyUnitDir_eq]
  rw [hfn]
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (haux j).2
    (by simpa only [← hfn] using hw_int j) (hX.integrable j)
  filter_upwards [hpull, hX.condExp_ae_eq_zero j] with ω hp hz
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, map_zero]

/-- On a `σ`-finite filtration, the cumulative Cutkosky–Mehta partial sum
`n ↦ cutkoskySignedProjectionSum (fun i ↦ X i ω) n` of a Hilbert-space martingale-difference
sequence `X` is a real-valued martingale. -/
theorem IsMartingaleDifference.martingale_cutkoskySignedProjectionSum
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ] {X : ℕ → Ω → E}
    (hX : IsMartingaleDifference X ℱ μ) :
    Martingale
      (fun n ω ↦ ProbabilityTheory.cutkoskySignedProjectionSum (fun i ↦ X i ω) n) ℱ μ := by
  have heq : martingaleSum
      (fun j ω ↦ ProbabilityTheory.cutkoskySignedProjectionSeq (fun i ↦ X i ω) j) =
      fun n ω ↦ ProbabilityTheory.cutkoskySignedProjectionSum (fun i ↦ X i ω) n := by
    ext n ω; rw [martingaleSum_def, sum_cutkoskySignedProjectionSeq_eq]
  simpa only [heq] using hX.cutkoskySignedProjectionSeq.martingale_martingaleSum

/-- If step `X j` of a martingale-difference sequence lies in `L^p(μ; E)`, then the `j`-th
Cutkosky–Mehta scalar projection `cutkoskySignedProjectionSeq (fun i ↦ X i ω) j` lies in
`L^p(μ; ℝ)`. -/
theorem IsMartingaleDifference.memLp_cutkoskySignedProjectionSeq_of_memLp
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {X : ℕ → Ω → E}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ≥0∞} {j : ℕ}
    (hLp : MemLp (X j) p μ) :
    MemLp (fun ω ↦ ProbabilityTheory.cutkoskySignedProjectionSeq (fun i ↦ X i ω) j) p μ := by
  have hsm := (hX.cutkoskySignedProjectionSeq.stronglyMeasurable_succ j).mono (ℱ.le (j + 1))
  refine hLp.norm.mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_cutkoskySignedProjectionSeq_le (fun i ↦ X i ω) j

/-- If every step `X j` of a martingale-difference sequence lies in `L^p(μ; E)`, then every
Cutkosky–Mehta scalar projection `cutkoskySignedProjectionSeq (fun i ↦ X i ω) j` lies in
`L^p(μ; ℝ)`. -/
theorem IsMartingaleDifference.memLp_cutkoskySignedProjectionSeq
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {X : ℕ → Ω → E}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ≥0∞}
    (hLp : ∀ j, MemLp (X j) p μ) (j : ℕ) :
    MemLp (fun ω ↦ ProbabilityTheory.cutkoskySignedProjectionSeq (fun i ↦ X i ω) j) p μ :=
  hX.memLp_cutkoskySignedProjectionSeq_of_memLp (hLp j)

end MartingalePreservation

end MeasureTheory

/-! ### Sharpness, `Real.sign` counterexample, and probabilistic example -/

namespace ProbabilityTheory

section DeterministicWitnesses

private def orthoTwoSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1
  | _ + 2 => 0

private def signFlipTwoSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 0 (-1) + EuclideanSpace.single 1 1
  | 2 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  | _ + 3 => 0

private lemma norm_single_one (i : Fin 2) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp

private lemma single_ne_zero (i : Fin 2) : EuclideanSpace.single i (1 : ℝ) ≠ 0 := fun h ↦ by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h; simp at this

private lemma norm_single_zero_add_one :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [PiLp.add_apply]; norm_num

private lemma signFlipTwoSeq_w1 : cutkoskySignedProjectionSeq signFlipTwoSeq 1 = -1 := by
  have hW1 : cutkoskySignedProjectionSum signFlipTwoSeq 1 = 0 := by simp
  rw [cutkoskySignedProjectionSeq_of_sum_ne_zero (by simp [signFlipTwoSeq]), Finset.sum_range_one,
    hW1]
  simp [signFlipTwoSeq, norm_single_one 0, EuclideanSpace.inner_single_left]

private lemma signFlipTwoSeq_W2 : cutkoskySignedProjectionSum signFlipTwoSeq 2 = -1 := by
  simp [signFlipTwoSeq_w1]

private lemma signFlipTwoSeq_w2 : cutkoskySignedProjectionSeq signFlipTwoSeq 2 = -1 := by
  have hS2 : ∑ i ∈ Finset.range 2, signFlipTwoSeq i = EuclideanSpace.single 1 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; ext i; fin_cases i <;> simp [signFlipTwoSeq]
  rw [cutkoskySignedProjectionSeq_of_sum_ne_zero (by rw [hS2]; exact single_ne_zero 1),
    hS2, signFlipTwoSeq_W2]
  simp [signFlipTwoSeq, norm_single_one 1, EuclideanSpace.inner_single_left]

/-- Sharpness and sign-switching examples in `EuclideanSpace ℝ (Fin 2)`:
(1) orthogonal unit vectors attain equality in `norm_sum_sub_abs_sum_cutkosky_le` at `n = 2` with
positive vector sum norm;
(2) a non-collinear three-step sequence triggers both the `0 ≤ W ↦ 1` and `W < 0 ↦ -1` binary
sign branches with nonzero scalar projections `w₁ = -1` and `w₂ = -1`. -/
theorem exists_nontrivial_cutkoskyNormBound_sharpness :
    (∃ X : ℕ → EuclideanSpace ℝ (Fin 2),
      0 < ‖∑ j ∈ Finset.range 2, X j‖ ∧
      (∑ j ∈ Finset.range 2, cutkoskySignedProjectionSeq X j) = 0 ∧
      ‖∑ j ∈ Finset.range 2, X j‖ -
        |∑ j ∈ Finset.range 2, cutkoskySignedProjectionSeq X j| =
          Real.sqrt (∑ j ∈ Finset.range 2, ‖X j‖ ^ 2)) ∧
    (∃ Y : ℕ → EuclideanSpace ℝ (Fin 2),
      cutkoskySignedProjectionSeq Y 1 = -1 ∧
      cutkoskySignedProjectionSum Y 2 = -1 ∧
      cutkoskySignedProjectionSeq Y 2 = -1 ∧
      |∑ j ∈ Finset.range 3, cutkoskySignedProjectionSeq Y j| = 2 ∧
      ‖∑ j ∈ Finset.range 3, Y j‖ = Real.sqrt 5 ∧
      ‖∑ j ∈ Finset.range 3, Y j‖ -
        |∑ j ∈ Finset.range 3, cutkoskySignedProjectionSeq Y j| ≤
          Real.sqrt (∑ j ∈ Finset.range 3, ‖Y j‖ ^ 2)) := by
  have hortho_w : ∑ j ∈ Finset.range 2, cutkoskySignedProjectionSeq orthoTwoSeq j = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, cutkoskySignedProjectionSeq_zero, zero_add,
      cutkoskySignedProjectionSeq_of_sum_ne_zero (by simp [orthoTwoSeq]), Finset.sum_range_one]
    simp [orthoTwoSeq, EuclideanSpace.inner_single_left]
  refine ⟨⟨orthoTwoSeq, ?_, hortho_w, ?_⟩,
    ⟨signFlipTwoSeq, signFlipTwoSeq_w1, signFlipTwoSeq_W2, signFlipTwoSeq_w2, ?_, ?_, ?_⟩⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [orthoTwoSeq, norm_single_zero_add_one]; positivity
  · rw [hortho_w, abs_zero, sub_zero, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [orthoTwoSeq, norm_single_zero_add_one, norm_single_one 0, norm_single_one 1]
    norm_num
  · rw [sum_cutkoskySignedProjectionSeq_eq, cutkoskySignedProjectionSum_succ, signFlipTwoSeq_W2,
      signFlipTwoSeq_w2]; norm_num
  · have hS3 : ∑ j ∈ Finset.range 3, signFlipTwoSeq j =
        EuclideanSpace.single 0 1 + (2 : ℝ) • EuclideanSpace.single 1 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      ext i; fin_cases i <;> simp [signFlipTwoSeq, PiLp.add_apply, PiLp.smul_apply]; norm_num
    rw [hS3, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [PiLp.add_apply, PiLp.smul_apply]
    norm_num
  · exact norm_sum_sub_abs_sum_cutkosky_le signFlipTwoSeq 3

/-- Counterexample showing that replacing the binary sign `if 0 ≤ W then 1 else -1` with
`Real.sign` (for which `Real.sign 0 = 0`) causes both the sharp and supremum-augmented
Cutkosky–Mehta norm bounds to fail on the constant sequence `X j = EuclideanSpace.single 0 1`
at `n = 3`. -/
theorem exists_realSign_cutkoskyNormBound_fails :
    ∃ (X : ℕ → EuclideanSpace ℝ (Fin 2)) (wSign : ℕ → ℝ),
      (let W : ℕ → ℝ := Nat.rec 0 (fun j Wj ↦ Wj + wSign j)
      ∀ j, wSign j =
        if ∑ i ∈ Finset.range j, X i = 0 then 0
        else Real.sign (W j) *
          (⟪∑ i ∈ Finset.range j, X i, X j⟫_ℝ / ‖∑ i ∈ Finset.range j, X i‖)) ∧
      ‖∑ j ∈ Finset.range 3, X j‖ >
        |∑ j ∈ Finset.range 3, wSign j| + Real.sqrt (∑ j ∈ Finset.range 3, ‖X j‖ ^ 2) ∧
      ‖∑ j ∈ Finset.range 3, X j‖ >
        |∑ j ∈ Finset.range 3, wSign j| +
          Real.sqrt ((((Finset.range 3).sup (fun j ↦ (‖X j‖₊ : ℝ≥0) ^ 2) : ℝ≥0) : ℝ) +
            ∑ j ∈ Finset.range 3, ‖X j‖ ^ 2) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let X : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e0
  let wSign : ℕ → ℝ := fun _ ↦ 0
  have hnorm3 : ‖∑ j ∈ Finset.range 3, X j‖ = 3 := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_natCast, norm_single_one 0, mul_one]; norm_num
  have hsum_sq : ∑ j ∈ Finset.range 3, ‖X j‖ ^ 2 = 3 := by simp [X, e0, norm_single_one 0]
  refine ⟨X, wSign, ?_, ?_, ?_⟩
  · intro W j
    have hrec : W j = 0 := by
      induction j with | zero => rfl | succ k ih => change W k + wSign k = 0; rw [ih, zero_add]
    rw [hrec, Real.sign_zero, zero_mul]; simp [wSign]
  · rw [hnorm3, hsum_sq]; simp only [wSign, Finset.sum_const_zero, abs_zero, zero_add]
    exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3 : ℝ) < 9)).trans_eq
      (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  · have hsup_sq : (((Finset.range 3).sup (fun j ↦ (‖X j‖₊ : ℝ≥0) ^ 2) : ℝ≥0) : ℝ) = 1 := by
      have h1 : ∀ j, (‖X j‖₊ : ℝ≥0) ^ 2 = 1 := fun _ ↦ by ext; simp [X, e0]
      simp [h1, Finset.sup_const (Finset.nonempty_range_iff.mpr (by decide : 3 ≠ 0))]
    rw [hnorm3, hsum_sq, hsup_sq]; simp only [wSign, Finset.sum_const_zero, abs_zero, zero_add]
    rw [show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

end DeterministicWitnesses

end ProbabilityTheory

namespace MeasureTheory

section ProbabilisticWitness

open ProbabilityTheory

private def coinPairFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Bool)
    | _ + 2 => inferInstance
  mono' i j hij := by
    rcases i with _ | _ | i
    · exact bot_le
    · rcases j with _ | _ | j <;> [omega; exact le_rfl; exact measurable_fst.comap_le]
    · rcases j with _ | _ | j <;> [omega; omega; exact le_rfl]
  le' n := by
    rcases n with _ | _ | n <;> [exact bot_le; exact measurable_fst.comap_le; exact le_rfl]

private def coinPairMeasure : Measure (Bool × Bool) := (4⁻¹ : ℝ≥0∞) • Measure.count

private lemma isProbabilityMeasure_coinPairMeasure : IsProbabilityMeasure coinPairMeasure where
  measure_univ := by
    simp only [coinPairMeasure, smul_apply, Measure.count_univ, smul_eq_mul]
    rw [show (ENat.card (Bool × Bool) : ℝ≥0∞) = 4 by simp]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def coinPairSign (b : Bool) : ℝ := if b then 1 else -1

private def coinPairVecDiff : ℕ → (Bool × Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, ω => coinPairSign ω.1 • EuclideanSpace.single 0 1
  | 1, ω => coinPairSign ω.2 • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  | _ + 2, _ => 0

private lemma isMartingaleDifference_coinPairVecDiff :
    IsMartingaleDifference coinPairVecDiff coinPairFiltration coinPairMeasure := by
  let : IsProbabilityMeasure coinPairMeasure := isProbabilityMeasure_coinPairMeasure
  refine isMartingaleDifference_iff.mpr ⟨fun n ↦ ?_, fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  · rcases n with _ | _ | n
    · change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
        ((fun b : Bool ↦ coinPairSign b • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∘ Prod.fst)
      exact ((@Measurable.of_discrete Bool ℝ ⊤ _ _ coinPairSign).stronglyMeasurable.smul
        stronglyMeasurable_const).comp_measurable (comap_measurable Prod.fst)
    · change StronglyMeasurable (fun ω : Bool × Bool ↦ (coinPairSign ∘ Prod.snd) ω •
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1))
      exact ((@Measurable.of_discrete Bool ℝ ⊤ _ _ coinPairSign).comp
        measurable_snd).stronglyMeasurable.smul
        (stronglyMeasurable_const : StronglyMeasurable (fun _ : Bool × Bool ↦
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1))
    · exact stronglyMeasurable_zero
  · rcases n with _ | _ | m
    · change coinPairMeasure[coinPairVecDiff 0 | ⊥] =ᵐ[coinPairMeasure] 0
      rw [condExp_bot]; refine ae_of_all _ fun _ ↦ by
        rw [coinPairMeasure, integral_smul_measure, integral_fintype Integrable.of_finite]
        simp only [coinPairVecDiff, coinPairSign, Fintype.sum_prod_type]; norm_num
    · refine (ae_eq_condExp_of_forall_setIntegral_eq (coinPairFiltration.le 1)
        Integrable.of_finite (fun _ _ _ ↦ integrableOn_zero) (fun s ⟨t, _, hs⟩ _ ↦ ?_)
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      subst hs
      rw [integral_zero, ← integral_indicator (coinPairFiltration.le 1 (Prod.fst ⁻¹' t)
        ⟨t, trivial, rfl⟩), coinPairMeasure, integral_smul_measure,
        integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
      have hsum : ∀ a : Bool, ∑ b : Bool, Measure.real Measure.count {(a, b)} •
          (Prod.fst ⁻¹' t).indicator (coinPairVecDiff 1) (a, b) = 0 := fun a ↦ by
        rw [Fintype.sum_bool]; by_cases ha : a ∈ t
        · simp [ha, coinPairVecDiff, coinPairSign, neg_smul]; abel
        · simp [ha]
      simp only [hsum, Finset.sum_const_zero, smul_zero]
    · rw [show coinPairVecDiff (m + 2) = 0 by ext; rfl, condExp_zero]

/-- Probabilistic example on `EuclideanSpace ℝ (Fin 2)` equipped with the two-step
fair-coin filtration on `Bool × Bool`: `coinPairVecDiff` is a genuinely two-dimensional
martingale-difference sequence whose Cutkosky–Mehta projection has `|w₁(ω)| = 1` everywhere,
preserves `MeasureTheory.IsMartingaleDifference`, and satisfies the sharp norm bound. -/
theorem exists_nontrivial_isMartingaleDifference_cutkosky :
    ∃ (μ : Measure (Bool × Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)))
      (X : ℕ → (Bool × Bool) → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ IsMartingaleDifference X ℱ μ ∧
      IsMartingaleDifference
        (fun j ω ↦ ProbabilityTheory.cutkoskySignedProjectionSeq (fun i ↦ X i ω) j) ℱ μ ∧
      (∀ ω, |ProbabilityTheory.cutkoskySignedProjectionSeq (fun i ↦ X i ω) 1| = 1) ∧
      (∀ ω, ‖∑ j ∈ Finset.range 2, X j ω‖ -
        |∑ j ∈ Finset.range 2,
          ProbabilityTheory.cutkoskySignedProjectionSeq (fun i ↦ X i ω) j| ≤
        Real.sqrt (∑ j ∈ Finset.range 2, ‖X j ω‖ ^ 2)) := by
  refine ⟨coinPairMeasure, coinPairFiltration, coinPairVecDiff,
    isProbabilityMeasure_coinPairMeasure, isMartingaleDifference_coinPairVecDiff,
    isMartingaleDifference_coinPairVecDiff.cutkoskySignedProjectionSeq, ?_,
    fun ω ↦ norm_sum_sub_abs_sum_cutkosky_le (fun i ↦ coinPairVecDiff i ω) 2⟩
  rintro ⟨a, b⟩
  have hS1_ne : ∑ i ∈ Finset.range 1, coinPairVecDiff i (a, b) ≠ 0 := by
    intro h0; rw [Finset.sum_range_one] at h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rcases a with _ | _ <;> simp [coinPairVecDiff, coinPairSign] at hc
  have hnorm_e0 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp
  have hW1 : cutkoskySignedProjectionSum (fun i ↦ coinPairVecDiff i (a, b)) 1 = 0 := by simp
  rw [cutkoskySignedProjectionSeq_of_sum_ne_zero hS1_ne, Finset.sum_range_one, hW1]
  simp only [le_refl, ↓reduceIte, one_mul, coinPairVecDiff, real_inner_smul_left,
    real_inner_smul_right, inner_add_right, EuclideanSpace.inner_single_left, norm_smul,
    Real.norm_eq_abs, hnorm_e0, mul_one]
  rcases a with _ | _ <;> rcases b with _ | _ <;> simp [coinPairSign]

end ProbabilisticWitness

end MeasureTheory
