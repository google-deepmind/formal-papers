/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.ContinuousMixing

import PaperLib.Probability.CentralLimitTheorem.BinomialLocal

/-!
# $\delta$-Lazy Markov Chains and One-Step Total-Variation Regularity

Defines the $\delta$-lazy transition matrix `deltaLazyMatrix δ Q = δ I + (1 - \delta) Q` on a
finite state space, establishes row-stochasticity, generator scaling, and stationary-measure
equivalence, and proves the quantitative $O(k^{-1/2})$ one-step total-variation regularity bound
$d_{\mathrm{TV}}(\nu P^{k+1}, \nu P^k) \le (10001 / \delta) / \sqrt{k}$ via binomial weight
unimodality and Petrov's quantitative local limit theorem.

## Main declarations

* `ProbabilityTheory.deltaLazyMatrix`, `ProbabilityTheory.deltaLazyMatrix_def`,
  `ProbabilityTheory.deltaLazyMatrix_apply`, `ProbabilityTheory.deltaLazyMatrix_sub_one`:
  $\delta$-lazy transition matrix $\delta I + (1 - \delta) Q$ and rate-$1$ generator scaling.
* `ProbabilityTheory.isStochasticMatrix_deltaLazyMatrix`,
  `ProbabilityTheory.isStationaryMeasure_deltaLazyMatrix`,
  `ProbabilityTheory.isStationaryMeasure_deltaLazyMatrix_iff`:
  row-stochasticity for $\delta \in [0, 1]$ and stationary-measure invariance for $\delta \ne 1$.
* `ProbabilityTheory.tvDistVec_vecMul_pow_succ_deltaLazyMatrix_le`:
  quantitative $O(k^{-1/2})$ one-step total-variation regularity bound for $k \ge 1$ and
  $\delta \in (0, 1)$.

## References

* Kazuki Okamura, *Cutoff on non-negatively curved chains without symmetric support condition*,
  arXiv:2609.28518 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory unitInterval

namespace ProbabilityTheory

section DeltaLazyMatrix

/-- The $\delta$-lazy transition matrix $\delta I + (1 - \delta) Q$ associated with a matrix `Q`
and laziness parameter `δ : ℝ`. -/
def deltaLazyMatrix {α : Type*} [DecidableEq α] (δ : ℝ) (Q : Matrix α α ℝ) : Matrix α α ℝ :=
  δ • 1 + (1 - δ) • Q

/-- Definitional unfolding of `ProbabilityTheory.deltaLazyMatrix`. -/
lemma deltaLazyMatrix_def {α : Type*} [DecidableEq α] (δ : ℝ) (Q : Matrix α α ℝ) :
    deltaLazyMatrix δ Q = δ • 1 + (1 - δ) • Q := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.deltaLazyMatrix`. -/
@[simp, grind =]
lemma deltaLazyMatrix_apply {α : Type*} [DecidableEq α] (δ : ℝ) (Q : Matrix α α ℝ) (x y : α) :
    deltaLazyMatrix δ Q x y = δ * (if x = y then 1 else 0) + (1 - δ) * Q x y := by
  rw [deltaLazyMatrix_def]
  simp [Matrix.one_apply]

/-- Rate-$1$ generator scaling for `deltaLazyMatrix`:
$\delta I + (1 - \delta) Q - I = (1 - \delta)(Q - I)$. -/
theorem deltaLazyMatrix_sub_one {α : Type*} [DecidableEq α] (δ : ℝ) (Q : Matrix α α ℝ) :
    deltaLazyMatrix δ Q - 1 = (1 - δ) • (Q - 1) := by
  ext x y
  simp only [Matrix.sub_apply, deltaLazyMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  split_ifs <;> ring

/-- Row-stochasticity of `deltaLazyMatrix δ Q` for `0 ≤ δ ≤ 1` and row-stochastic `Q`. -/
theorem isStochasticMatrix_deltaLazyMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) {Q : Matrix α α ℝ} (hQ : IsStochasticMatrix Q) :
    IsStochasticMatrix (deltaLazyMatrix δ Q) := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [deltaLazyMatrix_apply]
    have hQnn := hQ.nonneg x y
    split_ifs <;> nlinarith
  · simp only [deltaLazyMatrix_apply, sum_add_distrib, ← mul_sum, hQ.row_sum x]
    rw [Finset.sum_ite_eq Finset.univ x (fun _ ↦ (1 : ℝ)),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ x) h]
    ring

/-- Any stationary measure for `Q` is stationary for `deltaLazyMatrix δ Q`. -/
theorem isStationaryMeasure_deltaLazyMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (δ : ℝ) {Q : Matrix α α ℝ} {π : α → ℝ} (hπ : IsStationaryMeasure Q π) :
    IsStationaryMeasure (deltaLazyMatrix δ Q) π := by
  rw [isStationaryMeasure_iff] at hπ ⊢
  rw [deltaLazyMatrix_def, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul,
    Matrix.vecMul_one, hπ]
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Equivalence of stationary measures between `deltaLazyMatrix δ Q` and `Q` when `δ ≠ 1`. -/
theorem isStationaryMeasure_deltaLazyMatrix_iff {α : Type*} [Fintype α] [DecidableEq α]
    {δ : ℝ} (hδ₁ : δ ≠ 1) {Q : Matrix α α ℝ} {π : α → ℝ} :
    IsStationaryMeasure (deltaLazyMatrix δ Q) π ↔ IsStationaryMeasure Q π := by
  refine ⟨fun h ↦ ?_, isStationaryMeasure_deltaLazyMatrix δ⟩
  have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ₁.symm
  rw [isStationaryMeasure_iff] at h ⊢
  rw [deltaLazyMatrix_def, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul,
    Matrix.vecMul_one] at h
  ext x
  have hx := congrFun h x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
  exact mul_left_cancel₀ h1δ (by linarith)

private def binomWeight (δ : ℝ) (k r : ℕ) : ℝ :=
  (k.choose r : ℝ) * (1 - δ) ^ r * δ ^ (k - r)

private lemma binomWeight_nonneg {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (k r : ℕ) :
    0 ≤ binomWeight δ k r :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hδ₁) _))
    (pow_nonneg hδ₀ _)

private lemma binomWeight_of_gt (δ : ℝ) {k r : ℕ} (hkr : k < r) :
    binomWeight δ k r = 0 := by
  simp [binomWeight, Nat.choose_eq_zero_of_lt hkr]

private lemma deltaLazyMatrix_pow_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (δ : ℝ)
    (Q : Matrix α α ℝ) (k : ℕ) :
    (deltaLazyMatrix δ Q) ^ k = ∑ r ∈ Finset.range (k + 1), binomWeight δ k r • Q ^ r := by
  have hcomm : Commute ((1 - δ) • Q) (δ • (1 : Matrix α α ℝ)) := by
    rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm]
  rw [deltaLazyMatrix_def, add_comm, hcomm.add_pow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_pow, smul_pow, one_pow, smul_mul_smul_comm, mul_one,
    show ((k.choose r : ℕ) : Matrix α α ℝ) = (k.choose r : ℝ) • 1 from by
      ext i j; simp [Matrix.one_apply, Matrix.natCast_apply],
    Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1
  dsimp only [binomWeight]
  ring

private lemma binomWeight_succ_zero (δ : ℝ) (k : ℕ) :
    binomWeight δ (k + 1) 0 - binomWeight δ k 0 = -(1 - δ) * binomWeight δ k 0 := by
  simp only [binomWeight, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
    pow_succ]
  ring

private lemma binomWeight_succ_succ (δ : ℝ) {k j : ℕ} (hjk : j ≤ k) :
    binomWeight δ (k + 1) (j + 1) - binomWeight δ k (j + 1) =
      (1 - δ) * (binomWeight δ k j - binomWeight δ k (j + 1)) := by
  rcases hjk.eq_or_lt with rfl | hlt
  · simp only [binomWeight, Nat.choose_self, Nat.choose_succ_self, Nat.cast_one, Nat.cast_zero,
      Nat.sub_self, pow_zero, mul_one, zero_mul, sub_zero, pow_succ]
    ring
  · have hsub : k + 1 - (j + 1) = k - j := Nat.succ_sub_succ k j
    have hpow : δ ^ (k - j) = δ * δ ^ (k - (j + 1)) := by
      rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
    dsimp only [binomWeight]
    rw [Nat.choose_succ_succ, Nat.cast_add, hsub, pow_succ]
    calc ((k.choose j : ℝ) + (k.choose (j + 1) : ℝ)) * ((1 - δ) ^ j * (1 - δ)) *
            δ ^ (k - j) -
          (k.choose (j + 1) : ℝ) * ((1 - δ) ^ j * (1 - δ)) * δ ^ (k - (j + 1))
        = (1 - δ) * ((k.choose j : ℝ) * (1 - δ) ^ j * δ ^ (k - j)) +
            (k.choose (j + 1) : ℝ) * ((1 - δ) ^ j * (1 - δ)) * (δ * δ ^ (k - (j + 1))) -
          (k.choose (j + 1) : ℝ) * ((1 - δ) ^ j * (1 - δ)) * δ ^ (k - (j + 1)) := by
          rw [← hpow]; ring
      _ = (1 - δ) * ((k.choose j : ℝ) * (1 - δ) ^ j * δ ^ (k - j) -
            (k.choose (j + 1) : ℝ) * ((1 - δ) ^ j * (1 - δ)) *
              δ ^ (k - (j + 1))) := by ring

private lemma binomWeight_ratio_eq (δ : ℝ) {k j : ℕ} (hjk : j < k) :
    ((j + 1 : ℕ) : ℝ) * δ * binomWeight δ k (j + 1) =
      ((k - j : ℕ) : ℝ) * (1 - δ) * binomWeight δ k j := by
  have hchoose : (k.choose (j + 1)) * (j + 1) = (k.choose j) * (k - j) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hjk)
    have h2 := Nat.choose_mul_factorial_mul_factorial hjk.le
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    rw [Nat.factorial_succ] at h1
    rw [hsub, Nat.factorial_succ] at h2
    have hpos : 0 < j.factorial * (k - (j + 1)).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.mul_right_cancel hpos ?_
    calc (k.choose (j + 1)) * (j + 1) * (j.factorial * (k - (j + 1)).factorial)
        = (k.choose (j + 1)) * ((j + 1) * j.factorial) * (k - (j + 1)).factorial := by ring
      _ = k.factorial := h1
      _ = (k.choose j) * j.factorial * ((k - (j + 1) + 1) * (k - (j + 1)).factorial) := h2.symm
      _ = (k.choose j) * (k - j) * (j.factorial * (k - (j + 1)).factorial) := by
          rw [← hsub]; ring
  have hchoose_real : ((k.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) =
      (k.choose j : ℝ) * ((k - j : ℕ) : ℝ) := by exact_mod_cast hchoose
  have hpow : δ * δ ^ (k - (j + 1)) = δ ^ (k - j) := by
    rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
  dsimp only [binomWeight]
  calc ((j + 1 : ℕ) : ℝ) * δ *
          ((k.choose (j + 1) : ℝ) * (1 - δ) ^ (j + 1) * δ ^ (k - (j + 1)))
      = ((k.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (1 - δ) ^ (j + 1) *
          (δ * δ ^ (k - (j + 1))) := by ring
    _ = ((k.choose j : ℝ) * ((k - j : ℕ) : ℝ)) * ((1 - δ) * (1 - δ) ^ j) * δ ^ (k - j) := by
        rw [hchoose_real, hpow, pow_succ']
    _ = ((k - j : ℕ) : ℝ) * (1 - δ) * ((k.choose j : ℝ) * (1 - δ) ^ j * δ ^ (k - j)) := by ring

private lemma sum_Ico_sub_succ {f : ℕ → ℝ} {m k : ℕ} (hmk : m ≤ k) :
    ∑ j ∈ Finset.Ico m k, (f j - f (j + 1)) = f m - f k := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, ih]
    ring

private lemma sum_abs_binomWeight_succ_sub_eq {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 2), |binomWeight δ (k + 1) r - binomWeight δ k r| =
      2 * (1 - δ) * binomWeight δ k ⌊((k + 1 : ℕ) : ℝ) * (1 - δ)⌋₊ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  set m₀ : ℕ := ⌊((k + 1 : ℕ) : ℝ) * (1 - δ)⌋₊
  have hm₀_lt : ((k + 1 : ℕ) : ℝ) * (1 - δ) < ((k + 1 : ℕ) : ℝ) := by
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hm₀_le : m₀ ≤ k := Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr hm₀_lt)
  have hmono_up : ∀ j < m₀, binomWeight δ k j ≤ binomWeight δ k (j + 1) := fun j hj ↦ by
    have hjk : j < k := lt_of_lt_of_le hj hm₀_le
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (1 - δ) :=
      (Nat.cast_le.mpr (Nat.succ_le_of_lt hj)).trans (Nat.floor_le (by positivity))
    have hcoef : ((j + 1 : ℕ) : ℝ) * δ ≤ ((k - j : ℕ) : ℝ) * (1 - δ) := by
      rw [Nat.cast_sub hjk.le]; push_cast at hj1_le ⊢; nlinarith
    have hpos : 0 < ((j + 1 : ℕ) : ℝ) * δ := by positivity
    have hmul : (((j + 1 : ℕ) : ℝ) * δ) * binomWeight δ k j ≤
        (((j + 1 : ℕ) : ℝ) * δ) * binomWeight δ k (j + 1) := by
      calc (((j + 1 : ℕ) : ℝ) * δ) * binomWeight δ k j
          ≤ (((k - j : ℕ) : ℝ) * (1 - δ)) * binomWeight δ k j :=
            mul_le_mul_of_nonneg_right hcoef (binomWeight_nonneg hδ₀.le hδ₁.le k j)
        _ = (((j + 1 : ℕ) : ℝ) * δ) * binomWeight δ k (j + 1) :=
            (binomWeight_ratio_eq δ hjk).symm
    exact le_of_mul_le_mul_left hmul hpos
  have hmono_dn : ∀ j, m₀ ≤ j → j < k → binomWeight δ k (j + 1) ≤ binomWeight δ k j :=
    fun j hmj hjk ↦ by
      have hj1_gt : ((k + 1 : ℕ) : ℝ) * (1 - δ) < ((j + 1 : ℕ) : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ hmj)
      have hcoef : ((k - j : ℕ) : ℝ) * (1 - δ) ≤ ((j + 1 : ℕ) : ℝ) * δ := by
        rw [Nat.cast_sub hjk.le]; push_cast at hj1_gt ⊢; nlinarith
      have hpos : 0 < ((j + 1 : ℕ) : ℝ) * δ := by positivity
      have hmul : (((j + 1 : ℕ) : ℝ) * δ) * binomWeight δ k (j + 1) ≤
          (((j + 1 : ℕ) : ℝ) * δ) * binomWeight δ k j := by
        calc (((j + 1 : ℕ) : ℝ) * δ) * binomWeight δ k (j + 1)
            = (((k - j : ℕ) : ℝ) * (1 - δ)) * binomWeight δ k j := binomWeight_ratio_eq δ hjk
          _ ≤ (((j + 1 : ℕ) : ℝ) * δ) * binomWeight δ k j :=
              mul_le_mul_of_nonneg_right hcoef (binomWeight_nonneg hδ₀.le hδ₁.le k j)
      exact le_of_mul_le_mul_left hmul hpos
  rw [Finset.sum_range_succ' _ (k + 1), binomWeight_succ_zero, neg_mul, abs_neg,
    abs_mul, abs_of_pos h1δ, abs_of_nonneg (binomWeight_nonneg hδ₀.le hδ₁.le k 0),
    Finset.sum_range_succ _ k, binomWeight_succ_succ δ le_rfl,
    binomWeight_of_gt δ (Nat.lt_succ_self k), sub_zero, abs_mul, abs_of_pos h1δ,
    abs_of_nonneg (binomWeight_nonneg hδ₀.le hδ₁.le k k)]
  have hmid : ∑ j ∈ Finset.range k, |binomWeight δ (k + 1) (j + 1) - binomWeight δ k (j + 1)| =
      (1 - δ) * ((binomWeight δ k m₀ - binomWeight δ k 0) +
        (binomWeight δ k m₀ - binomWeight δ k k)) := by
    have hcongr : ∑ j ∈ Finset.range k,
        |binomWeight δ (k + 1) (j + 1) - binomWeight δ k (j + 1)| =
        (1 - δ) * ∑ j ∈ Finset.range k, |binomWeight δ k j - binomWeight δ k (j + 1)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [binomWeight_succ_succ δ (Finset.mem_range.mp hj).le, abs_mul, abs_of_pos h1δ]
    rw [hcongr, ← Finset.sum_range_add_sum_Ico _ hm₀_le]
    congr 1
    have hleft : ∑ j ∈ Finset.range m₀, |binomWeight δ k j - binomWeight δ k (j + 1)| =
        binomWeight δ k m₀ - binomWeight δ k 0 := by
      rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono_up j (Finset.mem_range.mp hj)))]]
      exact Finset.sum_range_sub (binomWeight δ k) m₀
    have hright : ∑ j ∈ Finset.Ico m₀ k, |binomWeight δ k j - binomWeight δ k (j + 1)| =
        binomWeight δ k m₀ - binomWeight δ k k := by
      rw [Finset.sum_congr rfl fun j hj ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        rw [abs_of_nonneg (sub_nonneg.mpr (hmono_dn j h1 h2))]]
      exact sum_Ico_sub_succ hm₀_le
    rw [hleft, hright]
  rw [hmid]
  ring

private lemma binomWeight_le_div_sqrt {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {k : ℕ}
    (hk : 1 ≤ k) (r : ℕ) :
    (1 - δ) * binomWeight δ k r ≤ (10001 / δ) / Real.sqrt k := by
  by_cases hr : k < r
  · rw [binomWeight_of_gt δ hr, mul_zero]
    positivity
  · push Not at hr
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
    let q : unitInterval := ⟨1 - δ, ⟨h1δ.le, by linarith⟩⟩
    have hq_coe : (q : ℝ) = 1 - δ := rfl
    have h1q : 1 - (q : ℝ) = δ := by rw [hq_coe]; ring
    have hbin_eq : Bin(k, q).real {r} = binomWeight δ k r := by
      rw [binomial_real_singleton, hq_coe, h1q, binomWeight]
    have hllt := abs_binomial_real_singleton_sub_gaussian_le hk
      (by rw [hq_coe]; exact h1δ) (by rw [hq_coe]; linarith) r
    rw [hbin_eq, hq_coe, h1q] at hllt
    set v : ℝ := (1 - δ) * δ
    have hv_pos : 0 < v := mul_pos h1δ hδ₀
    have hv_lt1 : v < 1 := by nlinarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsqrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have hsqrt_k_le : Real.sqrt k ≤ (k : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hk_pos.le, by nlinarith⟩
    have hv_le_sqrt : v ≤ Real.sqrt v :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have hkv_ge : Real.sqrt k * v ≤ Real.sqrt (2 * Real.pi * ((k : ℝ) * v)) := by
      have h1 : (k : ℝ) * v ≤ 2 * Real.pi * ((k : ℝ) * v) :=
        le_mul_of_one_le_left (mul_nonneg hk_pos.le hv_pos.le) (by linarith [Real.two_le_pi])
      calc Real.sqrt k * v
          ≤ Real.sqrt k * Real.sqrt v := mul_le_mul_of_nonneg_left hv_le_sqrt hsqrt_k_pos.le
        _ = Real.sqrt ((k : ℝ) * v) := (Real.sqrt_mul hk_pos.le v).symm
        _ ≤ Real.sqrt (2 * Real.pi * ((k : ℝ) * v)) := Real.sqrt_le_sqrt h1
    have hexp_le1 : Real.exp (-((r : ℝ) - (k : ℝ) * (1 - δ)) ^ 2 /
        (2 * ((k : ℝ) * v))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hg_le : (1 / Real.sqrt (2 * Real.pi * ((k : ℝ) * v))) *
        Real.exp (-((r : ℝ) - (k : ℝ) * (1 - δ)) ^ 2 / (2 * ((k : ℝ) * v))) ≤
        1 / (Real.sqrt k * v) := by
      calc _ ≤ (1 / Real.sqrt (2 * Real.pi * ((k : ℝ) * v))) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
        _ = 1 / Real.sqrt (2 * Real.pi * ((k : ℝ) * v)) := mul_one _
        _ ≤ 1 / (Real.sqrt k * v) := one_div_le_one_div_of_le (by positivity) hkv_ge
    have herr_le : 10000 / ((k : ℝ) * v) ≤ 10000 / (Real.sqrt k * v) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hsqrt_k_le hv_pos.le)
    have hb_le : binomWeight δ k r ≤ 10001 / (Real.sqrt k * v) := by
      have hup := (le_abs_self _).trans hllt
      rw [show (k : ℝ) * (1 - δ) * δ = (k : ℝ) * v by dsimp only [v]; ring] at hup
      have hsum : binomWeight δ k r ≤ 1 / (Real.sqrt k * v) + 10000 / (Real.sqrt k * v) := by
        linarith
      calc binomWeight δ k r
          ≤ 1 / (Real.sqrt k * v) + 10000 / (Real.sqrt k * v) := hsum
        _ = 10001 / (Real.sqrt k * v) := by ring
    calc (1 - δ) * binomWeight δ k r
        ≤ (1 - δ) * (10001 / (Real.sqrt k * ((1 - δ) * δ))) :=
          mul_le_mul_of_nonneg_left hb_le h1δ.le
      _ = (10001 / δ) / Real.sqrt k := by
          field_simp [h1δ.ne', hδ₀.ne', hsqrt_k_pos.ne']

private lemma vecMul_sum_smul {α : Type*} [Fintype α] (ν : α → ℝ) (s : Finset ℕ) (c : ℕ → ℝ)
    (M : ℕ → Matrix α α ℝ) (y : α) :
    (ν ᵥ* ∑ r ∈ s, c r • M r) y = ∑ r ∈ s, c r * (ν ᵥ* M r) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hrs ih =>
    rw [Finset.sum_insert hrs, Matrix.vecMul_add, Matrix.vecMul_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ih, Finset.sum_insert hrs]

/-- Quantitative one-step total-variation regularity of a $\delta$-lazy Markov chain
`deltaLazyMatrix δ Q` ($\delta \in (0, 1)$): for every $k \ge 1$ and initial probability
distribution $\nu$,
$d_{\mathrm{TV}}(\nu P^{k+1}, \nu P^k) \le (10001 / \delta) / \sqrt{k}$. -/
theorem tvDistVec_vecMul_pow_succ_deltaLazyMatrix_le {α : Type*} [Fintype α] [DecidableEq α]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {Q : Matrix α α ℝ} (hQ : IsStochasticMatrix Q)
    {k : ℕ} (hk : 1 ≤ k) {ν : α → ℝ} (hν : IsProbDist ν) :
    tvDistVec (ν ᵥ* (deltaLazyMatrix δ Q) ^ (k + 1)) (ν ᵥ* (deltaLazyMatrix δ Q) ^ k) ≤
      (10001 / δ) / Real.sqrt k := by
  have hdiff_pow : (deltaLazyMatrix δ Q) ^ (k + 1) - (deltaLazyMatrix δ Q) ^ k =
      ∑ r ∈ Finset.range (k + 2),
        (binomWeight δ (k + 1) r - binomWeight δ k r) • Q ^ r := by
    have hk_eq : (deltaLazyMatrix δ Q) ^ k =
        ∑ r ∈ Finset.range (k + 2), binomWeight δ k r • Q ^ r := by
      rw [deltaLazyMatrix_pow_eq_sum δ Q k, Finset.sum_range_succ _ (k + 1),
        binomWeight_of_gt δ (Nat.lt_succ_self k), zero_smul, add_zero]
    rw [deltaLazyMatrix_pow_eq_sum δ Q (k + 1), hk_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (sub_smul _ _ _).symm
  have hpt (y : α) : (ν ᵥ* (deltaLazyMatrix δ Q) ^ (k + 1)) y -
      (ν ᵥ* (deltaLazyMatrix δ Q) ^ k) y =
      ∑ r ∈ Finset.range (k + 2),
        (binomWeight δ (k + 1) r - binomWeight δ k r) * (ν ᵥ* Q ^ r) y := by
    have h1 : (ν ᵥ* (deltaLazyMatrix δ Q) ^ (k + 1)) y -
        (ν ᵥ* (deltaLazyMatrix δ Q) ^ k) y =
        (ν ᵥ* ((deltaLazyMatrix δ Q) ^ (k + 1) - (deltaLazyMatrix δ Q) ^ k)) y := by
      rw [Matrix.vecMul_sub]; rfl
    rw [h1, hdiff_pow, vecMul_sum_smul]
  have hsum_abs : ∑ y : α, |(ν ᵥ* (deltaLazyMatrix δ Q) ^ (k + 1)) y -
      (ν ᵥ* (deltaLazyMatrix δ Q) ^ k) y| ≤
      ∑ r ∈ Finset.range (k + 2), |binomWeight δ (k + 1) r - binomWeight δ k r| := by
    calc ∑ y : α, |(ν ᵥ* (deltaLazyMatrix δ Q) ^ (k + 1)) y -
          (ν ᵥ* (deltaLazyMatrix δ Q) ^ k) y|
        ≤ ∑ y : α, ∑ r ∈ Finset.range (k + 2),
            |(binomWeight δ (k + 1) r - binomWeight δ k r) * (ν ᵥ* Q ^ r) y| :=
          Finset.sum_le_sum fun y _ ↦ by rw [hpt y]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ Finset.range (k + 2),
            |binomWeight δ (k + 1) r - binomWeight δ k r| * ∑ y : α, |(ν ᵥ* Q ^ r) y| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ abs_mul _ _
      _ = ∑ r ∈ Finset.range (k + 2), |binomWeight δ (k + 1) r - binomWeight δ k r| := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hprob := (hQ.pow r).vecMul_isProbDist hν
          have hsum1 : ∑ y : α, |(ν ᵥ* Q ^ r) y| = 1 := by
            rw [Finset.sum_congr rfl fun y _ ↦ abs_of_nonneg (hprob.nonneg y)]
            exact hprob.sum_eq_one
          rw [hsum1, mul_one]
  rw [tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ y : α, |(ν ᵥ* (deltaLazyMatrix δ Q) ^ (k + 1)) y -
        (ν ᵥ* (deltaLazyMatrix δ Q) ^ k) y|
      ≤ (1 / 2 : ℝ) * ∑ r ∈ Finset.range (k + 2),
          |binomWeight δ (k + 1) r - binomWeight δ k r| :=
        mul_le_mul_of_nonneg_left hsum_abs (by norm_num)
    _ = (1 - δ) * binomWeight δ k ⌊((k + 1 : ℕ) : ℝ) * (1 - δ)⌋₊ := by
        rw [sum_abs_binomWeight_succ_sub_eq hδ₀ hδ₁ k]; ring
    _ ≤ (10001 / δ) / Real.sqrt k := binomWeight_le_div_sqrt hδ₀ hδ₁ hk _

end DeltaLazyMatrix

end ProbabilityTheory
