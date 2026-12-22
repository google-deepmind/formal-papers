module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.PMF

import TauCeti.Probability.Kernel.Invariance

/-!
# Binomial–Poisson Convolution and Mehler Transition Kernels

This module develops the real-valued extended binomial and Poisson probability mass functions on
$\mathbb{N}$, their Binomial–Poisson (Mehler) convolution $H_k(a, b, n)$, and their canonical bridge
to `PMF ℕ`, `ProbabilityTheory.binomial`, `ProbabilityTheory.poissonMeasure`, and countable-state
Markov kernels `ProbabilityTheory.Kernel.ofPMF`. We establish boundary evaluations, Pascal's
recurrence, binomial and Poisson thinning, Vandermonde and additive convolutions,
Chapman–Kolmogorov composition, uniform dyadic–exponential majorants, rate derivatives, and
reversible detailed balance and stationarity with respect to the Poisson measure.

## Main declarations

- `ProbabilityTheory.mmInfBinomialPMF`: extended binomial mass function
  $\mathcal{B}(k, a)(j) = \binom{k}{j} a^j (1 - a)^{k - j}$ for $j \le k$ (and $0$ for $j > k$).
- `ProbabilityTheory.mmInfPoissonPMF`: extended Poisson mass function
  $\pi_b(k) = \frac{b^k}{k!} e^{-b}$ for $b \ge 0$ (and $0$ for $b < 0$).
- `ProbabilityTheory.mmInfBinomPoissonConv`: Binomial–Poisson convolution
  $H_k(a, b, n) = \sum_{j=0}^n \mathcal{B}(k, a)(j)\,\pi_b(n - j)$.
- `ProbabilityTheory.binomPoissonPMF`: discrete probability mass function on $\mathbb{N}$ induced by
  $H_k(a, b, \cdot)$ for $a \in [0, 1]$ and $b \in \mathbb{R}_{\ge 0}$.
- `ProbabilityTheory.binomPoissonKernel`: countable-state Markov transition kernel
  `Kernel.ofPMF (binomPoissonPMF a b)` on $\mathbb{N}$, together with reversibility
  `ProbabilityTheory.isReversible_binomPoissonKernel` and stationarity
  `ProbabilityTheory.invariant_binomPoissonKernel` with respect to `poissonMeasure c`.

## References

* Liuquan Yao, Pei Yang, Zhichao Liu, Wenyan Li, Jianghua Liu, et al., *Erlang Model for
  Multi-type Data Flow*, arXiv:2411.00792 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section BinomialPMF

/-- The extended binomial mass function $\mathcal{B}(k, a)(j) = \binom{k}{j} a^j (1 - a)^{k - j}$
for $j \le k$ (and $0$ for $j > k$). -/
@[expose]
def mmInfBinomialPMF (k : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  if j ≤ k then (k.choose j : ℝ) * a ^ j * (1 - a) ^ (k - j) else 0

/-- Definitional equation for `ProbabilityTheory.mmInfBinomialPMF`. -/
lemma mmInfBinomialPMF_def (k : ℕ) (a : ℝ) (j : ℕ) :
    mmInfBinomialPMF k a j =
      if j ≤ k then (k.choose j : ℝ) * a ^ j * (1 - a) ^ (k - j) else 0 :=
  rfl

/-- Evaluation of `ProbabilityTheory.mmInfBinomialPMF` for $j \le k$. -/
lemma mmInfBinomialPMF_of_le {k j : ℕ} (a : ℝ) (h : j ≤ k) :
    mmInfBinomialPMF k a j = (k.choose j : ℝ) * a ^ j * (1 - a) ^ (k - j) := by
  simp [mmInfBinomialPMF_def, h]

/-- Vanishing of `ProbabilityTheory.mmInfBinomialPMF` beyond the trial count ($k < j$). -/
lemma mmInfBinomialPMF_of_lt {k j : ℕ} (a : ℝ) (h : k < j) :
    mmInfBinomialPMF k a j = 0 := by
  simp [mmInfBinomialPMF_def, not_le.mpr h]

/-- At $k = 0$ trials, $\mathcal{B}(0, a)(j) = \delta_{j, 0}$. -/
@[simp, grind =]
lemma mmInfBinomialPMF_zero_left (a : ℝ) (j : ℕ) :
    mmInfBinomialPMF 0 a j = if j = 0 then 1 else 0 := by
  rcases j with _ | j <;> simp [mmInfBinomialPMF_def]

/-- At survival parameter $a = 1$, $\mathcal{B}(k, 1)(j) = \delta_{j, k}$. -/
@[simp, grind =]
lemma mmInfBinomialPMF_one (k j : ℕ) :
    mmInfBinomialPMF k 1 j = if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp [mmInfBinomialPMF_def]
  · simp only [hjk, ↓reduceIte]
    by_cases hle : j ≤ k
    · have hsub : k - j ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle hjk)
      rw [mmInfBinomialPMF_of_le 1 hle, sub_self, zero_pow hsub, mul_zero]
    · exact mmInfBinomialPMF_of_lt 1 (not_le.mp hle)

/-- At survival parameter $a = 0$, $\mathcal{B}(k, 0)(j) = \delta_{j, 0}$. -/
@[simp, grind =]
lemma mmInfBinomialPMF_zero_prob (k j : ℕ) :
    mmInfBinomialPMF k 0 j = if j = 0 then 1 else 0 := by
  by_cases hj0 : j = 0
  · subst hj0
    simp [mmInfBinomialPMF_def]
  · simp only [hj0, ↓reduceIte]
    by_cases hle : j ≤ k
    · rw [mmInfBinomialPMF_of_le 0 hle, zero_pow hj0, mul_zero, zero_mul]
    · exact mmInfBinomialPMF_of_lt 0 (not_le.mp hle)

/-- Bridge identifying `ProbabilityTheory.mmInfBinomialPMF` for $p \in [0, 1]$ (`unitInterval`) with
the real singleton mass of Mathlib's `ProbabilityTheory.binomial`. -/
@[simp, grind =]
lemma mmInfBinomialPMF_coe_unitInterval (k : ℕ) (p : unitInterval) (j : ℕ) :
    mmInfBinomialPMF k (p : ℝ) j = (binomial k p).real {j} := by
  rw [binomial_real_singleton, mmInfBinomialPMF_def]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp h), Nat.cast_zero, zero_mul, zero_mul]

/-- Bridge identifying `ProbabilityTheory.mmInfBinomialPMF` for $a \in [0, 1]$ with the real
singleton mass of `ProbabilityTheory.binomial` at $j$. -/
lemma mmInfBinomialPMF_eq_binomial_real {a : ℝ} (ha : a ∈ Set.Icc 0 1) (k j : ℕ) :
    mmInfBinomialPMF k a j = (binomial k ⟨a, ha⟩).real {j} :=
  mmInfBinomialPMF_coe_unitInterval k ⟨a, ha⟩ j

/-- For $a \in [0, 1]$, the binomial mass $\mathcal{B}(k, a)(j)$ is nonnegative. -/
lemma mmInfBinomialPMF_nonneg {k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ) :
    0 ≤ mmInfBinomialPMF k a j := by
  rw [mmInfBinomialPMF_def]
  split_ifs with h
  · have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    positivity
  · exact le_rfl

/-- For fixed $k \in \mathbb{N}$ and $j \in \mathbb{N}$, $a \mapsto \mathcal{B}(k, a)(j)$ is
continuous on $\mathbb{R}$. -/
lemma continuous_mmInfBinomialPMF (k j : ℕ) :
    Continuous fun a : ℝ ↦ mmInfBinomialPMF k a j := by
  simp only [mmInfBinomialPMF_def]
  split_ifs <;> fun_prop

/-- The sequence $j \mapsto \|\mathcal{B}(k, a)(j)\|$ has finite support and is therefore
summable. -/
lemma summable_norm_mmInfBinomialPMF (k : ℕ) (a : ℝ) :
    Summable fun j : ℕ ↦ ‖mmInfBinomialPMF k a j‖ := by
  refine summable_of_ne_finset_zero (s := range (k + 1)) fun j hj ↦ ?_
  rw [mem_range, not_lt] at hj
  rw [mmInfBinomialPMF_of_lt a hj, norm_zero]

/-- The sequence $j \mapsto \mathcal{B}(k, a)(j)$ is summable over $\mathbb{N}$. -/
lemma summable_mmInfBinomialPMF (k : ℕ) (a : ℝ) :
    Summable (mmInfBinomialPMF k a) :=
  (summable_norm_mmInfBinomialPMF k a).of_norm

/-- Normalization of the extended binomial weights over $\{0, \dots, k\}$:
$\sum_{j=0}^k \mathcal{B}(k, a)(j) = 1$ for every $k \in \mathbb{N}$ and $a \in \mathbb{R}$. -/
@[simp, grind =]
theorem sum_range_succ_mmInfBinomialPMF (k : ℕ) (a : ℝ) :
    (∑ j ∈ range (k + 1), mmInfBinomialPMF k a j) = 1 := by
  have h_eq : (∑ j ∈ range (k + 1), mmInfBinomialPMF k a j) =
      ∑ j ∈ range (k + 1), a ^ j * (1 - a) ^ (k - j) * (k.choose j : ℝ) := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mmInfBinomialPMF_of_le a (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    ring
  rw [h_eq, ← add_pow, add_sub_cancel, one_pow]

/-- Countable series normalization $\sum_{j=0}^\infty \mathcal{B}(k, a)(j) = 1$ for every
$k \in \mathbb{N}$ and $a \in \mathbb{R}$. -/
theorem hasSum_mmInfBinomialPMF (k : ℕ) (a : ℝ) :
    HasSum (mmInfBinomialPMF k a) 1 := by
  rw [← sum_range_succ_mmInfBinomialPMF k a]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦
    mmInfBinomialPMF_of_lt a (not_lt.mp (mt mem_range.mpr hj))

/-- Total sum $\sum_{j=0}^\infty \mathcal{B}(k, a)(j) = 1$. -/
@[simp, grind =]
theorem tsum_mmInfBinomialPMF (k : ℕ) (a : ℝ) :
    (∑' j : ℕ, mmInfBinomialPMF k a j) = 1 :=
  (hasSum_mmInfBinomialPMF k a).tsum_eq

/-- Pascal's recurrence at $j = 0$:
$\mathcal{B}(k + 1, a)(0) = (1 - a)\,\mathcal{B}(k, a)(0)$. -/
lemma mmInfBinomialPMF_succ_zero (k : ℕ) (a : ℝ) :
    mmInfBinomialPMF (k + 1) a 0 = (1 - a) * mmInfBinomialPMF k a 0 := by
  simp [mmInfBinomialPMF_def, pow_succ, mul_comm]

/-- Pascal's recurrence at $j + 1$:
$\mathcal{B}(k + 1, a)(j + 1) = a\,\mathcal{B}(k, a)(j) + (1 - a)\,\mathcal{B}(k, a)(j + 1)$. -/
lemma mmInfBinomialPMF_succ_succ (k j : ℕ) (a : ℝ) :
    mmInfBinomialPMF (k + 1) a (j + 1) =
      a * mmInfBinomialPMF k a j + (1 - a) * mmInfBinomialPMF k a (j + 1) := by
  by_cases hjk : j + 1 ≤ k
  · rw [mmInfBinomialPMF_of_le a (by omega), mmInfBinomialPMF_of_le a (by omega),
      mmInfBinomialPMF_of_le a hjk, Nat.choose_succ_succ, Nat.cast_add]
    have hsub : k + 1 - (j + 1) = k - j := Nat.succ_sub_succ_eq_sub k j
    have hsub2 : k - j = (k - (j + 1)) + 1 := by omega
    rw [hsub, hsub2, pow_succ a j, pow_succ (1 - a) (k - (j + 1))]
    ring
  · push Not at hjk
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with rfl | h_lt
    · rw [mmInfBinomialPMF_of_le a (le_refl (k + 1)), mmInfBinomialPMF_of_le a (le_refl k),
        mmInfBinomialPMF_of_lt a (Nat.lt_succ_self k)]
      simp [pow_succ, mul_comm]
    · rw [mmInfBinomialPMF_of_lt a (by omega), mmInfBinomialPMF_of_lt a (by omega),
        mmInfBinomialPMF_of_lt a (by omega)]
      ring

/-- Binomial thinning identity:
$\sum_{j=0}^k \mathcal{B}(k, a_1)(j)\,\mathcal{B}(j, a_2)(u) = \mathcal{B}(k, a_1 a_2)(u)$. -/
theorem sum_mmInfBinomialPMF_mul (k u : ℕ) (a₁ a₂ : ℝ) :
    (∑ j ∈ range (k + 1), mmInfBinomialPMF k a₁ j * mmInfBinomialPMF j a₂ u) =
      mmInfBinomialPMF k (a₁ * a₂) u := by
  induction k generalizing u with
  | zero => rcases u with _ | u <;> simp
  | succ k ih =>
    rw [sum_range_succ']
    simp only [mmInfBinomialPMF_succ_zero, mmInfBinomialPMF_succ_succ]
    have hsplit : (∑ j ∈ range (k + 1),
          (a₁ * mmInfBinomialPMF k a₁ j + (1 - a₁) * mmInfBinomialPMF k a₁ (j + 1)) *
            mmInfBinomialPMF (j + 1) a₂ u) +
        (1 - a₁) * mmInfBinomialPMF k a₁ 0 * mmInfBinomialPMF 0 a₂ u =
        a₁ * (∑ j ∈ range (k + 1), mmInfBinomialPMF k a₁ j * mmInfBinomialPMF (j + 1) a₂ u) +
          (1 - a₁) * (∑ j ∈ range (k + 1), mmInfBinomialPMF k a₁ j * mmInfBinomialPMF j a₂ u) := by
      have hs1 := sum_range_succ'
        (fun j ↦ (1 - a₁) * mmInfBinomialPMF k a₁ j * mmInfBinomialPMF j a₂ u) (k + 1)
      have hs2 := sum_range_succ
        (fun j ↦ (1 - a₁) * mmInfBinomialPMF k a₁ j * mmInfBinomialPMF j a₂ u) (k + 1)
      rw [mmInfBinomialPMF_of_lt a₁ (Nat.lt_succ_self k), mul_zero, zero_mul, add_zero] at hs2
      simp only [add_mul, sum_add_distrib, mul_sum]
      have hc1 :
          ∑ x ∈ range (k + 1), a₁ * mmInfBinomialPMF k a₁ x * mmInfBinomialPMF (x + 1) a₂ u =
            ∑ x ∈ range (k + 1), a₁ * (mmInfBinomialPMF k a₁ x * mmInfBinomialPMF (x + 1) a₂ u) :=
        sum_congr rfl fun _ _ ↦ by ring
      have hc2 :
          ∑ x ∈ range (k + 1), (1 - a₁) * mmInfBinomialPMF k a₁ x * mmInfBinomialPMF x a₂ u =
            ∑ x ∈ range (k + 1), (1 - a₁) * (mmInfBinomialPMF k a₁ x * mmInfBinomialPMF x a₂ u) :=
        sum_congr rfl fun _ _ ↦ by ring
      linarith
    rw [hsplit, ih u]
    rcases u with _ | v
    · simp only [mmInfBinomialPMF_succ_zero]
      have h0 : ∑ j ∈ range (k + 1), mmInfBinomialPMF k a₁ j *
          ((1 - a₂) * mmInfBinomialPMF j a₂ 0) =
          (1 - a₂) * ∑ j ∈ range (k + 1), mmInfBinomialPMF k a₁ j * mmInfBinomialPMF j a₂ 0 := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [h0, ih 0]
      ring
    · simp only [mmInfBinomialPMF_succ_succ]
      have hv : ∑ j ∈ range (k + 1), mmInfBinomialPMF k a₁ j *
          (a₂ * mmInfBinomialPMF j a₂ v + (1 - a₂) * mmInfBinomialPMF j a₂ (v + 1)) =
          a₂ * (∑ j ∈ range (k + 1), mmInfBinomialPMF k a₁ j * mmInfBinomialPMF j a₂ v) +
            (1 - a₂) * (∑ j ∈ range (k + 1),
              mmInfBinomialPMF k a₁ j * mmInfBinomialPMF j a₂ (v + 1)) := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring
      rw [hv, ih v, ih (v + 1)]
      ring

/-- Vandermonde convolution identity for `ProbabilityTheory.mmInfBinomialPMF`:
$\mathcal{B}(j + \ell, a)(r) = \sum_{u=0}^r \mathcal{B}(j, a)(u)\,\mathcal{B}(\ell, a)(r - u)$. -/
theorem mmInfBinomialPMF_add (j ℓ r : ℕ) (a : ℝ) :
    mmInfBinomialPMF (j + ℓ) a r =
      ∑ u ∈ range (r + 1), mmInfBinomialPMF j a u * mmInfBinomialPMF ℓ a (r - u) := by
  induction j generalizing r with
  | zero =>
    rw [zero_add, sum_range_succ']
    have h0 :
        ∑ k ∈ range r, mmInfBinomialPMF 0 a (k + 1) * mmInfBinomialPMF ℓ a (r - (k + 1)) = 0 :=
      sum_eq_zero fun k _ ↦ by simp
    rw [h0, zero_add, Nat.sub_zero]
    simp
  | succ j ih =>
    rw [Nat.succ_add]
    rcases r with _ | r
    · simp [mmInfBinomialPMF_succ_zero, ih 0]
      ring
    · rw [mmInfBinomialPMF_succ_succ, ih r, ih (r + 1)]
      symm
      rw [sum_range_succ' (fun u ↦ mmInfBinomialPMF (j + 1) a u * mmInfBinomialPMF ℓ a (r + 1 - u))
        (r + 1)]
      simp only [Nat.sub_zero, mmInfBinomialPMF_succ_zero, mmInfBinomialPMF_succ_succ]
      have hc : ∑ x ∈ range (r + 1),
          (a * mmInfBinomialPMF j a x + (1 - a) * mmInfBinomialPMF j a (x + 1)) *
            mmInfBinomialPMF ℓ a (r + 1 - (x + 1)) =
          a * (∑ x ∈ range (r + 1), mmInfBinomialPMF j a x * mmInfBinomialPMF ℓ a (r - x)) +
            (1 - a) * (∑ x ∈ range (r + 1),
              mmInfBinomialPMF j a (x + 1) * mmInfBinomialPMF ℓ a (r + 1 - (x + 1))) := by
        simp only [add_mul, sum_add_distrib, mul_sum, Nat.succ_sub_succ_eq_sub]
        congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring
      have hs := sum_range_succ'
        (fun u ↦ mmInfBinomialPMF j a u * mmInfBinomialPMF ℓ a (r + 1 - u)) (r + 1)
      simp only [Nat.sub_zero] at hs
      rw [hc, hs]
      ring

/-- Uniform dyadic majorant for `ProbabilityTheory.mmInfBinomialPMF`: for $a \in [0, 1]$,
$\mathcal{B}(k, a)(j) \le 2^k\,\mathcal{B}(k, 1 / 2)(j)$. -/
theorem mmInfBinomialPMF_le_two_pow_mul_half {a : ℝ} (ha : a ∈ Set.Icc 0 1) (k j : ℕ) :
    mmInfBinomialPMF k a j ≤ 2 ^ k * mmInfBinomialPMF k (1 / 2) j := by
  rcases ha with ⟨ha0, ha1⟩
  by_cases hjk : j ≤ k
  · rw [mmInfBinomialPMF_of_le a hjk, mmInfBinomialPMF_of_le (1 / 2) hjk]
    have hprod : a ^ j * (1 - a) ^ (k - j) ≤ 1 :=
      (mul_le_of_le_one_right (pow_nonneg ha0 j)
        (pow_le_one₀ (sub_nonneg.mpr ha1) (by linarith))).trans (pow_le_one₀ ha0 ha1)
    have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    have h2 : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (k - j)) = 1 := by
      rw [hhalf, ← pow_add, Nat.add_sub_of_le hjk, ← mul_pow]
      norm_num
    have h2c : 2 ^ k * ((k.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (k - j)) =
        (k.choose j : ℝ) := by
      linear_combination (k.choose j : ℝ) * h2
    rw [h2c, mul_assoc]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hprod
  · rw [mmInfBinomialPMF_of_lt a (not_le.mp hjk), mmInfBinomialPMF_of_lt (1 / 2) (not_le.mp hjk),
      mul_zero]

end BinomialPMF

section PoissonPMF

/-- The extended Poisson probability mass function $\pi_b(k) = \frac{b^k}{k!} e^{-b}$ for $b \ge 0$
(and $0$ for $b < 0$) on $\mathbb{N}$. -/
@[expose]
noncomputable def mmInfPoissonPMF (b : ℝ) (k : ℕ) : ℝ :=
  if 0 ≤ b then b ^ k / (k.factorial : ℝ) * exp (-b) else 0

/-- Definitional equation for `ProbabilityTheory.mmInfPoissonPMF`. -/
lemma mmInfPoissonPMF_def (b : ℝ) (k : ℕ) :
    mmInfPoissonPMF b k = if 0 ≤ b then b ^ k / (k.factorial : ℝ) * exp (-b) else 0 :=
  rfl

/-- Evaluation of `ProbabilityTheory.mmInfPoissonPMF` at a nonnegative rate $b \ge 0$. -/
lemma mmInfPoissonPMF_of_nonneg {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    mmInfPoissonPMF b k = b ^ k / (k.factorial : ℝ) * exp (-b) := by
  simp [mmInfPoissonPMF_def, hb]

/-- Vanishing of `ProbabilityTheory.mmInfPoissonPMF` at a negative rate $b < 0$. -/
lemma mmInfPoissonPMF_of_neg {b : ℝ} (hb : b < 0) (k : ℕ) :
    mmInfPoissonPMF b k = 0 := by
  simp [mmInfPoissonPMF_def, not_le.mpr hb]

/-- At rate $b = 0$, the Poisson mass function equals the Dirac weight $\delta_{k, 0}$. -/
@[simp, grind =]
lemma mmInfPoissonPMF_zero_left (k : ℕ) :
    mmInfPoissonPMF 0 k = if k = 0 then 1 else 0 := by
  rcases k with _ | k <;> simp [mmInfPoissonPMF_def]

/-- Bridge identifying `ProbabilityTheory.mmInfPoissonPMF` at nonnegative rate
$r \in \mathbb{R}_{\ge 0}$ with the real singleton mass of `ProbabilityTheory.poissonMeasure`. -/
@[simp, grind =]
lemma mmInfPoissonPMF_coe_nnreal (r : NNReal) (k : ℕ) :
    mmInfPoissonPMF (r : ℝ) k = (poissonMeasure r).real {k} := by
  rw [mmInfPoissonPMF_of_nonneg r.coe_nonneg, poissonMeasure_real_singleton]
  ring

/-- Bridge identifying `ProbabilityTheory.mmInfPoissonPMF` for $b \ge 0$ with the real singleton
mass of `ProbabilityTheory.poissonMeasure` at $k$. -/
lemma mmInfPoissonPMF_eq_poissonMeasure_real {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    mmInfPoissonPMF b k = (poissonMeasure ⟨b, hb⟩).real {k} :=
  mmInfPoissonPMF_coe_nnreal ⟨b, hb⟩ k

/-- The extended Poisson mass $\pi_b(k)$ is nonnegative for all $b \in \mathbb{R}$ and
$k \in \mathbb{N}$. -/
lemma mmInfPoissonPMF_nonneg (b : ℝ) (k : ℕ) : 0 ≤ mmInfPoissonPMF b k := by
  rw [mmInfPoissonPMF_def]
  split_ifs with hb
  · positivity
  · exact le_rfl

/-- For strictly positive rate $b > 0$, $\pi_b(k) > 0$ for every $k \in \mathbb{N}$. -/
lemma mmInfPoissonPMF_pos {b : ℝ} (hb : 0 < b) (k : ℕ) : 0 < mmInfPoissonPMF b k := by
  rw [mmInfPoissonPMF_of_nonneg hb.le]
  positivity

/-- For $b \ge 0$, the Poisson masses $\pi_b(k)$ sum to $1$ over $k \in \mathbb{N}$. -/
theorem hasSum_mmInfPoissonPMF {b : ℝ} (hb : 0 ≤ b) : HasSum (mmInfPoissonPMF b) 1 := by
  refine (hasSum_one_poissonMeasure ⟨b, hb⟩).congr_fun fun k ↦ ?_
  rw [mmInfPoissonPMF_of_nonneg hb]
  change b ^ k / (k.factorial : ℝ) * exp (-b) = exp (-b) * b ^ k / (k.factorial : ℝ)
  ring

/-- Total mass $\sum_{k=0}^\infty \pi_b(k) = 1$ for $b \ge 0$. -/
theorem tsum_mmInfPoissonPMF {b : ℝ} (hb : 0 ≤ b) :
    (∑' k : ℕ, mmInfPoissonPMF b k) = 1 :=
  (hasSum_mmInfPoissonPMF hb).tsum_eq

/-- For every $b \in \mathbb{R}$, the sequence $k \mapsto \pi_b(k)$ is summable. -/
lemma summable_mmInfPoissonPMF (b : ℝ) : Summable (mmInfPoissonPMF b) := by
  by_cases hb : 0 ≤ b
  · exact (hasSum_mmInfPoissonPMF hb).summable
  · have hfn : mmInfPoissonPMF b = 0 := funext fun k ↦ mmInfPoissonPMF_of_neg (not_le.mp hb) k
    rw [hfn]
    exact summable_zero

/-- For every $b \in \mathbb{R}$, the norm sequence $k \mapsto \|\pi_b(k)\|$ is summable. -/
lemma summable_norm_mmInfPoissonPMF (b : ℝ) :
    Summable fun j : ℕ ↦ ‖mmInfPoissonPMF b j‖ :=
  (summable_mmInfPoissonPMF b).congr fun j ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mmInfPoissonPMF_nonneg b j)]

/-- Birth–death factorial recursion $(n + 1)\,\pi_b(n + 1) = b\,\pi_b(n)$ for $b \ge 0$. -/
theorem mmInfPoissonPMF_succ_mul {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * mmInfPoissonPMF b (n + 1) = b * mmInfPoissonPMF b n := by
  rw [mmInfPoissonPMF_of_nonneg hb, mmInfPoissonPMF_of_nonneg hb, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]
  have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2]

/-- Tail decay $\lim_{n \to \infty} \pi_b(n) = 0$ for every $b \in \mathbb{R}$. -/
theorem tendsto_mmInfPoissonPMF_atTop (b : ℝ) :
    Tendsto (mmInfPoissonPMF b) atTop (𝓝 0) :=
  (summable_mmInfPoissonPMF b).tendsto_atTop_zero

/-- First-moment summability $\sum_{n=0}^\infty n\,\pi_b(n) < \infty$ for every
$b \in \mathbb{R}$. -/
theorem summable_mul_mmInfPoissonPMF (b : ℝ) :
    Summable fun n : ℕ ↦ (n : ℝ) * mmInfPoissonPMF b n := by
  by_cases hb : 0 ≤ b
  · rw [← summable_nat_add_iff 1]
    refine ((summable_mmInfPoissonPMF b).mul_left b).congr fun n ↦ ?_
    exact (mmInfPoissonPMF_succ_mul hb n).symm
  · have hfn : (fun n : ℕ ↦ (n : ℝ) * mmInfPoissonPMF b n) = 0 :=
      funext fun n ↦ by rw [mmInfPoissonPMF_of_neg (not_le.mp hb), mul_zero]; rfl
    rw [hfn]
    exact summable_zero

/-- Poisson thinning identity: for $b \ge 0$ and $a \in [0, 1]$, the series
$\sum_{\ell=0}^\infty \pi_b(\ell)\,\mathcal{B}(\ell, a)(w)$ converges to $\pi_{b a}(w)$. -/
theorem hasSum_mmInfPoissonPMF_mul_mmInfBinomialPMF {b a : ℝ} (hb : 0 ≤ b) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (w : ℕ) :
    HasSum (fun ℓ : ℕ ↦ mmInfPoissonPMF b ℓ * mmInfBinomialPMF ℓ a w)
      (mmInfPoissonPMF (b * a) w) := by
  have hba : 0 ≤ b * a := mul_nonneg hb ha0
  have hb1a : 0 ≤ b * (1 - a) := mul_nonneg hb (sub_nonneg.mpr ha1)
  have hzero : ∑ i ∈ range w, mmInfPoissonPMF b i * mmInfBinomialPMF i a w = 0 :=
    sum_eq_zero fun i hi ↦ by rw [mmInfBinomialPMF_of_lt a (mem_range.mp hi), mul_zero]
  suffices HasSum (fun q : ℕ ↦ mmInfPoissonPMF b (q + w) * mmInfBinomialPMF (q + w) a w)
      (mmInfPoissonPMF (b * a) w) by
    have h := (hasSum_nat_add_iff (f := fun ℓ ↦ mmInfPoissonPMF b ℓ * mmInfBinomialPMF ℓ a w)
      w).mp this
    rwa [hzero, add_zero] at h
  have hterm : (fun q : ℕ ↦ mmInfPoissonPMF b (q + w) * mmInfBinomialPMF (q + w) a w) =
      fun q : ℕ ↦ mmInfPoissonPMF (b * a) w * mmInfPoissonPMF (b * (1 - a)) q := by
    ext q
    rw [mmInfPoissonPMF_of_nonneg hb, mmInfBinomialPMF_of_le a (Nat.le_add_left w q),
      mmInfPoissonPMF_of_nonneg hba, mmInfPoissonPMF_of_nonneg hb1a, Nat.add_sub_cancel]
    have hfac : ((q + w).factorial : ℝ) =
        ((q + w).choose w : ℝ) * (w.factorial : ℝ) * (q.factorial : ℝ) := by
      have hnat := (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left w q)).symm
      rw [Nat.add_sub_cancel] at hnat
      exact_mod_cast hnat
    have hc_ne : ((q + w).choose w : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left w q)).ne'
    have hw_ne : (w.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w)
    have hq_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hexp : exp (-b) = exp (-(b * a)) * exp (-(b * (1 - a))) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hfac, hexp, pow_add b q w, mul_pow b a w, mul_pow b (1 - a) q]
    field_simp [hc_ne, hw_ne, hq_ne]
  rw [hterm]
  simpa using (hasSum_mmInfPoissonPMF hb1a).mul_left (mmInfPoissonPMF (b * a) w)

/-- Additive convolution of Poisson probability mass functions: for $b_1, b_2 \ge 0$,
$\sum_{w=0}^m \pi_{b_1}(w)\,\pi_{b_2}(m - w) = \pi_{b_1 + b_2}(m)$. -/
theorem sum_mmInfPoissonPMF_mul {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (m : ℕ) :
    (∑ w ∈ range (m + 1), mmInfPoissonPMF b₁ w * mmInfPoissonPMF b₂ (m - w)) =
      mmInfPoissonPMF (b₁ + b₂) m := by
  have hb12 : 0 ≤ b₁ + b₂ := add_nonneg hb₁ hb₂
  rw [mmInfPoissonPMF_of_nonneg hb12, add_pow, sum_div, sum_mul]
  refine sum_congr rfl fun w hw ↦ ?_
  rw [mem_range, Nat.lt_succ_iff] at hw
  rw [mmInfPoissonPMF_of_nonneg hb₁, mmInfPoissonPMF_of_nonneg hb₂]
  have hfac : (m.factorial : ℝ) =
      (m.choose w : ℝ) * (w.factorial : ℝ) * ((m - w).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hw).symm
  have hc_ne : (m.choose w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hw).ne'
  have hw_ne : (w.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w)
  have hmw_ne : ((m - w).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - w))
  have hexp : exp (-(b₁ + b₂)) = exp (-b₁) * exp (-b₂) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hfac, hexp]
  field_simp [hc_ne, hw_ne, hmw_ne]

/-- Exponential rate-monotonicity bound: for $0 \le b \le B$ and $r \in \mathbb{N}$,
$\pi_b(r) \le e^B\,\pi_B(r)$. -/
theorem mmInfPoissonPMF_le_exp_mul {b B : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (r : ℕ) :
    mmInfPoissonPMF b r ≤ exp B * mmInfPoissonPMF B r := by
  rw [mmInfPoissonPMF_of_nonneg hb, mmInfPoissonPMF_of_nonneg (hb.trans hbB)]
  have hexp : exp B * exp (-B) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hpc : exp B * (B ^ r / (r.factorial : ℝ) * exp (-B)) = B ^ r / (r.factorial : ℝ) := by
    linear_combination (B ^ r / (r.factorial : ℝ)) * hexp
  rw [hpc]
  exact (mul_le_of_le_one_right (div_nonneg (pow_nonneg hb r) (Nat.cast_nonneg _))
    (exp_le_one_iff.mpr (by linarith))).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hb hbB r) (Nat.cast_nonneg _))

/-- Derivative of the smooth Poisson weight $x \mapsto \frac{x^m}{m!} e^{-x}$ on $\mathbb{R}$:
for every $b \in \mathbb{R}$ and $m \in \mathbb{N}$, its derivative at $b$ equals
$\frac{b^{m - 1}}{(m - 1)!} e^{-b}\mathbf{1}_{m \ne 0} - \frac{b^m}{m!} e^{-b}$. -/
lemma hasDerivAt_pow_div_factorial_mul_exp (b : ℝ) (m : ℕ) :
    HasDerivAt (fun x : ℝ ↦ x ^ m / (m.factorial : ℝ) * exp (-x))
      ((if m = 0 then 0 else b ^ (m - 1) / ((m - 1).factorial : ℝ) * exp (-b)) -
        b ^ m / (m.factorial : ℝ) * exp (-b)) b := by
  have hexp : HasDerivAt (fun x : ℝ ↦ exp (-x)) (-exp (-b)) b := by
    simpa using (hasDerivAt_id b).neg.exp
  rcases m with _ | r
  · simp only [↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_sub]
    exact hexp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (r + 1) / ((r + 1).factorial : ℝ))
        (b ^ r / (r.factorial : ℝ)) b := by
      convert (hasDerivAt_pow (r + 1) b).div_const ((r + 1).factorial : ℝ) using 1
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      field_simp [hr1]
    convert hpow.mul hexp using 1
    ring

/-- Right-hand rate derivative of `ProbabilityTheory.mmInfPoissonPMF` on $[0, \infty)$: for
$b \ge 0$, $x \mapsto \pi_x(m)$ has right-hand derivative
$\pi_b(m - 1)\mathbf{1}_{m \ne 0} - \pi_b(m)$ at $b$. -/
theorem hasDerivWithinAt_mmInfPoissonPMF {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    HasDerivWithinAt (fun x : ℝ ↦ mmInfPoissonPMF x m)
      ((if m = 0 then 0 else mmInfPoissonPMF b (m - 1)) - mmInfPoissonPMF b m)
      (Set.Ici 0) b := by
  have hraw := hasDerivAt_pow_div_factorial_mul_exp b m
  have hval : (if m = 0 then 0 else b ^ (m - 1) / ((m - 1).factorial : ℝ) * exp (-b)) -
      b ^ m / (m.factorial : ℝ) * exp (-b) =
      (if m = 0 then 0 else mmInfPoissonPMF b (m - 1)) - mmInfPoissonPMF b m := by
    rw [mmInfPoissonPMF_of_nonneg hb, mmInfPoissonPMF_of_nonneg hb]
  rw [hval] at hraw
  exact hraw.hasDerivWithinAt.congr (fun x hx ↦ mmInfPoissonPMF_of_nonneg hx m)
    (mmInfPoissonPMF_of_nonneg hb m)

end PoissonPMF

section BinomPoissonConv

/-- The Binomial–Poisson convolution
$H_k(a, b, n) = \sum_{j=0}^n \mathcal{B}(k, a)(j)\,\pi_b(n - j)$ on $\mathbb{N}$. -/
@[expose]
noncomputable def mmInfBinomPoissonConv (k : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), mmInfBinomialPMF k a j * mmInfPoissonPMF b (n - j)

/-- Definitional evaluation of `ProbabilityTheory.mmInfBinomPoissonConv` as a finite sum. -/
@[grind =]
lemma mmInfBinomPoissonConv_apply (k : ℕ) (a b : ℝ) (n : ℕ) :
    mmInfBinomPoissonConv k a b n =
      ∑ j ∈ range (n + 1), mmInfBinomialPMF k a j * mmInfPoissonPMF b (n - j) :=
  rfl

/-- Truncation of the Binomial–Poisson convolution sum to $0 \le j \le \min(k, n)$. -/
lemma mmInfBinomPoissonConv_eq_sum_range (k : ℕ) (a b : ℝ) (n : ℕ) :
    mmInfBinomPoissonConv k a b n =
      ∑ j ∈ range (min k n + 1), mmInfBinomialPMF k a j * mmInfPoissonPMF b (n - j) := by
  rw [mmInfBinomPoissonConv_apply]
  symm
  refine sum_subset (range_mono (by omega)) fun j hj hnot ↦ ?_
  rw [mem_range, not_lt] at hnot
  rw [mem_range] at hj
  rw [mmInfBinomialPMF_of_lt a (by omega), zero_mul]

/-- For $a \in [0, 1]$ and arbitrary $b \in \mathbb{R}$, $H_k(a, b, n) \ge 0$. -/
lemma mmInfBinomPoissonConv_nonneg (k : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (b : ℝ) (n : ℕ) :
    0 ≤ mmInfBinomPoissonConv k a b n := by
  rw [mmInfBinomPoissonConv_apply]
  exact sum_nonneg fun j _ ↦
    mul_nonneg (mmInfBinomialPMF_nonneg ha0 ha1 j) (mmInfPoissonPMF_nonneg b (n - j))

/-- For $a \in [0, 1)$ and $b > 0$, every convolution weight $H_k(a, b, n)$ is strictly positive. -/
lemma mmInfBinomPoissonConv_pos (k : ℕ) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 < b)
    (n : ℕ) : 0 < mmInfBinomPoissonConv k a b n := by
  rw [mmInfBinomPoissonConv_apply]
  refine sum_pos' (fun j _ ↦ mul_nonneg (mmInfBinomialPMF_nonneg ha0 ha1.le j)
    (mmInfPoissonPMF_nonneg b (n - j))) ⟨0, mem_range.mpr (Nat.succ_pos n), ?_⟩
  rw [Nat.sub_zero, mmInfBinomialPMF_of_le a (Nat.zero_le k)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
  exact mul_pos (pow_pos (sub_pos.mpr ha1) k) (mmInfPoissonPMF_pos hb n)

/-- For all $k \in \mathbb{N}$ and $a, b \in \mathbb{R}$, $n \mapsto H_k(a, b, n)$ is summable. -/
lemma summable_mmInfBinomPoissonConv (k : ℕ) (a b : ℝ) :
    Summable (mmInfBinomPoissonConv k a b) :=
  (summable_norm_sum_mul_range_of_summable_norm
    (summable_norm_mmInfBinomialPMF k a) (summable_norm_mmInfPoissonPMF b)).of_norm

/-- Normalization of the Binomial–Poisson convolution: for $b \ge 0$, the series
$\sum_{n=0}^\infty H_k(a, b, n)$ converges to $1$. -/
theorem hasSum_mmInfBinomPoissonConv (k : ℕ) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    HasSum (mmInfBinomPoissonConv k a b) 1 := by
  have h_sum : Summable (mmInfBinomPoissonConv k a b) := summable_mmInfBinomPoissonConv k a b
  have h_tsum : (∑' n : ℕ, mmInfBinomPoissonConv k a b n) = 1 := by
    have h_prod := (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_norm_mmInfBinomialPMF k a) (summable_norm_mmInfPoissonPMF b)).symm
    simp_rw [← mmInfBinomPoissonConv_apply] at h_prod
    rw [h_prod, tsum_mmInfBinomialPMF, tsum_mmInfPoissonPMF hb, mul_one]
  rw [← h_tsum]
  exact h_sum.hasSum

/-- Total mass $\sum_{n=0}^\infty H_k(a, b, n) = 1$ for $b \ge 0$. -/
theorem tsum_mmInfBinomPoissonConv (k : ℕ) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (∑' n : ℕ, mmInfBinomPoissonConv k a b n) = 1 :=
  (hasSum_mmInfBinomPoissonConv k a hb).tsum_eq

/-- Degenerate identity evaluation $H_k(1, 0, n) = \delta_{n, k}$ at $(a, b) = (1, 0)$. -/
@[grind =]
theorem mmInfBinomPoissonConv_one_zero (k n : ℕ) :
    mmInfBinomPoissonConv k 1 0 n = if n = k then 1 else 0 := by
  rw [mmInfBinomPoissonConv_apply]
  simp_rw [mmInfBinomialPMF_one, mmInfPoissonPMF_zero_left]
  by_cases hnk : n = k
  · subst hnk
    rw [sum_eq_single n (fun j _ hjn ↦ by simp [hjn])
      (fun hn ↦ absurd (mem_range.mpr (Nat.lt_succ_self n)) hn)]
    simp
  · simp only [hnk, ↓reduceIte]
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range, Nat.lt_succ_iff] at hj
    by_cases hjk : j = k
    · subst hjk
      have hsub : n - j ≠ 0 := by omega
      simp [hsub]
    · simp [hjk]

/-- Zero-survival evaluation $H_k(0, b, n) = \pi_b(n)$ at $a = 0$. -/
@[grind =]
theorem mmInfBinomPoissonConv_zero_left (k : ℕ) (b : ℝ) (n : ℕ) :
    mmInfBinomPoissonConv k 0 b n = mmInfPoissonPMF b n := by
  rw [mmInfBinomPoissonConv_apply]
  simp_rw [mmInfBinomialPMF_zero_prob, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single 0 (fun j _ hj ↦ by simp [hj])
    (fun h0 ↦ absurd (mem_range.mpr (Nat.succ_pos n)) h0)]
  simp

/-- Binomial thinning of a Binomial–Poisson convolution: for $b_1 \ge 0$ and $a_2 \in [0, 1]$, the
series $\sum_{m=0}^\infty H_k(a_1, b_1, m)\,\mathcal{B}(m, a_2)(r)$ converges to
$H_k(a_1 a_2, b_1 a_2, r)$. -/
theorem hasSum_mmInfBinomPoissonConv_mul_mmInfBinomialPMF (k : ℕ) (a₁ : ℝ) {b₁ a₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (ha₂0 : 0 ≤ a₂) (ha₂1 : a₂ ≤ 1) (r : ℕ) :
    HasSum (fun m : ℕ ↦ mmInfBinomPoissonConv k a₁ b₁ m * mmInfBinomialPMF m a₂ r)
      (mmInfBinomPoissonConv k (a₁ * a₂) (b₁ * a₂) r) := by
  let term : ℕ → ℕ → ℝ := fun j m ↦
    if j ≤ m then mmInfBinomialPMF k a₁ j * mmInfPoissonPMF b₁ (m - j) * mmInfBinomialPMF m a₂ r
    else 0
  have hconv : ∀ m : ℕ, mmInfBinomPoissonConv k a₁ b₁ m * mmInfBinomialPMF m a₂ r =
      ∑ j ∈ range (k + 1), term j m := fun m ↦ by
    rw [mmInfBinomPoissonConv_eq_sum_range, sum_mul]
    have hmin : min k m + 1 ≤ k + 1 := by omega
    refine (sum_congr rfl fun j hj ↦ ?_).trans
      (sum_subset (range_mono hmin) fun j hj hnot ↦ ?_)
    · rw [mem_range, Nat.lt_succ_iff, le_min_iff] at hj
      simp [term, hj.2]
    · rw [mem_range] at hj
      rw [mem_range, not_lt] at hnot
      have hgt : ¬ (j ≤ m) := by omega
      simp [term, hgt]
  have h_inner : ∀ j ∈ range (k + 1), HasSum (term j)
      (mmInfBinomialPMF k a₁ j *
        ∑ u ∈ range (r + 1), mmInfBinomialPMF j a₂ u * mmInfPoissonPMF (b₁ * a₂) (r - u)) := by
    intro j _
    have hzero : ∑ m ∈ range j, term j m = 0 :=
      sum_eq_zero fun m hm ↦ by simp [term, not_le.mpr (mem_range.mp hm)]
    suffices HasSum (fun ℓ : ℕ ↦ term j (ℓ + j))
        (mmInfBinomialPMF k a₁ j *
          ∑ u ∈ range (r + 1), mmInfBinomialPMF j a₂ u * mmInfPoissonPMF (b₁ * a₂) (r - u)) by
      have h := (hasSum_nat_add_iff (f := term j) j).mp this
      rwa [hzero, add_zero] at h
    have hshift : (fun ℓ : ℕ ↦ term j (ℓ + j)) = fun ℓ : ℕ ↦
        ∑ u ∈ range (r + 1), mmInfBinomialPMF k a₁ j * mmInfBinomialPMF j a₂ u *
          (mmInfPoissonPMF b₁ ℓ * mmInfBinomialPMF ℓ a₂ (r - u)) := by
      ext ℓ
      simp only [term, Nat.le_add_left j ℓ, ↓reduceIte, Nat.add_sub_cancel]
      rw [add_comm ℓ j, mmInfBinomialPMF_add j ℓ r a₂, mul_sum]
      exact sum_congr rfl fun u _ ↦ by ring
    rw [hshift, mul_sum]
    refine hasSum_sum fun u _ ↦ ?_
    rw [← mul_assoc]
    exact (hasSum_mmInfPoissonPMF_mul_mmInfBinomialPMF hb₁ ha₂0 ha₂1 (r - u)).mul_left _
  have hsum := hasSum_sum h_inner
  have h_target : (∑ j ∈ range (k + 1), mmInfBinomialPMF k a₁ j *
      ∑ u ∈ range (r + 1), mmInfBinomialPMF j a₂ u * mmInfPoissonPMF (b₁ * a₂) (r - u)) =
      mmInfBinomPoissonConv k (a₁ * a₂) (b₁ * a₂) r := by
    simp_rw [mul_sum]
    rw [sum_comm, mmInfBinomPoissonConv_apply]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← sum_mmInfBinomialPMF_mul k u a₁ a₂, sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [h_target] at hsum
  exact hsum.congr_fun hconv

/-- Chapman–Kolmogorov composition law for Binomial–Poisson convolutions: for $b_1, b_2 \ge 0$ and
$a_2 \in [0, 1]$, the series $\sum_{m=0}^\infty H_k(a_1, b_1, m)\,H_m(a_2, b_2, n)$ converges to
$H_k(a_1 a_2, b_1 a_2 + b_2, n)$. -/
theorem hasSum_mmInfBinomPoissonConv_mul (k : ℕ) (a₁ : ℝ) {b₁ a₂ b₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (ha₂0 : 0 ≤ a₂) (ha₂1 : a₂ ≤ 1) (hb₂ : 0 ≤ b₂) (n : ℕ) :
    HasSum (fun m : ℕ ↦ mmInfBinomPoissonConv k a₁ b₁ m * mmInfBinomPoissonConv m a₂ b₂ n)
      (mmInfBinomPoissonConv k (a₁ * a₂) (b₁ * a₂ + b₂) n) := by
  have hsum := hasSum_sum (s := range (n + 1)) fun r _ ↦ by
    simpa only [mul_assoc] using
      (hasSum_mmInfBinomPoissonConv_mul_mmInfBinomialPMF k a₁ hb₁ ha₂0 ha₂1 r).mul_right
        (mmInfPoissonPMF b₂ (n - r))
  have hfn : (fun m : ℕ ↦ ∑ r ∈ range (n + 1), mmInfBinomPoissonConv k a₁ b₁ m *
      (mmInfBinomialPMF m a₂ r * mmInfPoissonPMF b₂ (n - r))) =
      fun m : ℕ ↦ mmInfBinomPoissonConv k a₁ b₁ m * mmInfBinomPoissonConv m a₂ b₂ n := by
    ext m
    rw [← mul_sum, ← mmInfBinomPoissonConv_apply]
  rw [hfn] at hsum
  suffices (∑ r ∈ range (n + 1),
      mmInfBinomPoissonConv k (a₁ * a₂) (b₁ * a₂) r * mmInfPoissonPMF b₂ (n - r)) =
      mmInfBinomPoissonConv k (a₁ * a₂) (b₁ * a₂ + b₂) n by rwa [this] at hsum
  simp_rw [mmInfBinomPoissonConv_apply, sum_mul]
  let g : ℕ → ℕ → ℝ := fun u r ↦
    if u ≤ r then mmInfBinomialPMF k (a₁ * a₂) u * mmInfPoissonPMF (b₁ * a₂) (r - u) *
      mmInfPoissonPMF b₂ (n - r) else 0
  have hl : (∑ r ∈ range (n + 1), ∑ u ∈ range (r + 1),
      mmInfBinomialPMF k (a₁ * a₂) u * mmInfPoissonPMF (b₁ * a₂) (r - u) *
        mmInfPoissonPMF b₂ (n - r)) = ∑ r ∈ range (n + 1), ∑ u ∈ range (n + 1), g u r := by
    refine sum_congr rfl fun r hr ↦ (sum_congr rfl fun u hu ↦ ?_).trans
      (sum_subset (range_mono (by rw [mem_range] at hr; omega)) fun u _ hnot ↦ ?_)
    · rw [mem_range, Nat.lt_succ_iff] at hu
      simp [g, hu]
    · rw [mem_range, not_lt] at hnot
      simp [g, not_le.mpr (Nat.lt_of_succ_le hnot)]
  rw [hl, sum_comm]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [mem_range, Nat.lt_succ_iff] at hu
  have hsplit : n + 1 = u + (n - u + 1) := by omega
  rw [hsplit, sum_range_add]
  have h0 : ∑ x ∈ range u, g u x = 0 :=
    sum_eq_zero fun x hx ↦ by simp [g, not_le.mpr (mem_range.mp hx)]
  rw [h0, zero_add, ← sum_mmInfPoissonPMF_mul (mul_nonneg hb₁ ha₂0) hb₂, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [g, Nat.le_add_right u w, ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_add_eq]
  ring

/-- Finite Binomial–Poisson Pascal increment identity:
$\sum_{j=0}^n \mathcal{B}(k, a)(j)\,a(q(n - j - 1)\mathbf{1}_{n - j \ne 0} - q(n - j)) =
\sum_{j=0}^n \mathcal{B}(k + 1, a)(j)\,q(n - j) - \sum_{j=0}^n \mathcal{B}(k, a)(j)\,q(n - j)$. -/
theorem sum_binom_poisson_increment_identity (k n : ℕ) (a : ℝ) (q : ℕ → ℝ) :
    (∑ j ∈ range (n + 1), mmInfBinomialPMF k a j *
        (a * ((if n - j = 0 then 0 else q (n - j - 1)) - q (n - j)))) =
      (∑ j ∈ range (n + 1), mmInfBinomialPMF (k + 1) a j * q (n - j)) -
        (∑ j ∈ range (n + 1), mmInfBinomialPMF k a j * q (n - j)) := by
  rw [sum_range_succ (fun j ↦ mmInfBinomialPMF k a j * (a * _)) n, Nat.sub_self]
  simp only [↓reduceIte, zero_sub]
  have h1 : ∑ j ∈ range n, mmInfBinomialPMF k a j *
      (a * ((if n - j = 0 then 0 else q (n - j - 1)) - q (n - j))) =
      ∑ j ∈ range n, (a * mmInfBinomialPMF k a j * q (n - 1 - j) -
        a * mmInfBinomialPMF k a j * q (n - j)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    have hne : n - j ≠ 0 := by omega
    have hsub : n - j - 1 = n - 1 - j := by omega
    simp only [hne, ↓reduceIte, hsub]
    ring
  rw [h1, sum_sub_distrib,
    sum_range_succ' (fun j ↦ mmInfBinomialPMF (k + 1) a j * q (n - j)) n,
    sum_range_succ' (fun j ↦ mmInfBinomialPMF k a j * q (n - j)) n]
  simp only [Nat.sub_zero, mmInfBinomialPMF_succ_zero]
  have h2 : ∑ j ∈ range n, mmInfBinomialPMF (k + 1) a (j + 1) * q (n - (j + 1)) =
      ∑ j ∈ range n, (a * mmInfBinomialPMF k a j * q (n - 1 - j) +
        (1 - a) * mmInfBinomialPMF k a (j + 1) * q (n - (j + 1))) :=
    sum_congr rfl fun j _ ↦ by
      have hsub : n - (j + 1) = n - 1 - j := by omega
      rw [mmInfBinomialPMF_succ_succ, hsub]
      ring
  rw [h2, sum_add_distrib]
  have hs1 := sum_range_succ (fun j ↦ a * mmInfBinomialPMF k a j * q (n - j)) n
  have hs2 := sum_range_succ' (fun j ↦ a * mmInfBinomialPMF k a j * q (n - j)) n
  rw [Nat.sub_self] at hs1
  rw [Nat.sub_zero] at hs2
  have h4 : ∑ j ∈ range n, (1 - a) * mmInfBinomialPMF k a (j + 1) * q (n - (j + 1)) -
      ∑ j ∈ range n, mmInfBinomialPMF k a (j + 1) * q (n - (j + 1)) =
      -∑ j ∈ range n, a * mmInfBinomialPMF k a (j + 1) * q (n - (j + 1)) := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  linear_combination hs1 - hs2 - h4

/-- Uniform dyadic–exponential majorant for `ProbabilityTheory.mmInfBinomPoissonConv`: when
$a \in [0, 1]$ and $0 \le b \le B$,
$H_k(a, b, n) \le 2^k e^B\,H_k(1 / 2, B, n)$. -/
theorem mmInfBinomPoissonConv_le_two_pow_mul_exp_mul (k : ℕ) {a b B : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : 0 ≤ b) (hbB : b ≤ B) (n : ℕ) :
    mmInfBinomPoissonConv k a b n ≤
      2 ^ k * exp B * mmInfBinomPoissonConv k (1 / 2) B n := by
  rw [mmInfBinomPoissonConv_apply, mmInfBinomPoissonConv_apply, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hbin := mmInfBinomialPMF_le_two_pow_mul_half ha k j
  have hpois := mmInfPoissonPMF_le_exp_mul hb hbB (n - j)
  have hbin_nn : 0 ≤ 2 ^ k * mmInfBinomialPMF k (1 / 2) j :=
    mul_nonneg (by positivity) (mmInfBinomialPMF_nonneg (by norm_num) (by norm_num) j)
  calc mmInfBinomialPMF k a j * mmInfPoissonPMF b (n - j)
    _ ≤ (2 ^ k * mmInfBinomialPMF k (1 / 2) j) * (exp B * mmInfPoissonPMF B (n - j)) :=
      mul_le_mul hbin hpois (mmInfPoissonPMF_nonneg b (n - j)) hbin_nn
    _ = 2 ^ k * exp B * (mmInfBinomialPMF k (1 / 2) j * mmInfPoissonPMF B (n - j)) := by ring

/-- Detailed balance (reversibility) of Binomial–Poisson convolutions with respect to the Poisson
distribution $\pi_c$ for $a \le 1$ and $c \ge 0$:
$H_j(a, c(1 - a), i)\,\pi_c(j) = H_i(a, c(1 - a), j)\,\pi_c(i)$. -/
theorem mmInfBinomPoissonConv_reversible {a c : ℝ} (ha : a ≤ 1) (hc : 0 ≤ c) (i j : ℕ) :
    mmInfBinomPoissonConv j a (c * (1 - a)) i * mmInfPoissonPMF c j =
      mmInfBinomPoissonConv i a (c * (1 - a)) j * mmInfPoissonPMF c i := by
  have hca : 0 ≤ c * (1 - a) := mul_nonneg hc (sub_nonneg.mpr ha)
  rw [mmInfBinomPoissonConv_eq_sum_range, mmInfBinomPoissonConv_eq_sum_range, sum_mul, sum_mul,
    Nat.min_comm j i]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range, Nat.lt_succ_iff, le_min_iff] at hm
  rcases hm with ⟨hmi, hmj⟩
  rw [mmInfBinomialPMF_of_le a hmj, mmInfBinomialPMF_of_le a hmi, mmInfPoissonPMF_of_nonneg hca,
    mmInfPoissonPMF_of_nonneg hca, mmInfPoissonPMF_of_nonneg hc, mmInfPoissonPMF_of_nonneg hc]
  have h_fac_j : (j.factorial : ℝ) =
      (j.choose m : ℝ) * (m.factorial : ℝ) * ((j - m).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hmj).symm
  have h_fac_i : (i.factorial : ℝ) =
      (i.choose m : ℝ) * (m.factorial : ℝ) * ((i - m).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hmi).symm
  have h_choose_j : (j.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmj).ne'
  have h_choose_i : (i.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmi).ne'
  have h_m_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h_jm_fac : ((j - m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - m))
  have h_im_fac : ((i - m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - m))
  rw [h_fac_j, h_fac_i, mul_pow, mul_pow]
  have h_c_pow : c ^ (i - m) * c ^ j = c ^ (j - m) * c ^ i := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  field_simp [h_choose_j, h_choose_i, h_m_fac, h_jm_fac, h_im_fac]
  linear_combination a ^ m * (1 - a) ^ (j - m) * (1 - a) ^ (i - m) * h_c_pow

end BinomPoissonConv

section MarkovKernelBridge

/-- The discrete probability mass function on $\mathbb{N}$ induced by the Binomial–Poisson
convolution $n \mapsto H_k(a, b, n)$ for $a \in [0, 1]$ and $b \in \mathbb{R}_{\ge 0}$. -/
@[expose]
noncomputable def binomPoissonPMF (a : unitInterval) (b : NNReal) (k : ℕ) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (mmInfBinomPoissonConv k (a : ℝ) (b : ℝ) n), by
    have hnn : ∀ n, 0 ≤ mmInfBinomPoissonConv k (a : ℝ) (b : ℝ) n :=
      mmInfBinomPoissonConv_nonneg k (unitInterval.nonneg a) (unitInterval.le_one a) (b : ℝ)
    have hsum : ∑' n, ENNReal.ofReal (mmInfBinomPoissonConv k (a : ℝ) (b : ℝ) n) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn (summable_mmInfBinomPoissonConv k (a : ℝ) (b : ℝ)),
        tsum_mmInfBinomPoissonConv k (a : ℝ) b.coe_nonneg, ENNReal.ofReal_one]
    exact CompleteLattice.summable.hasSum_iff.mpr hsum⟩

/-- Definitional equation for `ProbabilityTheory.binomPoissonPMF`. -/
lemma binomPoissonPMF_def (a : unitInterval) (b : NNReal) (k : ℕ) :
    binomPoissonPMF a b k =
      ⟨fun n ↦ ENNReal.ofReal (mmInfBinomPoissonConv k (a : ℝ) (b : ℝ) n),
        (binomPoissonPMF a b k).property⟩ :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.binomPoissonPMF` at $n \in \mathbb{N}$. -/
@[simp, grind =]
lemma binomPoissonPMF_apply (a : unitInterval) (b : NNReal) (k n : ℕ) :
    binomPoissonPMF a b k n = ENNReal.ofReal (mmInfBinomPoissonConv k (a : ℝ) (b : ℝ) n) :=
  rfl

/-- The countable-state Markov transition kernel on $\mathbb{N}$ whose row at $k$ is the
Binomial–Poisson convolution `ProbabilityTheory.binomPoissonPMF a b k`. -/
@[expose]
noncomputable def binomPoissonKernel (a : unitInterval) (b : NNReal) : Kernel ℕ ℕ :=
  Kernel.ofPMF (binomPoissonPMF a b)

/-- Definitional equation for `ProbabilityTheory.binomPoissonKernel`. -/
lemma binomPoissonKernel_def (a : unitInterval) (b : NNReal) :
    binomPoissonKernel a b = Kernel.ofPMF (binomPoissonPMF a b) :=
  rfl

/-- Row measure of `ProbabilityTheory.binomPoissonKernel` at initial state $k \in \mathbb{N}$. -/
lemma binomPoissonKernel_apply (a : unitInterval) (b : NNReal) (k : ℕ) :
    binomPoissonKernel a b k = (binomPoissonPMF a b k).toMeasure := by
  rw [binomPoissonKernel_def, Kernel.ofPMF_apply]

/-- `ProbabilityTheory.binomPoissonKernel` is a Markov transition kernel on $\mathbb{N}$. -/
instance instIsMarkovKernelBinomPoissonKernel (a : unitInterval) (b : NNReal) :
    IsMarkovKernel (binomPoissonKernel a b) := by
  rw [binomPoissonKernel_def]
  infer_instance

/-- Singleton extended-real mass of `ProbabilityTheory.binomPoissonKernel` at $(k, \{n\})$. -/
@[simp, grind =]
lemma binomPoissonKernel_apply_singleton (a : unitInterval) (b : NNReal) (k n : ℕ) :
    binomPoissonKernel a b k {n} = ENNReal.ofReal (mmInfBinomPoissonConv k (a : ℝ) (b : ℝ) n) := by
  rw [binomPoissonKernel_def, Kernel.ofPMF_apply_singleton, binomPoissonPMF_apply]

/-- Singleton real-mass evaluation of `ProbabilityTheory.binomPoissonKernel`, recovering
`ProbabilityTheory.mmInfBinomPoissonConv`. -/
@[simp, grind =]
theorem binomPoissonKernel_real_singleton (a : unitInterval) (b : NNReal) (k n : ℕ) :
    (binomPoissonKernel a b k).real {n} = mmInfBinomPoissonConv k (a : ℝ) (b : ℝ) n := by
  rw [measureReal_def, binomPoissonKernel_apply_singleton,
    ENNReal.toReal_ofReal
      (mmInfBinomPoissonConv_nonneg k (unitInterval.nonneg a) (unitInterval.le_one a) (b : ℝ) n)]

/-- Reversibility (detailed balance) of `ProbabilityTheory.binomPoissonKernel` with arrival mean
$c(1 - a)$ with respect to `ProbabilityTheory.poissonMeasure c`. -/
theorem isReversible_binomPoissonKernel (a : unitInterval) (c : NNReal) :
    (binomPoissonKernel a (c * ⟨1 - (a : ℝ), unitInterval.one_sub_nonneg a⟩)).IsReversible
      (poissonMeasure c) := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  rw [poissonMeasure_singleton, poissonMeasure_singleton, binomPoissonKernel_apply_singleton,
    binomPoissonKernel_apply_singleton]
  have hpx : exp (-(c : ℝ)) * (c : ℝ) ^ x / (x.factorial : ℝ) = mmInfPoissonPMF (c : ℝ) x := by
    rw [mmInfPoissonPMF_coe_nnreal, poissonMeasure_real_singleton]
  have hpy : exp (-(c : ℝ)) * (c : ℝ) ^ y / (y.factorial : ℝ) = mmInfPoissonPMF (c : ℝ) y := by
    rw [mmInfPoissonPMF_coe_nnreal, poissonMeasure_real_singleton]
  rw [hpx, hpy, ← ENNReal.ofReal_mul (mmInfPoissonPMF_nonneg (c : ℝ) x),
    ← ENNReal.ofReal_mul (mmInfPoissonPMF_nonneg (c : ℝ) y)]
  congr 1
  have hcoe : ((c * ⟨1 - (a : ℝ), unitInterval.one_sub_nonneg a⟩ : NNReal) : ℝ) =
      (c : ℝ) * (1 - (a : ℝ)) :=
    NNReal.coe_mul c ⟨1 - (a : ℝ), unitInterval.one_sub_nonneg a⟩
  rw [hcoe, mul_comm (mmInfPoissonPMF (c : ℝ) x), mul_comm (mmInfPoissonPMF (c : ℝ) y)]
  exact mmInfBinomPoissonConv_reversible (unitInterval.le_one a) c.coe_nonneg y x

/-- Stationarity (invariance) of `ProbabilityTheory.poissonMeasure c` under
`ProbabilityTheory.binomPoissonKernel` with arrival mean $c(1 - a)$. -/
theorem invariant_binomPoissonKernel (a : unitInterval) (c : NNReal) :
    (binomPoissonKernel a (c * ⟨1 - (a : ℝ), unitInterval.one_sub_nonneg a⟩)).Invariant
      (poissonMeasure c) :=
  (isReversible_binomPoissonKernel a c).invariant

end MarkovKernelBridge

end ProbabilityTheory
