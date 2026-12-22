/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Recurrence
public import Mathlib.Analysis.Normed.Group.Basic

import PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Convergence

/-!
# Two-Parameter Parareal Error Recurrences and Predictor–Corrector Bounds

This module develops the discrete comparison theory and closed-form binomial error bounds for
two-parameter parareal and surrogate-accelerated predictor–corrector recurrences, factored onto
`Parareal.pararealRecurrence`, `Parareal.pararealHomog`, and `Parareal.pararealInhomog`:
1. **Exact reference recurrence and binomial bounds (`pararealRecurrenceExact`,
   `pararealHomogBound`, `pararealRecurrenceBound`)**: recursive reference sequence
   $E_{k, i}$ with $E_{k, 0} = 0$, $E_{0, i+1} = B E_{0, i} + \gamma$, and
   $E_{k+1, i+1} = B E_{k+1, i} + A E_{k, i} + \Lambda$, closed-form homogeneous and inhomogeneous
   binomial sums over `Finset.range (i - k)` (vanishing automatically on the subdiagonal $i \le k$),
   closed-interval `Finset.Icc 0 (i - k - 1)` representation when $k + 1 \le i$, and unconditional
   algebraic equality `pararealRecurrenceExact A B γ Λ k i = pararealRecurrenceBound A B γ Λ k i`
   for all $A, B, \gamma, \Lambda \in \mathbb{R}$ and $k, i \in \mathbb{N}$.
2. **Double-index comparison principles (`pararealRecurrence_le_on`, `pararealRecurrence_le`,
   `pararealRecurrence_le_of_nonneg_init`, `pararealRecurrence_le_homogeneous`)**: finite-horizon
   and global comparison theorems under $A \ge 0$ and $B \ge 0$, relaxation of the initial sweep
   growth factor $\beta_0 \le B$ for non-negative initial sweeps, homogeneous ($\Lambda = 0$)
   bounds, and subdiagonal vanishing $E_{k, i} \le 0$ ($E_{k, i} = 0$ when $E_{k, i} \ge 0$) for
   $i \le k$.
3. **Hockey-stick identity, power envelopes, and monotonicity (`sum_range_choose_add_eq`,
   `pararealHomogBound_le_choose_mul_max_pow`)**: upper-index hockey-stick summation
   $\sum_{l=0}^{m-1} \binom{l+k}{l} = \binom{m+k}{k+1}$, exact evaluation at $B = 1$,
   superlinear factor-$\binom{i}{k+1}$ envelope bound with $\max(1, B)^{i - k - 1}$, and
   non-negativity and monotonicity in all parameters $A, B, \gamma, \Lambda$ and in the slice
   index $i$.
4. **Seminormed predictor–corrector parareal error bounds
   (`norm_sub_seqTraj_pararealPredictor_le`, `norm_sub_seqTraj_pararealIter_le`)**: finite-horizon
   error estimates on arbitrary seminormed abelian groups for surrogate-corrected parareal
   iterations with defect $\eta \|U^{k+1}_i - U^k_i\| + \Lambda$, homogeneous and power-envelope
   specializations, and classical `pararealIter` error bounds.
5. **Sign-sharpness counterexamples (`exists_gt_pararealRecurrenceBound_of_neg_left`,
   `exists_gt_pararealRecurrenceBound_of_neg_right`)**: explicit counterexample sequences showing
   failure of the comparison principle whenever $A < 0$ or $B < 0$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `NumericalAnalysis.pararealRecurrenceExact`: recursive two-parameter parareal reference sequence.
- `NumericalAnalysis.pararealHomogBound`: closed-form homogeneous parareal binomial bound.
- `NumericalAnalysis.pararealRecurrenceBound`: closed-form inhomogeneous parareal binomial bound.

## Main results

- `NumericalAnalysis.pararealHomogBound_eq_Icc`,
  `NumericalAnalysis.pararealRecurrenceBound_eq_add_sum_homog`,
  `NumericalAnalysis.pararealRecurrenceExact_eq_bound`: closed-interval summation rewriting for
  $k + 1 \le i$, additive superposition over inhomogeneous sweeps, and unconditional equality
  between the recursive reference sequence and the closed-form binomial formula.
- `NumericalAnalysis.pararealRecurrence_le_on`, `NumericalAnalysis.pararealRecurrence_le`,
  `NumericalAnalysis.pararealRecurrence_le_on_of_nonneg_init`,
  `NumericalAnalysis.pararealRecurrence_le_of_nonneg_init`,
  `NumericalAnalysis.pararealRecurrence_le_on_homogeneous`,
  `NumericalAnalysis.pararealRecurrence_le_homogeneous`,
  `NumericalAnalysis.pararealRecurrence_le_zero_of_le`,
  `NumericalAnalysis.pararealRecurrence_eq_zero_of_le`: double-index comparison theorems and
  subdiagonal vanishing.
- `NumericalAnalysis.sum_range_choose_add_eq`, `NumericalAnalysis.pararealHomogBound_one_right`,
  `NumericalAnalysis.pararealHomogBound_le_choose_mul_max_pow`,
  `NumericalAnalysis.pararealHomogBound_nonneg`,
  `NumericalAnalysis.pararealRecurrenceBound_nonneg`,
  `NumericalAnalysis.pararealHomogBound_mono_params`,
  `NumericalAnalysis.pararealRecurrenceBound_mono_params`,
  `NumericalAnalysis.pararealHomogBound_mono_right`,
  `NumericalAnalysis.pararealRecurrenceBound_mono_right`: hockey-stick identity, power-envelope
  bound, non-negativity, and parameter and slice monotonicity.
- `NumericalAnalysis.norm_sub_seqTraj_pararealPredictor_le`,
  `NumericalAnalysis.norm_sub_seqTraj_pararealPredictor_le_homog`,
  `NumericalAnalysis.norm_sub_seqTraj_pararealPredictor_le_choose_mul_max_pow`,
  `NumericalAnalysis.norm_sub_seqTraj_pararealIter_le`: seminormed error bounds for surrogate
  predictor–corrector and classical parareal iterations.
- `NumericalAnalysis.exists_gt_pararealRecurrenceBound_of_neg_left`,
  `NumericalAnalysis.exists_gt_pararealRecurrenceBound_of_neg_right`: sign-sharpness
  counterexamples for $A < 0$ and $B < 0$.

## References

- J.-L. Lions, Y. Maday, and G. Turinici, *Résolution d'EDP par un schéma en temps «pararéel»*,
  C. R. Acad. Sci. Paris Sér. I Math. **332** (2001), no. 7, 661–668.
- M. J. Gander and S. Vandewalle, *Analysis of the parareal time-parallel time-integration
  method*, SIAM J. Sci. Comput. **29** (2007), no. 2, 556–578.
- M. J. Gander and E. Hairer, *Nonlinear convergence analysis for the parareal algorithm*, in
  *Domain Decomposition Methods in Science and Engineering XVII*, Lect. Notes Comput. Sci. Eng.
  **60**, Springer, Berlin, 2008, 45–56.
* Guglielmo Gattiglio, Lyudmila Grigoryeva, Massimiliano Tamborrino, *Nearest Neighbors
  GParareal: Improving Scalability of Gaussian Processes for Parallel-in-Time Solvers*,
  arXiv:2405.12182 (2025) (source licensed under CC BY 4.0).

## Tags

parareal, time integration, predictor-corrector, two-parameter recurrence, binomial bound
-/

public section

namespace NumericalAnalysis

section ExactRecurrenceAndBounds

/-- Exact two-parameter parareal reference sequence $\mathcal{E}_{A, B, \gamma, \Lambda}(k, i)$ on
$\mathbb{N} \times \mathbb{N}$, factored onto `NumericalAnalysis.Parareal.pararealRecurrence`. -/
@[expose] def pararealRecurrenceExact (A B γ Λ : ℝ) (k i : ℕ) : ℝ :=
  Parareal.pararealRecurrence A B γ Λ i k

/-- Equational unfolding of `pararealRecurrenceExact` at outer sweep $k$ and slice index $i$. -/
lemma pararealRecurrenceExact_def (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceExact A B γ Λ k i =
      match k, i with
      | _, 0 => 0
      | 0, m + 1 => B * pararealRecurrenceExact A B γ Λ 0 m + γ
      | m + 1, n + 1 =>
          B * pararealRecurrenceExact A B γ Λ (m + 1) n +
            A * pararealRecurrenceExact A B γ Λ m n + Λ := by
  cases k <;> cases i <;>
    simp only [pararealRecurrenceExact, Parareal.pararealRecurrence_zero_left,
      Parareal.pararealRecurrence_succ_zero, Parareal.pararealRecurrence_succ_succ] <;> ring

/-- Initial-slice boundary condition $\mathcal{E}_{A, B, \gamma, \Lambda}(k, 0) = 0$. -/
@[simp, grind =]
lemma pararealRecurrenceExact_zero_right (A B γ Λ : ℝ) (k : ℕ) :
    pararealRecurrenceExact A B γ Λ k 0 = 0 := rfl

/-- Initial-sweep recurrence
$\mathcal{E}_{A, B, \gamma, \Lambda}(0, i + 1) =
B \mathcal{E}_{A, B, \gamma, \Lambda}(0, i) + \gamma$. -/
@[simp, grind =]
lemma pararealRecurrenceExact_zero_left_succ (A B γ Λ : ℝ) (i : ℕ) :
    pararealRecurrenceExact A B γ Λ 0 (i + 1) =
      B * pararealRecurrenceExact A B γ Λ 0 i + γ := by
  simp only [pararealRecurrenceExact, Parareal.pararealRecurrence_succ_zero]; ring

/-- Two-parameter step recurrence
$\mathcal{E}(k + 1, i + 1) = B \mathcal{E}(k + 1, i) + A \mathcal{E}(k, i) + \Lambda$. -/
@[simp, grind =]
lemma pararealRecurrenceExact_succ_succ (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceExact A B γ Λ (k + 1) (i + 1) =
      B * pararealRecurrenceExact A B γ Λ (k + 1) i +
        A * pararealRecurrenceExact A B γ Λ k i + Λ := by
  simp only [pararealRecurrenceExact, Parareal.pararealRecurrence_succ_succ]; ring

/-- Closed-form homogeneous parareal binomial bound
$\mathcal{H}_{A, B, \gamma}(k, i) = \gamma A^k \sum_{l=0}^{i-k-1} \binom{l + k}{l} B^l$, indexed
over `Finset.range (i - k)` so that $\mathcal{H}_{A, B, \gamma}(k, i) = 0$ whenever $i \le k$. -/
@[expose] def pararealHomogBound (A B γ : ℝ) (k i : ℕ) : ℝ :=
  Parareal.pararealHomog A B γ k i

/-- Definitional unfolding of `pararealHomogBound`. -/
lemma pararealHomogBound_def (A B γ : ℝ) (k i : ℕ) :
    pararealHomogBound A B γ k i =
      γ * A ^ k * ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B ^ l := rfl

/-- At slice $i = 0$, `pararealHomogBound` vanishes for every sweep $k \in \mathbb{N}$. -/
@[simp, grind =]
lemma pararealHomogBound_zero_right (A B γ : ℝ) (k : ℕ) :
    pararealHomogBound A B γ k 0 = 0 :=
  Parareal.pararealHomog_zero_right A B γ k

/-- On the subdiagonal $i \le k$, `pararealHomogBound` vanishes identically. -/
@[grind =]
lemma pararealHomogBound_of_le (A B γ : ℝ) {k i : ℕ} (hik : i ≤ k) :
    pararealHomogBound A B γ k i = 0 :=
  Parareal.pararealHomog_of_le A B γ hik

/-- At sweep $k = 0$, `pararealHomogBound` reduces to the geometric sum
$\gamma \sum_{l=0}^{i-1} B^l$. -/
lemma pararealHomogBound_zero_left (A B γ : ℝ) (i : ℕ) :
    pararealHomogBound A B γ 0 i = γ * ∑ l ∈ Finset.range i, B ^ l :=
  Parareal.pararealHomog_zero_left A B γ i

/-- Initial-sweep recurrence
$\mathcal{H}_{A, B, \gamma}(0, i + 1) = B \mathcal{H}_{A, B, \gamma}(0, i) + \gamma$. -/
@[simp, grind =]
lemma pararealHomogBound_zero_left_succ (A B γ : ℝ) (i : ℕ) :
    pararealHomogBound A B γ 0 (i + 1) = B * pararealHomogBound A B γ 0 i + γ :=
  Parareal.pararealHomog_zero_left_succ A B γ i

/-- Homogeneous two-parameter step identity
$\mathcal{H}_{A, B, \gamma}(k + 1, i + 1) =
B \mathcal{H}_{A, B, \gamma}(k + 1, i) + A \mathcal{H}_{A, B, \gamma}(k, i)$. -/
@[simp, grind =]
lemma pararealHomogBound_succ_succ (A B γ : ℝ) (k i : ℕ) :
    pararealHomogBound A B γ (k + 1) (i + 1) =
      B * pararealHomogBound A B γ (k + 1) i + A * pararealHomogBound A B γ k i :=
  Parareal.pararealHomog_succ_succ A B γ k i

/-- When $\gamma = 0$, `pararealHomogBound` vanishes for all $A, B \in \mathbb{R}$ and
$k, i \in \mathbb{N}$. -/
lemma pararealHomogBound_zero_gamma (A B : ℝ) (k i : ℕ) :
    pararealHomogBound A B 0 k i = 0 := by
  rw [pararealHomogBound_def, zero_mul, zero_mul]

/-- Closed-interval summation form of `pararealHomogBound`: whenever $k + 1 \le i$, the range
`Finset.range (i - k)` coincides with `Finset.Icc 0 (i - k - 1)`. -/
theorem pararealHomogBound_eq_Icc (A B γ : ℝ) {k i : ℕ} (hki : k + 1 ≤ i) :
    pararealHomogBound A B γ k i =
      γ * A ^ k * ∑ l ∈ Finset.Icc 0 (i - k - 1), ((l + k).choose l : ℝ) * B ^ l := by
  rw [pararealHomogBound_def]
  congr 1
  have hset : Finset.range (i - k) = Finset.Icc 0 (i - k - 1) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_Icc, zero_le, true_and]
    omega
  rw [hset]

/-- Full inhomogeneous parareal binomial recurrence bound
$\mathcal{B}_{A, B, \gamma, \Lambda}(k, i) = \mathcal{H}_{A, B, \gamma}(k, i) +
\Lambda \sum_{j=0}^{k-1} A^j \sum_{l=0}^{i-j-1} \binom{l + j}{l} B^l$. -/
@[expose] def pararealRecurrenceBound (A B γ Λ : ℝ) (k i : ℕ) : ℝ :=
  Parareal.pararealInhomog A B γ Λ k i

/-- Definitional unfolding of `pararealRecurrenceBound`. -/
lemma pararealRecurrenceBound_def (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceBound A B γ Λ k i =
      pararealHomogBound A B γ k i +
        Λ * ∑ j ∈ Finset.range k,
          A ^ j * ∑ l ∈ Finset.range (i - j), ((l + j).choose l : ℝ) * B ^ l := rfl

/-- Superposition representation expressing `pararealRecurrenceBound` as `pararealHomogBound` plus
the sum of homogeneous kernels with initial forcing $\Lambda$ across sweeps $0 \le j < k$. -/
lemma pararealRecurrenceBound_eq_add_sum_homog (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceBound A B γ Λ k i =
      pararealHomogBound A B γ k i + ∑ j ∈ Finset.range k, pararealHomogBound A B Λ j i :=
  Parareal.pararealInhomog_eq_add_sum_homog A B γ Λ k i

/-- Homogeneous specialization ($\Lambda = 0$) of `pararealRecurrenceBound`. -/
@[simp, grind =]
lemma pararealRecurrenceBound_zero_inhomog (A B γ : ℝ) (k i : ℕ) :
    pararealRecurrenceBound A B γ 0 k i = pararealHomogBound A B γ k i := by
  rw [pararealRecurrenceBound_def, zero_mul, add_zero]

/-- At slice $i = 0$, `pararealRecurrenceBound` vanishes for every sweep $k \in \mathbb{N}$. -/
@[simp, grind =]
lemma pararealRecurrenceBound_zero_right (A B γ Λ : ℝ) (k : ℕ) :
    pararealRecurrenceBound A B γ Λ k 0 = 0 :=
  Parareal.pararealInhomog_zero_right A B γ Λ k

/-- At sweep $k = 0$, `pararealRecurrenceBound` coincides with `pararealHomogBound`. -/
lemma pararealRecurrenceBound_zero_left (A B γ Λ : ℝ) (i : ℕ) :
    pararealRecurrenceBound A B γ Λ 0 i = pararealHomogBound A B γ 0 i :=
  Parareal.pararealInhomog_zero_left A B γ Λ i

/-- Initial-sweep recurrence
$\mathcal{B}_{A, B, \gamma, \Lambda}(0, i + 1) =
B \mathcal{B}_{A, B, \gamma, \Lambda}(0, i) + \gamma$. -/
@[simp, grind =]
lemma pararealRecurrenceBound_zero_left_succ (A B γ Λ : ℝ) (i : ℕ) :
    pararealRecurrenceBound A B γ Λ 0 (i + 1) =
      B * pararealRecurrenceBound A B γ Λ 0 i + γ :=
  Parareal.pararealInhomog_zero_left_succ A B γ Λ i

/-- Full two-parameter step identity
$\mathcal{B}(k + 1, i + 1) = B \mathcal{B}(k + 1, i) + A \mathcal{B}(k, i) + \Lambda$. -/
@[simp, grind =]
lemma pararealRecurrenceBound_succ_succ (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceBound A B γ Λ (k + 1) (i + 1) =
      B * pararealRecurrenceBound A B γ Λ (k + 1) i +
        A * pararealRecurrenceBound A B γ Λ k i + Λ :=
  Parareal.pararealInhomog_succ_succ A B γ Λ k i

/-- Homogeneous subdiagonal vanishing of `pararealRecurrenceBound`: when $\Lambda = 0$ and
$i \le k$, $\mathcal{B}_{A, B, \gamma, 0}(k, i) = 0$. -/
@[grind =]
lemma pararealRecurrenceBound_of_le (A B γ : ℝ) {k i : ℕ} (hik : i ≤ k) :
    pararealRecurrenceBound A B γ 0 k i = 0 := by
  rw [pararealRecurrenceBound_zero_inhomog, pararealHomogBound_of_le A B γ hik]

/-- Exact closed-form representation of the two-parameter parareal recurrence: for all parameters
$A, B, \gamma, \Lambda \in \mathbb{R}$ and all indices $k, i \in \mathbb{N}$ (with zero sign
restrictions), `pararealRecurrenceExact` equals `pararealRecurrenceBound`. -/
theorem pararealRecurrenceExact_eq_bound (A B γ Λ : ℝ) (k i : ℕ) :
    pararealRecurrenceExact A B γ Λ k i = pararealRecurrenceBound A B γ Λ k i :=
  Parareal.pararealRecurrence_eq_pararealInhomog A B γ Λ i k

/-- Homogeneous specialization ($\Lambda = 0$) of `pararealRecurrenceExact`: for all
$A, B, \gamma \in \mathbb{R}$ and $k, i \in \mathbb{N}$,
$\mathcal{E}_{A, B, \gamma, 0}(k, i) = \mathcal{H}_{A, B, \gamma}(k, i)$. -/
lemma pararealRecurrenceExact_zero_inhomog (A B γ : ℝ) (k i : ℕ) :
    pararealRecurrenceExact A B γ 0 k i = pararealHomogBound A B γ k i := by
  rw [pararealRecurrenceExact_eq_bound, pararealRecurrenceBound_zero_inhomog]

/-- When $\Lambda = 0$ and $i \le k$, `pararealRecurrenceExact` vanishes identically. -/
lemma pararealRecurrenceExact_of_le (A B γ : ℝ) {k i : ℕ} (hik : i ≤ k) :
    pararealRecurrenceExact A B γ 0 k i = 0 := by
  rw [pararealRecurrenceExact_zero_inhomog, pararealHomogBound_of_le A B γ hik]

end ExactRecurrenceAndBounds

section DoubleIndexComparison

/-- Finite-horizon double-index comparison theorem: if $A \ge 0$, $B \ge 0$, $E_{k, 0} \le 0$ for
$k \le K$, $E_{0, i+1} \le B E_{0, i} + \gamma$ for $i < N$, and
$E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i} + \Lambda$ for $k < K$ and $i < N$, then
$E_{k, i} \le \mathcal{B}_{A, B, \gamma, \Lambda}(k, i)$ for all $k \le K$ and $i \le N$. -/
theorem pararealRecurrence_le_on {E : ℕ → ℕ → ℝ} {A B γ Λ : ℝ} {K N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k ≤ K, E k 0 ≤ 0)
    (hinit : ∀ i < N, E 0 (i + 1) ≤ B * E 0 i + γ)
    (hstep : ∀ k < K, ∀ i < N, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ N) :
    E k i ≤ pararealRecurrenceBound A B γ Λ k i :=
  (Parareal.le_pararealRecurrence_of_le_of_lt hA hB h0 hinit hstep hk hi).trans_eq
    (Parareal.pararealRecurrence_eq_pararealInhomog A B γ Λ i k)

/-- Global double-index comparison theorem: if $A \ge 0$, $B \ge 0$, $E_{k, 0} \le 0$ for all $k$,
$E_{0, i+1} \le B E_{0, i} + \gamma$ for all $i$, and
$E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i} + \Lambda$ for all $k, i \in \mathbb{N}$, then
$E_{k, i} \le \mathcal{B}_{A, B, \gamma, \Lambda}(k, i)$ for all $k, i \in \mathbb{N}$. -/
theorem pararealRecurrence_le {E : ℕ → ℕ → ℝ} {A B γ Λ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hinit : ∀ i, E 0 (i + 1) ≤ B * E 0 i + γ)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ)
    (k i : ℕ) :
    E k i ≤ pararealRecurrenceBound A B γ Λ k i :=
  pararealRecurrence_le_on hA hB (fun m _ ↦ h0 m) (fun m _ ↦ hinit m)
    (fun m _ n _ ↦ hstep m n) le_rfl le_rfl

/-- Finite-horizon comparison theorem with relaxed initial growth factor $\beta_0 \le B$: when
$E_{0, i} \ge 0$ and $E_{0, i+1} \le \beta_0 E_{0, i} + \gamma$ for $i < N$, the bound
$E_{k, i} \le \mathcal{B}_{A, B, \gamma, \Lambda}(k, i)$ holds for all $k \le K$ and $i \le N$. -/
theorem pararealRecurrence_le_on_of_nonneg_init {E : ℕ → ℕ → ℝ} {A B β₀ γ Λ : ℝ} {K N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ₀ : β₀ ≤ B)
    (hE0_nonneg : ∀ i < N, 0 ≤ E 0 i)
    (h0 : ∀ k ≤ K, E k 0 ≤ 0)
    (hinit : ∀ i < N, E 0 (i + 1) ≤ β₀ * E 0 i + γ)
    (hstep : ∀ k < K, ∀ i < N, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ N) :
    E k i ≤ pararealRecurrenceBound A B γ Λ k i :=
  (Parareal.le_pararealRecurrence_of_nonneg_init hA hB hβ₀ hE0_nonneg h0 hinit hstep
    hk hi).trans_eq (Parareal.pararealRecurrence_eq_pararealInhomog A B γ Λ i k)

/-- Global comparison theorem with relaxed initial growth factor $\beta_0 \le B$: when
$E_{0, i} \ge 0$ and $E_{0, i+1} \le \beta_0 E_{0, i} + \gamma$ for all $i \in \mathbb{N}$, one has
$E_{k, i} \le \mathcal{B}_{A, B, \gamma, \Lambda}(k, i)$ for all $k, i \in \mathbb{N}$. -/
theorem pararealRecurrence_le_of_nonneg_init {E : ℕ → ℕ → ℝ} {A B β₀ γ Λ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ₀ : β₀ ≤ B)
    (hE0_nonneg : ∀ i, 0 ≤ E 0 i)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hinit : ∀ i, E 0 (i + 1) ≤ β₀ * E 0 i + γ)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ)
    (k i : ℕ) :
    E k i ≤ pararealRecurrenceBound A B γ Λ k i :=
  pararealRecurrence_le_on_of_nonneg_init hA hB hβ₀ (fun m _ ↦ hE0_nonneg m)
    (fun m _ ↦ h0 m) (fun m _ ↦ hinit m) (fun m _ n _ ↦ hstep m n) le_rfl le_rfl

/-- Finite-horizon homogeneous ($\Lambda = 0$) comparison theorem bounding $E_{k, i}$ by
`pararealHomogBound A B γ k i` for $k \le K$ and $i \le N$. -/
theorem pararealRecurrence_le_on_homogeneous {E : ℕ → ℕ → ℝ} {A B γ : ℝ} {K N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k ≤ K, E k 0 ≤ 0)
    (hinit : ∀ i < N, E 0 (i + 1) ≤ B * E 0 i + γ)
    (hstep : ∀ k < K, ∀ i < N, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ N) :
    E k i ≤ pararealHomogBound A B γ k i := by
  have h := pararealRecurrence_le_on (Λ := 0) hA hB h0 hinit
    (fun m hm n hn ↦ by simpa only [add_zero] using hstep m hm n hn) hk hi
  rwa [pararealRecurrenceBound_zero_inhomog] at h

/-- Global homogeneous ($\Lambda = 0$) comparison theorem bounding $E_{k, i}$ by
`pararealHomogBound A B γ k i` for all $k, i \in \mathbb{N}$. -/
theorem pararealRecurrence_le_homogeneous {E : ℕ → ℕ → ℝ} {A B γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hinit : ∀ i, E 0 (i + 1) ≤ B * E 0 i + γ)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i)
    (k i : ℕ) :
    E k i ≤ pararealHomogBound A B γ k i :=
  pararealRecurrence_le_on_homogeneous hA hB (fun m _ ↦ h0 m) (fun m _ ↦ hinit m)
    (fun m _ n _ ↦ hstep m n) le_rfl le_rfl

/-- Subdiagonal non-positivity for homogeneous two-parameter error recurrences: if $A \ge 0$,
$B \ge 0$, $E_{k, 0} \le 0$ for all $k$, and
$E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i}$ for all $k, i \in \mathbb{N}$, then $E_{k, i} \le 0$
whenever $i \le k$ (completely independent of the initial sweep $E_{0, i+1}$). -/
theorem pararealRecurrence_le_zero_of_le {E : ℕ → ℕ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i)
    {k i : ℕ} (hik : i ≤ k) :
    E k i ≤ 0 :=
  Parareal.le_zero_of_parareal_step_le hA hB h0 hstep hik

/-- Subdiagonal exact vanishing for non-negative homogeneous error recurrences: if $A \ge 0$,
$B \ge 0$, $E_{k, 0} \le 0$ for all $k$, $E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i}$ for all
$k, i \in \mathbb{N}$, $i \le k$, and $0 \le E_{k, i}$, then $E_{k, i} = 0$. -/
theorem pararealRecurrence_eq_zero_of_le {E : ℕ → ℕ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i)
    {k i : ℕ} (hik : i ≤ k) (hnonneg : 0 ≤ E k i) :
    E k i = 0 :=
  le_antisymm (pararealRecurrence_le_zero_of_le hA hB h0 hstep hik) hnonneg

end DoubleIndexComparison

section HockeyStickAndEnvelopeBounds

/-- Hockey-stick binomial summation identity over `Finset.range m`: for all $m, k \in \mathbb{N}$,
$\sum_{l=0}^{m-1} \binom{l + k}{l} = \binom{m + k}{k + 1}$ in $\mathbb{R}$ (with both sides equal
to $0$ at $m = 0$). -/
theorem sum_range_choose_add_eq (m k : ℕ) :
    ∑ l ∈ Finset.range m, ((l + k).choose l : ℝ) = ((m + k).choose (k + 1) : ℝ) :=
  Parareal.sum_range_choose_add_eq m k

/-- At unit amplification $B = 1$, `pararealHomogBound` simplifies unconditionally to
$\gamma A^k \binom{i}{k + 1}$ for all $A, \gamma \in \mathbb{R}$ and $k, i \in \mathbb{N}$. -/
theorem pararealHomogBound_one_right (A γ : ℝ) (k i : ℕ) :
    pararealHomogBound A 1 γ k i = γ * A ^ k * (i.choose (k + 1) : ℝ) :=
  Parareal.pararealHomog_one_right A γ k i

/-- Power-envelope upper bound on `pararealHomogBound`: whenever $A \ge 0$, $B \ge 0$, and
$\gamma \ge 0$, for all $k, i \in \mathbb{N}$ one has
$\mathcal{H}_{A, B, \gamma}(k, i) \le \gamma A^k \binom{i}{k + 1} \max(1, B)^{i - k - 1}$. -/
theorem pararealHomogBound_le_choose_mul_max_pow {A B γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (k i : ℕ) :
    pararealHomogBound A B γ k i ≤
      γ * A ^ k * (i.choose (k + 1) : ℝ) * (max 1 B) ^ (i - k - 1) :=
  Parareal.pararealHomog_le_choose_mul_max_pow hA hB hγ k i

/-- Non-negativity of `pararealHomogBound` for $A, B, \gamma \ge 0$. -/
theorem pararealHomogBound_nonneg {A B γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (k i : ℕ) :
    0 ≤ pararealHomogBound A B γ k i :=
  Parareal.pararealHomog_nonneg hA hB hγ k i

/-- Non-negativity of `pararealRecurrenceBound` for $A, B, \gamma, \Lambda \ge 0$. -/
theorem pararealRecurrenceBound_nonneg {A B γ Λ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hΛ : 0 ≤ Λ) (k i : ℕ) :
    0 ≤ pararealRecurrenceBound A B γ Λ k i :=
  Parareal.pararealInhomog_nonneg hA hB hγ hΛ k i

/-- Joint parameter monotonicity of `pararealHomogBound` in $(A, B, \gamma)$ on $[0, \infty)^3$. -/
theorem pararealHomogBound_mono_params {A₁ A₂ B₁ B₂ γ₁ γ₂ : ℝ}
    (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂)
    (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (k i : ℕ) :
    pararealHomogBound A₁ B₁ γ₁ k i ≤ pararealHomogBound A₂ B₂ γ₂ k i :=
  Parareal.pararealHomog_mono_params hA₁ hA hB₁ hB hγ₁ hγ k i

/-- Joint parameter monotonicity of `pararealRecurrenceBound` in $(A, B, \gamma, \Lambda)$ on
$[0, \infty)^4$. -/
theorem pararealRecurrenceBound_mono_params {A₁ A₂ B₁ B₂ γ₁ γ₂ Λ₁ Λ₂ : ℝ}
    (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂)
    (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂)
    (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (hΛ₁ : 0 ≤ Λ₁) (hΛ : Λ₁ ≤ Λ₂) (k i : ℕ) :
    pararealRecurrenceBound A₁ B₁ γ₁ Λ₁ k i ≤ pararealRecurrenceBound A₂ B₂ γ₂ Λ₂ k i :=
  Parareal.pararealInhomog_mono_params hA₁ hA hB₁ hB hγ₁ hγ hΛ₁ hΛ k i

/-- Slice-index monotonicity of `pararealHomogBound`: when $A, B, \gamma \ge 0$, the bound
$\mathcal{H}_{A, B, \gamma}(k, i)$ is non-decreasing in $i$. -/
theorem pararealHomogBound_mono_right {A B γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (k : ℕ) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    pararealHomogBound A B γ k i₁ ≤ pararealHomogBound A B γ k i₂ :=
  Parareal.pararealHomog_mono_right hA hB hγ k hi

/-- Slice-index monotonicity of `pararealRecurrenceBound`: when $A, B, \gamma, \Lambda \ge 0$, the
bound $\mathcal{B}_{A, B, \gamma, \Lambda}(k, i)$ is non-decreasing in $i$. -/
theorem pararealRecurrenceBound_mono_right {A B γ Λ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hΛ : 0 ≤ Λ) (k : ℕ) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    pararealRecurrenceBound A B γ Λ k i₁ ≤ pararealRecurrenceBound A B γ Λ k i₂ :=
  Parareal.pararealInhomog_mono_right hA hB hγ hΛ k hi

end HockeyStickAndEnvelopeBounds

section NormedPredictorCorrectorBounds

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma norm_fine_sub_coarse_le {F G : E → E} {β γ : ℝ} {u v : E}
    (hG : ‖G u - G v‖ ≤ β * ‖u - v‖) (hcons : ‖F u - G u‖ ≤ γ) :
    ‖F u - G v‖ ≤ β * ‖u - v‖ + γ := by
  have hsplit : F u - G v = (G u - G v) + (F u - G u) := by abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hG hcons)

/-- **Generic seminormed predictor–corrector parareal error theorem**: let $F, G : E \to E$ be fine
and coarse propagators on a seminormed abelian group $E$, let $U_i := \mathcal{T}_{(F)}(U_0)(i)$ be
the autonomous fine rollout from $U_0 \in E$, and let $U^k_i$ satisfy $U^k_0 = U_0$,
$U^0_{i+1} = G(U^0_i)$ for $i < N$, and
$U^{k+1}_{i+1} = G(U^{k+1}_i) + \widehat{f}_{k, i}(U^{k+1}_i)$ for $i < N$. If $G$ is
$\beta$-Lipschitz, $F - G$ is $\alpha$-Lipschitz, $\|F(U_i) - G(U_i)\| \le \gamma$ for $i < N$,
and the surrogate defect satisfies
$\|(F(U^{k+1}_i) - G(U^{k+1}_i)) - \widehat{f}_{k, i}(U^{k+1}_i)\| \le
\eta \|U^{k+1}_i - U^k_i\| + \Lambda$ for $i < N$ with $\alpha, \beta, \eta \ge 0$, then for every
$k \in \mathbb{N}$ and $i \le N$,
$\|U_i - U^k_i\| \le \mathcal{B}_{\eta, \alpha + \beta + \eta, \gamma, \Lambda}(k, i)$. -/
theorem norm_sub_seqTraj_pararealPredictor_le
    {F G : E → E} {U₀ : E} {UIter : ℕ → ℕ → E} {fHat : ℕ → ℕ → E → E}
    {α β γ η Λ : ℝ} {N : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hG : ∀ u v, ‖G u - G v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ u v, ‖(F u - G u) - (F v - G v)‖ ≤ α * ‖u - v‖)
    (hcons : ∀ i < N, ‖F (seqTraj (fun _ ↦ F) U₀ i) - G (seqTraj (fun _ ↦ F) U₀ i)‖ ≤ γ)
    (hfHat : ∀ k i, i < N →
      ‖(F (UIter (k + 1) i) - G (UIter (k + 1) i)) - fHat k i (UIter (k + 1) i)‖ ≤
        η * ‖UIter (k + 1) i - UIter k i‖ + Λ)
    (hU0 : ∀ k, UIter k 0 = U₀)
    (hUinit : ∀ i < N, UIter 0 (i + 1) = G (UIter 0 i))
    (hUstep : ∀ k i, i < N →
      UIter (k + 1) (i + 1) = G (UIter (k + 1) i) + fHat k i (UIter (k + 1) i))
    (k : ℕ) {i : ℕ} (hi : i ≤ N) :
    ‖seqTraj (fun _ ↦ F) U₀ i - UIter k i‖ ≤
      pararealRecurrenceBound η (α + β + η) γ Λ k i := by
  let U : ℕ → E := seqTraj (fun _ ↦ F) U₀
  let err : ℕ → ℕ → ℝ := fun m n ↦ ‖U n - UIter m n‖
  have hB : 0 ≤ α + β + η := by linarith
  have hβ_le : β ≤ α + β + η := by linarith
  refine pararealRecurrence_le_on_of_nonneg_init (E := err) (K := k) (N := N)
    hη hB hβ_le (fun _ _ ↦ norm_nonneg _) (fun m _ ↦ ?_) (fun m hm ↦ ?_)
    (fun m _ n hn ↦ ?_) le_rfl hi
  · -- Step 1: initial slice `i = 0` matches `U₀`.
    dsimp only [err, U]
    rw [seqTraj_zero, hU0 m, sub_self, norm_zero]
  · -- Step 2: coarse initial sweep `k = 0`.
    dsimp only [err, U]
    rw [seqTraj_succ, hUinit m hm]
    exact norm_fine_sub_coarse_le (hG (U m) (UIter 0 m)) (hcons m hm)
  · -- Step 3: predictor–corrector step `k + 1` via Lipschitz and surrogate defect splitting.
    dsimp only [err, U]
    rw [seqTraj_succ, hUstep m n hn]
    set u := U n
    set v := UIter (m + 1) n
    set w := fHat m n v
    have hsplit : F u - (G v + w) =
        (G u - G v) + ((F u - G u) - (F v - G v)) + ((F v - G v) - w) := by
      abel
    rw [hsplit]
    have htri1 := norm_add_le ((G u - G v) + ((F u - G u) - (F v - G v))) ((F v - G v) - w)
    have htri2 := norm_add_le (G u - G v) ((F u - G u) - (F v - G v))
    have hdiff : v - UIter m n = (u - UIter m n) - (u - v) := by abel
    have hinc : ‖v - UIter m n‖ ≤ ‖u - UIter m n‖ + ‖u - v‖ := by
      rw [hdiff]
      exact norm_sub_le (u - UIter m n) (u - v)
    have hη_mul : η * ‖v - UIter m n‖ ≤ η * (‖u - UIter m n‖ + ‖u - v‖) :=
      mul_le_mul_of_nonneg_left hinc hη
    linarith [hG u v, hFG u v, hfHat m n hn]

/-- Homogeneous ($\Lambda = 0$) surrogate predictor–corrector error corollary: when the surrogate
defect satisfies $\|(F(U^{k+1}_i) - G(U^{k+1}_i)) - \widehat{f}_{k, i}(U^{k+1}_i)\| \le
\eta \|U^{k+1}_i - U^k_i\|$ for $i < N$, one has
$\|U_i - U^k_i\| \le \mathcal{H}_{\eta, \alpha + \beta + \eta, \gamma}(k, i)$ for all $k$ and
$i \le N$. -/
theorem norm_sub_seqTraj_pararealPredictor_le_homog
    {F G : E → E} {U₀ : E} {UIter : ℕ → ℕ → E} {fHat : ℕ → ℕ → E → E}
    {α β γ η : ℝ} {N : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hG : ∀ u v, ‖G u - G v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ u v, ‖(F u - G u) - (F v - G v)‖ ≤ α * ‖u - v‖)
    (hcons : ∀ i < N, ‖F (seqTraj (fun _ ↦ F) U₀ i) - G (seqTraj (fun _ ↦ F) U₀ i)‖ ≤ γ)
    (hfHat : ∀ k i, i < N →
      ‖(F (UIter (k + 1) i) - G (UIter (k + 1) i)) - fHat k i (UIter (k + 1) i)‖ ≤
        η * ‖UIter (k + 1) i - UIter k i‖)
    (hU0 : ∀ k, UIter k 0 = U₀)
    (hUinit : ∀ i < N, UIter 0 (i + 1) = G (UIter 0 i))
    (hUstep : ∀ k i, i < N →
      UIter (k + 1) (i + 1) = G (UIter (k + 1) i) + fHat k i (UIter (k + 1) i))
    (k : ℕ) {i : ℕ} (hi : i ≤ N) :
    ‖seqTraj (fun _ ↦ F) U₀ i - UIter k i‖ ≤
      pararealHomogBound η (α + β + η) γ k i := by
  have h := norm_sub_seqTraj_pararealPredictor_le (Λ := 0) hα hβ hη hG hFG hcons
    (fun m n hn ↦ by simpa only [add_zero] using hfHat m n hn) hU0 hUinit hUstep k hi
  rwa [pararealRecurrenceBound_zero_inhomog] at h

/-- Power-envelope surrogate predictor–corrector error bound: under the homogeneous surrogate
defect hypothesis ($\Lambda = 0$), for every $k \in \mathbb{N}$ and $i \le N$,
$\|U_i - U^k_i\| \le \gamma \eta^k \binom{i}{k + 1} \max(1, \alpha + \beta + \eta)^{i - k - 1}$. -/
theorem norm_sub_seqTraj_pararealPredictor_le_choose_mul_max_pow
    {F G : E → E} {U₀ : E} {UIter : ℕ → ℕ → E} {fHat : ℕ → ℕ → E → E}
    {α β γ η : ℝ} {N : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hG : ∀ u v, ‖G u - G v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ u v, ‖(F u - G u) - (F v - G v)‖ ≤ α * ‖u - v‖)
    (hcons : ∀ i < N, ‖F (seqTraj (fun _ ↦ F) U₀ i) - G (seqTraj (fun _ ↦ F) U₀ i)‖ ≤ γ)
    (hfHat : ∀ k i, i < N →
      ‖(F (UIter (k + 1) i) - G (UIter (k + 1) i)) - fHat k i (UIter (k + 1) i)‖ ≤
        η * ‖UIter (k + 1) i - UIter k i‖)
    (hU0 : ∀ k, UIter k 0 = U₀)
    (hUinit : ∀ i < N, UIter 0 (i + 1) = G (UIter 0 i))
    (hUstep : ∀ k i, i < N →
      UIter (k + 1) (i + 1) = G (UIter (k + 1) i) + fHat k i (UIter (k + 1) i))
    (k : ℕ) {i : ℕ} (hi : i ≤ N) :
    ‖seqTraj (fun _ ↦ F) U₀ i - UIter k i‖ ≤
      γ * η ^ k * (i.choose (k + 1) : ℝ) * (max 1 (α + β + η)) ^ (i - k - 1) := by
  have hhom := norm_sub_seqTraj_pararealPredictor_le_homog hα hβ hη hG hFG hcons hfHat
    hU0 hUinit hUstep k hi
  by_cases hik : i ≤ k
  · rw [pararealHomogBound_of_le _ _ _ hik] at hhom
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hik), Nat.cast_zero, mul_zero, zero_mul]
    exact hhom
  · have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le k) (lt_of_lt_of_le (Nat.lt_of_not_ge hik) hi)
    have hγ : 0 ≤ γ := (norm_nonneg _).trans (hcons 0 hNpos)
    have hB : 0 ≤ α + β + η := by linarith
    exact hhom.trans (pararealHomogBound_le_choose_mul_max_pow hη hB hγ k i)

/-- Classical parareal error bound for `pararealIter` initialized at the coarse trajectory
$\mathcal{T}_{(G)}(U_0)$: if $G$ is $\beta$-Lipschitz, $F - G$ is $\alpha$-Lipschitz, and
$\|F(U_i) - G(U_i)\| \le \gamma$ for $i < N$ with $\alpha, \beta \ge 0$, then for every
$k \in \mathbb{N}$ and $i \le N$,
$\|U_i - y^k(i)\| \le \mathcal{H}_{\alpha, \beta, \gamma}(k, i)$. -/
theorem norm_sub_seqTraj_pararealIter_le
    {F G : E → E} {U₀ : E} {α β γ : ℝ} {N : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hG : ∀ u v, ‖G u - G v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ u v, ‖(F u - G u) - (F v - G v)‖ ≤ α * ‖u - v‖)
    (hcons : ∀ i < N, ‖F (seqTraj (fun _ ↦ F) U₀ i) - G (seqTraj (fun _ ↦ F) U₀ i)‖ ≤ γ)
    (k : ℕ) {i : ℕ} (hi : i ≤ N) :
    ‖seqTraj (fun _ ↦ F) U₀ i -
        pararealIter (fun _ ↦ G) (fun _ ↦ F) U₀ (seqTraj (fun _ ↦ G) U₀) k i‖ ≤
      pararealHomogBound α β γ k i := by
  rw [norm_sub_rev]
  exact Parareal.norm_pararealIter_sub_homog_on_le (fun _ ↦ G) (fun _ ↦ F) U₀ k N Set.univ
    hα hβ (fun _ _ ↦ Set.mem_univ _) (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun _ _ u _ v _ ↦ hG u v) (fun _ _ u _ v _ ↦ hFG u v) hcons le_rfl hi

end NormedPredictorCorrectorBounds

section Sharpness

private def negLeftCounterexample : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _ + 1 => -1
  | k + 1, i + 1 => (-1) * negLeftCounterexample k i

/-- Sharpness of the non-negativity hypothesis $0 \le A$ in `pararealRecurrence_le`: at
$A = -1 < 0$, $B = 0 \ge 0$, $\gamma = 0$, and $\Lambda = 0$, there exists a sequence
$E : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ satisfying $E_{k, 0} = 0$ for all $k$,
$E_{0, i+1} \le B E_{0, i} + \gamma$ for all $i$, and
$E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i} + \Lambda$ for all $k, i$, yet
$E_{1, 2} = 1 > 0 = \mathcal{B}_{-1, 0, 0, 0}(1, 2)$. -/
theorem exists_gt_pararealRecurrenceBound_of_neg_left :
    ∃ (E : ℕ → ℕ → ℝ) (A B γ Λ : ℝ),
      A < 0 ∧ 0 ≤ B ∧
        (∀ k, E k 0 = 0) ∧
        (∀ i, E 0 (i + 1) ≤ B * E 0 i + γ) ∧
        (∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ) ∧
        pararealRecurrenceBound A B γ Λ 1 2 < E 1 2 := by
  refine ⟨negLeftCounterexample, -1, 0, 0, 0, by linarith, le_rfl, fun k ↦ ?_, fun i ↦ ?_,
    fun k i ↦ ?_, ?_⟩
  · cases k <;> rfl
  · change (-1 : ℝ) ≤ 0 * negLeftCounterexample 0 i + 0
    linarith
  · change (-1 : ℝ) * negLeftCounterexample k i ≤
      0 * negLeftCounterexample (k + 1) i + (-1) * negLeftCounterexample k i + 0
    linarith
  · rw [pararealRecurrenceBound_zero_inhomog, pararealHomogBound_zero_gamma]
    change (0 : ℝ) < (-1 : ℝ) * (-1 : ℝ)
    linarith

private def negRightCounterexample : ℕ → ℕ → ℝ
  | 0 => fun
    | 0 => 0
    | i + 1 => (-1 : ℝ) ^ (i + 1)
  | _ + 1 => fun _ ↦ 0

/-- Sharpness of the non-negativity hypothesis $0 \le B$ in `pararealRecurrence_le`: at
$A = 0 \ge 0$, $B = -1 < 0$, $\gamma = 0$, and $\Lambda = 0$, there exists a sequence
$E : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ satisfying $E_{k, 0} = 0$ for all $k$,
$E_{0, i+1} \le B E_{0, i} + \gamma$ for all $i$, and
$E_{k+1, i+1} \le B E_{k+1, i} + A E_{k, i} + \Lambda$ for all $k, i$, yet
$E_{0, 2} = 1 > 0 = \mathcal{B}_{0, -1, 0, 0}(0, 2)$. -/
theorem exists_gt_pararealRecurrenceBound_of_neg_right :
    ∃ (E : ℕ → ℕ → ℝ) (A B γ Λ : ℝ),
      0 ≤ A ∧ B < 0 ∧
        (∀ k, E k 0 = 0) ∧
        (∀ i, E 0 (i + 1) ≤ B * E 0 i + γ) ∧
        (∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ) ∧
        pararealRecurrenceBound A B γ Λ 0 2 < E 0 2 := by
  refine ⟨negRightCounterexample, 0, -1, 0, 0, le_rfl, by linarith, fun k ↦ ?_, fun i ↦ ?_,
    fun k i ↦ ?_, ?_⟩
  · cases k <;> rfl
  · cases i with
    | zero =>
      change (-1 : ℝ) ^ 1 ≤ (-1) * 0 + 0
      linarith
    | succ i =>
      change (-1 : ℝ) ^ (i + 1 + 1) ≤ (-1) * (-1 : ℝ) ^ (i + 1) + 0
      rw [pow_succ']
      linarith
  · change (0 : ℝ) ≤ (-1) * 0 + 0 * negRightCounterexample k i + 0
    linarith
  · rw [pararealRecurrenceBound_zero_inhomog, pararealHomogBound_zero_gamma]
    change (0 : ℝ) < (-1 : ℝ) ^ 2
    linarith

end Sharpness

end NumericalAnalysis
