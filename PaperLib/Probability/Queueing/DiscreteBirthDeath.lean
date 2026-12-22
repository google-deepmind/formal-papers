/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Queueing.SlottedBernoulli

import TauCeti.Probability.Kernel.Invariance

/-!
# State-Dependent Discrete-Time Birth–Death Queues

State-dependent discrete-time birth–death Markov transition weights and `Kernel.ofPMF` transition
kernels on $\mathbb{N}$, unnormalized product step ratios and stationary distributions, the
three-way equivalence between cut-edge balance, pointwise detailed balance, and global balance,
reversibility and uniqueness of the stationary distribution and measure, the two-threshold and
one-threshold geometric specializations with closed-form mean queue lengths, and exact bridges to
the homogeneous slotted Bernoulli single-server queue.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `ProbabilityTheory.discreteBDTransition`, `ProbabilityTheory.discreteBDPMF`,
  `ProbabilityTheory.discreteBDKernel`: state-dependent discrete-time birth–death transition
  weights, row PMFs, and countable-state Markov kernel.
- `ProbabilityTheory.discreteBDRatio`, `ProbabilityTheory.discreteBDWeight`,
  `ProbabilityTheory.discreteBDNormConst`, `ProbabilityTheory.discreteBDStationary`,
  `ProbabilityTheory.discreteBDStationaryPMF`, `ProbabilityTheory.discreteBDStationaryMeasure`:
  step ratio $\gamma_{\alpha, \beta}$, product weight $w_{\alpha, \beta}$, normalization constant
  $Z_{\alpha, \beta}$, normalized stationary law $\pi_{\alpha, \beta}$, and stationary measure
  $\mu_{\alpha, \beta}$.
- `ProbabilityTheory.IsDiscreteBDCutBalanced`: cut-edge detailed balance predicate.
- `ProbabilityTheory.twoThresholdBDStationary`: closed-form subcritical two-threshold stationary
  distribution.

## Main results

- `ProbabilityTheory.discreteBDTransition_eq_zero_of_dist_gt_one`,
  `ProbabilityTheory.hasSum_discreteBDTransition`: nearest-neighbor support and unit row-sum
  properties of `discreteBDTransition`.
- `ProbabilityTheory.isDiscreteBDCutBalanced_iff_detailed_balance`,
  `ProbabilityTheory.isDiscreteBDCutBalanced_iff_global_balance`: three-way equivalence between
  cut-edge balance, full pairwise detailed balance, and global balance.
- `ProbabilityTheory.isDiscreteBDCutBalanced_discreteBDStationary`,
  `ProbabilityTheory.isReversible_discreteBDKernel`,
  `ProbabilityTheory.invariant_discreteBDKernel`,
  `ProbabilityTheory.eq_discreteBDStationary_of_global_balance`,
  `ProbabilityTheory.eq_discreteBDStationaryMeasure_of_invariant`: cut-edge balance, reversibility,
  stationarity, and uniqueness of the product stationary distribution and probability measure.
- `ProbabilityTheory.tsum_twoThresholdBDStationary_mean`,
  `ProbabilityTheory.discreteBDStationary_eq_twoThresholdBDStationary`,
  `ProbabilityTheory.integral_discreteBDStationaryMeasure_mean_of_two_threshold`,
  `ProbabilityTheory.discreteBDStationary_const`: two-threshold and one-threshold geometric laws,
  mean queue lengths, and homogeneous bridge to `ProbabilityTheory.slottedBernoulliStationary`.
- `ProbabilityTheory.discreteBDStationary_quarter_threeQuarters`,
  `ProbabilityTheory.not_summable_discreteBDWeight_half_half`,
  `ProbabilityTheory.not_exists_global_balance_half_half`,
  `ProbabilityTheory.exists_two_threshold_nonhomogeneous_discreteBDStationary`,
  `ProbabilityTheory.exists_ne_invariant_discreteBDKernel_of_alpha_eq_one`: concrete subcritical,
  critical, non-homogeneous, and boundary sharpness results.

## References

- J. R. Norris, *Markov Chains*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511810633`.
- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer, 1993,
  `doi:10.1007/978-1-4471-3267-7`.
- W. J. Stewart, *Probability, Markov Chains, Queues, and Simulation*, Princeton University Press,
  2009, `doi:10.1515/9781400832811`.
- S. Karlin and J. McGregor, *The Classification of Birth and Death Processes*, Trans. Amer. Math.
  Soc. **86** (1957), no. 2, 366–400, `doi:10.1090/s0002-9947-1957-0094854-8`.
- G. Fort and E. Moulines, *Polynomial ergodicity of Markov transition kernels*, Stochastic
  Process. Appl. **103** (2002), no. 1, 57–99, `doi:10.1016/s0304-4149(02)00182-5`.
* Muhammad El-Taha, *Classification of Discrete-Time Queues*, arXiv:2509.01696 (2025) (source
  licensed under CC BY 4.0).

## Tags

queueing theory, birth-death chain, Markov kernel, detailed balance, reversibility,
stationary distribution
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal unitInterval

namespace ProbabilityTheory

/-! ### 1. Transition Kernels and Product Weights -/

section TransitionAndProductWeights

/-- State-dependent discrete-time birth–death transition weight $P_{\alpha, \beta}(x, y)$ on
$\mathbb{N}$ with arrival and service completion parameters $\alpha, \beta : \mathbb{N} \to
\mathbb{R}$. -/
@[expose] noncomputable def discreteBDTransition (α β : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, y => if y = 0 then 1 - α 0 * (1 - β 0) else if y = 1 then α 0 * (1 - β 0) else 0
  | n + 1, y => if y = n then (1 - α (n + 1)) * β (n + 1)
      else if y = n + 1 then 1 - α (n + 1) * (1 - β (n + 1)) - (1 - α (n + 1)) * β (n + 1)
      else if y = n + 2 then α (n + 1) * (1 - β (n + 1)) else 0

/-- Definitional equation for `ProbabilityTheory.discreteBDTransition`. -/
lemma discreteBDTransition_def (α β : ℕ → ℝ) (x y : ℕ) :
    discreteBDTransition α β x y = match x with
      | 0 => if y = 0 then 1 - α 0 * (1 - β 0) else if y = 1 then α 0 * (1 - β 0) else 0
      | n + 1 => if y = n then (1 - α (n + 1)) * β (n + 1)
          else if y = n + 1 then 1 - α (n + 1) * (1 - β (n + 1)) - (1 - α (n + 1)) * β (n + 1)
          else if y = n + 2 then α (n + 1) * (1 - β (n + 1)) else 0 := by
  rcases x with _ | n <;> rfl

/-- Boundary row $x = 0$ of `ProbabilityTheory.discreteBDTransition`. -/
@[simp, grind =] lemma discreteBDTransition_zero (α β : ℕ → ℝ) (y : ℕ) :
    discreteBDTransition α β 0 y =
      if y = 0 then 1 - α 0 * (1 - β 0) else if y = 1 then α 0 * (1 - β 0) else 0 := rfl

/-- Interior row $x = n + 1$ of `ProbabilityTheory.discreteBDTransition`. -/
@[simp, grind =] lemma discreteBDTransition_succ (α β : ℕ → ℝ) (n y : ℕ) :
    discreteBDTransition α β (n + 1) y = if y = n then (1 - α (n + 1)) * β (n + 1)
      else if y = n + 1 then 1 - α (n + 1) * (1 - β (n + 1)) - (1 - α (n + 1)) * β (n + 1)
      else if y = n + 2 then α (n + 1) * (1 - β (n + 1)) else 0 := rfl

/-- Factored diagonal retention weight at interior state $n + 1$. -/
lemma discreteBDTransition_succ_self (α β : ℕ → ℝ) (n : ℕ) :
    discreteBDTransition α β (n + 1) (n + 1) =
      (1 - α (n + 1)) * (1 - β (n + 1)) + α (n + 1) * β (n + 1) := by
  rw [discreteBDTransition_succ]
  simp only [show n + 1 ≠ n by omega, ↓reduceIte]
  ring

/-- Upward birth transition formula $P_{\alpha, \beta}(n, n + 1) = \alpha(n)(1 - \beta(n))$. -/
lemma discreteBDTransition_self_succ (α β : ℕ → ℝ) (n : ℕ) :
    discreteBDTransition α β n (n + 1) = α n * (1 - β n) := by
  rcases n with _ | m
  · simp
  · rw [discreteBDTransition_succ]
    simp [show m + 2 ≠ m by omega]

private lemma discreteBDTransition_zero_eq_zero {α β : ℕ → ℝ} {y : ℕ}
    (hy : y ∉ ({0, 1} : Finset ℕ)) : discreteBDTransition α β 0 y = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hy
  simp [hy.1, hy.2]

private lemma discreteBDTransition_succ_eq_zero {α β : ℕ → ℝ} {n y : ℕ}
    (hy : y ∉ ({n, n + 1, n + 2} : Finset ℕ)) : discreteBDTransition α β (n + 1) y = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hy
  simp [hy.1, hy.2.1, hy.2.2]

/-- Nearest-neighbor support property: `discreteBDTransition α β x y = 0` for `1 < dist x y`. -/
theorem discreteBDTransition_eq_zero_of_dist_gt_one (α β : ℕ → ℝ) {x y : ℕ} (h : 1 < dist x y) :
    discreteBDTransition α β x y = 0 := by
  rw [Nat.dist_eq, lt_abs] at h
  have hsep : y + 1 < x ∨ x + 1 < y := h.elim
    (fun hxy ↦ Or.inl (by exact_mod_cast (show (y : ℝ) + 1 < (x : ℝ) by linarith)))
    (fun hyx ↦ Or.inr (by exact_mod_cast (show (x : ℝ) + 1 < (y : ℝ) by linarith)))
  rcases x with _ | n
  · rw [discreteBDTransition_zero]
    simp [show y ≠ 0 by omega, show y ≠ 1 by omega]
  · rw [discreteBDTransition_succ]
    simp [show y ≠ n by omega, show y ≠ n + 1 by omega, show y ≠ n + 2 by omega]

/-- Contrapositive step bound: any nonzero entry of `discreteBDTransition` moves by at most `1`. -/
theorem abs_sub_le_one_of_discreteBDTransition_ne_zero {α β : ℕ → ℝ} {x y : ℕ}
    (h : discreteBDTransition α β x y ≠ 0) : |(y : ℝ) - (x : ℝ)| ≤ 1 := by
  by_contra hgt
  rw [not_le, abs_sub_comm, ← Nat.dist_eq] at hgt
  exact h (discreteBDTransition_eq_zero_of_dist_gt_one α β hgt)

/-- Skip-free increment bound for strictly positive birth–death transition weights. -/
theorem abs_sub_le_one_of_discreteBDTransition_pos {α β : ℕ → ℝ} {x y : ℕ}
    (h : 0 < discreteBDTransition α β x y) : |(y : ℝ) - (x : ℝ)| ≤ 1 :=
  abs_sub_le_one_of_discreteBDTransition_ne_zero h.ne'

/-- Nonnegativity of `discreteBDTransition α β x y` when `0 ≤ α n ≤ 1` and `0 ≤ β n ≤ 1`. -/
theorem discreteBDTransition_nonneg {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1)
    (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x y : ℕ) : 0 ≤ discreteBDTransition α β x y := by
  rcases x with _ | n
  · obtain ⟨hα0, hα1⟩ := hα 0
    obtain ⟨hβ0, hβ1⟩ := hβ 0
    rw [discreteBDTransition_zero]
    split_ifs <;> [nlinarith; exact mul_nonneg hα0 (sub_nonneg.mpr hβ1); exact le_rfl]
  · obtain ⟨hα0, hα1⟩ := hα (n + 1)
    obtain ⟨hβ0, hβ1⟩ := hβ (n + 1)
    rw [discreteBDTransition_succ]
    split_ifs <;> [exact mul_nonneg (sub_nonneg.mpr hα1) hβ0; nlinarith;
      exact mul_nonneg hα0 (sub_nonneg.mpr hβ1); exact le_rfl]

/-- Every row `discreteBDTransition α β x` has sum `1`. -/
theorem hasSum_discreteBDTransition (α β : ℕ → ℝ) (x : ℕ) :
    HasSum (discreteBDTransition α β x) 1 := by
  rcases x with _ | n
  · rw [← (show (∑ y ∈ ({0, 1} : Finset ℕ), discreteBDTransition α β 0 y) = 1 by simp)]
    exact hasSum_sum_of_ne_finset_zero fun y hy ↦ discreteBDTransition_zero_eq_zero hy
  · have hsum : (∑ y ∈ ({n, n + 1, n + 2} : Finset ℕ),
        discreteBDTransition α β (n + 1) y) = 1 := by
      rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
      simp only [discreteBDTransition_succ, ↓reduceIte,
        show n + 1 ≠ n by omega, show n + 2 ≠ n by omega, show n + 2 ≠ n + 1 by omega]
      ring
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero fun y hy ↦ discreteBDTransition_succ_eq_zero hy

/-- Each row of `discreteBDTransition α β` sums to `1`. -/
@[simp] theorem tsum_discreteBDTransition (α β : ℕ → ℝ) (x : ℕ) :
    (∑' y : ℕ, discreteBDTransition α β x y) = 1 :=
  (hasSum_discreteBDTransition α β x).tsum_eq

/-- Upper bound `discreteBDTransition α β x y ≤ 1` when `0 ≤ α n ≤ 1` and `0 ≤ β n ≤ 1`. -/
theorem discreteBDTransition_le_one {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1)
    (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x y : ℕ) : discreteBDTransition α β x y ≤ 1 := by
  have hsum := hasSum_discreteBDTransition α β x
  rw [← hsum.tsum_eq]
  exact hsum.summable.le_tsum y fun z _ ↦ discreteBDTransition_nonneg hα hβ x z

/-- Row `PMF ℕ` of the state-dependent discrete-time birth–death chain at state `x : ℕ`. -/
@[expose] noncomputable def discreteBDPMF {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1)
    (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x : ℕ) : PMF ℕ :=
  ⟨fun y ↦ ENNReal.ofReal (discreteBDTransition α β x y),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (discreteBDTransition_nonneg hα hβ x)
        (hasSum_discreteBDTransition α β x).summable,
        tsum_discreteBDTransition, ENNReal.ofReal_one])⟩

/-- Underlying function of `ProbabilityTheory.discreteBDPMF`. -/
lemma discreteBDPMF_def {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1)
    (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x : ℕ) : (discreteBDPMF hα hβ x : ℕ → ℝ≥0∞) =
      fun y ↦ ENNReal.ofReal (discreteBDTransition α β x y) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.discreteBDPMF`. -/
@[simp, grind =] lemma discreteBDPMF_apply {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1)
    (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x y : ℕ) :
    discreteBDPMF hα hβ x y = ENNReal.ofReal (discreteBDTransition α β x y) := rfl

/-- Markov kernel $\kappa_{\alpha, \beta}$ of the state-dependent birth–death queue. -/
@[expose] noncomputable def discreteBDKernel {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1)
    (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) : Kernel ℕ ℕ :=
  Kernel.ofPMF (discreteBDPMF hα hβ)

/-- Definitional equation for `ProbabilityTheory.discreteBDKernel`. -/
lemma discreteBDKernel_def {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1)
    (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) :
    discreteBDKernel hα hβ = Kernel.ofPMF (discreteBDPMF hα hβ) := rfl

/-- `discreteBDKernel hα hβ` is a Markov transition kernel on `ℕ`. -/
instance instIsMarkovKernelDiscreteBDKernel {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1)
    (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) : IsMarkovKernel (discreteBDKernel hα hβ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Singleton extended-real mass of `ProbabilityTheory.discreteBDKernel` at `(x, {y})`. -/
@[simp, grind =] theorem discreteBDKernel_apply_singleton {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x y : ℕ) :
    discreteBDKernel hα hβ x {y} = ENNReal.ofReal (discreteBDTransition α β x y) := by
  rw [discreteBDKernel, Kernel.ofPMF_apply_singleton, discreteBDPMF_apply]

/-- Singleton real mass of `ProbabilityTheory.discreteBDKernel` at `(x, {y})`. -/
@[simp, grind =] theorem discreteBDKernel_real_singleton {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x y : ℕ) :
    (discreteBDKernel hα hβ x).real {y} = discreteBDTransition α β x y := by
  rw [measureReal_def, discreteBDKernel_apply_singleton,
    ENNReal.toReal_ofReal (discreteBDTransition_nonneg hα hβ x y)]

/-- Birth–death step ratio $\gamma_{\alpha, \beta}(j) =
\frac{\alpha(j)(1 - \beta(j))}{(1 - \alpha(j + 1))\beta(j + 1)}$. -/
@[expose] noncomputable def discreteBDRatio (α β : ℕ → ℝ) (j : ℕ) : ℝ :=
  α j * (1 - β j) / ((1 - α (j + 1)) * β (j + 1))

/-- Definitional equation for `ProbabilityTheory.discreteBDRatio`. -/
lemma discreteBDRatio_def (α β : ℕ → ℝ) :
    discreteBDRatio α β = fun j ↦ α j * (1 - β j) / ((1 - α (j + 1)) * β (j + 1)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.discreteBDRatio`. -/
@[simp, grind =] lemma discreteBDRatio_apply (α β : ℕ → ℝ) (j : ℕ) :
    discreteBDRatio α β j = α j * (1 - β j) / ((1 - α (j + 1)) * β (j + 1)) := rfl

/-- Denominator-clearing identity for `discreteBDRatio` when $\alpha(j + 1) < 1$ and
$\beta(j + 1) > 0$. -/
lemma discreteBDRatio_mul_den {α β : ℕ → ℝ} {j : ℕ} (hα1 : α (j + 1) < 1) (hβ1 : 0 < β (j + 1)) :
    discreteBDRatio α β j * ((1 - α (j + 1)) * β (j + 1)) = α j * (1 - β j) :=
  div_mul_cancel₀ _ (mul_pos (sub_pos.mpr hα1) hβ1).ne'

/-- Unnormalized product weight $w_{\alpha, \beta}(n) = \prod_{j = 0}^{n - 1}
\gamma_{\alpha, \beta}(j)$. -/
@[expose] noncomputable def discreteBDWeight (α β : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, discreteBDRatio α β j

/-- Definitional equation for `ProbabilityTheory.discreteBDWeight`. -/
lemma discreteBDWeight_def (α β : ℕ → ℝ) (n : ℕ) :
    discreteBDWeight α β n = ∏ j ∈ Finset.range n, discreteBDRatio α β j := rfl

/-- Initial product weight $w_{\alpha, \beta}(0) = 1$. -/
@[simp, grind =] lemma discreteBDWeight_zero (α β : ℕ → ℝ) : discreteBDWeight α β 0 = 1 := by
  simp [discreteBDWeight]

/-- Single-step product weight $w_{\alpha, \beta}(1) = \gamma_{\alpha, \beta}(0)$. -/
@[simp, grind =] lemma discreteBDWeight_one (α β : ℕ → ℝ) :
    discreteBDWeight α β 1 = discreteBDRatio α β 0 := by
  simp [discreteBDWeight]

/-- Step recursion $w_{\alpha, \beta}(n + 1) = w_{\alpha, \beta}(n)\,\gamma_{\alpha, \beta}(n)$. -/
theorem discreteBDWeight_succ (α β : ℕ → ℝ) (n : ℕ) :
    discreteBDWeight α β (n + 1) = discreteBDWeight α β n * discreteBDRatio α β n := by
  rw [discreteBDWeight, Finset.prod_range_succ, ← discreteBDWeight]

/-- Nonnegativity of `discreteBDWeight α β n` whenever every step ratio is nonnegative. -/
theorem discreteBDWeight_nonneg {α β : ℕ → ℝ} (hγ : ∀ j, 0 ≤ discreteBDRatio α β j) (n : ℕ) :
    0 ≤ discreteBDWeight α β n :=
  Finset.prod_nonneg fun j _ ↦ hγ j

/-- Normalization constant $Z_{\alpha, \beta} = \sum_{n = 0}^\infty w_{\alpha, \beta}(n)$. -/
@[expose] noncomputable def discreteBDNormConst (α β : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, discreteBDWeight α β n

/-- Definitional equation for `ProbabilityTheory.discreteBDNormConst`. -/
lemma discreteBDNormConst_def (α β : ℕ → ℝ) :
    discreteBDNormConst α β = ∑' n : ℕ, discreteBDWeight α β n := rfl

/-- Lower bound `1 ≤ discreteBDNormConst α β` for summable nonnegative product weights. -/
theorem one_le_discreteBDNormConst {α β : ℕ → ℝ} (hγ : ∀ j, 0 ≤ discreteBDRatio α β j)
    (hsum : Summable (discreteBDWeight α β)) : 1 ≤ discreteBDNormConst α β := by
  rw [discreteBDNormConst_def, ← discreteBDWeight_zero α β]
  exact hsum.le_tsum 0 fun n _ ↦ discreteBDWeight_nonneg hγ n

/-- Strict positivity `0 < discreteBDNormConst α β` for summable nonnegative product weights. -/
theorem discreteBDNormConst_pos {α β : ℕ → ℝ} (hγ : ∀ j, 0 ≤ discreteBDRatio α β j)
    (hsum : Summable (discreteBDWeight α β)) : 0 < discreteBDNormConst α β :=
  zero_lt_one.trans_le (one_le_discreteBDNormConst hγ hsum)

/-- Normalized product stationary distribution $\pi_{\alpha, \beta}(n) =
w_{\alpha, \beta}(n) / Z_{\alpha, \beta}$ (`0` off the summable nonnegative-ratio domain). -/
@[expose] noncomputable def discreteBDStationary (α β : ℕ → ℝ) (n : ℕ) : ℝ :=
  @ite ℝ ((∀ j, 0 ≤ discreteBDRatio α β j) ∧ Summable (discreteBDWeight α β))
    (Classical.propDecidable _) (discreteBDWeight α β n / discreteBDNormConst α β) 0

/-- Definitional equation for `ProbabilityTheory.discreteBDStationary`. -/
lemma discreteBDStationary_def (α β : ℕ → ℝ) :
    discreteBDStationary α β = fun n ↦
      @ite ℝ ((∀ j, 0 ≤ discreteBDRatio α β j) ∧ Summable (discreteBDWeight α β))
        (Classical.propDecidable _) (discreteBDWeight α β n / discreteBDNormConst α β) 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.discreteBDStationary`. -/
@[simp, grind =] lemma discreteBDStationary_apply (α β : ℕ → ℝ) (n : ℕ) :
    discreteBDStationary α β n =
      @ite ℝ ((∀ j, 0 ≤ discreteBDRatio α β j) ∧ Summable (discreteBDWeight α β))
        (Classical.propDecidable _) (discreteBDWeight α β n / discreteBDNormConst α β) 0 := rfl

/-- Normalized quotient formula for `ProbabilityTheory.discreteBDStationary` on the summable
nonnegative step-ratio domain. -/
lemma discreteBDStationary_of_summable {α β : ℕ → ℝ} (hγ : ∀ j, 0 ≤ discreteBDRatio α β j)
    (hsum : Summable (discreteBDWeight α β)) (n : ℕ) :
    discreteBDStationary α β n = discreteBDWeight α β n / discreteBDNormConst α β := by
  rw [discreteBDStationary_apply, ite_eq_left ⟨hγ, hsum⟩]

/-- Pointwise nonnegativity of `discreteBDStationary α β n`. -/
theorem discreteBDStationary_nonneg (α β : ℕ → ℝ) (n : ℕ) : 0 ≤ discreteBDStationary α β n := by
  rw [discreteBDStationary_apply]
  split_ifs with h
  · exact div_nonneg (discreteBDWeight_nonneg h.1 n) (discreteBDNormConst_pos h.1 h.2).le
  · exact le_rfl

/-- For nonnegative step ratios and summable weights, `HasSum (discreteBDStationary α β) 1`. -/
theorem hasSum_discreteBDStationary {α β : ℕ → ℝ} (hγ : ∀ j, 0 ≤ discreteBDRatio α β j)
    (hsum : Summable (discreteBDWeight α β)) : HasSum (discreteBDStationary α β) 1 := by
  have hZ : discreteBDNormConst α β ≠ 0 := (discreteBDNormConst_pos hγ hsum).ne'
  rw [funext (discreteBDStationary_of_summable hγ hsum)]
  have hdiv := hsum.hasSum.div_const (discreteBDNormConst α β)
  rwa [← discreteBDNormConst_def, div_self hZ] at hdiv

/-- For nonnegative step ratios and summable weights, `∑' n, discreteBDStationary α β n = 1`. -/
theorem tsum_discreteBDStationary {α β : ℕ → ℝ} (hγ : ∀ j, 0 ≤ discreteBDRatio α β j)
    (hsum : Summable (discreteBDWeight α β)) : (∑' n : ℕ, discreteBDStationary α β n) = 1 :=
  (hasSum_discreteBDStationary hγ hsum).tsum_eq

/-- Stationary `PMF ℕ` induced by `discreteBDStationary α β` for summable nonnegative weights. -/
@[expose] noncomputable def discreteBDStationaryPMF {α β : ℕ → ℝ}
    (hγ : ∀ j, 0 ≤ discreteBDRatio α β j) (hsum : Summable (discreteBDWeight α β)) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (discreteBDStationary α β n),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (discreteBDStationary_nonneg α β)
        (hasSum_discreteBDStationary hγ hsum).summable,
        tsum_discreteBDStationary hγ hsum, ENNReal.ofReal_one])⟩

/-- Underlying function of `ProbabilityTheory.discreteBDStationaryPMF`. -/
lemma discreteBDStationaryPMF_def {α β : ℕ → ℝ} (hγ : ∀ j, 0 ≤ discreteBDRatio α β j)
    (hsum : Summable (discreteBDWeight α β)) : (discreteBDStationaryPMF hγ hsum : ℕ → ℝ≥0∞) =
      fun n ↦ ENNReal.ofReal (discreteBDStationary α β n) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.discreteBDStationaryPMF`. -/
@[simp, grind =] lemma discreteBDStationaryPMF_apply {α β : ℕ → ℝ}
    (hγ : ∀ j, 0 ≤ discreteBDRatio α β j) (hsum : Summable (discreteBDWeight α β)) (n : ℕ) :
    discreteBDStationaryPMF hγ hsum n = ENNReal.ofReal (discreteBDStationary α β n) := rfl

/-- Stationary probability measure $\mu_{\alpha, \beta}$ on $\mathbb{N}$ induced by
`discreteBDStationaryPMF`. -/
@[expose] noncomputable def discreteBDStationaryMeasure {α β : ℕ → ℝ}
    (hγ : ∀ j, 0 ≤ discreteBDRatio α β j) (hsum : Summable (discreteBDWeight α β)) : Measure ℕ :=
  (discreteBDStationaryPMF hγ hsum).toMeasure

/-- Definitional equation for `ProbabilityTheory.discreteBDStationaryMeasure`. -/
lemma discreteBDStationaryMeasure_def {α β : ℕ → ℝ} (hγ : ∀ j, 0 ≤ discreteBDRatio α β j)
    (hsum : Summable (discreteBDWeight α β)) :
    discreteBDStationaryMeasure hγ hsum = (discreteBDStationaryPMF hγ hsum).toMeasure := rfl

/-- `discreteBDStationaryMeasure hγ hsum` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureDiscreteBDStationaryMeasure {α β : ℕ → ℝ}
    (hγ : ∀ j, 0 ≤ discreteBDRatio α β j) (hsum : Summable (discreteBDWeight α β)) :
    IsProbabilityMeasure (discreteBDStationaryMeasure hγ hsum) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

/-- Singleton extended-real mass of `ProbabilityTheory.discreteBDStationaryMeasure`. -/
@[simp, grind =] theorem discreteBDStationaryMeasure_apply_singleton {α β : ℕ → ℝ}
    (hγ : ∀ j, 0 ≤ discreteBDRatio α β j) (hsum : Summable (discreteBDWeight α β)) (n : ℕ) :
    discreteBDStationaryMeasure hγ hsum {n} = ENNReal.ofReal (discreteBDStationary α β n) := by
  rw [discreteBDStationaryMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    discreteBDStationaryPMF_apply]

/-- Singleton real mass of `ProbabilityTheory.discreteBDStationaryMeasure`. -/
@[simp, grind =] theorem discreteBDStationaryMeasure_real_singleton {α β : ℕ → ℝ}
    (hγ : ∀ j, 0 ≤ discreteBDRatio α β j) (hsum : Summable (discreteBDWeight α β)) (n : ℕ) :
    (discreteBDStationaryMeasure hγ hsum).real {n} = discreteBDStationary α β n := by
  rw [measureReal_def, discreteBDStationaryMeasure_apply_singleton,
    ENNReal.toReal_ofReal (discreteBDStationary_nonneg α β n)]

end TransitionAndProductWeights

/-! ### 2. Cut-Edge Balance, Reversibility, Stationarity, and Uniqueness -/

section BalanceStationarityAndUniqueness

/-- Cut-edge birth–death detailed balance equations $\alpha(n)(1 - \beta(n))\,\pi(n) =
(1 - \alpha(n + 1))\beta(n + 1)\,\pi(n + 1)$ for all $n \in \mathbb{N}$. -/
@[expose] def IsDiscreteBDCutBalanced (α β π : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, α n * (1 - β n) * π n = (1 - α (n + 1)) * β (n + 1) * π (n + 1)

/-- Characterization of `ProbabilityTheory.IsDiscreteBDCutBalanced`. -/
@[simp, grind =] lemma isDiscreteBDCutBalanced_iff (α β π : ℕ → ℝ) :
    IsDiscreteBDCutBalanced α β π ↔
      ∀ n : ℕ, α n * (1 - β n) * π n = (1 - α (n + 1)) * β (n + 1) * π (n + 1) := Iff.rfl

private lemma detailed_balance_of_cut_lt {α β π : ℕ → ℝ} (hcut : IsDiscreteBDCutBalanced α β π)
    {x y : ℕ} (hxy : x < y) :
    π x * discreteBDTransition α β x y = π y * discreteBDTransition α β y x := by
  by_cases hadj : y = x + 1
  · subst hadj
    rw [discreteBDTransition_self_succ, discreteBDTransition_succ]
    simp only [↓reduceIte]
    linarith [hcut x]
  · have hdist : 1 < dist x y := by
      rw [Nat.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hxy.le))]
      have hlt : (x : ℝ) + 1 < (y : ℝ) := by exact_mod_cast (show x + 1 < y by omega)
      linarith
    rw [discreteBDTransition_eq_zero_of_dist_gt_one α β hdist,
      discreteBDTransition_eq_zero_of_dist_gt_one α β (by rwa [dist_comm]), mul_zero, mul_zero]

/-- Equivalence between the cut-edge birth–death equations and full pairwise detailed balance for
`discreteBDTransition α β`. -/
theorem isDiscreteBDCutBalanced_iff_detailed_balance (α β π : ℕ → ℝ) :
    IsDiscreteBDCutBalanced α β π ↔
      ∀ x y : ℕ, π x * discreteBDTransition α β x y = π y * discreteBDTransition α β y x := by
  refine ⟨fun hcut x y ↦ ?_, fun hdb n ↦ ?_⟩
  · rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact detailed_balance_of_cut_lt hcut hlt
    · rfl
    · exact (detailed_balance_of_cut_lt hcut hgt).symm
  · have h := hdb n (n + 1)
    rw [discreteBDTransition_self_succ, discreteBDTransition_succ] at h
    simp only [↓reduceIte] at h
    linarith

private lemma discreteBDTransition_col_zero_eq_zero {α β : ℕ → ℝ} {x : ℕ}
    (hx : x ∉ ({0, 1} : Finset ℕ)) : discreteBDTransition α β x 0 = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hx
  rcases x with _ | _ | k <;> [exact absurd rfl hx.1; exact absurd rfl hx.2; simp]

private lemma discreteBDTransition_col_succ_eq_zero {α β : ℕ → ℝ} {m x : ℕ}
    (hx : x ∉ ({m, m + 1, m + 2} : Finset ℕ)) : discreteBDTransition α β x (m + 1) = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hx
  rcases x with _ | k
  · rcases m with _ | m' <;> [exact absurd rfl hx.1; rfl]
  · rw [discreteBDTransition_succ]
    split_ifs <;> [omega; omega; omega; rfl]

/-- Every column `x ↦ π x * discreteBDTransition α β x y` has finite support and is summable. -/
theorem summable_mul_discreteBDTransition (α β π : ℕ → ℝ) (y : ℕ) :
    Summable (fun x : ℕ ↦ π x * discreteBDTransition α β x y) := by
  rcases y with _ | m
  · exact summable_of_ne_finset_zero (s := {0, 1}) fun x hx ↦ by
      rw [discreteBDTransition_col_zero_eq_zero hx, mul_zero]
  · exact summable_of_ne_finset_zero (s := {m, m + 1, m + 2}) fun x hx ↦ by
      rw [discreteBDTransition_col_succ_eq_zero hx, mul_zero]

/-- Explicit column sum at boundary state `y = 0`. -/
lemma tsum_mul_discreteBDTransition_zero (α β π : ℕ → ℝ) :
    (∑' x : ℕ, π x * discreteBDTransition α β x 0) =
      π 0 - (α 0 * (1 - β 0) * π 0 - (1 - α 1) * β 1 * π 1) := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun x hx ↦ by
    rw [discreteBDTransition_col_zero_eq_zero hx, mul_zero]]
  simp only [sum_insert (by simp : (0 : ℕ) ∉ ({1} : Finset ℕ)), sum_singleton,
    discreteBDTransition_zero, discreteBDTransition_succ, ↓reduceIte]
  ring

/-- Explicit column sum at interior state `y = m + 1` in terms of adjacent cut-edge fluxes. -/
lemma tsum_mul_discreteBDTransition_succ (α β π : ℕ → ℝ) (m : ℕ) :
    (∑' x : ℕ, π x * discreteBDTransition α β x (m + 1)) =
      π (m + 1) + (α m * (1 - β m) * π m - (1 - α (m + 1)) * β (m + 1) * π (m + 1)) -
        (α (m + 1) * (1 - β (m + 1)) * π (m + 1) - (1 - α (m + 2)) * β (m + 2) * π (m + 2)) := by
  rw [tsum_eq_sum (s := ({m, m + 1, m + 2} : Finset ℕ)) fun x hx ↦ by
    rw [discreteBDTransition_col_succ_eq_zero hx, mul_zero]]
  rw [sum_insert (by simp), sum_insert (by simp), sum_singleton,
    discreteBDTransition_self_succ, discreteBDTransition_succ, discreteBDTransition_succ]
  simp only [show m + 1 ≠ m by omega, ↓reduceIte]
  ring

/-- Equivalence between cut-edge balance and global balance for `discreteBDTransition α β`. -/
theorem isDiscreteBDCutBalanced_iff_global_balance (α β π : ℕ → ℝ) :
    IsDiscreteBDCutBalanced α β π ↔
      ∀ y : ℕ, (∑' x : ℕ, π x * discreteBDTransition α β x y) = π y := by
  refine ⟨fun hcut y ↦ ?_, fun hgb n ↦ ?_⟩
  · rcases y with _ | m
    · rw [tsum_mul_discreteBDTransition_zero]
      linarith [hcut 0]
    · rw [tsum_mul_discreteBDTransition_succ]
      linarith [hcut m, hcut (m + 1)]
  · induction n with
    | zero =>
      have h0 := hgb 0
      rw [tsum_mul_discreteBDTransition_zero] at h0
      linarith
    | succ m ih =>
      have hm := hgb (m + 1)
      rw [tsum_mul_discreteBDTransition_succ, ih] at hm
      linarith

/-- Weakening pointwise bounds `0 ≤ α n < 1` to `0 ≤ α n ≤ 1`. -/
lemma discreteBD_mem_Icc_of_lt_one {α : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n ∧ α n < 1) (n : ℕ) : 0 ≤ α n ∧ α n ≤ 1 :=
  ⟨(hα n).1, (hα n).2.le⟩

/-- Combining `0 ≤ β 0 ≤ 1` with `0 < β (n + 1) ≤ 1` into `∀ n, 0 ≤ β n ∧ β n ≤ 1`. -/
lemma discreteBD_mem_Icc_of_pos_succ {β : ℕ → ℝ} (hβ0 : 0 ≤ β 0 ∧ β 0 ≤ 1)
    (hβ_pos : ∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1) : ∀ n : ℕ, 0 ≤ β n ∧ β n ≤ 1
  | 0 => hβ0
  | n + 1 => ⟨(hβ_pos n).1.le, (hβ_pos n).2⟩

/-- Nonnegativity of `discreteBDRatio α β j` when `0 ≤ α n < 1`, `0 ≤ β 0 ≤ 1`, and
`0 < β (n + 1) ≤ 1`. -/
lemma discreteBDRatio_nonneg_of_pos_den {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n < 1)
    (hβ0 : 0 ≤ β 0 ∧ β 0 ≤ 1) (hβ_pos : ∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1) (j : ℕ) :
    0 ≤ discreteBDRatio α β j := by
  have hβ := discreteBD_mem_Icc_of_pos_succ hβ0 hβ_pos
  rw [discreteBDRatio_apply]
  exact div_nonneg (mul_nonneg (hα j).1 (sub_nonneg.mpr (hβ j).2))
    (mul_pos (sub_pos.mpr (hα (j + 1)).2) (hβ_pos j).1).le

/-- Under `0 ≤ α n < 1`, `0 ≤ β 0 ≤ 1`, `0 < β (n + 1) ≤ 1`, and `Summable (discreteBDWeight α β)`,
the product stationary distribution `discreteBDStationary α β` satisfies cut-edge balance. -/
theorem isDiscreteBDCutBalanced_discreteBDStationary {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n < 1)
    (hβ0 : 0 ≤ β 0 ∧ β 0 ≤ 1) (hβ_pos : ∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1)
    (hsum : Summable (discreteBDWeight α β)) :
    IsDiscreteBDCutBalanced α β (discreteBDStationary α β) := by
  have hγ := discreteBDRatio_nonneg_of_pos_den hα hβ0 hβ_pos
  intro n
  rw [discreteBDStationary_of_summable hγ hsum n,
    discreteBDStationary_of_summable hγ hsum (n + 1), discreteBDWeight_succ]
  have hclear := discreteBDRatio_mul_den (hα (n + 1)).2 (hβ_pos n).1
  have hZ : discreteBDNormConst α β ≠ 0 := (discreteBDNormConst_pos hγ hsum).ne'
  calc α n * (1 - β n) * (discreteBDWeight α β n / discreteBDNormConst α β)
      = (discreteBDRatio α β n * ((1 - α (n + 1)) * β (n + 1))) *
          discreteBDWeight α β n / discreteBDNormConst α β := by rw [hclear, mul_div_assoc]
    _ = (1 - α (n + 1)) * β (n + 1) *
          (discreteBDWeight α β n * discreteBDRatio α β n / discreteBDNormConst α β) := by
        field_simp [hZ]

/-- Pointwise detailed balance of `discreteBDStationary α β` for `discreteBDTransition α β`. -/
theorem discreteBDStationary_mul_transition_comm {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n < 1)
    (hβ0 : 0 ≤ β 0 ∧ β 0 ≤ 1) (hβ_pos : ∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1)
    (hsum : Summable (discreteBDWeight α β)) (x y : ℕ) :
    discreteBDStationary α β x * discreteBDTransition α β x y =
      discreteBDStationary α β y * discreteBDTransition α β y x :=
  (isDiscreteBDCutBalanced_iff_detailed_balance α β _).mp
    (isDiscreteBDCutBalanced_discreteBDStationary hα hβ0 hβ_pos hsum) x y

/-- Global balance identity for `discreteBDStationary α β` under `discreteBDTransition α β`. -/
theorem tsum_discreteBDStationary_mul_transition {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n < 1)
    (hβ0 : 0 ≤ β 0 ∧ β 0 ≤ 1) (hβ_pos : ∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1)
    (hsum : Summable (discreteBDWeight α β)) (y : ℕ) :
    (∑' x : ℕ, discreteBDStationary α β x * discreteBDTransition α β x y) =
      discreteBDStationary α β y :=
  (isDiscreteBDCutBalanced_iff_global_balance α β _).mp
    (isDiscreteBDCutBalanced_discreteBDStationary hα hβ0 hβ_pos hsum) y

/-- Reversibility (`Kernel.IsReversible`) of `discreteBDKernel` for `discreteBDStationaryMeasure`.
-/
theorem isReversible_discreteBDKernel {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n < 1)
    (hβ0 : 0 ≤ β 0 ∧ β 0 ≤ 1) (hβ_pos : ∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1)
    (hsum : Summable (discreteBDWeight α β)) :
    (discreteBDKernel (discreteBD_mem_Icc_of_lt_one hα)
      (discreteBD_mem_Icc_of_pos_succ hβ0 hβ_pos)).IsReversible
      (discreteBDStationaryMeasure (discreteBDRatio_nonneg_of_pos_den hα hβ0 hβ_pos) hsum) := by
  rw [discreteBDKernel, discreteBDStationaryMeasure, Kernel.isReversible_ofPMF_toMeasure_iff]
  intro x y
  simp only [discreteBDStationaryPMF_apply, discreteBDPMF_apply]
  rw [← ENNReal.ofReal_mul (discreteBDStationary_nonneg α β x),
    ← ENNReal.ofReal_mul (discreteBDStationary_nonneg α β y),
    discreteBDStationary_mul_transition_comm hα hβ0 hβ_pos hsum x y]

/-- Stationarity (`Kernel.Invariant`) of `discreteBDStationaryMeasure` under `discreteBDKernel`. -/
theorem invariant_discreteBDKernel {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n < 1)
    (hβ0 : 0 ≤ β 0 ∧ β 0 ≤ 1) (hβ_pos : ∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1)
    (hsum : Summable (discreteBDWeight α β)) :
    (discreteBDKernel (discreteBD_mem_Icc_of_lt_one hα)
      (discreteBD_mem_Icc_of_pos_succ hβ0 hβ_pos)).Invariant
      (discreteBDStationaryMeasure (discreteBDRatio_nonneg_of_pos_den hα hβ0 hβ_pos) hsum) :=
  (isReversible_discreteBDKernel hα hβ0 hβ_pos hsum).invariant

/-- Every cut-balanced `ν : ℕ → ℝ` is proportional to `discreteBDWeight α β`. -/
theorem eq_mul_discreteBDWeight_of_isDiscreteBDCutBalanced {α β ν : ℕ → ℝ}
    (hα_lt : ∀ n, α (n + 1) < 1) (hβ_pos : ∀ n, 0 < β (n + 1))
    (hcut : IsDiscreteBDCutBalanced α β ν) : ∀ n : ℕ, ν n = discreteBDWeight α β n * ν 0
  | 0 => by simp
  | n + 1 => by
    have hden : (1 - α (n + 1)) * β (n + 1) ≠ 0 :=
      (mul_pos (sub_pos.mpr (hα_lt n)) (hβ_pos n)).ne'
    have hstep : ν (n + 1) = discreteBDRatio α β n * ν n := by
      rw [discreteBDRatio_apply, div_mul_eq_mul_div, eq_div_iff hden, mul_comm, hcut n]
    rw [hstep, eq_mul_discreteBDWeight_of_isDiscreteBDCutBalanced hα_lt hβ_pos hcut n,
      discreteBDWeight_succ]
    ring

/-- Uniqueness of the normalized stationary distribution: any `ν : ℕ → ℝ` with `HasSum ν 1` solving
global balance for `discreteBDTransition α β` equals `discreteBDStationary α β`. -/
theorem eq_discreteBDStationary_of_global_balance {α β ν : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n < 1)
    (hβ0 : 0 ≤ β 0 ∧ β 0 ≤ 1) (hβ_pos : ∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1)
    (hsum : Summable (discreteBDWeight α β)) (hν_sum : HasSum ν 1)
    (hgb : ∀ y : ℕ, (∑' x : ℕ, ν x * discreteBDTransition α β x y) = ν y) :
    ν = discreteBDStationary α β := by
  have hγ := discreteBDRatio_nonneg_of_pos_den hα hβ0 hβ_pos
  -- Step 1: Global balance implies cut-edge balance, so `ν` is proportional to `discreteBDWeight`.
  have hcut := (isDiscreteBDCutBalanced_iff_global_balance α β ν).mpr hgb
  have hprop := eq_mul_discreteBDWeight_of_isDiscreteBDCutBalanced
    (fun n ↦ (hα (n + 1)).2) (fun n ↦ (hβ_pos n).1) hcut
  -- Step 2: Normalization `HasSum ν 1` pins `ν 0 = (discreteBDNormConst α β)⁻¹`.
  have hw_sum : HasSum (fun n ↦ discreteBDWeight α β n * ν 0) (discreteBDNormConst α β * ν 0) :=
    hsum.hasSum.mul_right (ν 0)
  rw [← funext hprop] at hw_sum
  have hZν : discreteBDNormConst α β * ν 0 = 1 := hw_sum.unique hν_sum
  have hZ : discreteBDNormConst α β ≠ 0 := (discreteBDNormConst_pos hγ hsum).ne'
  have hν0 : ν 0 = 1 / discreteBDNormConst α β := by rw [eq_div_iff hZ, mul_comm, hZν]
  ext n
  rw [hprop n, hν0, mul_one_div, discreteBDStationary_of_summable hγ hsum n]

private lemma hasSum_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (fun n : ℕ ↦ μ.real {n}) 1 := by
  have htsum : (∑' n : ℕ, μ.real {n}) = 1 := by
    simpa using (integral_countable (X := ℕ) (E := ℝ) (μ := μ) (f := fun _ ↦ (1 : ℝ))
      (integrable_const 1)).symm
  have hsumm : Summable (fun n : ℕ ↦ μ.real {n}) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at htsum
    norm_num at htsum
  exact htsum ▸ hsumm.hasSum

private lemma tsum_measureReal_mul_transition_eq_of_support {α β : ℕ → ℝ}
    (hα_Icc : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (hβ_Icc : ∀ n, 0 ≤ β n ∧ β n ≤ 1)
    {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hinv : (discreteBDKernel hα_Icc hβ_Icc).Invariant μ) (y : ℕ) (s : Finset ℕ)
    (hs : ∀ x ∉ s, discreteBDTransition α β x y = 0) :
    (∑' x : ℕ, μ.real {x} * discreteBDTransition α β x y) = μ.real {y} := by
  have hy := (Kernel.invariant_iff_singleton.mp hinv) y
  have h_enn : (∑ x ∈ s, μ {x} * discreteBDKernel hα_Icc hβ_Icc x {y}) = μ {y} := by
    rw [← hy, tsum_eq_sum fun x hx ↦ by
      rw [discreteBDKernel_apply_singleton, hs x hx, ENNReal.ofReal_zero, mul_zero]]
  have h_real := congrArg ENNReal.toReal h_enn
  rw [ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (measure_ne_top μ {x})
    (measure_ne_top _ {y}), ← measureReal_def] at h_real
  rw [tsum_eq_sum fun x hx ↦ by rw [hs x hx, mul_zero], ← h_real]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, ← measureReal_def, discreteBDKernel_apply_singleton,
    ENNReal.toReal_ofReal (discreteBDTransition_nonneg hα_Icc hβ_Icc x y)]

/-- Measure-level uniqueness: every invariant probability measure `μ : Measure ℕ` for
`discreteBDKernel` equals `discreteBDStationaryMeasure`. -/
theorem eq_discreteBDStationaryMeasure_of_invariant {α β : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n ∧ α n < 1)
    (hβ0 : 0 ≤ β 0 ∧ β 0 ≤ 1) (hβ_pos : ∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1)
    (hsum : Summable (discreteBDWeight α β)) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hinv : (discreteBDKernel (discreteBD_mem_Icc_of_lt_one hα)
      (discreteBD_mem_Icc_of_pos_succ hβ0 hβ_pos)).Invariant μ) :
    μ = discreteBDStationaryMeasure (discreteBDRatio_nonneg_of_pos_den hα hβ0 hβ_pos) hsum := by
  have hα_Icc := discreteBD_mem_Icc_of_lt_one hα
  have hβ_Icc := discreteBD_mem_Icc_of_pos_succ hβ0 hβ_pos
  -- Step 1: Convert kernel invariance of `μ` into pointwise real global balance.
  have hgb : ∀ y : ℕ, (∑' x : ℕ, μ.real {x} * discreteBDTransition α β x y) = μ.real {y} := by
    intro y
    rcases y with _ | m
    · exact tsum_measureReal_mul_transition_eq_of_support hα_Icc hβ_Icc hinv 0 {0, 1}
        fun x hx ↦ discreteBDTransition_col_zero_eq_zero hx
    · exact tsum_measureReal_mul_transition_eq_of_support hα_Icc hβ_Icc hinv (m + 1)
        {m, m + 1, m + 2} fun x hx ↦ discreteBDTransition_col_succ_eq_zero hx
  -- Step 2: Apply distribution-level uniqueness and singleton extensionality on `ℕ`.
  have h_eq := eq_discreteBDStationary_of_global_balance hα hβ0 hβ_pos hsum
    (hasSum_measureReal_singleton μ) hgb
  rw [Measure.ext_iff_singleton]
  intro n
  rw [discreteBDStationaryMeasure_apply_singleton, ← congrFun h_eq n, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ {n})]

end BalanceStationarityAndUniqueness

/-! ### 3. Two-Threshold Geometric Laws and Slotted Bernoulli Bridge -/

section TwoThresholdGeometricAndSlottedBernoulli

private lemma twoThresholdDenom_pos {γ₀ γ₁ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) (hγ1 : γ < 1) :
    0 < 1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁ := by
  nlinarith

/-- Closed-form stationary distribution of a subcritical two-threshold discrete-time birth–death
queue with initial step ratios $\gamma_0, \gamma_1 \ge 0$ and tail ratio $\gamma \in [0, 1)$
(totalized to `0` outside the subcritical domain). -/
@[expose] noncomputable def twoThresholdBDStationary (γ₀ γ₁ γ : ℝ) (n : ℕ) : ℝ :=
  if 0 ≤ γ₀ ∧ 0 ≤ γ₁ ∧ 0 ≤ γ ∧ γ < 1 then match n with
    | 0 => (1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)
    | 1 => γ₀ * ((1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁))
    | k + 2 => γ₀ * γ₁ * γ ^ k * ((1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁))
  else 0

/-- Definitional equation for `ProbabilityTheory.twoThresholdBDStationary`. -/
lemma twoThresholdBDStationary_def (γ₀ γ₁ γ : ℝ) :
    twoThresholdBDStationary γ₀ γ₁ γ = fun n ↦
      if 0 ≤ γ₀ ∧ 0 ≤ γ₁ ∧ 0 ≤ γ ∧ γ < 1 then match n with
        | 0 => (1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)
        | 1 => γ₀ * ((1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁))
        | k + 2 => γ₀ * γ₁ * γ ^ k * ((1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁))
      else 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.twoThresholdBDStationary`. -/
@[simp, grind =] lemma twoThresholdBDStationary_apply (γ₀ γ₁ γ : ℝ) (n : ℕ) :
    twoThresholdBDStationary γ₀ γ₁ γ n =
      if 0 ≤ γ₀ ∧ 0 ≤ γ₁ ∧ 0 ≤ γ ∧ γ < 1 then match n with
        | 0 => (1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)
        | 1 => γ₀ * ((1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁))
        | k + 2 => γ₀ * γ₁ * γ ^ k * ((1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁))
      else 0 := rfl

/-- Empty-queue probability `twoThresholdBDStationary γ₀ γ₁ γ 0` in the subcritical regime. -/
theorem twoThresholdBDStationary_zero {γ₀ γ₁ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    twoThresholdBDStationary γ₀ γ₁ γ 0 = (1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁) := by
  simp [hγ₀, hγ₁, hγ0, hγ1]

/-- State-`1` probability `twoThresholdBDStationary γ₀ γ₁ γ 1` in the subcritical regime. -/
theorem twoThresholdBDStationary_one {γ₀ γ₁ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    twoThresholdBDStationary γ₀ γ₁ γ 1 = γ₀ * ((1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)) := by
  simp [hγ₀, hγ₁, hγ0, hγ1]

/-- Geometric tail probability `twoThresholdBDStationary γ₀ γ₁ γ (k + 2)` when subcritical. -/
theorem twoThresholdBDStationary_add_two {γ₀ γ₁ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : ℕ) : twoThresholdBDStationary γ₀ γ₁ γ (k + 2) =
      γ₀ * γ₁ * γ ^ k * ((1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)) := by
  simp [hγ₀, hγ₁, hγ0, hγ1]

/-- State-`1` factorization `twoThresholdBDStationary γ₀ γ₁ γ 1 = γ₀ * π(0)`. -/
lemma twoThresholdBDStationary_one_eq_mul_zero (γ₀ γ₁ γ : ℝ) :
    twoThresholdBDStationary γ₀ γ₁ γ 1 = γ₀ * twoThresholdBDStationary γ₀ γ₁ γ 0 := by
  rw [twoThresholdBDStationary_apply, twoThresholdBDStationary_apply]
  split_ifs <;> simp

/-- Geometric tail factorization `twoThresholdBDStationary γ₀ γ₁ γ (k + 2) = γ₀ * γ₁ * γ ^ k *
π(0)`. -/
lemma twoThresholdBDStationary_add_two_eq_mul_zero (γ₀ γ₁ γ : ℝ) (k : ℕ) :
    twoThresholdBDStationary γ₀ γ₁ γ (k + 2) =
      γ₀ * γ₁ * γ ^ k * twoThresholdBDStationary γ₀ γ₁ γ 0 := by
  rw [twoThresholdBDStationary_apply, twoThresholdBDStationary_apply]
  split_ifs <;> simp

/-- Pointwise nonnegativity of `twoThresholdBDStationary γ₀ γ₁ γ n`. -/
theorem twoThresholdBDStationary_nonneg (γ₀ γ₁ γ : ℝ) (n : ℕ) :
    0 ≤ twoThresholdBDStationary γ₀ γ₁ γ n := by
  rw [twoThresholdBDStationary_apply]
  split_ifs with h
  · obtain ⟨hγ₀, hγ₁, hγ0, hγ1⟩ := h
    have hp₀ : 0 ≤ (1 - γ) / (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁) :=
      div_nonneg (sub_nonneg.mpr hγ1.le) (twoThresholdDenom_pos hγ₀ hγ₁ hγ1).le
    rcases n with _ | _ | k
    · exact hp₀
    · exact mul_nonneg hγ₀ hp₀
    · exact mul_nonneg (mul_nonneg (mul_nonneg hγ₀ hγ₁) (pow_nonneg hγ0 k)) hp₀
  · exact le_rfl

/-- In the subcritical regime `0 ≤ γ₀, γ₁` and `0 ≤ γ < 1`, `twoThresholdBDStationary` sums to `1`.
-/
theorem hasSum_twoThresholdBDStationary {γ₀ γ₁ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : HasSum (twoThresholdBDStationary γ₀ γ₁ γ) 1 := by
  set D := 1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁
  have hD : D ≠ 0 := (twoThresholdDenom_pos hγ₀ hγ₁ hγ1).ne'
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  -- Step 1: Split off states `0, 1` and reduce to the geometric series on `k + 2`.
  rw [← hasSum_nat_add_iff' 2]
  have hfn : (fun k : ℕ ↦ twoThresholdBDStationary γ₀ γ₁ γ (k + 2)) =
      fun k : ℕ ↦ (γ₀ * γ₁ * ((1 - γ) / D)) * γ ^ k := by
    ext k
    rw [twoThresholdBDStationary_add_two hγ₀ hγ₁ hγ0 hγ1 k]
    ring
  rw [hfn, Finset.sum_range_succ, Finset.sum_range_one,
    twoThresholdBDStationary_zero hγ₀ hγ₁ hγ0 hγ1, twoThresholdBDStationary_one hγ₀ hγ₁ hγ0 hγ1]
  -- Step 2: Evaluate the scaled geometric series sum `(1 - γ)⁻¹`.
  have hgeom := (hasSum_geometric_of_lt_one hγ0 hγ1).mul_left (γ₀ * γ₁ * ((1 - γ) / D))
  have hval : γ₀ * γ₁ * ((1 - γ) / D) * (1 - γ)⁻¹ =
      1 - ((1 - γ) / D + γ₀ * ((1 - γ) / D)) := by
    field_simp [hD, h1γ]
    dsimp [D]
    ring
  rwa [hval] at hgeom

/-- Subcritical normalization identity `∑' n, twoThresholdBDStationary γ₀ γ₁ γ n = 1`. -/
theorem tsum_twoThresholdBDStationary {γ₀ γ₁ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : (∑' n : ℕ, twoThresholdBDStationary γ₀ γ₁ γ n) = 1 :=
  (hasSum_twoThresholdBDStationary hγ₀ hγ₁ hγ0 hγ1).tsum_eq

/-- `HasSum` formula for the subcritical mean queue length of `twoThresholdBDStationary`. -/
theorem hasSum_twoThresholdBDStationary_mean {γ₀ γ₁ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * twoThresholdBDStationary γ₀ γ₁ γ n)
      ((γ₀ * (1 - γ) ^ 2 + γ₀ * γ₁ * (2 - γ)) /
        ((1 - γ) * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁))) := by
  set D := 1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁
  have hD : D ≠ 0 := (twoThresholdDenom_pos hγ₀ hγ₁ hγ1).ne'
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  -- Step 1: Shift the mean series by `2` and combine `k * γ^k` with `2 * γ^k`.
  rw [← hasSum_nat_add_iff' 2]
  have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hγ0]
  have hk_sum := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left
    (γ₀ * γ₁ * ((1 - γ) / D))).add
    ((hasSum_geometric_of_lt_one hγ0 hγ1).mul_left (2 * γ₀ * γ₁ * ((1 - γ) / D)))
  have hfn : (fun k : ℕ ↦ γ₀ * γ₁ * ((1 - γ) / D) * ((k : ℝ) * γ ^ k) +
        2 * γ₀ * γ₁ * ((1 - γ) / D) * γ ^ k) =
      fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * twoThresholdBDStationary γ₀ γ₁ γ (k + 2) := by
    ext k
    rw [twoThresholdBDStationary_add_two hγ₀ hγ₁ hγ0 hγ1 k]
    push_cast
    ring
  rw [hfn] at hk_sum
  -- Step 2: Subtract the `n = 0, 1` prefix terms and simplify the closed form.
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one,
    one_mul, twoThresholdBDStationary_one hγ₀ hγ₁ hγ0 hγ1]
  have hval : γ₀ * γ₁ * ((1 - γ) / D) * (γ / (1 - γ) ^ 2) +
        2 * γ₀ * γ₁ * ((1 - γ) / D) * (1 - γ)⁻¹ =
      (γ₀ * (1 - γ) ^ 2 + γ₀ * γ₁ * (2 - γ)) / ((1 - γ) * D) - γ₀ * ((1 - γ) / D) := by
    field_simp [hD, h1γ]
    ring
  rwa [hval] at hk_sum

/-- Closed-form subcritical stationary mean queue length of `twoThresholdBDStationary`. -/
theorem tsum_twoThresholdBDStationary_mean {γ₀ γ₁ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∑' n : ℕ, (n : ℝ) * twoThresholdBDStationary γ₀ γ₁ γ n) =
      (γ₀ * (1 - γ) ^ 2 + γ₀ * γ₁ * (2 - γ)) / ((1 - γ) * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)) :=
  (hasSum_twoThresholdBDStationary_mean hγ₀ hγ₁ hγ0 hγ1).tsum_eq

/-- One-threshold empty-queue specialization (`γ₁ = γ`, with `0 ≤ γ₀` and `0 ≤ γ < 1`). -/
theorem twoThresholdBDStationary_self_zero {γ₀ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    twoThresholdBDStationary γ₀ γ γ 0 = (1 - γ) / (1 - γ + γ₀) := by
  rw [twoThresholdBDStationary_zero hγ₀ hγ0 hγ0 hγ1]
  congr 1
  ring

/-- One-threshold positive-queue specialization (`γ₁ = γ`, with `0 ≤ γ₀` and `0 ≤ γ < 1`). -/
theorem twoThresholdBDStationary_self_succ {γ₀ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (n : ℕ) : twoThresholdBDStationary γ₀ γ γ (n + 1) = γ₀ * (1 - γ) * γ ^ n / (1 - γ + γ₀) := by
  rcases n with _ | k
  · rw [zero_add, twoThresholdBDStationary_one_eq_mul_zero,
      twoThresholdBDStationary_self_zero hγ₀ hγ0 hγ1, pow_zero]
    ring
  · rw [twoThresholdBDStationary_add_two_eq_mul_zero,
      twoThresholdBDStationary_self_zero hγ₀ hγ0 hγ1, pow_succ']
    ring

/-- One-threshold `HasSum` mean queue-length formula (`γ₁ = γ`, `0 ≤ γ₀`, `0 ≤ γ < 1`). -/
theorem hasSum_twoThresholdBDStationary_self_mean {γ₀ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : HasSum (fun n : ℕ ↦ (n : ℝ) * twoThresholdBDStationary γ₀ γ γ n)
      (γ₀ / ((1 - γ) * (1 - γ + γ₀))) := by
  have h := hasSum_twoThresholdBDStationary_mean hγ₀ hγ0 hγ0 hγ1
  have hval : (γ₀ * (1 - γ) ^ 2 + γ₀ * γ * (2 - γ)) /
        ((1 - γ) * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ)) =
      γ₀ / ((1 - γ) * (1 - γ + γ₀)) := by
    congr 1 <;> ring
  rwa [hval] at h

/-- One-threshold closed-form mean queue length (`γ₁ = γ`, `0 ≤ γ₀`, `0 ≤ γ < 1`). -/
theorem tsum_twoThresholdBDStationary_self_mean {γ₀ γ : ℝ} (hγ₀ : 0 ≤ γ₀) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : (∑' n : ℕ, (n : ℝ) * twoThresholdBDStationary γ₀ γ γ n) =
      γ₀ / ((1 - γ) * (1 - γ + γ₀)) :=
  (hasSum_twoThresholdBDStationary_self_mean hγ₀ hγ0 hγ1).tsum_eq

/-- Product weight formula `discreteBDWeight α β (k + 2) = γ₀ * γ₁ * γ ^ k` under two-threshold
step ratios. -/
lemma discreteBDWeight_of_two_threshold_add_two {α β : ℕ → ℝ} {γ₀ γ₁ γ : ℝ}
    (h0 : discreteBDRatio α β 0 = γ₀) (h1 : discreteBDRatio α β 1 = γ₁)
    (hge : ∀ j, 2 ≤ j → discreteBDRatio α β j = γ) :
    ∀ k : ℕ, discreteBDWeight α β (k + 2) = γ₀ * γ₁ * γ ^ k
  | 0 => by rw [zero_add, discreteBDWeight_succ, discreteBDWeight_one, h0, h1, pow_zero, mul_one]
  | k + 1 => by
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, discreteBDWeight_succ,
      discreteBDWeight_of_two_threshold_add_two h0 h1 hge k, hge (k + 2) (by omega), pow_succ]
    ring

/-- Exact `HasSum` of `discreteBDWeight α β` for subcritical two-threshold step ratios. -/
theorem hasSum_discreteBDWeight_of_two_threshold {α β : ℕ → ℝ} {γ₀ γ₁ γ : ℝ}
    (h0 : discreteBDRatio α β 0 = γ₀) (h1 : discreteBDRatio α β 1 = γ₁)
    (hge : ∀ j, 2 ≤ j → discreteBDRatio α β j = γ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    HasSum (discreteBDWeight α β) ((1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁) / (1 - γ)) := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  rw [← hasSum_nat_add_iff' 2]
  have hfn : (fun k : ℕ ↦ discreteBDWeight α β (k + 2)) = fun k : ℕ ↦ (γ₀ * γ₁) * γ ^ k := by
    ext k
    rw [discreteBDWeight_of_two_threshold_add_two h0 h1 hge k, mul_assoc]
  rw [hfn, Finset.sum_range_succ, Finset.sum_range_one, discreteBDWeight_zero,
    discreteBDWeight_one, h0]
  have hgeom := (hasSum_geometric_of_lt_one hγ0 hγ1).mul_left (γ₀ * γ₁)
  have hval : γ₀ * γ₁ * (1 - γ)⁻¹ =
      (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁) / (1 - γ) - (1 + γ₀) := by
    field_simp [h1γ]
    ring
  rwa [hval] at hgeom

/-- Summability of `discreteBDWeight α β` whenever step ratios stabilize to `γ ∈ [0, 1)` (`j ≥ 2`).
-/
theorem summable_discreteBDWeight_of_two_threshold {α β : ℕ → ℝ} {γ₀ γ₁ γ : ℝ}
    (h0 : discreteBDRatio α β 0 = γ₀) (h1 : discreteBDRatio α β 1 = γ₁)
    (hge : ∀ j, 2 ≤ j → discreteBDRatio α β j = γ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable (discreteBDWeight α β) :=
  (hasSum_discreteBDWeight_of_two_threshold h0 h1 hge hγ0 hγ1).summable

/-- Closed-form normalization constant `discreteBDNormConst α β` under two-threshold step ratios. -/
theorem discreteBDNormConst_of_two_threshold {α β : ℕ → ℝ} {γ₀ γ₁ γ : ℝ}
    (h0 : discreteBDRatio α β 0 = γ₀) (h1 : discreteBDRatio α β 1 = γ₁)
    (hge : ∀ j, 2 ≤ j → discreteBDRatio α β j = γ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    discreteBDNormConst α β = (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁) / (1 - γ) :=
  (hasSum_discreteBDWeight_of_two_threshold h0 h1 hge hγ0 hγ1).tsum_eq

/-- Nonnegativity of `discreteBDRatio α β` under nonnegative two-threshold step ratios. -/
lemma discreteBDRatio_nonneg_of_two_threshold {α β : ℕ → ℝ} {γ₀ γ₁ γ : ℝ}
    (h0 : discreteBDRatio α β 0 = γ₀) (h1 : discreteBDRatio α β 1 = γ₁)
    (hge : ∀ j, 2 ≤ j → discreteBDRatio α β j = γ) (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) (hγ0 : 0 ≤ γ) :
    ∀ j : ℕ, 0 ≤ discreteBDRatio α β j
  | 0 => h0 ▸ hγ₀
  | 1 => h1 ▸ hγ₁
  | j + 2 => hge (j + 2) (by omega) ▸ hγ0

/-- Exact bridge identifying `discreteBDStationary α β` with `twoThresholdBDStationary γ₀ γ₁ γ`
under subcritical two-threshold step ratios. -/
theorem discreteBDStationary_eq_twoThresholdBDStationary {α β : ℕ → ℝ} {γ₀ γ₁ γ : ℝ}
    (h0 : discreteBDRatio α β 0 = γ₀) (h1 : discreteBDRatio α β 1 = γ₁)
    (hge : ∀ j, 2 ≤ j → discreteBDRatio α β j = γ)
    (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) :
    discreteBDStationary α β n = twoThresholdBDStationary γ₀ γ₁ γ n := by
  have hγ_nn := discreteBDRatio_nonneg_of_two_threshold h0 h1 hge hγ₀ hγ₁ hγ0
  have hsum := summable_discreteBDWeight_of_two_threshold h0 h1 hge hγ0 hγ1
  have hD : 1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁ ≠ 0 := (twoThresholdDenom_pos hγ₀ hγ₁ hγ1).ne'
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  rw [discreteBDStationary_of_summable hγ_nn hsum n,
    discreteBDNormConst_of_two_threshold h0 h1 hge hγ0 hγ1]
  rcases n with _ | _ | k
  · rw [discreteBDWeight_zero, twoThresholdBDStationary_zero hγ₀ hγ₁ hγ0 hγ1]
    field_simp [hD, h1γ]
  · rw [discreteBDWeight_one, h0, twoThresholdBDStationary_one hγ₀ hγ₁ hγ0 hγ1]
    field_simp [hD, h1γ]
  · rw [discreteBDWeight_of_two_threshold_add_two h0 h1 hge k,
      twoThresholdBDStationary_add_two hγ₀ hγ₁ hγ0 hγ1 k]
    field_simp [hD, h1γ]

/-- `HasSum` mean queue length of `discreteBDStationary α β` under two-threshold step ratios. -/
theorem hasSum_discreteBDStationary_mean_of_two_threshold {α β : ℕ → ℝ} {γ₀ γ₁ γ : ℝ}
    (h0 : discreteBDRatio α β 0 = γ₀) (h1 : discreteBDRatio α β 1 = γ₁)
    (hge : ∀ j, 2 ≤ j → discreteBDRatio α β j = γ)
    (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * discreteBDStationary α β n)
      ((γ₀ * (1 - γ) ^ 2 + γ₀ * γ₁ * (2 - γ)) /
        ((1 - γ) * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁))) := by
  have hfn : (fun n : ℕ ↦ (n : ℝ) * discreteBDStationary α β n) =
      fun n : ℕ ↦ (n : ℝ) * twoThresholdBDStationary γ₀ γ₁ γ n := by
    ext n
    rw [discreteBDStationary_eq_twoThresholdBDStationary h0 h1 hge hγ₀ hγ₁ hγ0 hγ1 n]
  rw [hfn]
  exact hasSum_twoThresholdBDStationary_mean hγ₀ hγ₁ hγ0 hγ1

/-- Closed-form mean queue length of `discreteBDStationary α β` under two-threshold step ratios. -/
theorem tsum_discreteBDStationary_mean_of_two_threshold {α β : ℕ → ℝ} {γ₀ γ₁ γ : ℝ}
    (h0 : discreteBDRatio α β 0 = γ₀) (h1 : discreteBDRatio α β 1 = γ₁)
    (hge : ∀ j, 2 ≤ j → discreteBDRatio α β j = γ)
    (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∑' n : ℕ, (n : ℝ) * discreteBDStationary α β n) =
      (γ₀ * (1 - γ) ^ 2 + γ₀ * γ₁ * (2 - γ)) / ((1 - γ) * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)) :=
  (hasSum_discreteBDStationary_mean_of_two_threshold h0 h1 hge hγ₀ hγ₁ hγ0 hγ1).tsum_eq

/-- Bochner integral mean queue length on `discreteBDStationaryMeasure` for two-threshold ratios. -/
theorem integral_discreteBDStationaryMeasure_mean_of_two_threshold {α β : ℕ → ℝ} {γ₀ γ₁ γ : ℝ}
    (h0 : discreteBDRatio α β 0 = γ₀) (h1 : discreteBDRatio α β 1 = γ₁)
    (hge : ∀ j, 2 ≤ j → discreteBDRatio α β j = γ)
    (hγ₀ : 0 ≤ γ₀) (hγ₁ : 0 ≤ γ₁) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∫ n : ℕ, (n : ℝ) ∂(discreteBDStationaryMeasure
        (discreteBDRatio_nonneg_of_two_threshold h0 h1 hge hγ₀ hγ₁ hγ0)
        (summable_discreteBDWeight_of_two_threshold h0 h1 hge hγ0 hγ1)) =
      (γ₀ * (1 - γ) ^ 2 + γ₀ * γ₁ * (2 - γ)) / ((1 - γ) * (1 - γ + γ₀ - γ₀ * γ + γ₀ * γ₁)) := by
  set μ := discreteBDStationaryMeasure
    (discreteBDRatio_nonneg_of_two_threshold h0 h1 hge hγ₀ hγ₁ hγ0)
    (summable_discreteBDWeight_of_two_threshold h0 h1 hge hγ0 hγ1)
  have hmean := hasSum_discreteBDStationary_mean_of_two_threshold h0 h1 hge hγ₀ hγ₁ hγ0 hγ1
  have hint_dirac : Integrable (fun n : ℕ ↦ (n : ℝ))
      (Measure.sum fun n : ℕ ↦ μ {n} • Measure.dirac n) := by
    refine integrable_sum_dirac (fun n ↦ measure_ne_top μ {n}) ?_
    have heq : (fun n : ℕ ↦ (μ {n}).toReal * ‖(n : ℝ)‖) =
        fun n : ℕ ↦ (n : ℝ) * discreteBDStationary α β n := by
      ext n
      rw [← measureReal_def, discreteBDStationaryMeasure_real_singleton,
        Real.norm_of_nonneg (Nat.cast_nonneg n), mul_comm]
    rw [heq]
    exact hmean.summable
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) μ := by
    rwa [Measure.sum_smul_dirac μ] at hint_dirac
  rw [integral_countable hint]
  have heq2 : (fun n : ℕ ↦ μ.real {n} • (n : ℝ)) =
      fun n : ℕ ↦ (n : ℝ) * discreteBDStationary α β n := by
    ext n
    rw [discreteBDStationaryMeasure_real_singleton, smul_eq_mul, mul_comm]
  rw [heq2, hmean.tsum_eq]

/-- Homogeneous transition weight bridge to `slottedBernoulliTransition p q`. -/
theorem discreteBDTransition_const (p q : ℝ) (x y : ℕ) :
    discreteBDTransition (fun _ ↦ p) (fun _ ↦ q) x y = slottedBernoulliTransition p q x y := by
  rcases x with _ | n <;> [rw [discreteBDTransition_zero, slottedBernoulliTransition_zero];
    rw [discreteBDTransition_succ, slottedBernoulliTransition_succ]] <;> split_ifs <;> ring

/-- Homogeneous transition kernel bridge to `slottedBernoulliKernel p q`. -/
theorem discreteBDKernel_const (p q : unitInterval) :
    discreteBDKernel (fun _ : ℕ ↦ ⟨p.property.1, p.property.2⟩)
        (fun _ : ℕ ↦ ⟨q.property.1, q.property.2⟩) =
      slottedBernoulliKernel p q := by
  refine Kernel.ext fun x ↦ Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [discreteBDKernel_apply_singleton, slottedBernoulliKernel_apply_singleton,
    discreteBDTransition_const]

/-- Homogeneous step-ratio bridge to `slottedBernoulliTrafficRatio p q`. -/
@[simp] theorem discreteBDRatio_const (p q : ℝ) (j : ℕ) :
    discreteBDRatio (fun _ ↦ p) (fun _ ↦ q) j = slottedBernoulliTrafficRatio p q := by
  rw [discreteBDRatio_apply, slottedBernoulliTrafficRatio_apply]

/-- Homogeneous product weight bridge to `(slottedBernoulliTrafficRatio p q) ^ n`. -/
@[simp] theorem discreteBDWeight_const (p q : ℝ) (n : ℕ) :
    discreteBDWeight (fun _ ↦ p) (fun _ ↦ q) n = (slottedBernoulliTrafficRatio p q) ^ n := by
  rw [discreteBDWeight_def]
  simp_rw [discreteBDRatio_const]
  rw [Finset.prod_const, card_range]

/-- Homogeneous specialization of `twoThresholdBDStationary` to `slottedBernoulliStationary p q`. -/
theorem twoThresholdBDStationary_eq_slottedBernoulliStationary {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (n : ℕ) :
    twoThresholdBDStationary (slottedBernoulliTrafficRatio p q)
      (slottedBernoulliTrafficRatio p q) (slottedBernoulliTrafficRatio p q) n =
      slottedBernoulliStationary p q n := by
  obtain ⟨hρ0, hρ1⟩ := slottedBernoulliTrafficRatio_bounds hp0 hpq hq1
  rw [slottedBernoulliStationary_of_subcritical hp0 hpq hq1 n]
  rcases n with _ | m
  · rw [twoThresholdBDStationary_self_zero hρ0 hρ0 hρ1, sub_add_cancel, div_one, pow_zero, mul_one]
  · rw [twoThresholdBDStationary_self_succ hρ0 hρ0 hρ1 m, sub_add_cancel, div_one, pow_succ]
    ring

/-- Homogeneous stationary distribution bridge to `slottedBernoulliStationary p q`. -/
theorem discreteBDStationary_const {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) (n : ℕ) :
    discreteBDStationary (fun _ ↦ p) (fun _ ↦ q) n = slottedBernoulliStationary p q n := by
  obtain ⟨hρ0, hρ1⟩ := slottedBernoulliTrafficRatio_bounds hp0 hpq hq1
  rw [discreteBDStationary_eq_twoThresholdBDStationary (discreteBDRatio_const p q 0)
    (discreteBDRatio_const p q 1) (fun j _ ↦ discreteBDRatio_const p q j) hρ0 hρ0 hρ0 hρ1 n,
    twoThresholdBDStationary_eq_slottedBernoulliStationary hp0 hpq hq1 n]

/-- Homogeneous stationary measure bridge to `slottedBernoulliStationaryMeasure`. -/
theorem discreteBDStationaryMeasure_const {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1) :
    discreteBDStationaryMeasure
      (fun j ↦ (discreteBDRatio_const p q j).symm ▸
        (slottedBernoulliTrafficRatio_bounds hp0 hpq hq1).1)
      (summable_discreteBDWeight_of_two_threshold (discreteBDRatio_const p q 0)
        (discreteBDRatio_const p q 1) (fun j _ ↦ discreteBDRatio_const p q j)
        (slottedBernoulliTrafficRatio_bounds hp0 hpq hq1).1
        (slottedBernoulliTrafficRatio_bounds hp0 hpq hq1).2) =
      slottedBernoulliStationaryMeasure hp0 hpq hq1 := by
  rw [Measure.ext_iff_singleton]
  intro n
  rw [discreteBDStationaryMeasure_apply_singleton,
    slottedBernoulliStationaryMeasure_apply_singleton, discreteBDStationary_const hp0 hpq hq1 n]

end TwoThresholdGeometricAndSlottedBernoulli

/-! ### 4. Benchmarks and Sharpness -/

section NonVacuityAndSharpness

/-- Concrete subcritical benchmark (`p = 1 / 4`, `q = 3 / 4`): `discreteBDWeight` is summable with
normalization constant `9 / 8`, stationary law `(8 / 9) * (1 / 9) ^ n`, and mean `1 / 8`. -/
theorem discreteBDStationary_quarter_threeQuarters :
    Summable (discreteBDWeight (fun _ : ℕ ↦ (1 / 4 : ℝ)) (fun _ : ℕ ↦ (3 / 4 : ℝ))) ∧
      discreteBDNormConst (fun _ : ℕ ↦ (1 / 4 : ℝ)) (fun _ : ℕ ↦ (3 / 4 : ℝ)) = 9 / 8 ∧
      (∀ n : ℕ, discreteBDStationary (fun _ : ℕ ↦ (1 / 4 : ℝ)) (fun _ : ℕ ↦ (3 / 4 : ℝ)) n =
        (8 / 9 : ℝ) * (1 / 9 : ℝ) ^ n) ∧
      (∑' n : ℕ, (n : ℝ) *
        discreteBDStationary (fun _ : ℕ ↦ (1 / 4 : ℝ)) (fun _ : ℕ ↦ (3 / 4 : ℝ)) n) = 1 / 8 := by
  have hratio : ∀ j : ℕ,
      discreteBDRatio (fun _ : ℕ ↦ (1 / 4 : ℝ)) (fun _ : ℕ ↦ (3 / 4 : ℝ)) j = 1 / 9 := fun j ↦ by
    rw [discreteBDRatio_apply]
    norm_num
  have hsum := summable_discreteBDWeight_of_two_threshold (hratio 0) (hratio 1)
    (fun j _ ↦ hratio j) (by norm_num) (by norm_num)
  have hZ : discreteBDNormConst (fun _ : ℕ ↦ (1 / 4 : ℝ)) (fun _ : ℕ ↦ (3 / 4 : ℝ)) = 9 / 8 := by
    rw [discreteBDNormConst_of_two_threshold (hratio 0) (hratio 1) (fun j _ ↦ hratio j)
      (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hsum, hZ, fun n ↦ ?_, ?_⟩
  · rw [discreteBDStationary_const (by norm_num) (by norm_num) (by norm_num) n,
      slottedBernoulliStationary_of_subcritical (by norm_num) (by norm_num) (by norm_num) n,
      slottedBernoulliTrafficRatio_apply]
    norm_num
  · rw [tsum_discreteBDStationary_mean_of_two_threshold (hratio 0) (hratio 1)
      (fun j _ ↦ hratio j) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- Critical sharpness witness (`p = q = 1 / 2`): `discreteBDWeight` fails to be summable. -/
theorem not_summable_discreteBDWeight_half_half :
    ¬ Summable (discreteBDWeight (fun _ : ℕ ↦ (1 / 2 : ℝ)) (fun _ : ℕ ↦ (1 / 2 : ℝ))) := by
  intro hsum
  have hw : discreteBDWeight (fun _ : ℕ ↦ (1 / 2 : ℝ)) (fun _ : ℕ ↦ (1 / 2 : ℝ)) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    rw [discreteBDWeight_const, slottedBernoulliTrafficRatio_apply]
    norm_num
  rw [hw] at hsum
  exact absurd (tendsto_nhds_unique hsum.tendsto_cofinite_zero tendsto_const_nhds) zero_ne_one

/-- Critical sharpness witness (`p = q = 1 / 2`): there exist parameters `α, β : ℕ → ℝ` satisfying
`0 ≤ α n < 1`, `0 ≤ β 0 ≤ 1`, and `0 < β (n + 1) ≤ 1` whose product weights are not summable. -/
theorem exists_bounds_not_summable_discreteBDWeight :
    ∃ α β : ℕ → ℝ, (∀ n, 0 ≤ α n ∧ α n < 1) ∧ (0 ≤ β 0 ∧ β 0 ≤ 1) ∧
      (∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1) ∧ ¬ Summable (discreteBDWeight α β) :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ by constructor <;> norm_num,
    by constructor <;> norm_num, fun _ ↦ by constructor <;> norm_num,
    not_summable_discreteBDWeight_half_half⟩

/-- Critical non-existence witness (`p = q = 1 / 2`): without `Summable (discreteBDWeight α β)`,
no sequence `ν : ℕ → ℝ` with `HasSum ν 1` solves the global balance equations. -/
theorem not_exists_global_balance_half_half :
    ¬ ∃ ν : ℕ → ℝ, HasSum ν 1 ∧
      ∀ y : ℕ, (∑' x : ℕ, ν x *
        discreteBDTransition (fun _ : ℕ ↦ (1 / 2 : ℝ)) (fun _ : ℕ ↦ (1 / 2 : ℝ)) x y) = ν y := by
  rintro ⟨ν, hν_sum, hgb⟩
  have hcut := (isDiscreteBDCutBalanced_iff_global_balance _ _ ν).mpr hgb
  have hprop := eq_mul_discreteBDWeight_of_isDiscreteBDCutBalanced
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hcut
  have hconst : ν = fun _ : ℕ ↦ ν 0 := by
    ext n
    rw [hprop n, discreteBDWeight_const, slottedBernoulliTrafficRatio_apply]
    norm_num
  rw [hconst] at hν_sum
  have hzero : ν 0 = 0 :=
    (tendsto_nhds_unique hν_sum.summable.tendsto_cofinite_zero tendsto_const_nhds).symm
  rw [hzero] at hν_sum
  exact one_ne_zero (hν_sum.unique hasSum_zero)

/-- Non-homogeneous two-threshold witness with distinct step ratios `γ₀ = 3 / 2 > 1`,
`γ₁ = 8 / 27`, and `γ = 1 / 9 < 1`. -/
theorem exists_two_threshold_nonhomogeneous_discreteBDStationary :
    ∃ α β : ℕ → ℝ, (∀ n, 0 ≤ α n ∧ α n < 1) ∧ (0 ≤ β 0 ∧ β 0 ≤ 1) ∧
      (∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1) ∧ discreteBDRatio α β 0 = 3 / 2 ∧
      discreteBDRatio α β 1 = 8 / 27 ∧ (∀ j, 2 ≤ j → discreteBDRatio α β j = 1 / 9) ∧
      Summable (discreteBDWeight α β) ∧
      IsDiscreteBDCutBalanced α β (discreteBDStationary α β) := by
  let α : ℕ → ℝ | 0 => 1 / 2 | 1 => 1 / 3 | _ + 2 => 1 / 4
  let β : ℕ → ℝ | 0 => 0 | 1 => 1 / 2 | _ + 2 => 3 / 4
  have hα : ∀ n, 0 ≤ α n ∧ α n < 1 := by
    rintro (_ | _ | _) <;> dsimp [α] <;> constructor <;> norm_num
  have hβ0 : 0 ≤ β 0 ∧ β 0 ≤ 1 := by dsimp [β]; constructor <;> norm_num
  have hβ_pos : ∀ n, 0 < β (n + 1) ∧ β (n + 1) ≤ 1 := by
    rintro (_ | _) <;> dsimp [β] <;> constructor <;> norm_num
  have h0 : discreteBDRatio α β 0 = 3 / 2 := by
    rw [discreteBDRatio_apply]
    dsimp [α, β]
    norm_num
  have h1 : discreteBDRatio α β 1 = 8 / 27 := by
    rw [discreteBDRatio_apply]
    dsimp [α, β]
    norm_num
  have hge : ∀ j, 2 ≤ j → discreteBDRatio α β j = 1 / 9 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [discreteBDRatio_apply]
    dsimp [α, β]
    norm_num
  have hsum := summable_discreteBDWeight_of_two_threshold h0 h1 hge (by norm_num) (by norm_num)
  exact ⟨α, β, hα, hβ0, hβ_pos, h0, h1, hge, hsum,
    isDiscreteBDCutBalanced_discreteBDStationary hα hβ0 hβ_pos hsum⟩

private lemma invariant_dirac_of_transition_eq_one {α β : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1) (x₀ : ℕ)
    (hself : ∀ y : ℕ, discreteBDTransition α β x₀ y = if y = x₀ then 1 else 0) :
    (discreteBDKernel hα hβ).Invariant (Measure.dirac x₀) := by
  rw [Kernel.invariant_iff_singleton]
  intro y
  rw [tsum_eq_single x₀ fun x hx ↦ by
    rw [Measure.dirac_apply' x₀ (measurableSet_singleton x)]
    simp [hx]]
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton x₀), one_mul,
    discreteBDKernel_apply_singleton, hself y,
    Measure.dirac_apply' x₀ (measurableSet_singleton y)]
  split_ifs with hy <;> simp [hy]

/-- Hypothesis-sharpness witness for `α n < 1` in stationary uniqueness: when `α 1 = 1` blocks
downward transitions from state `1`, `discreteBDKernel` admits two distinct invariant probability
measures (`Measure.dirac 0` and `Measure.dirac 1`). -/
theorem exists_ne_invariant_discreteBDKernel_of_alpha_eq_one :
    ∃ (α β : ℕ → ℝ) (hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1) (hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1),
      (discreteBDKernel hα hβ).Invariant (Measure.dirac 0) ∧
      (discreteBDKernel hα hβ).Invariant (Measure.dirac 1) ∧
      (Measure.dirac 0 : Measure ℕ) ≠ Measure.dirac 1 := by
  let α : ℕ → ℝ | 0 => 0 | 1 => 1 | _ + 2 => 0
  let β : ℕ → ℝ := fun _ ↦ 1
  have hα : ∀ n, 0 ≤ α n ∧ α n ≤ 1 := by
    rintro (_ | _ | _) <;> dsimp [α] <;> constructor <;> norm_num
  have hβ : ∀ n, 0 ≤ β n ∧ β n ≤ 1 := fun _ ↦ by dsimp [β]; constructor <;> norm_num
  refine ⟨α, β, hα, hβ, ?_, ?_, ?_⟩
  · refine invariant_dirac_of_transition_eq_one hα hβ 0 fun y ↦ ?_
    rw [discreteBDTransition_zero]
    rcases y with _ | _ | k <;> simp [α, β]
  · refine invariant_dirac_of_transition_eq_one hα hβ 1 fun y ↦ ?_
    rw [discreteBDTransition_succ]
    rcases y with _ | _ | k <;> simp [α, β]
  · intro heq
    have h0 := congrArg (fun μ : Measure ℕ ↦ μ {0}) heq
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton 0),
      Measure.dirac_apply' 1 (measurableSet_singleton 0)] at h0
    simp at h0

end NonVacuityAndSharpness

end ProbabilityTheory
