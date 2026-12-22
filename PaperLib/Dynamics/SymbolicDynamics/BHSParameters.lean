/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berger–Hoffman–Sidoravicius Hierarchical Parameter Schedule

This module defines the recursive parameter schedule of Berger, Hoffman, and Sidoravicius for
hierarchical block constructions in symbolic dynamics, together with its deterministic growth,
monotonicity, mark- and gap-failure, binomial-tail, Hoeffding-error, and $\ell^{2+\varepsilon}$
summability bounds.

## Main definitions

* `PaperLib.SymbolicDynamics.FullShift.bhsParamOfEps`: integer parameter $P(\varepsilon) \ge 32$
  calibrated to $\varepsilon > 0$ (clamped to $32$ for $\varepsilon \le 0$).
* `PaperLib.SymbolicDynamics.FullShift.bhsGrowthExp`: base growth exponent $A(P) = 16 P$.
* `PaperLib.SymbolicDynamics.FullShift.bhsQCount`,
  `PaperLib.SymbolicDynamics.FullShift.bhsOpenCard`: odd branching factors $q_k(P)$ and cumulative
  products $m_k(P) = \prod_{r=1}^k q_r(P)$.
* `PaperLib.SymbolicDynamics.FullShift.bhsLen`,
  `PaperLib.SymbolicDynamics.FullShift.bhsBegCap`,
  `PaperLib.SymbolicDynamics.FullShift.bhsRunLen`,
  `PaperLib.SymbolicDynamics.FullShift.bhsLookback`: block lengths $L_k$, beginning capacities
  $Q_k$, marker run lengths $a_k$, and lookback radii $L_k + a_k + 2$.
* `PaperLib.SymbolicDynamics.FullShift.bhsBias`,
  `PaperLib.SymbolicDynamics.FullShift.bhsMarkProb`: level-$k$ bias schedule $\alpha_k$ and
  marker probability $p_k = 2^{-(a_k + 1)}$.

## Main results

* `PaperLib.SymbolicDynamics.FullShift.bhsBegCap_mul_bhsMarkProb_le`,
  `PaperLib.SymbolicDynamics.FullShift.bhsGapFail_le`,
  `PaperLib.SymbolicDynamics.FullShift.bhsBinomFail_le`: exponential marker-collision,
  gap-failure, and binomial-tail bounds.
* `PaperLib.SymbolicDynamics.FullShift.summable_bhsLookback_mul_bias_pow`: $\ell^{2+\varepsilon}$
  summability of lookback-weighted biases.
* `PaperLib.SymbolicDynamics.FullShift.summable_bhsHoeffding_error`: summability of Hoeffding
  error bounds $\exp(-m_k \alpha_{k+1}^2)$.
* `PaperLib.SymbolicDynamics.FullShift.summable_bhsLen_mul_markProb_mul_two_pow`: summability of
  length-weighted marker probabilities.

## References

* Noam Berger, Christopher Hoffman, and Vladas Sidoravicius, *Nonuniqueness for specifications in
  $\ell^{2+\epsilon}$*, Ergodic Theory and Dynamical Systems **38** (2018), no. 4, 1342–1352,
  doi:10.1017/etds.2016.101.

## Tags

symbolic dynamics, Doeblin measure, g-measure, hierarchical block construction, parameter schedule
-/

public section

namespace PaperLib.SymbolicDynamics.FullShift

/-! ### Parameter Definitions -/

/-- Integer parameter `P ≥ 32` calibrated to a summability excess `ε > 0`.
For `ε ≤ 0`, `16 / min ε 1 ≤ 0`, so `Nat.ceil` clamps to `0` and the value defaults to `32`. -/
noncomputable def bhsParamOfEps (ε : ℝ) : ℕ :=
  Nat.ceil (16 / min ε 1) + 32

/-- Base exponential growth factor `A = 16 * P` for the BHS hierarchy. -/
def bhsGrowthExp (P : ℕ) : ℕ :=
  16 * P

/-- Odd branching count `q_k` at level `k` of the BHS hierarchy. -/
def bhsQCount (P : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (bhsGrowthExp P * (k + 1)) + 1

/-- Cumulative product `m_k = ∏_{r=1}^k q_r` of odd branching counts up to level `k`. -/
def bhsOpenCard (P : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => bhsQCount P (k + 1) * bhsOpenCard P k

/-- Block length `L_k` at level `k` of the BHS hierarchy. -/
def bhsLen (P : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let Q := 2 * bhsQCount P (k + 1) * bhsLen P k
    let a := Nat.log 2 (2 ^ (k + 6) * Q)
    32 * (a + 2) * (bhsGrowthExp P * (k + 2) + 8) * 2 ^ (a + 1)

/-- Beginning-window capacity `Q_k` at level `k` of the BHS hierarchy. -/
def bhsBegCap (P : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * bhsQCount P (k + 1) * bhsLen P k

/-- Marker run length `a_k` at level `k` of the BHS hierarchy. -/
def bhsRunLen (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.log 2 (2 ^ (k + 6) * bhsBegCap P (k + 1))

/-- Lookback horizon `L_k + a_k + 2` at level `k`. -/
def bhsLookback (P k : ℕ) : ℕ :=
  bhsLen P k + bhsRunLen P k + 2

/-- Bias schedule `α_k` at level `k`. -/
noncomputable def bhsBias (P : ℕ) : ℕ → ℝ
  | 0 => 1 / 4
  | k + 1 => (1 / 4 : ℝ) * (bhsLen P (k + 1) : ℝ) ^ (-(1 / 2 : ℝ) + 1 / (P : ℝ))

/-- Marker occurrence probability `2^{-(a_k + 1)}` at level `k`. -/
noncomputable def bhsMarkProb (P k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(bhsRunLen P k + 1 : ℤ))

/-! ### Definitional API Lemmas -/

private theorem two_zpow_neg_of_nat (n : ℕ) (z : ℤ) (hz : z = -(n : ℤ)) :
    (2 : ℝ) ^ z = ((2 : ℝ) ^ n)⁻¹ := by
  rw [hz, zpow_neg, zpow_natCast]

/-- Unfolding equation for `bhsParamOfEps`. -/
theorem bhsParamOfEps_def (ε : ℝ) : bhsParamOfEps ε = Nat.ceil (16 / min ε 1) + 32 := by rfl

/-- Unfolding equation for `bhsGrowthExp`. -/
theorem bhsGrowthExp_def (P : ℕ) : bhsGrowthExp P = 16 * P := by rfl

/-- Base value `q_0 = 1`. -/
@[simp] theorem bhsQCount_zero (P : ℕ) : bhsQCount P 0 = 1 := by rfl

/-- Recursive formula for `q_{k+1}`. -/
theorem bhsQCount_succ (P k : ℕ) :
    bhsQCount P (k + 1) = 2 ^ (bhsGrowthExp P * (k + 1)) + 1 := by rfl

/-- Base value `m_0 = 1`. -/
@[simp] theorem bhsOpenCard_zero (P : ℕ) : bhsOpenCard P 0 = 1 := by rfl

/-- Recursive formula for `m_{k+1}`. -/
theorem bhsOpenCard_succ (P k : ℕ) :
    bhsOpenCard P (k + 1) = bhsQCount P (k + 1) * bhsOpenCard P k := by rfl

/-- Base value `L_0 = 1`. -/
@[simp] theorem bhsLen_zero (P : ℕ) : bhsLen P 0 = 1 := by rfl

/-- Recursive formula for `L_{k+1}` expressed directly in terms of `bhsRunLen`. -/
theorem bhsLen_succ (P k : ℕ) :
    bhsLen P (k + 1) =
      32 * (bhsRunLen P (k + 1) + 2) * (bhsGrowthExp P * (k + 2) + 8) *
        2 ^ (bhsRunLen P (k + 1) + 1) := by rfl

/-- Base value `Q_0 = 1`. -/
@[simp] theorem bhsBegCap_zero (P : ℕ) : bhsBegCap P 0 = 1 := by rfl

/-- Recursive formula for `Q_{k+1}`. -/
theorem bhsBegCap_succ (P k : ℕ) :
    bhsBegCap P (k + 1) = 2 * bhsQCount P (k + 1) * bhsLen P k := by rfl

/-- Base value `a_0 = 0`. -/
@[simp] theorem bhsRunLen_zero (P : ℕ) : bhsRunLen P 0 = 0 := by rfl

/-- Recursive formula for `a_{k+1}`. -/
theorem bhsRunLen_succ (P k : ℕ) :
    bhsRunLen P (k + 1) = Nat.log 2 (2 ^ (k + 6) * bhsBegCap P (k + 1)) := by rfl

/-- Unfolding equation for `bhsLookback`. -/
theorem bhsLookback_def (P k : ℕ) : bhsLookback P k = bhsLen P k + bhsRunLen P k + 2 := by rfl

/-- Base value `α_0 = 1 / 4`. -/
@[simp] theorem bhsBias_zero (P : ℕ) : bhsBias P 0 = 1 / 4 := by rfl

/-- Formula for `α_{k+1}`. -/
theorem bhsBias_succ (P k : ℕ) :
    bhsBias P (k + 1) =
      (1 / 4 : ℝ) * (bhsLen P (k + 1) : ℝ) ^ (-(1 / 2 : ℝ) + 1 / (P : ℝ)) := by rfl

/-- Unfolding equation for `bhsMarkProb`. -/
theorem bhsMarkProb_def (P k : ℕ) :
    bhsMarkProb P k = (2 : ℝ) ^ (-(bhsRunLen P k + 1 : ℤ)) := by rfl

/-- Marker probability expressed as the inverse of a natural power of `2`. -/
theorem bhsMarkProb_eq_inv (P k : ℕ) :
    bhsMarkProb P k = ((2 : ℝ) ^ (bhsRunLen P k + 1))⁻¹ := by
  rw [bhsMarkProb_def, two_zpow_neg_of_nat (bhsRunLen P k + 1) _ (by push_cast; ring)]

/-! ### Calibration, Parity, and Basic Growth Bounds -/

/-- The calibrated parameter `bhsParamOfEps ε` is always at least `32`. -/
theorem bhsParamOfEps_ge (ε : ℝ) : 32 ≤ bhsParamOfEps ε := by
  rw [bhsParamOfEps_def]
  exact Nat.le_add_left 32 _

/-- Reciprocal bound `1 / bhsParamOfEps ε ≤ min ε 1 / 16` for positive `ε`. -/
theorem one_div_bhsParamOfEps_le {ε : ℝ} (hε : 0 < ε) :
    (1 : ℝ) / (bhsParamOfEps ε : ℝ) ≤ min ε 1 / 16 := by
  set ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have h1 : 16 / ε₀ ≤ (bhsParamOfEps ε : ℝ) := by
    rw [bhsParamOfEps_def]; push_cast; linarith [Nat.le_ceil (16 / ε₀)]
  calc (1 : ℝ) / (bhsParamOfEps ε : ℝ) ≤ 1 / (16 / ε₀) :=
    one_div_le_one_div_of_le (by positivity) h1
    _ = ε₀ / 16 := by field_simp

/-- Lower bound `512 ≤ bhsGrowthExp P` whenever `32 ≤ P`. -/
theorem bhsGrowthExp_ge {P : ℕ} (hP : 32 ≤ P) : 512 ≤ bhsGrowthExp P := by
  rw [bhsGrowthExp_def]; omega

/-- Every branching count `q_k(P)` is odd for `P > 0`. -/
theorem odd_bhsQCount {P : ℕ} (hP : 0 < P) (k : ℕ) : Odd (bhsQCount P k) := by
  cases k with
  | zero => exact odd_one
  | succ k =>
    rw [bhsQCount_succ]
    have hpos : 1 ≤ bhsGrowthExp P * (k + 1) := by rw [bhsGrowthExp_def]; nlinarith
    refine ⟨2 ^ (bhsGrowthExp P * (k + 1) - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel hpos]

/-- Every branching count `q_k(P)` is at least `1`. -/
theorem one_le_bhsQCount (P k : ℕ) : 1 ≤ bhsQCount P k := by
  cases k with
  | zero => simp
  | succ k => rw [bhsQCount_succ]; exact Nat.le_add_left 1 _

/-- Strict lower bound `2 ^ (bhsGrowthExp P * (k + 1)) < bhsQCount P (k + 1)`. -/
theorem two_pow_lt_bhsQCount (P k : ℕ) :
    2 ^ (bhsGrowthExp P * (k + 1)) < bhsQCount P (k + 1) := by
  rw [bhsQCount_succ]; exact Nat.lt_succ_self _

/-- Upper bound `bhsQCount P (k + 1) ≤ 2 ^ (bhsGrowthExp P * (k + 1) + 1)`. -/
theorem bhsQCount_le_two_pow (P k : ℕ) :
    bhsQCount P (k + 1) ≤ 2 ^ (bhsGrowthExp P * (k + 1) + 1) := by
  rw [bhsQCount_succ, pow_succ]
  have h1 : 1 ≤ 2 ^ (bhsGrowthExp P * (k + 1)) := Nat.one_le_two_pow
  omega

/-- Every cumulative cardinality `m_k(P)` is odd for `P > 0`. -/
theorem odd_bhsOpenCard {P : ℕ} (hP : 0 < P) (k : ℕ) : Odd (bhsOpenCard P k) := by
  induction k with
  | zero => exact odd_one
  | succ k ih => rw [bhsOpenCard_succ]; exact (odd_bhsQCount hP (k + 1)).mul ih

/-- Every cumulative cardinality `m_k(P)` is at least `1`. -/
theorem one_le_bhsOpenCard (P k : ℕ) : 1 ≤ bhsOpenCard P k := by
  induction k with
  | zero => simp
  | succ k ih => rw [bhsOpenCard_succ]; exact Nat.mul_pos (one_le_bhsQCount P (k + 1)) ih

private theorem tri_succ (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- Super-exponential lower bound `2 ^ (bhsGrowthExp P * (k * (k + 1) / 2)) ≤ bhsOpenCard P k`. -/
theorem two_pow_le_bhsOpenCard (P k : ℕ) :
    2 ^ (bhsGrowthExp P * (k * (k + 1) / 2)) ≤ bhsOpenCard P k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bhsOpenCard_succ, tri_succ, Nat.mul_add, pow_add, mul_comm]
    exact Nat.mul_le_mul (two_pow_lt_bhsQCount P k).le ih

/-! ### Positivity, Log Bounds, and Monotonicity -/

/-- Every block length `L_k(P)` is positive. -/
theorem bhsLen_pos (P k : ℕ) : 0 < bhsLen P k := by
  cases k with
  | zero => simp
  | succ k => rw [bhsLen_succ]; positivity

/-- Every beginning-window capacity `Q_k(P)` is positive. -/
theorem bhsBegCap_pos (P k : ℕ) : 0 < bhsBegCap P k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [bhsBegCap_succ]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (one_le_bhsQCount P (k + 1))) (bhsLen_pos P k)

/-- Sharp power-of-two bracket for `2 ^ (bhsRunLen P (k + 1) + 1)`. -/
theorem two_pow_bhsRunLen_bounds (P k : ℕ) :
    2 ^ (k + 6) * bhsBegCap P (k + 1) < 2 ^ (bhsRunLen P (k + 1) + 1) ∧
      2 ^ (bhsRunLen P (k + 1) + 1) ≤ 2 ^ (k + 7) * bhsBegCap P (k + 1) := by
  rw [bhsRunLen_succ]
  set N : ℕ := 2 ^ (k + 6) * bhsBegCap P (k + 1)
  have hN : N ≠ 0 := (Nat.mul_pos (by positivity) (bhsBegCap_pos P (k + 1))).ne'
  refine ⟨Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N, ?_⟩
  calc 2 ^ (Nat.log 2 N + 1) = 2 * 2 ^ Nat.log 2 N := by rw [pow_succ']
    _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hN)
    _ = 2 ^ (k + 7) * bhsBegCap P (k + 1) := by dsimp only [N]; rw [← mul_assoc, ← pow_succ']

/-- For every level `k + 1`, the marker run length `a_{k+1}` is positive. -/
theorem bhsRunLen_pos (P k : ℕ) : 0 < bhsRunLen P (k + 1) := by
  rw [bhsRunLen_succ]
  have hge : 2 ^ 1 ≤ 2 ^ (k + 6) * bhsBegCap P (k + 1) := by
    have h1 := bhsBegCap_pos P (k + 1)
    have h2 : 2 ^ 1 ≤ 2 ^ (k + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  exact lt_of_lt_of_le (by norm_num : 0 < 1) (Nat.le_log_of_pow_le (by norm_num : 1 < 2) hge)

/-- Block length `L_k` is bounded above by the next beginning-window capacity `Q_{k+1}`. -/
theorem bhsLen_le_bhsBegCap_succ (P k : ℕ) : bhsLen P k ≤ bhsBegCap P (k + 1) := by
  rw [bhsBegCap_succ]
  have hq := one_le_bhsQCount P (k + 1)
  nlinarith [bhsLen_pos P k]

/-- Beginning-window capacity `Q_{k+1}` is at most a quarter of `L_{k+1}`. -/
theorem four_mul_bhsBegCap_le_bhsLen (P k : ℕ) :
    4 * bhsBegCap P (k + 1) ≤ bhsLen P (k + 1) := by
  rw [bhsLen_succ]
  have hpow := (two_pow_bhsRunLen_bounds P k).1
  have h26 : 4 ≤ 2 ^ (k + 6) :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hcoef : 1 ≤ 32 * (bhsRunLen P (k + 1) + 2) * (bhsGrowthExp P * (k + 2) + 8) :=
    Nat.succ_le_of_lt (by positivity)
  have hmul : 4 * bhsBegCap P (k + 1) ≤ 2 ^ (bhsRunLen P (k + 1) + 1) := by nlinarith
  exact hmul.trans (Nat.le_mul_of_pos_left _ hcoef)

/-- Beginning-window capacity `Q_{k+1}` is strictly smaller than `L_{k+1}`. -/
theorem bhsBegCap_lt_bhsLen (P k : ℕ) : bhsBegCap P (k + 1) < bhsLen P (k + 1) := by
  have := four_mul_bhsBegCap_le_bhsLen P k
  have := bhsBegCap_pos P (k + 1)
  omega

/-- Block lengths `L_k(P)` are strictly increasing in `k`. -/
theorem bhsLen_strictMono (P : ℕ) : StrictMono (bhsLen P) :=
  strictMono_nat_of_lt_succ fun k ↦
    lt_of_le_of_lt (bhsLen_le_bhsBegCap_succ P k) (bhsBegCap_lt_bhsLen P k)

/-- Marker run lengths `a_k(P)` are strictly increasing in `k`. -/
theorem bhsRunLen_strictMono (P : ℕ) : StrictMono (bhsRunLen P) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  cases k with
  | zero => rw [bhsRunLen_zero]; exact bhsRunLen_pos P 0
  | succ k =>
    have hQ : bhsBegCap P (k + 1) ≤ bhsBegCap P (k + 2) :=
      le_trans (bhsBegCap_lt_bhsLen P k).le (bhsLen_le_bhsBegCap_succ P (k + 1))
    have h2 : 2 ^ (bhsRunLen P (k + 1) + 1) ≤ 2 ^ (k + 1 + 6) * bhsBegCap P (k + 2) :=
      (two_pow_bhsRunLen_bounds P k).2.trans (Nat.mul_le_mul_left _ hQ)
    rw [bhsRunLen_succ]
    exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2

/-- Lookback radii `bhsLookback P k` are strictly increasing in `k`. -/
theorem bhsLookback_strictMono (P : ℕ) : StrictMono (bhsLookback P) := by
  intro i j hij
  simp only [bhsLookback_def]
  have := bhsLen_strictMono P hij
  have := bhsRunLen_strictMono P hij
  omega

/-- For `k ≥ 1`, the marker window `a_k + 2` fits inside `L_k`. -/
theorem bhsRunLen_add_two_le_bhsLen (P : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    bhsRunLen P k + 2 ≤ bhsLen P k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [bhsLen_succ]
  have hpos : 1 ≤ (bhsGrowthExp P * (m + 2) + 8) * 2 ^ (bhsRunLen P (m + 1) + 1) :=
    Nat.succ_le_of_lt (by positivity)
  nlinarith

/-- For every level `k + 1`, the lookback radius is at most `2 * L_{k+1}`. -/
theorem bhsLookback_le_two_mul_bhsLen (P k : ℕ) :
    bhsLookback P (k + 1) ≤ 2 * bhsLen P (k + 1) := by
  rw [bhsLookback_def]
  have := bhsRunLen_add_two_le_bhsLen P (by omega : 1 ≤ k + 1)
  omega

/-- Exponential lower bound `2 ^ k ≤ bhsLen P k`. -/
theorem two_pow_le_bhsLen (P k : ℕ) : 2 ^ k ≤ bhsLen P k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq := one_le_bhsQCount P (k + 1)
    have hbeg : 2 * bhsLen P k ≤ bhsBegCap P (k + 1) := by
      rw [bhsBegCap_succ]; nlinarith [bhsLen_pos P k]
    calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      _ ≤ 2 * bhsLen P k := Nat.mul_le_mul_left 2 ih
      _ ≤ bhsBegCap P (k + 1) := hbeg
      _ ≤ bhsLen P (k + 1) := (bhsBegCap_lt_bhsLen P k).le

/-! ### Bias Bounds -/

/-- Every bias `α_k(P)` is strictly positive. -/
theorem bhsBias_pos (P k : ℕ) : 0 < bhsBias P k := by
  cases k with
  | zero => rw [bhsBias_zero]; norm_num
  | succ k =>
    rw [bhsBias_succ]
    have hL : (0 : ℝ) < (bhsLen P (k + 1) : ℝ) := by exact_mod_cast bhsLen_pos P (k + 1)
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hL _)

private theorem bias_exp_nonpos {P : ℕ} (hP : 2 ≤ P) : -(1 / 2 : ℝ) + 1 / (P : ℝ) ≤ 0 := by
  have hPR : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hPR
  linarith

/-- For `2 ≤ P`, every bias `α_k(P)` is at most `1 / 4`. -/
theorem bhsBias_le_quarter {P : ℕ} (hP : 2 ≤ P) (k : ℕ) : bhsBias P k ≤ 1 / 4 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [bhsBias_succ]
    have hL : (1 : ℝ) ≤ (bhsLen P (k + 1) : ℝ) := by exact_mod_cast bhsLen_pos P (k + 1)
    have := Real.rpow_le_one_of_one_le_of_nonpos hL (bias_exp_nonpos hP)
    nlinarith

/-- For `2 ≤ P`, the bias sequence `α_k(P)` is antitone. -/
theorem bhsBias_antitone {P : ℕ} (hP : 2 ≤ P) : Antitone (bhsBias P) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  cases k with
  | zero => rw [bhsBias_zero]; exact bhsBias_le_quarter hP 1
  | succ k =>
    rw [bhsBias_succ, bhsBias_succ]
    have hLpos : (0 : ℝ) < (bhsLen P (k + 1) : ℝ) := by exact_mod_cast bhsLen_pos P (k + 1)
    have hLle : (bhsLen P (k + 1) : ℝ) ≤ (bhsLen P (k + 2) : ℝ) := by
      exact_mod_cast (bhsLen_strictMono P (Nat.lt_succ_self (k + 1))).le
    have := Real.rpow_le_rpow_of_nonpos hLpos hLle (bias_exp_nonpos hP)
    nlinarith

/-! ### Marker, Gap-Failure, and Binomial-Tail Bounds -/

private theorem two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2 m
    _ = Real.exp (m : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]

/-- Union bound `Q_{k+1} * p_{k+1} ≤ 2^{-(k + 6)}`. -/
theorem bhsBegCap_mul_bhsMarkProb_le (P k : ℕ) :
    (bhsBegCap P (k + 1) : ℝ) * bhsMarkProb P (k + 1) ≤ (2 : ℝ) ^ (-(k + 6 : ℤ)) := by
  rw [bhsMarkProb_eq_inv, two_zpow_neg_of_nat (k + 6) _ (by push_cast; ring)]
  have hlt : (2 : ℝ) ^ (k + 6) * (bhsBegCap P (k + 1) : ℝ) ≤
      (2 : ℝ) ^ (bhsRunLen P (k + 1) + 1) := by
    exact_mod_cast (two_pow_bhsRunLen_bounds P k).1.le
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

private theorem bhsLen_half_div_runLen (P k : ℕ) :
    (bhsLen P (k + 1) / 2) / (bhsRunLen P (k + 1) + 2) =
      16 * (bhsGrowthExp P * (k + 2) + 8) * 2 ^ (bhsRunLen P (k + 1) + 1) := by
  set a := bhsRunLen P (k + 1)
  set B := bhsGrowthExp P * (k + 2) + 8
  have h1 : bhsLen P (k + 1) = 2 * (16 * (a + 2) * B * 2 ^ (a + 1)) := by rw [bhsLen_succ]; ring
  rw [h1, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have h2 : 16 * (a + 2) * B * 2 ^ (a + 1) = (a + 2) * (16 * B * 2 ^ (a + 1)) := by ring
  rw [h2, Nat.mul_div_cancel_left _ (by omega : 0 < a + 2)]

/-- Exponential marker-gap failure bound at level `k + 1`. -/
theorem bhsGapFail_le {P : ℕ} (hP : 1 ≤ P) (k : ℕ) :
    (2 * bhsQCount P (k + 2) : ℝ) *
        (1 - bhsMarkProb P (k + 1)) ^
          ((bhsLen P (k + 1) / 2) / (bhsRunLen P (k + 1) + 2)) ≤
      (2 : ℝ) ^ (-(k + 6 : ℤ)) := by
  -- Step 1: Simplify the integer quotient and upper-bound `(1 - p)^N ≤ exp(-N p)`.
  rw [bhsLen_half_div_runLen, two_zpow_neg_of_nat (k + 6) _ (by push_cast; ring)]
  set A : ℕ := bhsGrowthExp P
  set N : ℕ := 16 * (A * (k + 2) + 8) * 2 ^ (bhsRunLen P (k + 1) + 1)
  set p : ℝ := bhsMarkProb P (k + 1)
  have hA : 16 ≤ A := by dsimp only [A]; rw [bhsGrowthExp_def]; omega
  have hp_le_one : p ≤ 1 := by
    dsimp only [p]; rw [bhsMarkProb_eq_inv]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
  have h1sub_nonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp_le_one
  have hpow_exp : (1 - p) ^ N ≤ Real.exp (-((N : ℝ) * p)) := by
    calc (1 - p) ^ N ≤ (Real.exp (-p)) ^ N :=
          pow_le_pow_left₀ h1sub_nonneg (by linarith [Real.add_one_le_exp (-p)]) N
      _ = Real.exp ((N : ℝ) * (-p)) := (Real.exp_natCast_mul N (-p)).symm
      _ = Real.exp (-((N : ℝ) * p)) := by ring_nf
  have hNp : (N : ℝ) * p = ((16 * (A * (k + 2) + 8) : ℕ) : ℝ) := by
    dsimp only [N, p]; rw [bhsMarkProb_eq_inv]; push_cast
    have : ((2 : ℝ) ^ (bhsRunLen P (k + 1) + 1)) ≠ 0 := by positivity
    field_simp
  -- Step 2: Bound `2 * q_{k+2}` by a dyadic power and compare exponents via `2 ≤ exp 1`.
  have hq : (2 * bhsQCount P (k + 2) : ℝ) ≤ (2 : ℝ) ^ (A * (k + 2) + 2) := by
    have hqNat : 2 * bhsQCount P (k + 2) ≤ 2 ^ (A * (k + 2) + 2) :=
      (Nat.mul_le_mul_left 2 (bhsQCount_le_two_pow P (k + 1))).trans (by rw [← pow_succ'])
    exact_mod_cast hqNat
  have hexp_le : A * (k + 2) + k + 8 ≤ 16 * (A * (k + 2) + 8) := by
    have hkA : k ≤ A * (k + 2) :=
      le_trans (by omega : k ≤ k + 2) (Nat.le_mul_of_pos_left _ (by omega : 0 < A))
    omega
  have h2bound : (2 : ℝ) ^ (A * (k + 2) + 2) * (2 : ℝ) ^ (k + 6) ≤
      Real.exp ((16 * (A * (k + 2) + 8) : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (A * (k + 2) + 2) * (2 : ℝ) ^ (k + 6)
        = (2 : ℝ) ^ (A * (k + 2) + k + 8) := by rw [← pow_add]; congr 1; omega
      _ ≤ Real.exp ((A * (k + 2) + k + 8 : ℕ) : ℝ) := two_pow_le_exp _
      _ ≤ Real.exp ((16 * (A * (k + 2) + 8) : ℕ) : ℝ) :=
          Real.exp_le_exp.mpr (by exact_mod_cast hexp_le)
  have hstep : (2 * bhsQCount P (k + 2) : ℝ) * (1 - p) ^ N ≤
      (2 : ℝ) ^ (A * (k + 2) + 2) * Real.exp (-((16 * (A * (k + 2) + 8) : ℕ) : ℝ)) := by
    rw [← hNp]
    exact mul_le_mul hq hpow_exp (pow_nonneg h1sub_nonneg N) (by positivity)
  refine hstep.trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  exact h2bound

/-- Exponential binomial-tail bound `exp(-q_{k+1} / 4) ≤ 2^{-(k + 6)}`. -/
theorem bhsBinomFail_le {P : ℕ} (hP : 1 ≤ P) (k : ℕ) :
    Real.exp (-(bhsQCount P (k + 1) : ℝ) / 4) ≤ (2 : ℝ) ^ (-(k + 6 : ℤ)) := by
  rw [two_zpow_neg_of_nat (k + 6) _ (by push_cast; ring)]
  have hA : 16 ≤ bhsGrowthExp P := by rw [bhsGrowthExp_def]; omega
  have h4q : 4 * (k + 6) ≤ bhsQCount P (k + 1) := by
    have hpow_le : 2 ^ 16 * 2 ^ k ≤ 2 ^ (bhsGrowthExp P * (k + 1)) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hlin : 4 * (k + 6) ≤ 2 ^ 16 * 2 ^ k := by
      have : 24 * (k + 1) ≤ 2 ^ 16 * 2 ^ k :=
        Nat.mul_le_mul (by norm_num : 24 ≤ 2 ^ 16) Nat.lt_two_pow_self
      omega
    exact hlin.trans (hpow_le.trans (two_pow_lt_bhsQCount P k).le)
  have hreal : ((k + 6 : ℕ) : ℝ) ≤ (bhsQCount P (k + 1) : ℝ) / 4 := by
    have : (4 * (k + 6 : ℕ) : ℝ) ≤ (bhsQCount P (k + 1) : ℝ) := by exact_mod_cast h4q
    linarith
  have h2exp := (two_pow_le_exp (k + 6)).trans (Real.exp_le_exp.mpr hreal)
  rw [show -(bhsQCount P (k + 1) : ℝ) / 4 = -((bhsQCount P (k + 1) : ℝ) / 4) by ring, Real.exp_neg]
  exact inv_anti₀ (by positivity) h2exp

/-! ### $\ell^{2+\varepsilon}$, Hoeffding, and Marker-Length Summability -/

/-- $\ell^{2+\varepsilon}$ summability of lookback-weighted BHS biases for any `ε > 0`. -/
theorem summable_bhsLookback_mul_bias_pow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : ℕ ↦
      (bhsLookback (bhsParamOfEps ε) (k + 1) : ℝ) *
        (bhsBias (bhsParamOfEps ε) (k + 1)) ^ (2 + ε)) := by
  -- Step 1: Calibrate `P = P(ε)` and compare against the geometric ratio `r = 2^{-(ε₀ / 4)}`.
  set P : ℕ := bhsParamOfEps ε
  set ε₀ : ℝ := min ε 1
  have hP : 32 ≤ P := bhsParamOfEps_ge ε
  have hP2 : 2 ≤ P := by omega
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  have hε₀_le_one : ε₀ ≤ 1 := min_le_right ε 1
  have hinvP : (1 : ℝ) / (P : ℝ) ≤ ε₀ / 16 := one_div_bhsParamOfEps_le hε
  set r : ℝ := (2 : ℝ) ^ (-(ε₀ / 4))
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left 2)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (bhsBias_pos P (k + 1)).le _)
  · -- Step 2: Bound the `k`-th term by `2 * r ^ k` via `R_{k+1} ≤ 2 L_{k+1}` and `2^{k+1} ≤ L`.
    set L : ℝ := (bhsLen P (k + 1) : ℝ)
    have hL_ge_one : 1 ≤ L := by dsimp only [L]; exact_mod_cast bhsLen_pos P (k + 1)
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
    have hbias_pos := bhsBias_pos P (k + 1)
    have hbias_le_one : bhsBias P (k + 1) ≤ 1 :=
      (bhsBias_le_quarter hP2 (k + 1)).trans (by norm_num)
    have hstep1 : (bhsBias P (k + 1)) ^ (2 + ε) ≤ (bhsBias P (k + 1)) ^ (2 + ε₀) :=
      Real.rpow_le_rpow_of_exponent_ge hbias_pos hbias_le_one (by linarith)
    have hlook : (bhsLookback P (k + 1) : ℝ) ≤ 2 * L := by
      dsimp only [L]; exact_mod_cast bhsLookback_le_two_mul_bhsLen P k
    have hquarter : (1 / 4 : ℝ) ^ (2 + ε₀) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have hbias_expand : (bhsBias P (k + 1)) ^ (2 + ε₀) ≤
        L ^ ((-(1 / 2 : ℝ) + 1 / (P : ℝ)) * (2 + ε₀)) := by
      rw [bhsBias_succ, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL_pos.le _),
        ← Real.rpow_mul hL_pos.le]
      simpa [one_mul] using mul_le_mul_of_nonneg_right hquarter (Real.rpow_nonneg hL_pos.le _)
    have hexp_le : 1 + (-(1 / 2 : ℝ) + 1 / (P : ℝ)) * (2 + ε₀) ≤ -(ε₀ / 4) := by nlinarith
    have hL_pow : (2 : ℝ) ^ (k + 1) ≤ L := by
      dsimp only [L]; exact_mod_cast two_pow_le_bhsLen P (k + 1)
    have htwo_nonneg : (0 : ℝ) ≤ 2 := by norm_num
    calc (bhsLookback P (k + 1) : ℝ) * (bhsBias P (k + 1)) ^ (2 + ε)
        ≤ (2 * L) * (bhsBias P (k + 1)) ^ (2 + ε₀) :=
          mul_le_mul hlook hstep1 (Real.rpow_nonneg hbias_pos.le _) (by positivity)
      _ ≤ (2 * L) * L ^ ((-(1 / 2 : ℝ) + 1 / (P : ℝ)) * (2 + ε₀)) :=
          mul_le_mul_of_nonneg_left hbias_expand (by positivity)
      _ = 2 * L ^ (1 + (-(1 / 2 : ℝ) + 1 / (P : ℝ)) * (2 + ε₀)) := by
          rw [mul_assoc, Real.rpow_add hL_pos, Real.rpow_one]
      _ ≤ 2 * L ^ (-(ε₀ / 4)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge_one hexp_le)
            (by norm_num)
      _ ≤ 2 * ((2 : ℝ) ^ (k + 1)) ^ (-(ε₀ / 4)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hL_pow (by linarith)) (by norm_num)
      _ = 2 * r ^ (k + 1) := by
          dsimp only [r]
          rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul htwo_nonneg,
            mul_comm ((k + 1 : ℕ) : ℝ), Real.rpow_mul htwo_nonneg, Real.rpow_natCast]
      _ ≤ 2 * r ^ k := by
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left hr_lt.le (pow_nonneg hr_nonneg k)]

private theorem pow_four_le_two_pow {n : ℕ} (hn : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : m ^ 3 * 16 ≤ m ^ 4 := by
      calc m ^ 3 * 16 ≤ m ^ 3 * m := Nat.mul_le_mul_left _ hm
        _ = m ^ 4 := by ring
    have hstep : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
      have : 6 * m ^ 2 + 4 * m + 1 ≤ 12 * m ^ 3 := by nlinarith
      nlinarith
    calc (m + 1) ^ 4 ≤ 2 * m ^ 4 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

private theorem bhsRunLen_add_two_of_len_bound {P k : ℕ} (hP : 32 ≤ P)
    (hlen : bhsLen P k ≤ 2 ^ (3 * bhsGrowthExp P * k ^ 2)) :
    bhsRunLen P (k + 1) + 2 ≤ 4 * bhsGrowthExp P * (k + 1) ^ 2 := by
  set A := bhsGrowthExp P
  have hA : 512 ≤ A := bhsGrowthExp_ge hP
  have hbeg : bhsBegCap P (k + 1) ≤ 2 ^ (3 * A * k ^ 2 + A * (k + 1) + 2) := by
    rw [bhsBegCap_succ]
    calc 2 * bhsQCount P (k + 1) * bhsLen P k
        ≤ 2 * 2 ^ (A * (k + 1) + 1) * 2 ^ (3 * A * k ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (bhsQCount_le_two_pow P k)) hlen
      _ = 2 ^ (3 * A * k ^ 2 + A * (k + 1) + 2) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  have harg : 2 ^ (k + 6) * bhsBegCap P (k + 1) ≤ 2 ^ (3 * A * k ^ 2 + A * (k + 1) + k + 8) := by
    calc 2 ^ (k + 6) * bhsBegCap P (k + 1)
        ≤ 2 ^ (k + 6) * 2 ^ (3 * A * k ^ 2 + A * (k + 1) + 2) := Nat.mul_le_mul_left _ hbeg
      _ = 2 ^ (3 * A * k ^ 2 + A * (k + 1) + k + 8) := by rw [← pow_add]; congr 1; omega
  have hlog : bhsRunLen P (k + 1) ≤ 3 * A * k ^ 2 + A * (k + 1) + k + 8 := by
    rw [bhsRunLen_succ]
    exact (Nat.log_mono_right harg).trans_eq (Nat.log_pow (by norm_num : 1 < 2) _)
  nlinarith

private theorem bhsLen_succ_le_of_runLen_bound {P k : ℕ} (hP : 32 ≤ P)
    (hrun : bhsRunLen P (k + 1) + 2 ≤ 4 * bhsGrowthExp P * (k + 1) ^ 2) :
    bhsLen P (k + 1) ≤ 2 ^ (bhsGrowthExp P + 4 * k) * bhsQCount P (k + 1) * bhsLen P k := by
  set A := bhsGrowthExp P
  have hA : 512 ≤ A := bhsGrowthExp_ge hP
  have hB : A * (k + 2) + 8 ≤ 3 * A * (k + 1) := by nlinarith
  have hpow : 2 ^ (bhsRunLen P (k + 1) + 1) ≤ 2 ^ (k + 8) * bhsQCount P (k + 1) * bhsLen P k := by
    calc 2 ^ (bhsRunLen P (k + 1) + 1) ≤ 2 ^ (k + 7) * bhsBegCap P (k + 1) :=
          (two_pow_bhsRunLen_bounds P k).2
      _ = 2 ^ (k + 8) * bhsQCount P (k + 1) * bhsLen P k := by
          rw [bhsBegCap_succ, show 2 ^ (k + 8) = 2 ^ (k + 7) * 2 by rw [pow_succ]]; ring
  have hA_pow : 2 ^ 17 * A ^ 2 ≤ 2 ^ A := by
    have : 2 ^ 17 ≤ A ^ 2 := by nlinarith
    have := pow_four_le_two_pow (by omega : 16 ≤ A)
    nlinarith
  have hk_pow : (k + 1) ^ 3 ≤ 2 ^ (3 * k) := by
    calc (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  have hcoef : 32 * (bhsRunLen P (k + 1) + 2) * (A * (k + 2) + 8) * 2 ^ (k + 8) ≤
      2 ^ (A + 4 * k) := by
    have hstep1 : 32 * (bhsRunLen P (k + 1) + 2) * (A * (k + 2) + 8) ≤
        2 ^ 9 * A ^ 2 * (k + 1) ^ 3 := by
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 32 hrun) hB
      have h3 : 32 * (4 * A * (k + 1) ^ 2) * (3 * A * (k + 1)) = 384 * A ^ 2 * (k + 1) ^ 3 := by
        ring
      rw [h3] at h2; nlinarith
    calc 32 * (bhsRunLen P (k + 1) + 2) * (A * (k + 2) + 8) * 2 ^ (k + 8)
        ≤ (2 ^ 9 * A ^ 2 * (k + 1) ^ 3) * 2 ^ (k + 8) := Nat.mul_le_mul_right _ hstep1
      _ = (2 ^ 17 * A ^ 2) * (k + 1) ^ 3 * 2 ^ k := by
          rw [show 2 ^ (k + 8) = 2 ^ 8 * 2 ^ k by rw [← pow_add, add_comm]]; ring
      _ ≤ 2 ^ A * 2 ^ (3 * k) * 2 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul hA_pow hk_pow)
      _ = 2 ^ (A + 4 * k) := by rw [← pow_add, ← pow_add]; congr 1; omega
  rw [bhsLen_succ]
  calc 32 * (bhsRunLen P (k + 1) + 2) * (A * (k + 2) + 8) * 2 ^ (bhsRunLen P (k + 1) + 1)
      ≤ 32 * (bhsRunLen P (k + 1) + 2) * (A * (k + 2) + 8) *
          (2 ^ (k + 8) * bhsQCount P (k + 1) * bhsLen P k) := Nat.mul_le_mul_left _ hpow
    _ = (32 * (bhsRunLen P (k + 1) + 2) * (A * (k + 2) + 8) * 2 ^ (k + 8)) *
          (bhsQCount P (k + 1) * bhsLen P k) := by ring
    _ ≤ 2 ^ (A + 4 * k) * (bhsQCount P (k + 1) * bhsLen P k) := Nat.mul_le_mul_right _ hcoef
    _ = 2 ^ (A + 4 * k) * bhsQCount P (k + 1) * bhsLen P k := by ring

private theorem bhsLen_le_two_pow_sq {P : ℕ} (hP : 32 ≤ P) (k : ℕ) :
    bhsLen P k ≤ 2 ^ (3 * bhsGrowthExp P * k ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set A := bhsGrowthExp P
    have hA : 512 ≤ A := bhsGrowthExp_ge hP
    have hstep := bhsLen_succ_le_of_runLen_bound hP (bhsRunLen_add_two_of_len_bound hP ih)
    calc bhsLen P (k + 1) ≤ 2 ^ (A + 4 * k) * bhsQCount P (k + 1) * bhsLen P k := hstep
      _ ≤ 2 ^ (A + 4 * k) * 2 ^ (A * (k + 1) + 1) * 2 ^ (3 * A * k ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (bhsQCount_le_two_pow P k)) ih
      _ = 2 ^ (A + 4 * k + (A * (k + 1) + 1) + 3 * A * k ^ 2) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (3 * A * (k + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem bhsRunLen_add_two_le {P : ℕ} (hP : 32 ≤ P) (k : ℕ) :
    bhsRunLen P (k + 1) + 2 ≤ 4 * bhsGrowthExp P * (k + 1) ^ 2 :=
  bhsRunLen_add_two_of_len_bound hP (bhsLen_le_two_pow_sq hP k)

private theorem bhsLen_le_mul_openCard {P : ℕ} (hP : 32 ≤ P) (k : ℕ) :
    bhsLen P k ≤ 2 ^ (bhsGrowthExp P * k + 2 * k ^ 2) * bhsOpenCard P k := by
  induction k with
  | zero => simp
  | succ k ih =>
    set A := bhsGrowthExp P
    have hstep := bhsLen_succ_le_of_runLen_bound hP (bhsRunLen_add_two_le hP k)
    calc bhsLen P (k + 1) ≤ 2 ^ (A + 4 * k) * bhsQCount P (k + 1) * bhsLen P k := hstep
      _ ≤ 2 ^ (A + 4 * k) * bhsQCount P (k + 1) * (2 ^ (A * k + 2 * k ^ 2) * bhsOpenCard P k) :=
          Nat.mul_le_mul_left _ ih
      _ = 2 ^ (A + 4 * k + (A * k + 2 * k ^ 2)) * bhsOpenCard P (k + 1) := by
          rw [bhsOpenCard_succ, pow_add]; ring
      _ ≤ 2 ^ (A * (k + 1) + 2 * (k + 1) ^ 2) * bhsOpenCard P (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

private theorem bhsLen_succ_le_mul_openCard {P : ℕ} (hP : 32 ≤ P) (k : ℕ) :
    bhsLen P (k + 1) ≤
      2 ^ (2 * bhsGrowthExp P * (k + 1) + 2 * k ^ 2 + 4 * k + 1) * bhsOpenCard P k := by
  set A := bhsGrowthExp P
  have hstep := bhsLen_succ_le_of_runLen_bound hP (bhsRunLen_add_two_le hP k)
  calc bhsLen P (k + 1) ≤ 2 ^ (A + 4 * k) * bhsQCount P (k + 1) * bhsLen P k := hstep
    _ ≤ 2 ^ (A + 4 * k) * 2 ^ (A * (k + 1) + 1) * (2 ^ (A * k + 2 * k ^ 2) * bhsOpenCard P k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (bhsQCount_le_two_pow P k))
          (bhsLen_le_mul_openCard hP k)
    _ = 2 ^ (2 * A * (k + 1) + 2 * k ^ 2 + 4 * k + 1) * bhsOpenCard P k := by
        rw [← mul_assoc, ← pow_add, ← pow_add]; congr 2; ring

private theorem eight_mul_P_le_openCard (P k : ℕ) :
    2 ^ (8 * P * k * (k + 1)) ≤ bhsOpenCard P k := by
  have heven := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  have hexp : bhsGrowthExp P * (k * (k + 1) / 2) = 8 * P * k * (k + 1) := by
    rw [bhsGrowthExp_def]
    calc 16 * P * (k * (k + 1) / 2) = 8 * P * (2 * (k * (k + 1) / 2)) := by ring
      _ = 8 * P * k * (k + 1) := by rw [heven]; ring
  rw [← hexp]; exact two_pow_le_bhsOpenCard P k

/-- Summability of the Hoeffding error bounds `exp(-m_k * α_{k+1}^2)` for `32 ≤ P`. -/
theorem summable_bhsHoeffding_error {P : ℕ} (hP : 32 ≤ P) :
    Summable (fun k : ℕ ↦
      Real.exp (-((bhsOpenCard P k : ℝ) * (bhsBias P (k + 1)) ^ 2))) := by
  -- Step 1: Shift the series by `A = 16 P` and compare against `∑ exp(-n)`.
  set A : ℕ := bhsGrowthExp P
  have hA : 512 ≤ A := bhsGrowthExp_ge hP
  have hPne : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  rw [← summable_nat_add_iff A]
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-1 : ℝ)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) hgeom
  -- Step 2: For `k = n + A`, bound `L_{k+1} ≤ m_k^{1 + 1/P}` from the coarse growth estimates.
  set k : ℕ := n + A
  have hkA : A ≤ k := Nat.le_add_left A n
  set m : ℝ := (bhsOpenCard P k : ℝ)
  set L : ℝ := (bhsLen P (k + 1) : ℝ)
  have hm_ge_one : 1 ≤ m := by dsimp only [m]; exact_mod_cast one_le_bhsOpenCard P k
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge_one
  have hL_pos : 0 < L := by dsimp only [L]; exact_mod_cast bhsLen_pos P (k + 1)
  have h2pow_le_m : ((2 : ℝ) ^ (8 * k * (k + 1))) ^ (P : ℝ) ≤ m := by
    rw [Real.rpow_natCast, ← pow_mul]
    have hNat : 2 ^ (8 * k * (k + 1) * P) ≤ bhsOpenCard P k := by
      rw [show 8 * k * (k + 1) * P = 8 * P * k * (k + 1) by ring]
      exact eight_mul_P_le_openCard P k
    dsimp only [m]; exact_mod_cast hNat
  have h2pow_le_m_rpow : (2 : ℝ) ^ (8 * k * (k + 1)) ≤ m ^ (1 / (P : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) h2pow_le_m (by positivity : (0 : ℝ) ≤ 1 / (P : ℝ))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hPne, Real.rpow_one] at h1
  have hL_le : L ≤ m ^ (1 + 1 / (P : ℝ)) := by
    have hLNat : bhsLen P (k + 1) ≤ 2 ^ (8 * k * (k + 1)) * bhsOpenCard P k :=
      (bhsLen_succ_le_mul_openCard hP k).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))
    have hLR : L ≤ (2 : ℝ) ^ (8 * k * (k + 1)) * m := by dsimp only [L, m]; exact_mod_cast hLNat
    calc L ≤ (2 : ℝ) ^ (8 * k * (k + 1)) * m := hLR
      _ ≤ m ^ (1 / (P : ℝ)) * m := mul_le_mul_of_nonneg_right h2pow_le_m_rpow hm_pos.le
      _ = m ^ (1 + 1 / (P : ℝ)) := by rw [Real.rpow_add hm_pos, Real.rpow_one, mul_comm]
  -- Step 3: Deduce `n ≤ (1 / 16) * 2^{8 k (k + 1)} ≤ m_k * α_{k+1}^2`.
  have hbias_sq : (bhsBias P (k + 1)) ^ 2 = (1 / 16 : ℝ) * L ^ (-(1 : ℝ) + 2 / (P : ℝ)) := by
    rw [bhsBias_succ, mul_pow]
    have hsq : (L ^ (-(1 / 2 : ℝ) + 1 / (P : ℝ))) ^ 2 = L ^ (-(1 : ℝ) + 2 / (P : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL_pos.le]
      congr 1; push_cast; ring
    change (1 / 4 : ℝ) ^ 2 * (L ^ (-(1 / 2 : ℝ) + 1 / (P : ℝ))) ^ 2 = _
    rw [hsq]; ring
  have hexp_neg : -(1 : ℝ) + 2 / (P : ℝ) ≤ 0 := by
    have hPR : (32 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hPR
    linarith
  have hL_pow_ge : m ^ ((1 + 1 / (P : ℝ)) * (-(1 : ℝ) + 2 / (P : ℝ))) ≤
      L ^ (-(1 : ℝ) + 2 / (P : ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos hL_pos hL_le hexp_neg
    rwa [← Real.rpow_mul hm_pos.le] at h
  have hexp_comb : 1 / (P : ℝ) ≤ 1 + (1 + 1 / (P : ℝ)) * (-(1 : ℝ) + 2 / (P : ℝ)) := by
    have hid : 1 + (1 + 1 / (P : ℝ)) * (-(1 : ℝ) + 2 / (P : ℝ)) =
        1 / (P : ℝ) + 2 / (P : ℝ) ^ 2 := by
      field_simp; ring
    linarith [show (0 : ℝ) ≤ 2 / (P : ℝ) ^ 2 by positivity]
  have hm_prod_ge : (1 / 16 : ℝ) * (2 : ℝ) ^ (8 * k * (k + 1)) ≤ m * (bhsBias P (k + 1)) ^ 2 := by
    rw [hbias_sq]
    calc (1 / 16 : ℝ) * (2 : ℝ) ^ (8 * k * (k + 1))
        ≤ (1 / 16 : ℝ) * m ^ (1 / (P : ℝ)) :=
          mul_le_mul_of_nonneg_left h2pow_le_m_rpow (by norm_num)
      _ ≤ (1 / 16 : ℝ) * m ^ (1 + (1 + 1 / (P : ℝ)) * (-(1 : ℝ) + 2 / (P : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge_one hexp_comb)
            (by norm_num)
      _ = (1 / 16 : ℝ) * (m * m ^ ((1 + 1 / (P : ℝ)) * (-(1 : ℝ) + 2 / (P : ℝ)))) := by
          rw [Real.rpow_add hm_pos, Real.rpow_one]
      _ ≤ (1 / 16 : ℝ) * (m * L ^ (-(1 : ℝ) + 2 / (P : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_pow_ge hm_pos.le) (by norm_num)
      _ = m * ((1 / 16 : ℝ) * L ^ (-(1 : ℝ) + 2 / (P : ℝ))) := by ring
  have hk_le_exp : (n : ℝ) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ (8 * k * (k + 1)) := by
    have hNat : 16 * n ≤ 2 ^ (8 * k * (k + 1)) :=
      (show 16 * n ≤ 16 * k by omega).trans
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))
    have hR : 16 * (n : ℝ) ≤ (2 : ℝ) ^ (8 * k * (k + 1)) := by exact_mod_cast hNat
    linarith
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by linarith [hk_le_exp.trans hm_prod_ge])

private theorem cube_mul_two_pow_le (k : ℕ) : (k + 1) ^ 3 * 2 ^ k ≤ 64 * 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | _ | _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have hstep : 2 * (k + 6 + 2) ^ 3 ≤ 3 * (k + 6 + 1) ^ 3 := by
        have hdiff : 2 * (k + 6 + 2) ^ 3 + (k ^ 3 + 15 * k ^ 2 + 57 * k + 5) =
            3 * (k + 6 + 1) ^ 3 := by ring
        omega
      calc (k + 6 + 2) ^ 3 * 2 ^ (k + 6 + 1) = (2 * (k + 6 + 2) ^ 3) * 2 ^ (k + 6) := by
            rw [pow_succ]; ring
        _ ≤ (3 * (k + 6 + 1) ^ 3) * 2 ^ (k + 6) := Nat.mul_le_mul_right _ hstep
        _ = 3 * ((k + 6 + 1) ^ 3 * 2 ^ (k + 6)) := by ring
        _ ≤ 3 * (64 * 3 ^ (k + 6)) := Nat.mul_le_mul_left 3 ih
        _ = 64 * 3 ^ (k + 6 + 1) := by rw [pow_succ]; ring

/-- Summability of length-weighted marker probabilities `L_{k+1} * p_{k+1} * 2^{-(k + 3)}`. -/
theorem summable_bhsLen_mul_markProb_mul_two_pow {P : ℕ} (hP : 32 ≤ P) :
    Summable (fun k : ℕ ↦
      (bhsLen P (k + 1) : ℝ) * bhsMarkProb P (k + 1) * (2 : ℝ) ^ (-(k + 3 : ℤ))) := by
  set A : ℕ := bhsGrowthExp P
  have hA : 512 ≤ A := bhsGrowthExp_ge hP
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left
      (3072 * (A : ℝ) ^ 2))
  · rw [bhsMarkProb_eq_inv]; positivity
  · -- Step 1: Cancel `2^{a_{k+1} + 1}` in `L_{k+1} * p_{k+1}` and bound the polynomial factor.
    have hcancel : (bhsLen P (k + 1) : ℝ) * bhsMarkProb P (k + 1) =
        32 * (bhsRunLen P (k + 1) + 2 : ℝ) * (A * (k + 2) + 8 : ℝ) := by
      dsimp only [A]; rw [bhsLen_succ, bhsMarkProb_eq_inv]; push_cast
      have : ((2 : ℝ) ^ (bhsRunLen P (k + 1) + 1)) ≠ 0 := by positivity
      field_simp
    have hprod_nat : 32 * (bhsRunLen P (k + 1) + 2) * (A * (k + 2) + 8) ≤
        384 * A ^ 2 * (k + 1) ^ 3 := by
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 32 (bhsRunLen_add_two_le hP k))
        (by nlinarith : A * (k + 2) + 8 ≤ 3 * A * (k + 1))
      have h3 : 32 * (4 * A * (k + 1) ^ 2) * (3 * A * (k + 1)) = 384 * A ^ 2 * (k + 1) ^ 3 := by
        ring
      exact h2.trans_eq h3
    have hprod_real : (bhsLen P (k + 1) : ℝ) * bhsMarkProb P (k + 1) ≤
        384 * (A : ℝ) ^ 2 * ((k + 1 : ℝ) ^ 3) := by rw [hcancel]; exact_mod_cast hprod_nat
    -- Step 2: Absorb `(k + 1)^3 * 2^{-(k + 3)}` into `8 * (3 / 4)^k`.
    have hpow_z : (2 : ℝ) ^ (-(k + 3 : ℤ)) = ((8 : ℝ) * (2 : ℝ) ^ k)⁻¹ := by
      rw [two_zpow_neg_of_nat (k + 3) _ (by push_cast; ring), pow_add]; norm_num; ring
    have hcube : (k + 1 : ℝ) ^ 3 * ((8 : ℝ) * (2 : ℝ) ^ k)⁻¹ ≤ 8 * (3 / 4 : ℝ) ^ k := by
      have hNatR : ((k + 1 : ℝ) ^ 3) * (2 : ℝ) ^ k ≤ 64 * (3 : ℝ) ^ k := by
        exact_mod_cast cube_mul_two_pow_le k
      rw [div_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
        show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
      field_simp; linarith
    rw [hpow_z]
    calc (bhsLen P (k + 1) : ℝ) * bhsMarkProb P (k + 1) * ((8 : ℝ) * (2 : ℝ) ^ k)⁻¹
        ≤ (384 * (A : ℝ) ^ 2 * (k + 1 : ℝ) ^ 3) * ((8 : ℝ) * (2 : ℝ) ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right hprod_real (by positivity)
      _ = (384 * (A : ℝ) ^ 2) * ((k + 1 : ℝ) ^ 3 * ((8 : ℝ) * (2 : ℝ) ^ k)⁻¹) := by ring
      _ ≤ (384 * (A : ℝ) ^ 2) * (8 * (3 / 4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = (3072 * (A : ℝ) ^ 2) * (3 / 4 : ℝ) ^ k := by ring

end PaperLib.SymbolicDynamics.FullShift
