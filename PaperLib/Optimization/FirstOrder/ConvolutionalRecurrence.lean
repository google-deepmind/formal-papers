/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometrically Weighted Convolutional Linear Recurrences

This module develops pointwise and cumulative finite-horizon upper bounds for nonnegative-weight
geometrically discounted convolutional linear recurrences of the form
$$V_k \le \gamma \sum_{m=0}^{k-1} \beta^m V_{k - 1 - m} + M \qquad (1 \le k < T),$$
where $\gamma \ge 0$, $\beta \ge 0$, and $\gamma + \beta < 1$. Such recurrences govern Lyapunov
and gradient-error sequences in first-order, zeroth-order, and momentum-accelerated optimization
algorithms where historical errors decay geometrically with factor $\beta$ and enter the current
step with gain $\gamma$.

Defining the auxiliary convolution sequence $S_k = \sum_{m=0}^{k-1} \beta^m V_{k - 1 - m}$, the
recurrence yields the one-step linear inequality
$S_{k+1} = V_k + \beta S_k \le (\gamma + \beta) S_k + M$, from which exact geometric contraction
bounds follow by induction.

## Main results

- `Optimization.convolutionalRecurrence_apply_le`: pointwise upper bound on $V_k$ for all
  $1 \le k < T$ in terms of $V_0$, $M$, and powers of $\gamma + \beta$.
- `Optimization.sum_convolutionalRecurrence_le`: exact cumulative bound on $\sum_{k=0}^{T-1} V_k$
  for $T \ge 1$, retaining the sharp finite-horizon damping factor $1 - (\gamma + \beta)^{T - 1}$
  in the negative $M$-correction term.
- `Optimization.sum_convolutionalRecurrence_le_of_nonneg`: simplified cumulative upper bound under
  the additional nonnegativity assumptions $V_0 \ge 0$ and $M \ge 0$.
- `Optimization.not_forall_sum_convolutionalRecurrence_unrepaired`: concrete counterexample
  showing that omitting the finite-horizon factor $1 - (\gamma + \beta)^{T - 1}$ from the
  subtracted $M$-correction renders the cumulative bound false even for nonnegative sequences.

## References

- M. Gürbüzbalaban, A. Ozdaglar, and P. A. Parrilo, *On the Convergence Rate of Incremental
  Aggregated Gradient Algorithms*, SIAM Journal on Optimization (2017),
  `doi:10.1137/15m1049695`.
- D. P. Bertsekas and J. N. Tsitsiklis, *Parallel and Distributed Computation: Numerical
  Methods*, Prentice-Hall, 1989.
* Yi Shen, Yan Zhang, Scott Nivison, Zachary I. Bell, Michael M. Zavlanos, *Asynchronous
  Zeroth-Order Distributed Optimization with Residual Feedback*, arXiv:2109.13866 (2021) (source
  licensed under CC BY 4.0).

## Tags

convolutional recurrence, geometric decay, finite-horizon bound, optimization
-/

public section

namespace Optimization

/-! ### Inductive Convolution Bound -/

private lemma convSum_succ (V : ℕ → ℝ) (β : ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), β ^ m * V (k - m) =
      V k + β * ∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ']
  rw [Finset.mul_sum, add_comm]
  refine congrArg (V k + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  have hsub : k - 1 - m = k - (m + 1) := by omega
  rw [hsub, mul_assoc]

private lemma convSum_le {V : ℕ → ℝ} {γ β M : ℝ} {T : ℕ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hγβ : γ + β < 1)
    (hrec : ∀ k, 1 ≤ k → k < T →
      V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M) :
    ∀ k, 1 ≤ k → k ≤ T →
      ∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m) ≤
        (γ + β) ^ (k - 1) * V 0 +
          ((1 - (γ + β) ^ (k - 1)) / (1 - (γ + β))) * M := by
  intro k hk1 hkT
  induction k with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · simp
    · set r : ℝ := γ + β
      set S : ℝ := ∑ j ∈ Finset.range (m + 1), β ^ j * V (m - j)
      have hr_nn : 0 ≤ r := add_nonneg hγ hβ
      have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hγβ.ne'
      -- Step 1: Apply the inductive bound on `S` and the recurrence hypothesis at `m + 1`.
      have hS : S ≤ r ^ m * V 0 + ((1 - r ^ m) / (1 - r)) * M := by
        simpa only [S, r, Nat.add_sub_cancel] using ih (by omega) (by omega)
      have hVn : V (m + 1) ≤ γ * S + M := by
        simpa only [S, Nat.add_sub_cancel] using hrec (m + 1) (by omega) (by omega)
      -- Step 2: Advance the auxiliary convolution sum from `m + 1` to `m + 2`.
      have hstep : ∑ j ∈ Finset.range (m + 2), β ^ j * V (m + 1 - j) ≤ r * S + M := by
        rw [convSum_succ V β (m + 1)]
        have hS_def : ∑ j ∈ Finset.range (m + 1), β ^ j * V (m + 1 - 1 - j) = S := by
          simp only [Nat.add_sub_cancel, S]
        rw [hS_def]
        calc
          V (m + 1) + β * S ≤ (γ * S + M) + β * S := add_le_add_left hVn (β * S)
          _ = r * S + M := by dsimp only [r]; ring
      -- Step 3: Propagate the affine contraction inequality via `r ≥ 0`.
      have hmul : r * S + M ≤
          r * (r ^ m * V 0 + ((1 - r ^ m) / (1 - r)) * M) + M :=
        add_le_add_left (mul_le_mul_of_nonneg_left hS hr_nn) M
      have halg : r * (r ^ m * V 0 + ((1 - r ^ m) / (1 - r)) * M) + M =
          r ^ (m + 1) * V 0 + ((1 - r ^ (m + 1)) / (1 - r)) * M := by
        rw [pow_succ']
        field_simp
        ring
      simpa only [Nat.add_sub_cancel, r] using (hstep.trans hmul).trans_eq halg

/-- Pointwise geometric contraction bound for a geometrically weighted convolutional linear
recurrence: if `0 ≤ γ`, `0 ≤ β`, `γ + β < 1`, and
`V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M` for all `1 ≤ k < T`, then for every
such `k`,
`V k ≤ γ * (γ + β) ^ (k - 1) * V 0 +`
`(1 - β - γ * (γ + β) ^ (k - 1)) / (1 - (γ + β)) * M`. -/
theorem convolutionalRecurrence_apply_le {V : ℕ → ℝ} {γ β M : ℝ} {T : ℕ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hγβ : γ + β < 1)
    (hrec : ∀ k, 1 ≤ k → k < T →
      V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M)
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : k < T) :
    V k ≤ γ * (γ + β) ^ (k - 1) * V 0 +
      (1 - β - γ * (γ + β) ^ (k - 1)) / (1 - (γ + β)) * M := by
  have h1r_ne : 1 - (γ + β) ≠ 0 := sub_ne_zero.mpr hγβ.ne'
  have hVk := hrec k hk1 hkT
  have hconv := convSum_le hγ hβ hγβ hrec k hk1 hkT.le
  have hmul : γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M ≤
      γ * ((γ + β) ^ (k - 1) * V 0 +
        ((1 - (γ + β) ^ (k - 1)) / (1 - (γ + β))) * M) + M :=
    add_le_add_left (mul_le_mul_of_nonneg_left hconv hγ) M
  have halg : γ * ((γ + β) ^ (k - 1) * V 0 +
        ((1 - (γ + β) ^ (k - 1)) / (1 - (γ + β))) * M) + M =
      γ * (γ + β) ^ (k - 1) * V 0 +
        (1 - β - γ * (γ + β) ^ (k - 1)) / (1 - (γ + β)) * M := by
    field_simp
    ring
  exact (hVk.trans hmul).trans_eq halg

/-! ### Cumulative Finite-Horizon Sum Bounds -/

private lemma sum_range_conv_bound_eq (γ β V0 M : ℝ) (hγβ : γ + β < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n,
        (γ * (γ + β) ^ j * V0 + (1 - β - γ * (γ + β) ^ j) / (1 - (γ + β)) * M)) + V0 =
      (1 - β - γ * (γ + β) ^ n) / (1 - (γ + β)) * V0 +
        (n : ℝ) * ((1 - β) / (1 - (γ + β))) * M -
        γ * (1 - (γ + β) ^ n) / (1 - (γ + β)) ^ 2 * M := by
  set r : ℝ := γ + β
  have hr_ne : r ≠ 1 := hγβ.ne
  have hr1_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
  have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  let c₁ : ℝ := γ * V0 - γ * M / (1 - r)
  let c₂ : ℝ := ((1 - β) / (1 - r)) * M
  have hterm : ∀ j : ℕ,
      γ * r ^ j * V0 + (1 - β - γ * r ^ j) / (1 - r) * M = c₁ * r ^ j + c₂ := by
    intro j
    dsimp only [c₁, c₂]
    field_simp
    ring
  have hsum : (∑ j ∈ Finset.range n,
      (γ * r ^ j * V0 + (1 - β - γ * r ^ j) / (1 - r) * M)) =
      c₁ * ((r ^ n - 1) / (r - 1)) + (n : ℝ) * c₂ := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, geom_sum_eq hr_ne n]
  rw [hsum]
  dsimp only [c₁, c₂]
  field_simp
  ring

/-- Cumulative finite-horizon sum bound for a geometrically weighted convolutional linear
recurrence: under `0 ≤ γ`, `0 ≤ β`, `γ + β < 1`, `1 ≤ T`, and
`V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M` for `1 ≤ k < T`, the partial sum
`∑ k ∈ Finset.range T, V k` is bounded above by
`(1 - β - γ * (γ + β) ^ (T - 1)) / (1 - (γ + β)) * V 0 +`
`((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M -`
`γ * (1 - (γ + β) ^ (T - 1)) / (1 - (γ + β)) ^ 2 * M`. -/
theorem sum_convolutionalRecurrence_le {V : ℕ → ℝ} {γ β M : ℝ} {T : ℕ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hγβ : γ + β < 1)
    (hrec : ∀ k, 1 ≤ k → k < T →
      V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M)
    (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, V k ≤
      (1 - β - γ * (γ + β) ^ (T - 1)) / (1 - (γ + β)) * V 0 +
        ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M -
        γ * (1 - (γ + β) ^ (T - 1)) / (1 - (γ + β)) ^ 2 * M := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [Finset.sum_range_succ', Nat.succ_sub_one]
  have hpt : ∀ j ∈ Finset.range n,
      V (j + 1) ≤ γ * (γ + β) ^ j * V 0 +
        (1 - β - γ * (γ + β) ^ j) / (1 - (γ + β)) * M := by
    intro j hj
    have hj_lt : j < n := Finset.mem_range.mp hj
    simpa only [Nat.add_sub_cancel] using
      convolutionalRecurrence_apply_le hγ hβ hγβ hrec (k := j + 1) (by omega) (by omega)
  have hsum_le : (∑ j ∈ Finset.range n, V (j + 1)) + V 0 ≤
      (∑ j ∈ Finset.range n,
        (γ * (γ + β) ^ j * V 0 + (1 - β - γ * (γ + β) ^ j) / (1 - (γ + β)) * M)) + V 0 :=
    add_le_add_left (Finset.sum_le_sum hpt) (V 0)
  exact hsum_le.trans_eq (sum_range_conv_bound_eq γ β (V 0) M hγβ n)

/-- Simplified cumulative finite-horizon sum bound when `0 ≤ V 0` and `0 ≤ M`: dropping the
nonpositive `-γ * (γ + β) ^ (T - 1)` initial-value term and `-γ * (1 - (γ + β) ^ (T - 1))`
finite-horizon `M`-correction yields
`∑ k ∈ Finset.range T, V k ≤ ((1 - β) / (1 - (γ + β))) * V 0 +`
`((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M`. -/
theorem sum_convolutionalRecurrence_le_of_nonneg {V : ℕ → ℝ} {γ β M : ℝ} {T : ℕ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hγβ : γ + β < 1)
    (hrec : ∀ k, 1 ≤ k → k < T →
      V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M)
    (hT : 1 ≤ T) (hV0 : 0 ≤ V 0) (hM : 0 ≤ M) :
    ∑ k ∈ Finset.range T, V k ≤
      ((1 - β) / (1 - (γ + β))) * V 0 +
        ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M := by
  have hbase := sum_convolutionalRecurrence_le hγ hβ hγβ hrec hT
  have h1r_pos : 0 < 1 - (γ + β) := sub_pos.mpr hγβ
  have hr_nn : 0 ≤ γ + β := add_nonneg hγ hβ
  have hpow_nn : 0 ≤ (γ + β) ^ (T - 1) := pow_nonneg hr_nn (T - 1)
  have hpow_le : (γ + β) ^ (T - 1) ≤ 1 := pow_le_one₀ hr_nn hγβ.le
  have hnum_le : 1 - β - γ * (γ + β) ^ (T - 1) ≤ 1 - β :=
    sub_le_self _ (mul_nonneg hγ hpow_nn)
  have hv0_le : (1 - β - γ * (γ + β) ^ (T - 1)) / (1 - (γ + β)) * V 0 ≤
      ((1 - β) / (1 - (γ + β))) * V 0 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le h1r_pos.le) hV0
  have hcorr_nn : 0 ≤ γ * (1 - (γ + β) ^ (T - 1)) / (1 - (γ + β)) ^ 2 * M :=
    mul_nonneg (div_nonneg (mul_nonneg hγ (sub_nonneg.mpr hpow_le)) (sq_nonneg _)) hM
  exact (hbase.trans (sub_le_self _ hcorr_nn)).trans (add_le_add hv0_le le_rfl)

/-! ### Sharpness Counterexample for the Finite-Horizon Correction -/

/-- Counterexample showing that omitting the finite-horizon damping factor
`1 - (γ + β) ^ (T - 1)` from the subtracted `M`-correction in `sum_convolutionalRecurrence_le`
renders the cumulative bound false, even when `0 < γ + β` and `∀ k, 0 ≤ V k`. -/
theorem not_forall_sum_convolutionalRecurrence_unrepaired :
    ¬ (∀ (V : ℕ → ℝ) (γ β M : ℝ) (T : ℕ),
      0 ≤ γ → 0 ≤ β → 0 < γ + β → γ + β < 1 → 1 ≤ T →
      (∀ k, 0 ≤ V k) →
      (∀ k, 1 ≤ k → k < T → V k ≤ γ * (∑ m ∈ Finset.range k, β ^ m * V (k - 1 - m)) + M) →
      ∑ k ∈ Finset.range T, V k ≤
        (1 - β) / (1 - (γ + β)) * V 0 +
          ((T - 1 : ℕ) : ℝ) * ((1 - β) / (1 - (γ + β))) * M -
          γ / (1 - (γ + β)) ^ 2 * M) := by
  intro h
  have hspec := h (fun k ↦ if k = 0 then 0 else 1) (1 / 2) 0 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun k ↦ by split_ifs <;> norm_num)
    (fun k hk1 hk2 ↦ by
      obtain rfl : k = 1 := by omega
      simp)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hspec
  norm_num at hspec

end Optimization

end
