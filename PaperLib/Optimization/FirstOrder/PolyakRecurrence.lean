/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polyak's Diminishing-Gain Scalar Recurrence

Reusable deterministic convergence theory for Polyak's diminishing-gain scalar recurrence
`v (k + 1) ≤ γ k * v k + ε k` (B. T. Polyak, *Introduction to Optimization*, 1987, Lemma 2.2.3),
with tail-indexed, `¬ Summable`, and `(1 - α k)` step-size parameterizations, the power-law
partial-sum divergence criterion `∑ (k + 1) ^ (-p) → ∞` (`p ≤ 1`), a power-law recurrence
corollary, and hypothesis-sharpness witnesses. All results are proved under standard Lean axioms.

## Main results

- **Polyak convergence theorems**:
  `Optimization.tendsto_zero_of_le_mul_add_of_tail`,
  `Optimization.tendsto_zero_of_le_mul_add`,
  `Optimization.tendsto_zero_of_le_mul_add_of_not_summable_of_tail`,
  `Optimization.tendsto_zero_of_le_mul_add_of_not_summable`,
  `Optimization.tendsto_zero_of_le_one_sub_mul_add_of_tail`,
  `Optimization.tendsto_zero_of_le_one_sub_mul_add`,
  `Optimization.tendsto_zero_of_le_one_sub_mul_add_of_not_summable_of_tail`,
  `Optimization.tendsto_zero_of_le_one_sub_mul_add_of_not_summable`.
- **Power-law divergence and convergence helpers**:
  `Optimization.tendsto_sum_range_rpow_neg_succ_atTop`,
  `Optimization.tendsto_sum_Ico_rpow_neg_succ_atTop`,
  `Optimization.tendsto_zero_of_le_one_sub_rpow_mul_add_of_tail`,
  `Optimization.tendsto_zero_of_le_one_sub_rpow_mul_add`.
- **Hypothesis-sharpness witnesses**:
  `Optimization.not_tendsto_zero_of_summable_one_sub`,
  `Optimization.not_tendsto_zero_of_ratio_pos_const`,
  `Optimization.not_tendsto_zero_of_gamma_eq_one`.

## References

- B. T. Polyak, *Introduction to Optimization*, Optimization Software, New York, 1987,
  Chapter 2, Section 2.2, Lemma 2.2.3, ISBN 0-911575-14-6.
- B. T. Polyak, *Gradient methods for the minimisation of functionals*, USSR Comput. Math. Math.
  Phys. **3** (1963), no. 4, 864–878, doi:10.1016/0041-5553(63)90382-3.
- Y. Nesterov, *Introductory Lectures on Convex Optimization*, Springer, 2004,
  doi:10.1007/978-1-4419-8853-9.
- L. Bottou, F. E. Curtis, and J. Nocedal, *Optimization Methods for Large-Scale Machine Learning*,
  SIAM Review **60** (2018), no. 2, 223–311, doi:10.1137/16m1080173.
* Xiaoyu Ma, Jinlong Lei, Peng Yi, Jie Chen, *Distributed coordination for seeking the optimal
  Nash equilibrium of aggregative games*, arXiv:2205.06979 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter Topology

namespace Optimization

/-! ### 1. Diminishing-gain scalar recurrence convergence and power-law helpers -/

private lemma step_max_sub_le {γ v v' ε δ : ℝ} (hγ : 0 ≤ γ) (hrec : v' ≤ γ * v + ε)
    (hε : ε ≤ (1 - γ) * δ) :
    max (v' - δ) 0 ≤ γ * max (v - δ) 0 := by
  have h1 : v' - δ ≤ γ * (v - δ) := by linarith
  have h2 : γ * (v - δ) ≤ γ * max (v - δ) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hγ
  exact max_le (h1.trans h2) (mul_nonneg hγ (le_max_right _ _))

private lemma max_sub_le_exp_neg_sum_Ico {v γ ε : ℕ → ℝ} {N : ℕ} {δ : ℝ}
    (hγ : ∀ k ≥ N, 0 ≤ γ k) (hrec : ∀ k ≥ N, v (k + 1) ≤ γ k * v k + ε k)
    (hε : ∀ k ≥ N, ε k ≤ (1 - γ k) * δ) (m : ℕ) :
    max (v (N + m) - δ) 0 ≤
      Real.exp (-∑ k ∈ Finset.Ico N (N + m), (1 - γ k)) * max (v N - δ) 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hk : N + m ≥ N := Nat.le_add_right N m
    have hγk : 0 ≤ γ (N + m) := hγ (N + m) hk
    have hstep : max (v (N + (m + 1)) - δ) 0 ≤ γ (N + m) * max (v (N + m) - δ) 0 := by
      rw [← Nat.add_assoc]
      exact step_max_sub_le hγk (hrec (N + m) hk) (hε (N + m) hk)
    have hexp : γ (N + m) ≤ Real.exp (-(1 - γ (N + m))) := by
      simpa only [sub_sub_cancel] using Real.one_sub_le_exp_neg (1 - γ (N + m))
    have hprod_nn : 0 ≤ Real.exp (-∑ k ∈ Finset.Ico N (N + m), (1 - γ k)) * max (v N - δ) 0 :=
      mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    calc max (v (N + (m + 1)) - δ) 0
        ≤ γ (N + m) * max (v (N + m) - δ) 0 := hstep
      _ ≤ γ (N + m) *
            (Real.exp (-∑ k ∈ Finset.Ico N (N + m), (1 - γ k)) * max (v N - δ) 0) :=
          mul_le_mul_of_nonneg_left ih hγk
      _ ≤ Real.exp (-(1 - γ (N + m))) *
            (Real.exp (-∑ k ∈ Finset.Ico N (N + m), (1 - γ k)) * max (v N - δ) 0) :=
          mul_le_mul_of_nonneg_right hexp hprod_nn
      _ = Real.exp (-∑ k ∈ Finset.Ico N (N + (m + 1)), (1 - γ k)) * max (v N - δ) 0 := by
          rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hk, neg_add, Real.exp_add, mul_assoc]
          ring

private lemma tendsto_sum_Ico_atTop_of_not_summable {a : ℕ → ℝ} {k₀ : ℕ}
    (ha : ∀ k ≥ k₀, 0 ≤ a k) (hnsum : ¬ Summable a) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.Ico k₀ n, a k) atTop atTop := by
  have hshift_nsum : ¬ Summable (fun m ↦ a (m + k₀)) :=
    mt (summable_nat_add_iff k₀).mp hnsum
  have hshift_div : Tendsto (fun m ↦ ∑ j ∈ Finset.range m, a (j + k₀)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun m ↦ ha (m + k₀) (Nat.le_add_left k₀ m)).mp
      hshift_nsum
  refine (hshift_div.comp (tendsto_sub_atTop_nat k₀)).congr fun n ↦ ?_
  rw [Function.comp_apply, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_comm]

/-- Polyak's diminishing-gain scalar recurrence convergence theorem (tail-indexed form): if
`0 ≤ v k`, `0 ≤ γ k < 1`, `0 ≤ ε k`, and `v (k + 1) ≤ γ k * v k + ε k` for all `k ≥ k₀`,
the tail partial sums `∑ k ∈ Finset.Ico k₀ n, (1 - γ k)` diverge to `+∞`, and
`ε k / (1 - γ k) → 0` as `k → ∞`, then `v k → 0`. -/
theorem tendsto_zero_of_le_mul_add_of_tail {v γ ε : ℕ → ℝ} {k₀ : ℕ}
    (hv : ∀ k ≥ k₀, 0 ≤ v k) (hγ₀ : ∀ k ≥ k₀, 0 ≤ γ k) (hγ₁ : ∀ k ≥ k₀, γ k < 1)
    (hε : ∀ k ≥ k₀, 0 ≤ ε k) (hrec : ∀ k ≥ k₀, v (k + 1) ≤ γ k * v k + ε k)
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.Ico k₀ n, (1 - γ k)) atTop atTop)
    (hratio : Tendsto (fun k ↦ ε k / (1 - γ k)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hδ : 0 < η / 2 := half_pos hη
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hratio (η / 2) hδ
  let N : ℕ := max k₀ N₁
  have hk₀N : k₀ ≤ N := le_max_left k₀ N₁
  have hN₁N : N₁ ≤ N := le_max_right k₀ N₁
  have hε_tail : ∀ k ≥ N, ε k ≤ (1 - γ k) * (η / 2) := fun k hk ↦ by
    have hk₀ : k₀ ≤ k := hk₀N.trans hk
    have hpos : 0 < 1 - γ k := sub_pos.mpr (hγ₁ k hk₀)
    have hdist : dist (ε k / (1 - γ k)) 0 < η / 2 := hN₁ k (hN₁N.trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hε k hk₀) hpos.le)] at hdist
    have hle := (div_le_iff₀ hpos).mp hdist.le
    linarith
  have hIco_div : Tendsto (fun n ↦ ∑ k ∈ Finset.Ico N n, (1 - γ k)) atTop atTop := by
    have hsub := tendsto_atTop_add_const_right atTop (-(∑ k ∈ Finset.Ico k₀ N, (1 - γ k))) hdiv
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← Finset.sum_Ico_consecutive (fun k ↦ 1 - γ k) hk₀N hn]
    ring
  have hexp_zero :
      Tendsto (fun n ↦ Real.exp (-∑ k ∈ Finset.Ico N n, (1 - γ k)) * max (v N - η / 2) 0)
        atTop (𝓝 0) := by
    have hneg : Tendsto (fun n ↦ -∑ k ∈ Finset.Ico N n, (1 - γ k)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hIco_div
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp hneg).mul_const (max (v N - η / 2) 0)
  obtain ⟨M, hM⟩ :=
    (eventually_ge_atTop N |>.and (hexp_zero.eventually (gt_mem_nhds hδ))).exists_forall_of_atTop
  refine ⟨M, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := (hM n hn).1
  have hlt : Real.exp (-∑ k ∈ Finset.Ico N n, (1 - γ k)) * max (v N - η / 2) 0 < η / 2 :=
    (hM n hn).2
  have hbound := max_sub_le_exp_neg_sum_Ico (fun k hk ↦ hγ₀ k (hk₀N.trans hk))
    (fun k hk ↦ hrec k (hk₀N.trans hk)) hε_tail (n - N)
  rw [Nat.add_sub_of_le hNn] at hbound
  have hvn_nn : 0 ≤ v n := hv n (hk₀N.trans hNn)
  have hvn_lt : v n < η := by linarith [le_max_left (v n - η / 2) 0]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hvn_nn]
  exact hvn_lt

/-- Global (`k₀ = 0`) specialization of Polyak's diminishing-gain scalar recurrence convergence
theorem: if `0 ≤ v k`, `0 ≤ γ k < 1`, `0 ≤ ε k`, and `v (k + 1) ≤ γ k * v k + ε k` for all
`k : ℕ`, `∑ k ∈ Finset.range n, (1 - γ k) → +∞`, and `ε k / (1 - γ k) → 0`, then `v k → 0`. -/
theorem tendsto_zero_of_le_mul_add {v γ ε : ℕ → ℝ}
    (hv : ∀ k, 0 ≤ v k) (hγ₀ : ∀ k, 0 ≤ γ k) (hγ₁ : ∀ k, γ k < 1)
    (hε : ∀ k, 0 ≤ ε k) (hrec : ∀ k, v (k + 1) ≤ γ k * v k + ε k)
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (1 - γ k)) atTop atTop)
    (hratio : Tendsto (fun k ↦ ε k / (1 - γ k)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) :=
  tendsto_zero_of_le_mul_add_of_tail (k₀ := 0) (fun k _ ↦ hv k) (fun k _ ↦ hγ₀ k)
    (fun k _ ↦ hγ₁ k) (fun k _ ↦ hε k) (fun k _ ↦ hrec k)
    (by simpa only [Nat.Ico_zero_eq_range] using hdiv) hratio

/-- Tail-indexed Polyak convergence theorem with `¬ Summable (fun k ↦ 1 - γ k)` in place of
explicit partial-sum divergence. -/
theorem tendsto_zero_of_le_mul_add_of_not_summable_of_tail {v γ ε : ℕ → ℝ} {k₀ : ℕ}
    (hv : ∀ k ≥ k₀, 0 ≤ v k) (hγ₀ : ∀ k ≥ k₀, 0 ≤ γ k) (hγ₁ : ∀ k ≥ k₀, γ k < 1)
    (hε : ∀ k ≥ k₀, 0 ≤ ε k) (hrec : ∀ k ≥ k₀, v (k + 1) ≤ γ k * v k + ε k)
    (hnsum : ¬ Summable (fun k ↦ 1 - γ k))
    (hratio : Tendsto (fun k ↦ ε k / (1 - γ k)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) :=
  tendsto_zero_of_le_mul_add_of_tail hv hγ₀ hγ₁ hε hrec
    (tendsto_sum_Ico_atTop_of_not_summable (fun k hk ↦ sub_nonneg.mpr (hγ₁ k hk).le) hnsum) hratio

/-- Global (`k₀ = 0`) Polyak convergence theorem with `¬ Summable (fun k ↦ 1 - γ k)` in place of
explicit partial-sum divergence. -/
theorem tendsto_zero_of_le_mul_add_of_not_summable {v γ ε : ℕ → ℝ}
    (hv : ∀ k, 0 ≤ v k) (hγ₀ : ∀ k, 0 ≤ γ k) (hγ₁ : ∀ k, γ k < 1)
    (hε : ∀ k, 0 ≤ ε k) (hrec : ∀ k, v (k + 1) ≤ γ k * v k + ε k)
    (hnsum : ¬ Summable (fun k ↦ 1 - γ k))
    (hratio : Tendsto (fun k ↦ ε k / (1 - γ k)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) :=
  tendsto_zero_of_le_mul_add_of_not_summable_of_tail (k₀ := 0) (fun k _ ↦ hv k)
    (fun k _ ↦ hγ₀ k) (fun k _ ↦ hγ₁ k) (fun k _ ↦ hε k) (fun k _ ↦ hrec k) hnsum hratio

/-- Tail-indexed step-size parameterization (`α k = 1 - γ k`) of Polyak's recurrence convergence
theorem: if `0 ≤ v k`, `0 < α k`, `α k ≤ 1`, `0 ≤ ε k`, and
`v (k + 1) ≤ (1 - α k) * v k + ε k` for all `k ≥ k₀`, `∑ k ∈ Finset.Ico k₀ n, α k → +∞`, and
`ε k / α k → 0`, then `v k → 0`. -/
theorem tendsto_zero_of_le_one_sub_mul_add_of_tail {v α ε : ℕ → ℝ} {k₀ : ℕ}
    (hv : ∀ k ≥ k₀, 0 ≤ v k) (hα₀ : ∀ k ≥ k₀, 0 < α k) (hα₁ : ∀ k ≥ k₀, α k ≤ 1)
    (hε : ∀ k ≥ k₀, 0 ≤ ε k) (hrec : ∀ k ≥ k₀, v (k + 1) ≤ (1 - α k) * v k + ε k)
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.Ico k₀ n, α k) atTop atTop)
    (hratio : Tendsto (fun k ↦ ε k / α k) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) :=
  tendsto_zero_of_le_mul_add_of_tail hv (fun k hk ↦ sub_nonneg.mpr (hα₁ k hk))
    (fun k hk ↦ sub_lt_self 1 (hα₀ k hk)) hε hrec (by simpa only [sub_sub_cancel] using hdiv)
    (by simpa only [sub_sub_cancel] using hratio)

/-- Global (`k₀ = 0`) step-size parameterization (`α k = 1 - γ k`) of Polyak's recurrence
convergence theorem: if `0 ≤ v k`, `0 < α k`, `α k ≤ 1`, `0 ≤ ε k`, and
`v (k + 1) ≤ (1 - α k) * v k + ε k` for all `k : ℕ`, `∑ k ∈ Finset.range n, α k → +∞`, and
`ε k / α k → 0`, then `v k → 0`. -/
theorem tendsto_zero_of_le_one_sub_mul_add {v α ε : ℕ → ℝ}
    (hv : ∀ k, 0 ≤ v k) (hα₀ : ∀ k, 0 < α k) (hα₁ : ∀ k, α k ≤ 1)
    (hε : ∀ k, 0 ≤ ε k) (hrec : ∀ k, v (k + 1) ≤ (1 - α k) * v k + ε k)
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, α k) atTop atTop)
    (hratio : Tendsto (fun k ↦ ε k / α k) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) :=
  tendsto_zero_of_le_one_sub_mul_add_of_tail (k₀ := 0) (fun k _ ↦ hv k) (fun k _ ↦ hα₀ k)
    (fun k _ ↦ hα₁ k) (fun k _ ↦ hε k) (fun k _ ↦ hrec k)
    (by simpa only [Nat.Ico_zero_eq_range] using hdiv) hratio

/-- Tail-indexed step-size parameterization (`α k = 1 - γ k`) with `¬ Summable α`. -/
theorem tendsto_zero_of_le_one_sub_mul_add_of_not_summable_of_tail {v α ε : ℕ → ℝ} {k₀ : ℕ}
    (hv : ∀ k ≥ k₀, 0 ≤ v k) (hα₀ : ∀ k ≥ k₀, 0 < α k) (hα₁ : ∀ k ≥ k₀, α k ≤ 1)
    (hε : ∀ k ≥ k₀, 0 ≤ ε k) (hrec : ∀ k ≥ k₀, v (k + 1) ≤ (1 - α k) * v k + ε k)
    (hnsum : ¬ Summable α)
    (hratio : Tendsto (fun k ↦ ε k / α k) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) :=
  tendsto_zero_of_le_one_sub_mul_add_of_tail hv hα₀ hα₁ hε hrec
    (tendsto_sum_Ico_atTop_of_not_summable (fun k hk ↦ (hα₀ k hk).le) hnsum) hratio

/-- Global (`k₀ = 0`) step-size parameterization (`α k = 1 - γ k`) with `¬ Summable α`. -/
theorem tendsto_zero_of_le_one_sub_mul_add_of_not_summable {v α ε : ℕ → ℝ}
    (hv : ∀ k, 0 ≤ v k) (hα₀ : ∀ k, 0 < α k) (hα₁ : ∀ k, α k ≤ 1)
    (hε : ∀ k, 0 ≤ ε k) (hrec : ∀ k, v (k + 1) ≤ (1 - α k) * v k + ε k)
    (hnsum : ¬ Summable α)
    (hratio : Tendsto (fun k ↦ ε k / α k) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) :=
  tendsto_zero_of_le_one_sub_mul_add_of_not_summable_of_tail (k₀ := 0) (fun k _ ↦ hv k)
    (fun k _ ↦ hα₀ k) (fun k _ ↦ hα₁ k) (fun k _ ↦ hε k) (fun k _ ↦ hrec k) hnsum hratio

/-- Power-law partial-sum divergence: for every `p ≤ 1`,
`∑ k ∈ Finset.range n, (k + 1 : ℝ) ^ (-p)` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_sum_range_rpow_neg_succ_atTop {p : ℝ} (hp : p ≤ 1) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ((k + 1 : ℝ) ^ (-p))) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ Finset.sum_le_sum fun k _ ↦ ?_)
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc (1 : ℝ) / ((k : ℝ) + 1)
      = ((k : ℝ) + 1) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ ((k : ℝ) + 1) ^ (-p) := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)

/-- Tail-indexed power-law partial-sum divergence: for every `k₀ : ℕ` and `p ≤ 1`,
`∑ k ∈ Finset.Ico k₀ n, (k + 1 : ℝ) ^ (-p)` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_sum_Ico_rpow_neg_succ_atTop (k₀ : ℕ) {p : ℝ} (hp : p ≤ 1) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.Ico k₀ n, ((k + 1 : ℝ) ^ (-p))) atTop atTop := by
  have hsub := tendsto_atTop_add_const_right atTop
    (-(∑ k ∈ Finset.range k₀, ((k + 1 : ℝ) ^ (-p)))) (tendsto_sum_range_rpow_neg_succ_atTop hp)
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop k₀] with n hn
  rw [Finset.sum_Ico_eq_sub _ hn]
  ring

/-- Tail-indexed power-law Polyak convergence corollary: if `0 ≤ p ≤ 1`, `p < q`, `0 < c ≤ 1`,
`0 ≤ C`, `0 ≤ v k`, and
`v (k + 1) ≤ (1 - c * (k + 1 : ℝ) ^ (-p)) * v k + C * (k + 1 : ℝ) ^ (-q)` for all `k ≥ k₀`,
then `v k → 0`. -/
theorem tendsto_zero_of_le_one_sub_rpow_mul_add_of_tail {v : ℕ → ℝ} {k₀ : ℕ} {p q c C : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hpq : p < q) (hc₀ : 0 < c) (hc₁ : c ≤ 1) (hC : 0 ≤ C)
    (hv : ∀ k ≥ k₀, 0 ≤ v k)
    (hrec : ∀ k ≥ k₀,
      v (k + 1) ≤ (1 - c * ((k + 1 : ℝ) ^ (-p))) * v k + C * ((k + 1 : ℝ) ^ (-q))) :
    Tendsto v atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun k ↦ c * ((k + 1 : ℝ) ^ (-p))
  let ε : ℕ → ℝ := fun k ↦ C * ((k + 1 : ℝ) ^ (-q))
  have hα₀ : ∀ k ≥ k₀, 0 < α k := fun k _ ↦
    mul_pos hc₀ (Real.rpow_pos_of_pos (by positivity) (-p))
  have hα₁ : ∀ k ≥ k₀, α k ≤ 1 := fun k _ ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrpow_le : ((k : ℝ) + 1) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (neg_nonpos.mpr hp₀)
    exact (mul_le_mul_of_nonneg_left hrpow_le hc₀.le).trans (by linarith)
  have hε₀ : ∀ k ≥ k₀, 0 ≤ ε k := fun k _ ↦
    mul_nonneg hC (Real.rpow_nonneg (by positivity) (-q))
  have hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.Ico k₀ n, α k) atTop atTop := by
    have hmul := (tendsto_sum_Ico_rpow_neg_succ_atTop k₀ hp₁).const_mul_atTop hc₀
    refine hmul.congr fun n ↦ ?_
    simp only [α, Finset.mul_sum]
  have hratio : Tendsto (fun k ↦ ε k / α k) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(q - p))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).comp hbase
    have hmul : Tendsto (fun k : ℕ ↦ (C / c) * (((k : ℝ) + 1) ^ (-(q - p)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hrpow.const_mul (C / c)
    refine hmul.congr fun k ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsub : -q - (-p) = -(q - p) := by ring
    dsimp only [α, ε]
    rw [mul_div_mul_comm, ← Real.rpow_sub hk_pos, hsub]
  exact tendsto_zero_of_le_one_sub_mul_add_of_tail hv hα₀ hα₁ hε₀ hrec hdiv hratio

/-- Global (`k₀ = 0`) power-law Polyak convergence corollary: if `0 ≤ p ≤ 1`, `p < q`,
`0 < c ≤ 1`, `0 ≤ C`, `0 ≤ v k`, and
`v (k + 1) ≤ (1 - c * (k + 1 : ℝ) ^ (-p)) * v k + C * (k + 1 : ℝ) ^ (-q)` for all `k : ℕ`,
then `v k → 0`. -/
theorem tendsto_zero_of_le_one_sub_rpow_mul_add {v : ℕ → ℝ} {p q c C : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hpq : p < q) (hc₀ : 0 < c) (hc₁ : c ≤ 1) (hC : 0 ≤ C)
    (hv : ∀ k, 0 ≤ v k)
    (hrec : ∀ k,
      v (k + 1) ≤ (1 - c * ((k + 1 : ℝ) ^ (-p))) * v k + C * ((k + 1 : ℝ) ^ (-q))) :
    Tendsto v atTop (𝓝 0) :=
  tendsto_zero_of_le_one_sub_rpow_mul_add_of_tail (k₀ := 0) hp₀ hp₁ hpq hc₀ hc₁ hC
    (fun k _ ↦ hv k) (fun k _ ↦ hrec k)

/-! ### 2. Hypothesis-sharpness witnesses -/

private lemma one_sub_sum_le_prod_one_sub {f : ℕ → ℝ}
    (hf₀ : ∀ i, 0 ≤ f i) (hf₁ : ∀ i, f i ≤ 1) (m : ℕ) :
    1 - ∑ i ∈ Finset.range m, f i ≤ ∏ i ∈ Finset.range m, (1 - f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 : 0 ≤ 1 - f m := sub_nonneg.mpr (hf₁ m)
    have h2 : 0 ≤ ∑ i ∈ Finset.range m, f i := Finset.sum_nonneg fun i _ ↦ hf₀ i
    have h3 : (1 - ∑ i ∈ Finset.range m, f i) * (1 - f m) ≤
        (∏ i ∈ Finset.range m, (1 - f i)) * (1 - f m) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg h2 (hf₀ m)]

private lemma sum_half_pow_add_two (m : ℕ) :
    ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ (i + 2)) = 1 / 2 - (1 / 2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma tendsto_two_mul_add_one_atTop :
    Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by dsimp only [id_eq]; omega) tendsto_id

/-- Sharpness witness for non-summability of `1 - γ k`: with `γ k = 1 - (1 / 2) ^ (k + 1)`,
`ε k = 0`, and `v k = ∏ j ∈ Finset.range k, γ j`, all other hypotheses hold while
`Summable (fun k ↦ 1 - γ k)`, yet `1 / 4 ≤ v k` for all `k` and `¬ Tendsto v atTop (𝓝 0)`. -/
theorem not_tendsto_zero_of_summable_one_sub :
    let γ : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ (k + 1)
    let ε : ℕ → ℝ := fun _ ↦ 0
    let v : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, γ j
    (∀ k, 0 ≤ v k) ∧ (∀ k, 0 ≤ γ k ∧ γ k < 1) ∧ (∀ k, 0 ≤ ε k) ∧
      (∀ k, v (k + 1) ≤ γ k * v k + ε k) ∧ Summable (fun k ↦ 1 - γ k) ∧
      Tendsto (fun k ↦ ε k / (1 - γ k)) atTop (𝓝 0) ∧
      (∀ k, (1 / 4 : ℝ) ≤ v k) ∧ ¬ Tendsto v atTop (𝓝 0) := by
  intro γ ε v
  have hpow_le : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := fun k ↦ by
    calc (1 / 2 : ℝ) ^ (k + 1)
        ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 1 k)
      _ = 1 / 2 := by norm_num
  have hγ : ∀ k, 0 ≤ γ k ∧ γ k < 1 := fun k ↦ by
    have hp0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    dsimp only [γ]
    exact ⟨by linarith [hpow_le k], by linarith⟩
  have hsum : Summable (fun k ↦ 1 - γ k) := by
    have heq : (fun k ↦ 1 - γ k) = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by
      ext k
      dsimp only [γ]
      rw [pow_succ]
      ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hv_ge : ∀ k, (1 / 4 : ℝ) ≤ v k := fun k ↦ by
    cases k with
    | zero =>
      simp only [v, Finset.range_zero, Finset.prod_empty]
      norm_num
    | succ m =>
      have hprod_split : v (m + 1) = (∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 2))) *
          (1 / 2 : ℝ) := by
        dsimp only [v, γ]
        rw [Finset.prod_range_succ']
        norm_num
      have hbern : 1 - ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ (j + 2)) ≤
          ∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 2)) :=
        one_sub_sum_le_prod_one_sub (fun j ↦ by positivity)
          (fun j ↦ by linarith [hpow_le (j + 1)]) m
      have htail_ge : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 2)) := by
        rw [sum_half_pow_add_two] at hbern
        have hp_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
        linarith
      rw [hprod_split]
      linarith
  have hv_not : ¬ Tendsto v atTop (𝓝 0) := fun hv0 ↦ by
    have hle := ge_of_tendsto' hv0 hv_ge
    norm_num at hle
  refine ⟨fun k ↦ by linarith [hv_ge k], hγ, fun _ ↦ le_rfl, fun k ↦ ?_, hsum, ?_, hv_ge, hv_not⟩
  · simp only [v, ε, Finset.prod_range_succ, add_zero, mul_comm, le_refl]
  · simpa only [ε, zero_div] using tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)

/-- Sharpness witness for `ε k / (1 - γ k) → 0`: for any `c > 0`, taking `γ k = 1 / 2`,
`ε k = c / 2`, and `v k = c` satisfies all hypotheses except `ε k / (1 - γ k) → 0` (the ratio
equals `c` identically), yet `¬ Tendsto v atTop (𝓝 0)`. -/
theorem not_tendsto_zero_of_ratio_pos_const {c : ℝ} (hc : 0 < c) :
    let γ : ℕ → ℝ := fun _ ↦ 1 / 2
    let ε : ℕ → ℝ := fun _ ↦ c / 2
    let v : ℕ → ℝ := fun _ ↦ c
    (∀ k, 0 ≤ v k) ∧ (∀ k, 0 ≤ γ k ∧ γ k < 1) ∧ (∀ k, 0 ≤ ε k) ∧
      (∀ k, v (k + 1) ≤ γ k * v k + ε k) ∧
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (1 - γ k)) atTop atTop ∧
      (∀ k, ε k / (1 - γ k) = c) ∧ ¬ Tendsto v atTop (𝓝 0) := by
  intro γ ε v
  have hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (1 - γ k)) atTop atTop := by
    have heq : (fun n ↦ ∑ k ∈ Finset.range n, (1 - γ k)) = fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) := by
      ext n
      simp only [γ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [heq]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hratio : ∀ k, ε k / (1 - γ k) = c := fun _ ↦ by
    dsimp only [γ, ε]
    ring
  have hv_not : ¬ Tendsto v atTop (𝓝 0) := fun hv0 ↦ by
    have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds hv0
    linarith
  exact ⟨fun _ ↦ hc.le, fun _ ↦ by norm_num, fun _ ↦ by positivity,
    fun _ ↦ by dsimp only [γ, ε, v]; linarith, hdiv, hratio, hv_not⟩

/-- Sharpness witness for strict contraction `γ k < 1`: alternating `γ (2 * k) = 1`,
`ε (2 * k) = 1` and `γ (2 * k + 1) = 1 / 2`, `ε (2 * k + 1) = 0` with `v 0 = 0`,
`v (k + 1) = γ k * v k + ε k` satisfies `0 ≤ γ k ≤ 1`, `∑ (1 - γ k) → +∞`, and
`ε k / (1 - γ k) = 0` identically (under Lean's totalized division), yet `1 ≤ v (2 * k + 1)`
for all `k` and `¬ Tendsto v atTop (𝓝 0)`. -/
theorem not_tendsto_zero_of_gamma_eq_one :
    let γ : ℕ → ℝ := fun k ↦ if Even k then 1 else 1 / 2
    let ε : ℕ → ℝ := fun k ↦ if Even k then 1 else 0
    let v : ℕ → ℝ := Nat.rec 0 fun k vk ↦ γ k * vk + ε k
    (∀ k, 0 ≤ v k) ∧ (∀ k, 0 ≤ γ k ∧ γ k ≤ 1) ∧ (∀ k, 0 ≤ ε k) ∧
      (∀ k, v (k + 1) ≤ γ k * v k + ε k) ∧
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (1 - γ k)) atTop atTop ∧
      (∀ k, ε k / (1 - γ k) = 0) ∧
      Tendsto (fun k ↦ ε k / (1 - γ k)) atTop (𝓝 0) ∧
      (∀ k, 1 ≤ v (2 * k + 1)) ∧ ¬ Tendsto v atTop (𝓝 0) := by
  intro γ ε v
  have hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1 := fun k ↦ by
    dsimp only [γ]
    split_ifs <;> norm_num
  have hε : ∀ k, 0 ≤ ε k := fun k ↦ by
    dsimp only [ε]
    split_ifs <;> norm_num
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg (mul_nonneg (hγ k).1 ih) (hε k)
  have hnsum : ¬ Summable (fun k ↦ 1 - γ k) := fun hs ↦ by
    have hlim := hs.tendsto_atTop_zero.comp tendsto_two_mul_add_one_atTop
    have hval : (fun k : ℕ ↦ 1 - γ (2 * k + 1)) = fun _ ↦ (1 / 2 : ℝ) := by
      ext k
      have hnot : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      simp only [γ, hnot, ↓reduceIte]
      norm_num
    have hlim' : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hval] using hlim
    have hhalf : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim'
    norm_num at hhalf
  have hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (1 - γ k)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ sub_nonneg.mpr (hγ k).2).mp hnsum
  have hdiv_zero : ∀ k, ε k / (1 - γ k) = 0 := fun k ↦ by
    dsimp only [γ, ε]
    split_ifs <;> simp
  have hodd_ge : ∀ k, 1 ≤ v (2 * k + 1) := fun k ↦ by
    have hev : Even (2 * k) := even_two_mul k
    have hstep : v (2 * k + 1) = γ (2 * k) * v (2 * k) + ε (2 * k) := rfl
    rw [hstep]
    simp only [γ, ε, hev, ↓reduceIte, one_mul]
    linarith [hv_nn (2 * k)]
  have hv_not : ¬ Tendsto v atTop (𝓝 0) := fun hv0 ↦ by
    have hge := ge_of_tendsto' (hv0.comp tendsto_two_mul_add_one_atTop) hodd_ge
    linarith
  refine ⟨hv_nn, hγ, hε, fun _ ↦ le_rfl, hdiv, hdiv_zero, ?_, hodd_ge, hv_not⟩
  simpa only [hdiv_zero] using tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)

end Optimization
