/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Monotonicity and Stirling Asymptotics of Uniform-Matroid Correlation-Gap Constants

This module develops the analytic properties of the finite-rank uniform-matroid correlation-gap
constants $c_{d, r} = 1 - \binom{r}{d} (d/r)^d (1 - d/r)^{r + 1 - d}$ and their dimension-free
Poisson limit $\gamma_d = 1 - e^{-d} d^d / d!$:

* **Monotonicity and Poisson convergence**: for fixed $d \ge 1$, the sequence $r \mapsto c_{d, r}$
  is non-increasing for $d < r$ and converges as $r \to \infty$ to $\gamma_d \in (0, 1)$, yielding
  $0 < \gamma_d \le c_{d, r}$ and $c_{d, r}^{-1} \le \gamma_d^{-1}$.
* **Stirling asymptotics**: using the quantitative complex Stirling bound for the Gamma function,
  we establish the second-order expansion
  $\gamma_d^{-1} = 1 + (2\pi d)^{-1/2} + O(d^{-1})$ and its first-order consequence
  $\gamma_d^{-1} = 1 + O(d^{-1/2})$ as $d \to \infty$.

## Main declarations

* `PaperLib.Optimization.correlationGapConst`,
  `PaperLib.Optimization.correlationGapConst_def`: the finite-rank uniform-matroid
  correlation-gap constant $c_{d, r}$.
* `PaperLib.Optimization.limitingCorrelationGapConst`,
  `PaperLib.Optimization.limitingCorrelationGapConst_def`: the limiting constant
  $\gamma_d = 1 - e^{-d} d^d / d!$.
* `PaperLib.Optimization.limitingCorrelationGapConst_lt_one`,
  `PaperLib.Optimization.limitingCorrelationGapConst_pos`: strict bounds $0 < \gamma_d < 1$ for
  $d \ge 1$ (and $\gamma_d < 1$ for all $d \in \mathbb{N}$).
* `PaperLib.Optimization.correlationGapConst_ge_succ`,
  `PaperLib.Optimization.tendsto_correlationGapConst`,
  `PaperLib.Optimization.limitingCorrelationGapConst_le_correlationGapConst`,
  `PaperLib.Optimization.correlationGapConst_pos`,
  `PaperLib.Optimization.inv_correlationGapConst_le_inv_limitingCorrelationGapConst`: rank
  monotonicity, convergence to $\gamma_d$, positivity, and inverse factor bounds.
* `PaperLib.Optimization.isBigO_inv_limitingCorrelationGapConst_sub_one_add`,
  `PaperLib.Optimization.isBigO_inv_limitingCorrelationGapConst_sub_one`: Stirling asymptotic
  expansions of $\gamma_d^{-1}$.

## References

* Minbo Gao, Zhengfeng Ji, Chenghua Liu, *A Correlation-Gap Bound for Nonlinear Gaussian PCA*,
  arXiv:2607.15035 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

open Asymptotics Filter Finset

/-! ### Finite-rank and limiting uniform-matroid correlation-gap constants -/

/-- The finite-rank uniform-matroid correlation-gap constant
$c_{d, r} = 1 - \binom{r}{d} (d/r)^d (1 - d/r)^{r + 1 - d}$. -/
noncomputable def correlationGapConst (d r : ℕ) : ℝ :=
  1 - (r.choose d : ℝ) * ((d : ℝ) / (r : ℝ)) ^ d * (1 - (d : ℝ) / (r : ℝ)) ^ (r + 1 - d)

/-- Definitional formula for `PaperLib.Optimization.correlationGapConst`. -/
theorem correlationGapConst_def (d r : ℕ) :
    correlationGapConst d r =
      1 - (r.choose d : ℝ) * ((d : ℝ) / (r : ℝ)) ^ d *
        (1 - (d : ℝ) / (r : ℝ)) ^ (r + 1 - d) := by
  rw [correlationGapConst]

/-- The limiting dimension-free uniform-matroid correlation-gap constant
$\gamma_d = 1 - e^{-d} d^d / d!$. -/
noncomputable def limitingCorrelationGapConst (d : ℕ) : ℝ :=
  1 - Real.exp (-(d : ℝ)) * (d : ℝ) ^ d / (d.factorial : ℝ)

/-- Definitional formula for `PaperLib.Optimization.limitingCorrelationGapConst`. -/
theorem limitingCorrelationGapConst_def (d : ℕ) :
    limitingCorrelationGapConst d =
      1 - Real.exp (-(d : ℝ)) * (d : ℝ) ^ d / (d.factorial : ℝ) := by
  rw [limitingCorrelationGapConst]

/-! ### Monotonicity, convergence, and positivity of $c_{d, r}$ and $\gamma_d$ -/

/-- For every $d \in \mathbb{N}$, the limiting correlation-gap constant satisfies
$\gamma_d < 1$. -/
theorem limitingCorrelationGapConst_lt_one (d : ℕ) : limitingCorrelationGapConst d < 1 := by
  rw [limitingCorrelationGapConst_def, sub_lt_self_iff]
  rcases eq_zero_or_pos d with rfl | hd
  · simp
  · have _hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity

/-- For $d \ge 1$, the limiting correlation-gap constant is strictly positive:
$0 < \gamma_d$. -/
theorem limitingCorrelationGapConst_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < limitingCorrelationGapConst d := by
  rw [limitingCorrelationGapConst_def, sub_pos]
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1)
  rw [sum_range_succ] at hsum
  have h0 : (1 : ℝ) ≤ ∑ i ∈ range d, (d : ℝ) ^ i / (i.factorial : ℝ) := by
    have hle := single_le_sum (f := fun i : ℕ ↦ (d : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (mem_range.mpr hd)
    simpa using hle
  have hlt : (d : ℝ) ^ d / (d.factorial : ℝ) < Real.exp (d : ℝ) := by linarith
  have hexp : Real.exp (-(d : ℝ)) * (d : ℝ) ^ d / (d.factorial : ℝ) <
      Real.exp (-(d : ℝ)) * Real.exp (d : ℝ) := by
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hexp

private theorem one_add_inv_pow_succ_ge (n : ℕ) (hn : 1 ≤ n) :
    (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 2) ≤ (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  have _hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by field_simp
  have h2 : 1 + 1 / ((n + 1 : ℕ) : ℝ) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
    push_cast; field_simp; ring
  have hsplit : ((n : ℝ) + 1) / (n : ℝ) =
      (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) := by
    field_simp; ring
  have ha_nonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 2)) := by positivity
  have hbern : 1 + ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 2))) ≤
      (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ (n + 1) :=
    one_add_mul_le_pow (by linarith) (n + 1)
  have hdiff : (1 + ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 2)))) -
      ((n : ℝ) + 2) / ((n : ℝ) + 1) =
      1 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
    push_cast; field_simp; ring
  have hpos : 0 ≤ 1 / ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) := by positivity
  have hfrac : ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤
      1 + ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 2))) := by linarith
  rw [h1, h2, hsplit, mul_pow, pow_succ (((n : ℝ) + 2) / ((n : ℝ) + 1)) (n + 1)]
  exact mul_le_mul_of_nonneg_left (hfrac.trans hbern) (by positivity)

private theorem one_add_inv_pow_succ_le_of_le {m r : ℕ} (hm : 1 ≤ m) (hmr : m ≤ r) :
    (1 + 1 / (r : ℝ)) ^ (r + 1) ≤ (1 + 1 / (m : ℝ)) ^ (m + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hmr with rfl | hlt
    · exact le_rfl
    · have hmr' : m ≤ r := Nat.le_of_lt_succ hlt
      exact (one_add_inv_pow_succ_ge r (hm.trans hmr')).trans (ih hmr')

/-- The finite-rank correlation-gap constant $c_{d, r}$ is non-increasing in the rank $r$ for
$1 \le d < r$. -/
theorem correlationGapConst_ge_succ {d r : ℕ} (hd : 1 ≤ d) (hdr : d < r) :
    correlationGapConst d (r + 1) ≤ correlationGapConst d r := by
  rw [correlationGapConst_def, correlationGapConst_def]
  set m : ℕ := r - d
  have hm : 1 ≤ m := by omega
  have hmr : m ≤ r := Nat.sub_le r d
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hd.trans hdr.le))
  have _hm1_0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hr1_0 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hpow := one_add_inv_pow_succ_le_of_le hm hmr
  have h1r : 1 + 1 / (r : ℝ) = ((r + 1 : ℕ) : ℝ) / (r : ℝ) := by push_cast; field_simp
  have h1m : 1 + 1 / (m : ℝ) = ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by push_cast; field_simp
  rw [h1r, h1m, div_pow, div_pow, div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hm0 _)] at hpow
  have hsub1 : r + 1 - d = m + 1 := by omega
  have hsub2 : r + 1 + 1 - d = m + 2 := by omega
  have h1dr : 1 - (d : ℝ) / (r : ℝ) = (m : ℝ) / (r : ℝ) := by
    rw [← (Nat.cast_sub hdr.le).symm]; field_simp
  have h1dr1 : 1 - (d : ℝ) / ((r + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) := by
    have hrm1 : ((r + 1 : ℕ) : ℝ) - (d : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      rw [← hsub1, Nat.cast_sub (by omega)]
    rw [← hrm1]; field_simp
  have hchoose : ((r + 1).choose d : ℝ) * ((m + 1 : ℕ) : ℝ) =
      (r.choose d : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    have h := (Nat.choose_mul_succ_eq r d).symm
    rw [hsub1] at h; exact_mod_cast h
  have hterm_r :
      (r.choose d : ℝ) * ((d : ℝ) / (r : ℝ)) ^ d * (1 - (d : ℝ) / (r : ℝ)) ^ (r + 1 - d) =
        (r.choose d : ℝ) * (d : ℝ) ^ d * ((m : ℝ) ^ (m + 1) / (r : ℝ) ^ (r + 1)) := by
    rw [h1dr, hsub1, div_pow, div_pow, mul_assoc, div_mul_div_comm, ← pow_add,
      show d + (m + 1) = r + 1 by omega]
    ring
  have hterm_r1 :
      ((r + 1).choose d : ℝ) * ((d : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ d *
          (1 - (d : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1 + 1 - d) =
        (r.choose d : ℝ) * (d : ℝ) ^ d *
          (((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) := by
    rw [h1dr1, hsub2, div_pow, div_pow]
    have hrexp : ((r + 1 : ℕ) : ℝ) ^ d * ((r + 1 : ℕ) : ℝ) ^ (m + 2) =
        ((r + 1 : ℕ) : ℝ) ^ (r + 1) * ((r + 1 : ℕ) : ℝ) := by
      rw [← pow_add, ← pow_succ, show d + (m + 2) = r + 1 + 1 by omega]
    rw [pow_succ ((m + 1 : ℕ) : ℝ) (m + 1), mul_assoc, div_mul_div_comm, hrexp, ← mul_div_assoc]
    have hcancel :
        ((r + 1).choose d : ℝ) * ((d : ℝ) ^ d *
          (((m + 1 : ℕ) : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ))) =
        (r.choose d : ℝ) * (d : ℝ) ^ d *
          ((m + 1 : ℕ) : ℝ) ^ (m + 1) * ((r + 1 : ℕ) : ℝ) := by
      linear_combination ((d : ℝ) ^ d * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) * hchoose
    rw [hcancel, mul_div_mul_right _ _ hr1_0.ne', mul_div_assoc]
  have hdiv_le : (m : ℝ) ^ (m + 1) / (r : ℝ) ^ (r + 1) ≤
      ((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) := by
    rw [div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hr1_0 _)]; linarith
  have hmul_le :
      (r.choose d : ℝ) * (d : ℝ) ^ d * ((m : ℝ) ^ (m + 1) / (r : ℝ) ^ (r + 1)) ≤
        (r.choose d : ℝ) * (d : ℝ) ^ d *
          (((m + 1 : ℕ) : ℝ) ^ (m + 1) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) :=
    mul_le_mul_of_nonneg_left hdiv_le (by positivity)
  linarith

private theorem choose_mul_sub_cast (n k : ℕ) :
    (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) = (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
  exact_mod_cast (Nat.choose_succ_right_eq n k).symm

private theorem factorial_mul_choose_div_pow_eq_prod {d r : ℕ} (hdr : d ≤ r) (hr : 0 < r) :
    (d.factorial : ℝ) * (r.choose d : ℝ) / (r : ℝ) ^ d =
      ∏ i ∈ range d, (1 - (i : ℝ) / (r : ℝ)) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  induction d with
  | zero => simp
  | succ d ih =>
    rw [prod_range_succ, ← ih (by omega)]
    have hchoose := choose_mul_sub_cast r d
    rw [Nat.cast_sub (by omega)] at hchoose
    have hfac : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ d
    have hsub : 1 - (d : ℝ) / (r : ℝ) = ((r : ℝ) - (d : ℝ)) / (r : ℝ) := by field_simp
    rw [hfac, hsub, pow_succ]
    field_simp
    linear_combination -hchoose

/-- As $r \to \infty$ with $d \ge 1$ fixed, the finite-rank correlation-gap constant $c_{d, r}$
converges to the limiting constant $\gamma_d = 1 - e^{-d} d^d / d!$. -/
theorem tendsto_correlationGapConst {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun r : ℕ ↦ correlationGapConst d r) Filter.atTop
      (nhds (limitingCorrelationGapConst d)) := by
  have h1_sub (c : ℝ) : Tendsto (fun r : ℕ ↦ 1 - c / (r : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hprod : ∀ m : ℕ,
      Tendsto (fun r : ℕ ↦ ∏ i ∈ range m, (1 - (i : ℝ) / (r : ℝ))) atTop (nhds 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => simpa [prod_range_succ] using ih.mul (h1_sub (m : ℝ))
  have hexp :
      Tendsto (fun r : ℕ ↦ (1 + -(d : ℝ) / (r : ℝ)) ^ r) atTop (nhds (Real.exp (-(d : ℝ)))) :=
    Real.tendsto_one_add_div_pow_exp (-(d : ℝ))
  have hpow_d : Tendsto (fun r : ℕ ↦ (1 - (d : ℝ) / (r : ℝ)) ^ d) atTop (nhds 1) := by
    simpa using (h1_sub (d : ℝ)).pow d
  have hmain :
      Tendsto (fun r : ℕ ↦
        1 - ((d : ℝ) ^ d / (d.factorial : ℝ)) *
          (∏ i ∈ range d, (1 - (i : ℝ) / (r : ℝ))) *
          ((1 + -(d : ℝ) / (r : ℝ)) ^ r * (1 - (d : ℝ) / (r : ℝ)) /
            (1 - (d : ℝ) / (r : ℝ)) ^ d))
        atTop (nhds (limitingCorrelationGapConst d)) := by
    rw [limitingCorrelationGapConst_def]
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (d : ℝ) ^ d / (d.factorial : ℝ))).mul (hprod d)).mul
        ((hexp.mul (h1_sub (d : ℝ))).div hpow_d one_ne_zero))
    convert hlim using 2; ring
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop d] with r hr
  rw [correlationGapConst_def]
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (hd.trans hr.le)
  have _hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  have h1dr_pos : 0 < 1 - (d : ℝ) / (r : ℝ) := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hr_pos)]; exact_mod_cast hr
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hprod_eq := factorial_mul_choose_div_pow_eq_prod hr.le hr_pos
  have hchoose_eq :
      (r.choose d : ℝ) * ((d : ℝ) / (r : ℝ)) ^ d =
        ((d : ℝ) ^ d / (d.factorial : ℝ)) * ∏ i ∈ range d, (1 - (i : ℝ) / (r : ℝ)) := by
    rw [← hprod_eq, div_pow]; field_simp
  have hpow_eq :
      (1 + -(d : ℝ) / (r : ℝ)) ^ r * (1 - (d : ℝ) / (r : ℝ)) /
          (1 - (d : ℝ) / (r : ℝ)) ^ d =
        (1 - (d : ℝ) / (r : ℝ)) ^ (r + 1 - d) := by
    have hneg : 1 + -(d : ℝ) / (r : ℝ) = 1 - (d : ℝ) / (r : ℝ) := by ring
    rw [hneg, ← pow_succ, div_eq_iff (pow_ne_zero d h1dr_pos.ne'), ← pow_add,
      Nat.sub_add_cancel (by omega)]
  rw [hchoose_eq, hpow_eq]

/-- For $1 \le d < r$, the finite-rank correlation-gap constant is bounded below by the
limiting constant: $\gamma_d \le c_{d, r}$. -/
theorem limitingCorrelationGapConst_le_correlationGapConst {d r : ℕ} (hd : 1 ≤ d)
    (hdr : d < r) :
    limitingCorrelationGapConst d ≤ correlationGapConst d r := by
  have hanti : ∀ m : ℕ, correlationGapConst d (m + r) ≤ correlationGapConst d r := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_add]; exact (correlationGapConst_ge_succ hd (by omega)).trans ih
  exact le_of_tendsto' ((tendsto_correlationGapConst hd).comp (tendsto_add_atTop_nat r)) hanti

/-- For $1 \le d < r$, the finite-rank correlation-gap constant is strictly positive:
$0 < c_{d, r}$. -/
theorem correlationGapConst_pos {d r : ℕ} (hd : 1 ≤ d) (hdr : d < r) :
    0 < correlationGapConst d r :=
  (limitingCorrelationGapConst_pos hd).trans_le
    (limitingCorrelationGapConst_le_correlationGapConst hd hdr)

/-- For $1 \le d < r$, the inverse finite-rank correlation-gap factor is bounded above by the
inverse limiting factor: $c_{d, r}^{-1} \le \gamma_d^{-1}$. -/
theorem inv_correlationGapConst_le_inv_limitingCorrelationGapConst {d r : ℕ} (hd : 1 ≤ d)
    (hdr : d < r) :
    (correlationGapConst d r)⁻¹ ≤ (limitingCorrelationGapConst d)⁻¹ :=
  inv_anti₀ (limitingCorrelationGapConst_pos hd)
    (limitingCorrelationGapConst_le_correlationGapConst hd hdr)

/-! ### Stirling asymptotic expansion of $\gamma_d^{-1}$ -/

private noncomputable def stirlingRatioTerm (d : ℕ) : ℝ :=
  Real.exp (-(d : ℝ)) * (d : ℝ) ^ d / (d.factorial : ℝ)

private noncomputable def stirlingMainTerm (d : ℕ) : ℝ :=
  1 / √(2 * Real.pi * (d : ℝ))

private theorem abs_exp_sub_one_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  have h1 := Real.add_one_le_exp u
  have h2 := Real.add_one_le_exp (-u)
  have hu_bounds := abs_le.mp hu
  have h3 : (1 - u) * Real.exp u ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos u).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  have _h4 : (1 - u) * (Real.exp u - 1) ≤ u := by linarith
  have hnonneg : 0 ≤ |u| := abs_nonneg u
  have hle_abs : u ≤ |u| := le_abs_self u
  have hneg_le : -|u| ≤ u := neg_abs_le u
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt (Real.exp u - 1) 0 with hle | hgt
  · linarith
  · have h5 : (1 / 2) * (Real.exp u - 1) ≤ (1 - u) * (Real.exp u - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hgt.le
    linarith

private theorem abs_log_stirlingRatioTerm_div_le {d : ℕ} (hd : 1 ≤ d) :
    |Real.log (stirlingRatioTerm d / stirlingMainTerm d)| ≤ 2 / (d : ℝ) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hslit : ((d : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hd0))
  have hst_lt : ‖TauCeti.stirlingRemainder (d : ℝ)‖ < 1 / (12 * (d : ℝ)) := by
    have h := TauCeti.norm_stirlingRemainder_lt hslit
    rw [Complex.arg_ofReal_of_nonneg hd0.le, zero_div, Real.cos_zero, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hd0.le] at h
    exact h
  have hst_re : (TauCeti.stirlingRemainder (d : ℝ)).re =
      Real.log (Real.Gamma (d : ℝ)) -
        (((d : ℝ) - 1 / 2) * Real.log (d : ℝ) - (d : ℝ) + Real.log (2 * Real.pi) / 2) := by
    rw [TauCeti.stirlingRemainder_ofReal hd0, Complex.ofReal_re]
  have hgamma_fac : (d : ℝ) * Real.Gamma (d : ℝ) = (d.factorial : ℝ) := by
    rw [← Real.Gamma_add_one hd0.ne', Real.Gamma_nat_eq_factorial d]
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hgamma_eq : Real.Gamma (d : ℝ) = (d.factorial : ℝ) / (d : ℝ) := by
    rw [← hgamma_fac, mul_div_cancel_left₀ _ hd0.ne']
  have hlog_gamma : Real.log (Real.Gamma (d : ℝ)) =
      Real.log (d.factorial : ℝ) - Real.log (d : ℝ) := by
    rw [hgamma_eq, Real.log_div hfac_pos.ne' hd0.ne']
  have hlog_ratio :
      Real.log (stirlingRatioTerm d / stirlingMainTerm d) =
        -(TauCeti.stirlingRemainder (d : ℝ)).re := by
    rw [hst_re]
    dsimp only [stirlingRatioTerm, stirlingMainTerm]
    have hsqrt_pos : 0 < √(2 * Real.pi * (d : ℝ)) := by positivity
    have hnum_pos : 0 < Real.exp (-(d : ℝ)) * (d : ℝ) ^ d := by positivity
    rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div,
      Real.log_div (mul_pos hnum_pos hsqrt_pos).ne' hfac_pos.ne',
      Real.log_mul hnum_pos.ne' hsqrt_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hd0 d).ne',
      Real.log_exp, Real.log_pow, Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) hd0.ne', hlog_gamma]
    ring
  rw [hlog_ratio, abs_neg]
  have hle : (1 : ℝ) / (12 * (d : ℝ)) ≤ 2 / (d : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hd0]; linarith
  exact (Complex.abs_re_le_norm _).trans (hst_lt.le.trans hle)

private theorem stirling_bounds_of_ge_four {d : ℕ} (hd : 4 ≤ d) :
    stirlingMainTerm d ≤ 1 / 4 ∧
      |stirlingRatioTerm d - stirlingMainTerm d| ≤ 1 / (d : ℝ) ∧
      stirlingRatioTerm d ≤ 2 * stirlingMainTerm d ∧
      1 / 2 ≤ limitingCorrelationGapConst d ∧
      stirlingRatioTerm d * stirlingMainTerm d ≤ 1 / (d : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hmain_pos : 0 < stirlingMainTerm d := by dsimp only [stirlingMainTerm]; positivity
  have hratio_pos : 0 < stirlingRatioTerm d := by dsimp only [stirlingRatioTerm]; positivity
  have hmain_le : stirlingMainTerm d ≤ 1 / 4 := by
    dsimp only [stirlingMainTerm]
    have h16 : (4 : ℝ) ≤ √(2 * Real.pi * (d : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    exact one_div_le_one_div_of_le (by norm_num) h16
  set u : ℝ := Real.log (stirlingRatioTerm d / stirlingMainTerm d)
  have hu_le : |u| ≤ 2 / (d : ℝ) := abs_log_stirlingRatioTerm_div_le hd1
  have h2d_le : 2 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hd0 (by norm_num)]; linarith
  have hu_half : |u| ≤ 1 / 2 := hu_le.trans h2d_le
  have hexp_u : stirlingMainTerm d * Real.exp u = stirlingRatioTerm d := by
    dsimp only [u]
    rw [Real.exp_log (div_pos hratio_pos hmain_pos), mul_div_cancel₀ _ hmain_pos.ne']
  have hexp_sub : |Real.exp u - 1| ≤ 4 / (d : ℝ) :=
    (abs_exp_sub_one_le hu_half).trans
      ((mul_le_mul_of_nonneg_left hu_le zero_le_two).trans_eq (by ring))
  have hdiff_le : |stirlingRatioTerm d - stirlingMainTerm d| ≤ 1 / (d : ℝ) := by
    have hfac : stirlingRatioTerm d - stirlingMainTerm d =
        stirlingMainTerm d * (Real.exp u - 1) := by linarith [hexp_u]
    rw [hfac, abs_mul, abs_of_pos hmain_pos]
    exact (mul_le_mul hmain_le hexp_sub (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hratio_le_two : stirlingRatioTerm d ≤ 2 * stirlingMainTerm d := by
    have hexp_le : Real.exp u ≤ 2 := by
      have h1 := (abs_le.mp (abs_exp_sub_one_le hu_half)).2; linarith
    calc
      stirlingRatioTerm d = stirlingMainTerm d * Real.exp u := hexp_u.symm
      _ ≤ stirlingMainTerm d * 2 := mul_le_mul_of_nonneg_left hexp_le hmain_pos.le
      _ = 2 * stirlingMainTerm d := mul_comm _ _
  have hgamma_ge : 1 / 2 ≤ limitingCorrelationGapConst d := by
    rw [limitingCorrelationGapConst_def]; change 1 / 2 ≤ 1 - stirlingRatioTerm d; linarith
  have hprod_le : stirlingRatioTerm d * stirlingMainTerm d ≤ 1 / (d : ℝ) := by
    have hsq : (stirlingMainTerm d) ^ 2 = 1 / (2 * Real.pi * (d : ℝ)) := by
      dsimp only [stirlingMainTerm]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    calc
      stirlingRatioTerm d * stirlingMainTerm d ≤ 2 * (stirlingMainTerm d) ^ 2 := by
        nlinarith [hmain_pos.le, hratio_le_two]
      _ = 1 / (Real.pi * (d : ℝ)) := by rw [hsq]; field_simp
      _ ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le hd0 (by nlinarith)
  exact ⟨hmain_le, hdiff_le, hratio_le_two, hgamma_ge, hprod_le⟩

/-- **Stirling asymptotic expansion of $\gamma_d^{-1}$ (second-order form)**:
$\gamma_d^{-1} = 1 + (2\pi d)^{-1/2} + O(d^{-1})$ as $d \to \infty$. -/
theorem isBigO_inv_limitingCorrelationGapConst_sub_one_add :
    (fun d : ℕ ↦
      (limitingCorrelationGapConst d)⁻¹ - (1 + 1 / √(2 * Real.pi * (d : ℝ)))) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ)⁻¹) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 4] with d hd
  obtain ⟨_, hdiff_le, _, hgamma_ge, hprod_le⟩ := stirling_bounds_of_ge_four hd
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hgamma_pos : 0 < limitingCorrelationGapConst d := by linarith
  have hratio_pos : 0 < stirlingRatioTerm d := by dsimp only [stirlingRatioTerm]; positivity
  have hmain_pos : 0 < stirlingMainTerm d := by dsimp only [stirlingMainTerm]; positivity
  have hgamma_eq : limitingCorrelationGapConst d = 1 - stirlingRatioTerm d :=
    limitingCorrelationGapConst_def d
  have halg :
      (limitingCorrelationGapConst d)⁻¹ - (1 + 1 / √(2 * Real.pi * (d : ℝ))) =
        ((stirlingRatioTerm d - stirlingMainTerm d) +
          stirlingRatioTerm d * stirlingMainTerm d) /
          limitingCorrelationGapConst d := by
    change (limitingCorrelationGapConst d)⁻¹ - (1 + stirlingMainTerm d) = _
    have hne : limitingCorrelationGapConst d ≠ 0 := hgamma_pos.ne'
    rw [eq_div_iff hne, sub_mul, inv_mul_cancel₀ hne, hgamma_eq]; ring
  rw [halg, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hgamma_pos,
    abs_inv, abs_of_pos hd0, ← one_div]
  have hnum :
      |(stirlingRatioTerm d - stirlingMainTerm d) +
          stirlingRatioTerm d * stirlingMainTerm d| ≤ 2 / (d : ℝ) := by
    calc
      |(stirlingRatioTerm d - stirlingMainTerm d) +
          stirlingRatioTerm d * stirlingMainTerm d| ≤
        |stirlingRatioTerm d - stirlingMainTerm d| +
          |stirlingRatioTerm d * stirlingMainTerm d| := abs_add_le _ _
      _ = |stirlingRatioTerm d - stirlingMainTerm d| +
          stirlingRatioTerm d * stirlingMainTerm d := by
        rw [abs_of_pos (mul_pos hratio_pos hmain_pos)]
      _ ≤ 1 / (d : ℝ) + 1 / (d : ℝ) := add_le_add hdiff_le hprod_le
      _ = 2 / (d : ℝ) := by ring
  rw [div_le_iff₀ hgamma_pos]
  calc
    |(stirlingRatioTerm d - stirlingMainTerm d) +
        stirlingRatioTerm d * stirlingMainTerm d| ≤ 2 / (d : ℝ) := hnum
    _ = 4 * (1 / (d : ℝ)) * (1 / 2) := by ring
    _ ≤ 4 * (1 / (d : ℝ)) * limitingCorrelationGapConst d :=
      mul_le_mul_of_nonneg_left hgamma_ge (by positivity)

/-- **Stirling asymptotic expansion of $\gamma_d^{-1}$ (first-order form)**:
$\gamma_d^{-1} = 1 + O(d^{-1/2})$ as $d \to \infty$. -/
theorem isBigO_inv_limitingCorrelationGapConst_sub_one :
    (fun d : ℕ ↦ (limitingCorrelationGapConst d)⁻¹ - 1) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine IsBigO.of_bound (4 / √(2 * Real.pi)) ?_
  filter_upwards [eventually_ge_atTop 4] with d hd
  obtain ⟨_, _, hratio_le_two, hgamma_ge, _⟩ := stirling_bounds_of_ge_four hd
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hgamma_pos : 0 < limitingCorrelationGapConst d := by linarith
  have hratio_pos : 0 < stirlingRatioTerm d := by dsimp only [stirlingRatioTerm]; positivity
  have hgamma_eq : limitingCorrelationGapConst d = 1 - stirlingRatioTerm d :=
    limitingCorrelationGapConst_def d
  have halg :
      (limitingCorrelationGapConst d)⁻¹ - 1 =
        stirlingRatioTerm d / limitingCorrelationGapConst d := by
    have hne : limitingCorrelationGapConst d ≠ 0 := hgamma_pos.ne'
    rw [eq_div_iff hne, sub_mul, inv_mul_cancel₀ hne, one_mul, hgamma_eq]; ring
  have hmain_rpow :
      stirlingMainTerm d = (1 / √(2 * Real.pi)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [stirlingMainTerm]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (d : ℝ),
      Real.rpow_neg hd0.le, ← one_div, div_mul_div_comm, one_mul]
  rw [halg, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos hratio_pos hgamma_pos),
    abs_of_pos (Real.rpow_pos_of_pos hd0 _), div_le_iff₀ hgamma_pos]
  calc
    stirlingRatioTerm d ≤ 2 * stirlingMainTerm d := hratio_le_two
    _ = 4 / √(2 * Real.pi) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2) := by rw [hmain_rpow]; ring
    _ ≤ 4 / √(2 * Real.pi) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * limitingCorrelationGapConst d :=
      mul_le_mul_of_nonneg_left hgamma_ge (by positivity)

end PaperLib.Optimization
