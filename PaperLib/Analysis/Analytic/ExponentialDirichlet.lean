/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Analyticity and Uniqueness of Real Exponential Dirichlet Series

Foundational theory of real exponential Dirichlet series
$f(t) = \sum_{j=0}^{\infty} \alpha_j e^{-\lambda_j t}$ on $(0, \infty)$: algebraic identities and
exponent shifting, Stirling exponential-monomial domination, Taylor coefficient asymptotics and
power series convergence on $(0, 2\tau)$, real analyticity on $(0, \infty)$ under both absolute
summability and polynomial-weighted summability, uniqueness from vanishing on intervals, and
non-vacuity and sharpness witnesses.

## Main declarations

- `PaperLib.Real.expDirichletSeries`, `PaperLib.Real.expDirichletSeries_def`,
  `PaperLib.Real.expDirichletSeries_zero`, `PaperLib.Real.expDirichletSeries_neg`,
  `PaperLib.Real.expDirichletSeries_smul`, `PaperLib.Real.expDirichletSeries_add`,
  `PaperLib.Real.expDirichletSeries_sub`, `PaperLib.Real.exp_mul_expDirichletSeries`:
  definition, linearity, and exponent shifting for real exponential Dirichlet series.
- `PaperLib.Real.expDirichletTaylorCoeff`, `PaperLib.Real.expDirichletTaylorCoeff_def`,
  `PaperLib.Real.expDirichletTaylorCoeff_zero`:
  Taylor coefficients at $\tau$ of a real exponential Dirichlet series.
- `PaperLib.Real.exp_neg_mul_pow_le`,
  `PaperLib.Real.exp_neg_mul_pow_div_factorial_le_of_pos`,
  `PaperLib.Real.isBigO_pow_div_exp_div_factorial_sqrt`:
  exponential-monomial upper bounds and Stirling square-root asymptotics.
- `PaperLib.Real.summable_norm_expDirichletSeries_of_abs_summable`,
  `PaperLib.Real.summable_expDirichletSeries_of_abs_summable`,
  `PaperLib.Real.summable_expDirichletTaylorCoeff_of_abs_summable`,
  `PaperLib.Real.isBigO_expDirichletTaylorCoeff_of_abs_summable`,
  `PaperLib.Real.hasSum_expDirichletSeries_taylor_of_abs_summable`,
  `PaperLib.Real.hasFPowerSeriesOnBall_expDirichletSeries_of_abs_summable`,
  `PaperLib.Real.analyticOnNhd_expDirichletSeries_of_abs_summable`,
  `PaperLib.Real.isBigO_expDirichletSeries_taylor_sub_partialSum`:
  convergence, Taylor expansion, power series representation, real analyticity on $(0, \infty)$, and
  remainder estimates under $\{j \mid \lambda_j \le 0\}$ finite and $\sum_j |\alpha_j| < \infty$.
- `PaperLib.Real.summable_abs_expDirichletSeries_of_div_rpow_summable`,
  `PaperLib.Real.summable_expDirichletSeries_of_div_rpow_summable`,
  `PaperLib.Real.iteratedDeriv_expDirichletSeries_div_pow_eq`,
  `PaperLib.Real.analyticOnNhd_expDirichletSeries_of_div_rpow_summable`:
  summability, termwise iterated derivatives, and real analyticity on $(0, \infty)$ under
  weighted summability $\sum_j |\alpha_j| / |\lambda_j|^k < \infty$.
- `PaperLib.Real.eq_zero_of_expDirichletSeries_eq_zero_on_Ioo`,
  `PaperLib.Real.eq_zero_of_expDirichletSeries_eq_zero_on_Ioc`,
  `PaperLib.Real.eq_zero_of_expDirichletSeries_eq_zero_on_Icc`:
  uniqueness of coefficients from vanishing on $(0, T)$, $(0, T]$, or $[0, T]$ when $\lambda$ is
  strictly increasing.
- `PaperLib.Real.not_summable_expDirichletSeries_zero_of_div_sq_summable`,
  `PaperLib.Real.exists_ne_zero_expDirichletSeries_eq_zero_without_strictMono`:
  non-vacuity and sharpness witnesses for $t = 0$ and the strict-monotonicity hypothesis.
-/

public section

open scoped Topology NNReal ENNReal Asymptotics

namespace PaperLib.Real

/-! ### Definitions and algebraic identities -/

section Definitions

/-- A real exponential Dirichlet series $t \mapsto \sum_{j=0}^{\infty} \alpha_j e^{-\lambda_j t}$.
-/
noncomputable def expDirichletSeries (α lam : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, α j * Real.exp (-lam j * t)

/-- Unfolding identity for `PaperLib.Real.expDirichletSeries`. -/
theorem expDirichletSeries_def (α lam : ℕ → ℝ) (t : ℝ) :
    expDirichletSeries α lam t = ∑' j : ℕ, α j * Real.exp (-lam j * t) := by rfl

@[simp]
theorem expDirichletSeries_zero (lam : ℕ → ℝ) (t : ℝ) :
    expDirichletSeries (0 : ℕ → ℝ) lam t = 0 := by
  simp [expDirichletSeries_def]

@[simp]
theorem expDirichletSeries_neg (α lam : ℕ → ℝ) (t : ℝ) :
    expDirichletSeries (-α) lam t = -expDirichletSeries α lam t := by
  simp [expDirichletSeries_def, tsum_neg]

@[simp]
theorem expDirichletSeries_smul (c : ℝ) (α lam : ℕ → ℝ) (t : ℝ) :
    expDirichletSeries (c • α) lam t = c * expDirichletSeries α lam t := by
  simp [expDirichletSeries_def, mul_assoc, tsum_mul_left]

/-- Addition identity for `PaperLib.Real.expDirichletSeries` under termwise summability. -/
theorem expDirichletSeries_add {α β lam : ℕ → ℝ} {t : ℝ}
    (hα : Summable fun j ↦ α j * Real.exp (-lam j * t))
    (hβ : Summable fun j ↦ β j * Real.exp (-lam j * t)) :
    expDirichletSeries (α + β) lam t =
      expDirichletSeries α lam t + expDirichletSeries β lam t := by
  simp only [expDirichletSeries_def, Pi.add_apply, add_mul]
  exact hα.tsum_add hβ

/-- Subtraction identity for `PaperLib.Real.expDirichletSeries` under termwise summability. -/
theorem expDirichletSeries_sub {α β lam : ℕ → ℝ} {t : ℝ}
    (hα : Summable fun j ↦ α j * Real.exp (-lam j * t))
    (hβ : Summable fun j ↦ β j * Real.exp (-lam j * t)) :
    expDirichletSeries (α - β) lam t =
      expDirichletSeries α lam t - expDirichletSeries β lam t := by
  rw [sub_eq_add_neg, expDirichletSeries_add hα (by simpa using hβ.neg), expDirichletSeries_neg,
    sub_eq_add_neg]

/-- Multiplying a real exponential Dirichlet series by $e^{\mu t}$ shifts all frequencies by
$-\mu$. -/
theorem exp_mul_expDirichletSeries (α lam : ℕ → ℝ) (μ t : ℝ) :
    Real.exp (μ * t) * expDirichletSeries α lam t =
      expDirichletSeries α (fun j ↦ lam j - μ) t := by
  rw [expDirichletSeries_def, ← tsum_mul_left, expDirichletSeries_def]
  refine tsum_congr fun j ↦ ?_
  rw [show Real.exp (μ * t) * (α j * Real.exp (-lam j * t)) =
      α j * (Real.exp (-lam j * t) * Real.exp (μ * t)) by ring, ← Real.exp_add]
  congr 2; ring

/-- The $n$-th formal Taylor coefficient at $\tau$ of a real exponential Dirichlet series:
$\sum_{j=0}^{\infty} \alpha_j e^{-\lambda_j \tau} (-\lambda_j)^n / n!$. -/
noncomputable def expDirichletTaylorCoeff (α lam : ℕ → ℝ) (τ : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, α j * Real.exp (-lam j * τ) * ((-lam j) ^ n / (n.factorial : ℝ))

/-- Unfolding identity for `PaperLib.Real.expDirichletTaylorCoeff`. -/
theorem expDirichletTaylorCoeff_def (α lam : ℕ → ℝ) (τ : ℝ) (n : ℕ) :
    expDirichletTaylorCoeff α lam τ n =
      ∑' j : ℕ, α j * Real.exp (-lam j * τ) * ((-lam j) ^ n / (n.factorial : ℝ)) := by rfl

@[simp]
theorem expDirichletTaylorCoeff_zero (α lam : ℕ → ℝ) (τ : ℝ) :
    expDirichletTaylorCoeff α lam τ 0 = expDirichletSeries α lam τ := by
  simp [expDirichletTaylorCoeff_def, expDirichletSeries_def]

end Definitions

/-! ### Stirling and exponential-monomial bounds -/

section StirlingBounds

/-- For $x \ge 0$ and $n \in \mathbb{N}$, $e^{-x} x^n \le (n / e)^n$. -/
theorem exp_neg_mul_pow_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.exp (-x) * x ^ n ≤ ((n : ℝ) / Real.exp 1) ^ n := by
  rcases n with _ | n
  · simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  · set m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h1 : x / (m : ℝ) ≤ Real.exp (x / (m : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (x / (m : ℝ) - 1)]
    have hpow : (x / (m : ℝ)) ^ m ≤ (Real.exp (x / (m : ℝ) - 1)) ^ m :=
      pow_le_pow_left₀ (div_nonneg hx hm_pos.le) h1 m
    have hexp : (Real.exp (x / (m : ℝ) - 1)) ^ m = Real.exp x / (Real.exp 1) ^ m := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_sub]
      congr 1
      field_simp [hm_pos.ne']
    rw [hexp, div_pow, div_le_div_iff₀ (pow_pos hm_pos m) (pow_pos (Real.exp_pos 1) m)] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-x)).le
    have hlhs : Real.exp (-x) * (x ^ m * (Real.exp 1) ^ m) =
        (Real.exp (-x) * x ^ m) * (Real.exp 1) ^ m := by ring
    have hrhs : Real.exp (-x) * (Real.exp x * (m : ℝ) ^ m) = (m : ℝ) ^ m := by
      rw [← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne', one_mul]
    rw [hlhs, hrhs] at hmul
    rwa [div_pow, le_div_iff₀ (pow_pos (Real.exp_pos 1) m)]

/-- Rescaled exponential-monomial bound: for $\lambda > 0$ and $\tau > 0$,
$e^{-\lambda \tau} \lambda^n / n! \le (n / (e \tau))^n / n!$. -/
theorem exp_neg_mul_pow_div_factorial_le_of_pos {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (n : ℕ) :
    Real.exp (-lam * τ) * lam ^ n / (n.factorial : ℝ) ≤
      ((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ) := by
  have hle := div_le_div_of_nonneg_right (exp_neg_mul_pow_le (mul_pos hlam hτ).le n)
    (by positivity : 0 ≤ τ ^ n * (n.factorial : ℝ))
  rw [show Real.exp (-lam * τ) * lam ^ n / (n.factorial : ℝ) =
      Real.exp (-(lam * τ)) * (lam * τ) ^ n / (τ ^ n * (n.factorial : ℝ)) by
        rw [mul_pow, neg_mul]; field_simp,
    show ((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ) =
      ((n : ℝ) / Real.exp 1) ^ n / (τ ^ n * (n.factorial : ℝ)) by
        rw [div_pow, div_pow, mul_pow]; field_simp]
  exact hle

/-- Stirling upper bound for $(n / e)^n / n!$ in terms of $1 / \sqrt{n}$. -/
theorem isBigO_pow_div_exp_div_factorial_sqrt :
    (fun n : ℕ ↦ ((n : ℝ) / Real.exp 1) ^ n / (n.factorial : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  obtain ⟨a, ha_pos, ha_le⟩ := Stirling.stirlingSeq'_bounded_by_pos_constant
  refine Asymptotics.IsBigO.of_bound (1 / (a * Real.sqrt 2)) ?_
  refine (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn) with ⟨m, rfl⟩
  have hst := ha_le m
  rw [Stirling.stirlingSeq, le_div_iff₀ (by positivity)] at hst
  have hsqrt : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (m + 1 : ℕ) :=
    Real.sqrt_mul (by norm_num) _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  calc
    (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)
        = (1 / (a * Real.sqrt 2 * Real.sqrt (m + 1 : ℕ))) *
            (a * (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
              (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1))) := by
          rw [hsqrt]; field_simp [ha_pos.ne']
    _ ≤ (1 / (a * Real.sqrt 2 * Real.sqrt (m + 1 : ℕ))) * ((m + 1).factorial : ℝ) := by gcongr
    _ = 1 / (a * Real.sqrt 2) * (1 / Real.sqrt (m + 1 : ℕ)) * ((m + 1).factorial : ℝ) := by ring

end StirlingBounds

/-! ### Analyticity under absolute summability -/

section AbsSummable

private theorem isBigO_pow_div_factorial_inv_pow_sqrt {r τ : ℝ} (hτ : 0 < τ) :
    (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (τ ^ n * Real.sqrt n)) := by
  have hsub : Filter.Tendsto (fun m : ℕ ↦ (|r| * τ) * ((|r| * τ) ^ m / (m.factorial : ℝ)))
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.summable_pow_div_factorial (|r| * τ)).tendsto_atTop_zero
  have htend : Filter.Tendsto (fun n : ℕ ↦ (|r| * τ) ^ n * Real.sqrt n / (n.factorial : ℝ))
      Filter.atTop (𝓝 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hsub
    have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ (m + 1 : ℕ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    calc
      (|r| * τ) ^ (m + 1) * Real.sqrt (m + 1 : ℕ) / ((m + 1).factorial : ℝ)
          ≤ (|r| * τ) ^ (m + 1) * (m + 1 : ℕ) / ((m + 1).factorial : ℝ) := by gcongr
      _ = (|r| * τ) * ((|r| * τ) ^ m / (m.factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
          field_simp
  obtain ⟨C, _, hC⟩ := htend.isBigO_one ℝ |>.exists_pos
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hC.bound] with n hn h1
  have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (τ ^ n * Real.sqrt n))]
  rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one] at h1
  calc
    |r| ^ n / (n.factorial : ℝ)
        = ((|r| * τ) ^ n * Real.sqrt n / (n.factorial : ℝ)) * (1 / (τ ^ n * Real.sqrt n)) := by
          rw [mul_pow]
          field_simp [hτ.ne', hn_pos.ne']
    _ ≤ C * (1 / (τ ^ n * Real.sqrt n)) := by gcongr

private theorem isBigO_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ i ∈ s, f i =O[Filter.atTop] g) :
    (fun n ↦ ∑ i ∈ s, f i n) =O[Filter.atTop] g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Asymptotics.isBigO_zero _ _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem abs_taylor_term_le {a l τ : ℝ} (hl : 0 < l) (hτ : 0 < τ) (n : ℕ) :
    ‖a * Real.exp (-l * τ) * ((-l) ^ n / (n.factorial : ℝ))‖ ≤
      |a| * (((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg,
    abs_of_pos (Real.exp_pos _), abs_of_pos hl, Nat.abs_cast,
    show |a| * Real.exp (-l * τ) * (l ^ n / (n.factorial : ℝ)) =
      |a| * (Real.exp (-l * τ) * l ^ n / (n.factorial : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left (exp_neg_mul_pow_div_factorial_le_of_pos hl hτ n)
    (abs_nonneg _)

/-- Norm-summability of a real exponential Dirichlet series for $t \ge 0$ when only finitely many
frequencies are nonpositive and the coefficients are absolutely summable. -/
theorem summable_norm_expDirichletSeries_of_abs_summable {α lam : ℕ → ℝ}
    (hfin : {j : ℕ | lam j ≤ 0}.Finite) (hα : Summable fun j ↦ |α j|)
    {t : ℝ} (ht : 0 ≤ t) :
    Summable fun j ↦ ‖α j * Real.exp (-lam j * t)‖ := by
  refine Summable.of_norm_bounded_eventually_nat hα ?_
  refine (Nat.cofinite_eq_atTop ▸ hfin.eventually_cofinite_notMem).mono fun j hj ↦ ?_
  have hlam : 0 < lam j := lt_of_not_ge (by simpa using hj)
  rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Summability of a real exponential Dirichlet series for $t \ge 0$ when only finitely many
frequencies are nonpositive and the coefficients are absolutely summable. -/
theorem summable_expDirichletSeries_of_abs_summable {α lam : ℕ → ℝ}
    (hfin : {j : ℕ | lam j ≤ 0}.Finite) (hα : Summable fun j ↦ |α j|)
    {t : ℝ} (ht : 0 ≤ t) :
    Summable fun j ↦ α j * Real.exp (-lam j * t) :=
  (summable_norm_expDirichletSeries_of_abs_summable hfin hα ht).of_norm

/-- Summability of the $j$-series defining `PaperLib.Real.expDirichletTaylorCoeff` at any $\tau > 0$
when only finitely many frequencies are nonpositive and the coefficients are absolutely summable.
-/
theorem summable_expDirichletTaylorCoeff_of_abs_summable {α lam : ℕ → ℝ}
    (hfin : {j : ℕ | lam j ≤ 0}.Finite) (hα : Summable fun j ↦ |α j|)
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    Summable fun j ↦
      α j * Real.exp (-lam j * τ) * ((-lam j) ^ n / (n.factorial : ℝ)) := by
  refine Summable.of_norm_bounded_eventually_nat
    (hα.mul_right (((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ))) ?_
  refine (Nat.cofinite_eq_atTop ▸ hfin.eventually_cofinite_notMem).mono fun j hj ↦ ?_
  exact abs_taylor_term_le (lt_of_not_ge (by simpa using hj)) hτ n

/-- Asymptotic decay of the Taylor coefficients of a real exponential Dirichlet series at
$\tau > 0$: $c_n(\tau) = O(\tau^{-n} n^{-1/2})$ as $n \to \infty$. -/
theorem isBigO_expDirichletTaylorCoeff_of_abs_summable {α lam : ℕ → ℝ}
    (hfin : {j : ℕ | lam j ≤ 0}.Finite) (hα : Summable fun j ↦ |α j|)
    {τ : ℝ} (hτ : 0 < τ) :
    (fun n : ℕ ↦ expDirichletTaylorCoeff α lam τ n) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (τ ^ n * Real.sqrt n)) := by
  classical
  let S : Finset ℕ := hfin.toFinset
  have hsplit : ∀ n : ℕ, expDirichletTaylorCoeff α lam τ n =
      (∑ j ∈ S, α j * Real.exp (-lam j * τ) * ((-lam j) ^ n / (n.factorial : ℝ))) +
        ∑' j : {j : ℕ // j ∉ S},
          α j.val * Real.exp (-lam j.val * τ) * ((-lam j.val) ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [expDirichletTaylorCoeff_def]
    exact ((summable_expDirichletTaylorCoeff_of_abs_summable hfin hα hτ
      n).sum_add_tsum_subtype_compl S).symm
  have hfin_bigO :
      (fun n : ℕ ↦ ∑ j ∈ S, α j * Real.exp (-lam j * τ) * ((-lam j) ^ n / (n.factorial : ℝ))) =O[
        Filter.atTop] (fun n : ℕ ↦ 1 / (τ ^ n * Real.sqrt n)) :=
    isBigO_finset_sum S fun j _ ↦
      (isBigO_pow_div_factorial_inv_pow_sqrt hτ).const_mul_left (α j * Real.exp (-lam j * τ))
  have htail_norm : ∀ (n : ℕ) (j : {j : ℕ // j ∉ S}),
      ‖α j.val * Real.exp (-lam j.val * τ) * ((-lam j.val) ^ n / (n.factorial : ℝ))‖ ≤
        |α j.val| * (((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ)) := fun n j ↦
    abs_taylor_term_le (lt_of_not_ge (by simpa [S] using j.property)) hτ n
  have htail_le : ∀ n : ℕ,
      ‖∑' j : {j : ℕ // j ∉ S},
          α j.val * Real.exp (-lam j.val * τ) * ((-lam j.val) ^ n / (n.factorial : ℝ))‖ ≤
        (∑' j : ℕ, |α j|) * (((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ)) := fun n ↦ by
    have hsub_mul : Summable fun j : {j : ℕ // j ∉ S} ↦
        |α j.val| * (((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ)) :=
      (hα.subtype _).mul_right _
    have hnorm_sum : Summable fun j : {j : ℕ // j ∉ S} ↦
        ‖α j.val * Real.exp (-lam j.val * τ) * ((-lam j.val) ^ n / (n.factorial : ℝ))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (htail_norm n) hsub_mul
    have hs_le : ∑' j : {j : ℕ // j ∉ S}, |α j.val| ≤ ∑' j : ℕ, |α j| := by
      have hs := hα.sum_add_tsum_subtype_compl S
      linarith [Finset.sum_nonneg (s := S) fun j _ ↦ abs_nonneg (α j)]
    calc
      ‖∑' j : {j : ℕ // j ∉ S},
          α j.val * Real.exp (-lam j.val * τ) * ((-lam j.val) ^ n / (n.factorial : ℝ))‖
          ≤ ∑' j : {j : ℕ // j ∉ S},
              ‖α j.val * Real.exp (-lam j.val * τ) * ((-lam j.val) ^ n / (n.factorial : ℝ))‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' j : {j : ℕ // j ∉ S},
              |α j.val| * (((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ)) :=
            hnorm_sum.tsum_le_tsum (htail_norm n) hsub_mul
      _ = (∑' j : {j : ℕ // j ∉ S}, |α j.val|) *
            (((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ)) := tsum_mul_right
      _ ≤ (∑' j : ℕ, |α j|) * (((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ)) := by gcongr
  have hstirling_tau :
      (fun n : ℕ ↦ ((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ 1 / (τ ^ n * Real.sqrt n)) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ)) =
        fun n : ℕ ↦ (1 / τ ^ n) * (((n : ℝ) / Real.exp 1) ^ n / (n.factorial : ℝ)) := by
      ext n
      rw [show (n : ℝ) / (Real.exp 1 * τ) = (1 / τ) * ((n : ℝ) / Real.exp 1) by
        field_simp [hτ.ne'], mul_pow, one_div_pow]
      ring
    rw [heq]
    refine ((Asymptotics.isBigO_refl (fun n : ℕ ↦ 1 / τ ^ n) Filter.atTop).mul
      isBigO_pow_div_exp_div_factorial_sqrt).congr_right fun n ↦ by ring
  have htail_bigO :
      (fun n : ℕ ↦ ∑' j : {j : ℕ // j ∉ S},
        α j.val * Real.exp (-lam j.val * τ) * ((-lam j.val) ^ n /
          (n.factorial : ℝ))) =O[Filter.atTop]
          (fun n : ℕ ↦ 1 / (τ ^ n * Real.sqrt n)) := by
    have hbound : (fun n : ℕ ↦ ∑' j : {j : ℕ // j ∉ S},
        α j.val * Real.exp (-lam j.val * τ) * ((-lam j.val) ^ n /
          (n.factorial : ℝ))) =O[Filter.atTop]
          (fun n : ℕ ↦ (∑' j : ℕ, |α j|) *
            (((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ))) :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ by
        rw [one_mul, Real.norm_of_nonneg
          (mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (by positivity))]
        exact htail_le n)
    exact hbound.trans (hstirling_tau.const_mul_left _)
  simpa only [funext hsplit] using hfin_bigO.add htail_bigO

/-- Taylor series convergence of a real exponential Dirichlet series on $(0, 2\tau)$ around
$\tau > 0$ when only finitely many frequencies are nonpositive and coefficients are absolutely
summable. -/
theorem hasSum_expDirichletSeries_taylor_of_abs_summable {α lam : ℕ → ℝ}
    (hfin : {j : ℕ | lam j ≤ 0}.Finite) (hα : Summable fun j ↦ |α j|)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Ioo 0 (2 * τ)) :
    HasSum (fun n : ℕ ↦ expDirichletTaylorCoeff α lam τ n * (t - τ) ^ n)
      (expDirichletSeries α lam t) := by
  classical
  have hq_nonneg : 0 ≤ |t - τ| / τ := div_nonneg (abs_nonneg _) hτ.le
  have hq_lt : |t - τ| / τ < 1 := by
    rw [div_lt_one hτ, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2]
  let S : Finset ℕ := hfin.toFinset
  let F : ℕ × ℕ → ℝ := fun nj ↦
    α nj.2 * Real.exp (-lam nj.2 * τ) * ((-lam nj.2) ^ nj.1 / (nj.1.factorial : ℝ)) *
      (t - τ) ^ nj.1
  have ha_sum : Summable fun n : ℕ ↦
      ((n : ℝ) / Real.exp 1) ^ n / (n.factorial : ℝ) * (|t - τ| / τ) ^ n := by
    obtain ⟨C, _, hC⟩ := isBigO_pow_div_exp_div_factorial_sqrt.exists_pos
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left C) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hC.bound] with n hn hCn
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hnorm_rhs : ‖(1 : ℝ) / Real.sqrt n‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ hsqrt_ge (by positivity)
    have hle : ((n : ℝ) / Real.exp 1) ^ n / (n.factorial : ℝ) ≤ C := by
      calc
        ((n : ℝ) / Real.exp 1) ^ n / (n.factorial : ℝ)
            ≤ ‖((n : ℝ) / Real.exp 1) ^ n / (n.factorial : ℝ)‖ := le_abs_self _
        _ ≤ C * ‖(1 : ℝ) / Real.sqrt n‖ := hCn
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hnorm_rhs (by positivity)
        _ = C := mul_one C
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg hq_nonneg n)
  have hg₁ : Summable fun nj : ℕ × ℕ ↦
      (((nj.1 : ℝ) / Real.exp 1) ^ nj.1 / (nj.1.factorial : ℝ) * (|t - τ| / τ) ^ nj.1) *
        |α nj.2| :=
    ha_sum.mul_of_nonneg hα (fun _ ↦ by positivity) (fun _ ↦ abs_nonneg _)
  let term : ℕ → ℕ × ℕ → ℝ := fun j nj ↦
    if nj.2 = j then
      |α j| * Real.exp (-lam j * τ) * ((|lam j| * |t - τ|) ^ nj.1 / (nj.1.factorial : ℝ))
    else 0
  have hterm_sum : ∀ j : ℕ, Summable (term j) := fun j ↦ by
    have hinj : Function.Injective fun n : ℕ ↦ (n, j) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    refine (hinj.summable_iff fun nj hnj ↦ ?_).mp ?_
    · simp only [Set.mem_range, not_exists] at hnj
      have hne : nj.2 ≠ j := fun h ↦ hnj nj.1 (Prod.ext rfl h.symm)
      simp [term, hne]
    · simpa [term, Function.comp_def] using
        (Real.summable_pow_div_factorial (|lam j| * |t - τ|)).mul_left
          (|α j| * Real.exp (-lam j * τ))
  have hg₂ : Summable fun nj : ℕ × ℕ ↦ ∑ j ∈ S, term j nj :=
    summable_sum fun j _ ↦ hterm_sum j
  have hF : Summable F := by
    refine Summable.of_norm_bounded (hg₁.add hg₂) fun nj ↦ ?_
    rcases nj with ⟨n, j⟩
    by_cases hj : j ∈ S
    · have hle_term : ‖F (n, j)‖ ≤ term j (n, j) := by
        simp only [F, term, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
          abs_of_pos (Real.exp_pos _), Nat.abs_cast]
        rw [mul_pow]; ring_nf; rfl
      have hterm_le_sum : term j (n, j) ≤ ∑ k ∈ S, term k (n, j) :=
        Finset.single_le_sum (f := fun k ↦ term k (n, j))
          (fun k _ ↦ by dsimp [term]; split_ifs <;> positivity) hj
      exact hle_term.trans (hterm_le_sum.trans (le_add_of_nonneg_left (by positivity)))
    · have hlam : 0 < lam j := lt_of_not_ge (by simpa [S] using hj)
      have hterm := abs_taylor_term_le (a := α j) hlam hτ n
      have hle_g₁ : ‖F (n, j)‖ ≤
          (((n : ℝ) / Real.exp 1) ^ n / (n.factorial : ℝ) * (|t - τ| / τ) ^ n) * |α j| := by
        rw [show ‖F (n, j)‖ = ‖α j * Real.exp (-lam j * τ) * ((-lam j) ^ n / (n.factorial : ℝ))‖ *
            |t - τ| ^ n by simp [F, Real.norm_eq_abs]]
        calc
          ‖α j * Real.exp (-lam j * τ) * ((-lam j) ^ n / (n.factorial : ℝ))‖ * |t - τ| ^ n
              ≤ |α j| * (((n : ℝ) / (Real.exp 1 * τ)) ^ n / (n.factorial : ℝ)) * |t - τ| ^ n :=
                mul_le_mul_of_nonneg_right hterm (by positivity)
          _ = (((n : ℝ) / Real.exp 1) ^ n / (n.factorial : ℝ) * (|t - τ| / τ) ^ n) * |α j| := by
                rw [show (n : ℝ) / (Real.exp 1 * τ) = ((n : ℝ) / Real.exp 1) / τ by
                  field_simp [hτ.ne'], div_pow, div_pow]
                ring
      exact hle_g₁.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ by
        dsimp [term]; split_ifs <;> positivity))
  have h1 : HasSum (fun n : ℕ ↦ expDirichletTaylorCoeff α lam τ n * (t - τ) ^ n)
      (∑' nj : ℕ × ℕ, F nj) := by
    refine hF.hasSum.prod_fiberwise fun n ↦ ?_
    rw [expDirichletTaylorCoeff_def]
    exact (summable_expDirichletTaylorCoeff_of_abs_summable hfin hα hτ n).hasSum.mul_right _
  have hswap : HasSum (fun jn : ℕ × ℕ ↦ F (jn.2, jn.1)) (∑' nj : ℕ × ℕ, F nj) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF.hasSum
  have h2 : HasSum (fun j : ℕ ↦ α j * Real.exp (-lam j * t)) (∑' nj : ℕ × ℕ, F nj) := by
    refine hswap.prod_fiberwise fun j ↦ ?_
    have hexp : HasSum (fun n : ℕ ↦ (-lam j * (t - τ)) ^ n / (n.factorial : ℝ))
        (Real.exp (-lam j * (t - τ))) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-lam j * (t - τ))
    have hmul := hexp.mul_left (α j * Real.exp (-lam j * τ))
    rw [show α j * Real.exp (-lam j * τ) * Real.exp (-lam j * (t - τ)) =
        α j * Real.exp (-lam j * t) by rw [mul_assoc, ← Real.exp_add]; congr 2; ring] at hmul
    exact hmul.congr_fun fun n ↦ by simp only [F]; rw [mul_pow]; ring
  rw [expDirichletSeries_def, h2.tsum_eq]
  exact h1

/-- Explicit power series representation of a real exponential Dirichlet series on $(0, 2\tau)$
centered at $\tau > 0$. -/
theorem hasFPowerSeriesOnBall_expDirichletSeries_of_abs_summable {α lam : ℕ → ℝ}
    (hfin : {j : ℕ | lam j ≤ 0}.Finite) (hα : Summable fun j ↦ |α j|)
    {τ : ℝ} (hτ : 0 < τ) :
    HasFPowerSeriesOnBall (expDirichletSeries α lam)
      (FormalMultilinearSeries.ofScalars ℝ (expDirichletTaylorCoeff α lam τ)) τ
      (ENNReal.ofNNReal ⟨τ, hτ.le⟩) := by
  let p := FormalMultilinearSeries.ofScalars ℝ (expDirichletTaylorCoeff α lam τ)
  let r : ℝ≥0 := ⟨τ, hτ.le⟩
  have hradius : (r : ℝ≥0∞) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_isBigO p ?_
    have hpow : (fun n : ℕ ↦ τ ^ n / (τ ^ n * Real.sqrt n)) =O[Filter.atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one]
      rw [show τ ^ n / (τ ^ n * Real.sqrt n) = 1 / Real.sqrt n by field_simp [hτ.ne']]
      exact div_le_one_of_le₀ hsqrt_ge (by positivity)
    have hr_coe : (r : ℝ) = τ := rfl
    have hcoeff := (isBigO_expDirichletTaylorCoeff_of_abs_summable hfin hα hτ).norm_left.mul
      (Asymptotics.isBigO_refl (fun n : ℕ ↦ (r : ℝ) ^ n) Filter.atTop)
    have hcoeff' : (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) =O[Filter.atTop]
        (fun n : ℕ ↦ (1 / (τ ^ n * Real.sqrt n)) * τ ^ n) := by
      simpa [p, FormalMultilinearSeries.ofScalars_norm, hr_coe] using hcoeff
    exact hcoeff'.trans (hpow.congr' (Filter.Eventually.of_forall fun n ↦ by ring)
      Filter.EventuallyEq.rfl)
  refine ⟨hradius, ENNReal.coe_pos.mpr ((NNReal.coe_pos (r := r)).mp hτ), fun {y} hy ↦ ?_⟩
  have hy_lt : |y| < τ := by
    rw [mem_eball_zero_iff, eNorm_eq_nnNorm] at hy
    have hy_nn : ‖y‖₊ < r := ENNReal.coe_lt_coe.mp hy
    simpa [Real.norm_eq_abs, show (r : ℝ) = τ from rfl] using NNReal.coe_lt_coe.mpr hy_nn
  have ht_Ioo : τ + y ∈ Set.Ioo 0 (2 * τ) := by
    rcases abs_lt.mp hy_lt with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
    hasSum_expDirichletSeries_taylor_of_abs_summable hfin hα hτ ht_Ioo

/-- Under $\{j \mid \lambda_j \le 0\}$ finite and $\sum_j |\alpha_j| < \infty$, the real
exponential Dirichlet series `PaperLib.Real.expDirichletSeries α lam` is real analytic on
$(0, \infty)$. -/
theorem analyticOnNhd_expDirichletSeries_of_abs_summable {α lam : ℕ → ℝ}
    (hfin : {j : ℕ | lam j ≤ 0}.Finite) (hα : Summable fun j ↦ |α j|) :
    AnalyticOnNhd ℝ (expDirichletSeries α lam) (Set.Ioi 0) :=
  fun _ hτ ↦ (hasFPowerSeriesOnBall_expDirichletSeries_of_abs_summable hfin hα hτ).analyticAt

/-- Remainder estimate for the Taylor partial sums of a real exponential Dirichlet series on
$(0, 2\tau)$ around $\tau > 0$. -/
theorem isBigO_expDirichletSeries_taylor_sub_partialSum {α lam : ℕ → ℝ}
    (hfin : {j : ℕ | lam j ≤ 0}.Finite) (hα : Summable fun j ↦ |α j|)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Set.Ioo 0 (2 * τ)) :
    (fun n : ℕ ↦ expDirichletSeries α lam t -
        ∑ j ∈ Finset.range (n + 1), expDirichletTaylorCoeff α lam τ j * (t - τ) ^ j) =O[
          Filter.atTop]
      (fun n : ℕ ↦ |t - τ| ^ n / (τ ^ n * Real.sqrt n)) := by
  let g : ℕ → ℝ := fun j ↦ expDirichletTaylorCoeff α lam τ j * (t - τ) ^ j
  have hsum : HasSum g (expDirichletSeries α lam t) :=
    hasSum_expDirichletSeries_taylor_of_abs_summable hfin hα hτ ht
  have hq_nonneg : 0 ≤ |t - τ| / τ := div_nonneg (abs_nonneg _) hτ.le
  have hq_lt : |t - τ| / τ < 1 := by
    rw [div_lt_one hτ, abs_sub_lt_iff]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C, _, hC⟩ := (isBigO_expDirichletTaylorCoeff_of_abs_summable hfin hα hτ).exists_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC.bound
  refine Asymptotics.IsBigO.of_bound (C / (1 - |t - τ| / τ)) ?_
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have htail_eq : expDirichletSeries α lam t - ∑ j ∈ Finset.range (n + 1), g j =
      ∑' m : ℕ, g (m + (n + 1)) := by
    have hsplit := hsum.summable.sum_add_tsum_nat_add (n + 1)
    rw [hsum.tsum_eq] at hsplit; linarith
  have hm_bound : ∀ m : ℕ,
      ‖g (m + (n + 1))‖ ≤ (C * (|t - τ| ^ n / (τ ^ n * Real.sqrt n))) * (|t - τ| / τ) ^ m := by
    intro m
    have hCk := hN (m + (n + 1)) (by omega)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg
      (by positivity : 0 ≤ 1 / (τ ^ (m + (n + 1)) * Real.sqrt (m + (n + 1) : ℕ)))] at hCk
    have hsqrt_le : Real.sqrt n ≤ Real.sqrt (m + (n + 1) : ℕ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ m + (n + 1)))
    have hpow_le : (|t - τ| / τ) ^ (n + 1) ≤ (|t - τ| / τ) ^ n :=
      pow_le_pow_of_le_one hq_nonneg hq_lt.le (Nat.le_succ n)
    calc
      ‖g (m + (n + 1))‖
          = |expDirichletTaylorCoeff α lam τ (m + (n + 1))| * |t - τ| ^ (m + (n + 1)) := by
            simp only [g, Real.norm_eq_abs, abs_mul, abs_pow]
      _ ≤ (C * (1 / (τ ^ (m + (n + 1)) * Real.sqrt (m + (n + 1) : ℕ)))) *
            |t - τ| ^ (m + (n + 1)) := by gcongr
      _ ≤ (C * (1 / (τ ^ (m + (n + 1)) * Real.sqrt n))) * |t - τ| ^ (m + (n + 1)) := by gcongr
      _ = (C / Real.sqrt n) * ((|t - τ| / τ) ^ (n + 1) * (|t - τ| / τ) ^ m) := by
            rw [← pow_add (|t - τ| / τ) (n + 1) m, add_comm (n + 1) m, div_pow]; ring
      _ ≤ (C / Real.sqrt n) * ((|t - τ| / τ) ^ n * (|t - τ| / τ) ^ m) := by gcongr
      _ = (C * (|t - τ| ^ n / (τ ^ n * Real.sqrt n))) * (|t - τ| / τ) ^ m := by
            rw [div_pow]; ring
  have hgeom : Summable fun m : ℕ ↦
      (C * (|t - τ| ^ n / (τ ^ n * Real.sqrt n))) * (|t - τ| / τ) ^ m :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _
  have hnorm_sum : Summable fun m : ℕ ↦ ‖g (m + (n + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hm_bound hgeom
  rw [htail_eq, Real.norm_of_nonneg (by positivity : 0 ≤ |t - τ| ^ n / (τ ^ n * Real.sqrt n))]
  calc
    ‖∑' m : ℕ, g (m + (n + 1))‖ ≤ ∑' m : ℕ, ‖g (m + (n + 1))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, (C * (|t - τ| ^ n / (τ ^ n * Real.sqrt n))) * (|t - τ| / τ) ^ m :=
        hnorm_sum.tsum_le_tsum hm_bound hgeom
    _ = C / (1 - |t - τ| / τ) * (|t - τ| ^ n / (τ ^ n * Real.sqrt n)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]; ring

end AbsSummable

/-! ### Analyticity under weighted summability -/

section DivRpowSummable

private theorem rpow_mul_exp_neg_le {u t k : ℝ} (hu : 0 < u) (ht : 0 < t) (hk : 0 ≤ k) :
    u ^ k * Real.exp (-u * t) ≤ max 1 (((Nat.ceil k : ℝ) / (Real.exp 1 * t)) ^ Nat.ceil k) := by
  by_cases hu1 : u ≤ 1
  · refine le_trans ?_ (le_max_left _ _)
    have hpow : u ^ k ≤ 1 := Real.rpow_le_one hu.le hu1 hk
    have hexp : Real.exp (-u * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (mul_le_mul hpow hexp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  · refine le_trans ?_ (le_max_right _ _)
    set m : ℕ := Nat.ceil k
    have hpow : u ^ k ≤ u ^ m := by
      simpa [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hu1) (Nat.le_ceil k)
    have hdiv : u ^ m * Real.exp (-u * t) ≤ ((m : ℝ) / (Real.exp 1 * t)) ^ m := by
      calc
        u ^ m * Real.exp (-u * t) = (Real.exp (-(u * t)) * (u * t) ^ m) / t ^ m := by
          rw [mul_pow, neg_mul]; field_simp [ht.ne']
        _ ≤ ((m : ℝ) / Real.exp 1) ^ m / t ^ m :=
          div_le_div_of_nonneg_right (exp_neg_mul_pow_le (mul_pos hu ht).le m) (by positivity)
        _ = ((m : ℝ) / (Real.exp 1 * t)) ^ m := by
          rw [div_pow, div_pow, mul_pow]; field_simp [ht.ne']
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hdiv

/-- Absolute summability of a real exponential Dirichlet series for $t > 0$ when frequencies are
strictly positive and $\sum_j |\alpha_j| / |\lambda_j|^k < \infty$ for some $k \ge 0$. -/
theorem summable_abs_expDirichletSeries_of_div_rpow_summable {α lam : ℕ → ℝ} {k : ℝ}
    (hlam : ∀ j, 0 < lam j) (hk : 0 ≤ k) (hα : Summable fun j ↦ |α j| / |lam j| ^ k)
    {t : ℝ} (ht : 0 < t) :
    Summable fun j ↦ |α j * Real.exp (-lam j * t)| := by
  let C : ℝ := max 1 (((Nat.ceil k : ℝ) / (Real.exp 1 * t)) ^ Nat.ceil k)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) (hα.mul_right C)
  have hpow_pos : 0 < (lam j) ^ k := Real.rpow_pos_of_pos (hlam j) k
  have hbound : (lam j) ^ k * Real.exp (-lam j * t) ≤ C := rpow_mul_exp_neg_le (hlam j) ht hk
  rw [abs_mul, abs_of_pos (Real.exp_pos _), show |α j| * Real.exp (-lam j * t) =
    (|α j| / |lam j| ^ k) * ((lam j) ^ k * Real.exp (-lam j * t)) by
      rw [abs_of_pos (hlam j)]; field_simp [hpow_pos.ne']]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

/-- Summability of a real exponential Dirichlet series for $t > 0$ when frequencies are strictly
positive and $\sum_j |\alpha_j| / |\lambda_j|^k < \infty$ for some $k \ge 0$. -/
theorem summable_expDirichletSeries_of_div_rpow_summable {α lam : ℕ → ℝ} {k : ℝ}
    (hlam : ∀ j, 0 < lam j) (hk : 0 ≤ k) (hα : Summable fun j ↦ |α j| / |lam j| ^ k)
    {t : ℝ} (ht : 0 < t) :
    Summable fun j ↦ α j * Real.exp (-lam j * t) :=
  (summable_abs_expDirichletSeries_of_div_rpow_summable hlam hk hα ht).of_norm

private theorem finite_nonpos_of_pos {lam : ℕ → ℝ} (hlam : ∀ j, 0 < lam j) :
    {j : ℕ | lam j ≤ 0}.Finite := by
  rw [show {j : ℕ | lam j ≤ 0} = ∅ from
    Set.eq_empty_of_forall_notMem fun j hj ↦ not_le_of_gt (hlam j) hj]
  exact Set.finite_empty

/-- Termwise $k$-th iterated differentiation formula for real exponential Dirichlet series on
$(0, \infty)$: differentiating $\sum_j \frac{\alpha_j}{(-\lambda_j)^k} e^{-\lambda_j t}$
$k$ times yields $\sum_j \alpha_j e^{-\lambda_j t}$. -/
theorem iteratedDeriv_expDirichletSeries_div_pow_eq {α lam : ℕ → ℝ} {k : ℕ}
    (hlam : ∀ j, 0 < lam j) (hα : Summable fun j ↦ |α j| / |lam j| ^ k)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (expDirichletSeries (fun j ↦ α j / (-lam j) ^ k) lam) t =
      expDirichletSeries α lam t := by
  let β : ℕ → ℝ := fun j ↦ α j / (-lam j) ^ k
  have hβ : Summable fun j ↦ |β j| := hα.congr fun j ↦ by simp only [β, abs_div, abs_pow, abs_neg]
  have hfact := (hasFPowerSeriesOnBall_expDirichletSeries_of_abs_summable
    (finite_nonpos_of_pos hlam) hβ ht).factorial_smul 1 k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [← hfact, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, expDirichletTaylorCoeff_def, ← tsum_mul_left, expDirichletSeries_def]
  refine tsum_congr fun j ↦ ?_
  have hne : (-lam j) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr (hlam j).ne')
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [β]; field_simp

/-- Real analyticity on $(0, \infty)$ of `PaperLib.Real.expDirichletSeries α lam` under strictly
positive frequencies and weighted summability $\sum_j |\alpha_j| / |\lambda_j|^k < \infty$ for
$k \ge 0$. -/
theorem analyticOnNhd_expDirichletSeries_of_div_rpow_summable {α lam : ℕ → ℝ} {k : ℝ}
    (hlam : ∀ j, 0 < lam j) (hk : 0 ≤ k) (hα : Summable fun j ↦ |α j| / |lam j| ^ k) :
    AnalyticOnNhd ℝ (expDirichletSeries α lam) (Set.Ioi 0) := by
  classical
  have hfin := finite_nonpos_of_pos hlam
  let α₁ : ℕ → ℝ := fun j ↦ if lam j ≤ 1 then α j else 0
  let α₂ : ℕ → ℝ := fun j ↦ if 1 < lam j then α j else 0
  have hα₁ : Summable fun j ↦ |α₁ j| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hα
    by_cases h1 : lam j ≤ 1
    · simp only [α₁, h1, ↓reduceIte]
      have hpow_le : (lam j) ^ k ≤ 1 := Real.rpow_le_one (hlam j).le h1 hk
      have hpow_pos : 0 < (lam j) ^ k := Real.rpow_pos_of_pos (hlam j) k
      rw [abs_of_pos (hlam j), le_div_iff₀ hpow_pos]
      exact mul_le_of_le_one_right (abs_nonneg _) hpow_le
    · simp [α₁, h1, div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)]
  have han₁ : AnalyticOnNhd ℝ (expDirichletSeries α₁ lam) (Set.Ioi 0) :=
    analyticOnNhd_expDirichletSeries_of_abs_summable hfin hα₁
  let m : ℕ := Nat.ceil k
  have hα₂_rpow : Summable fun j ↦ |α₂ j| / |lam j| ^ k := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hα
    by_cases h1 : 1 < lam j
    · simp [α₂, h1]
    · simp only [α₂, h1, ↓reduceIte, abs_zero, zero_div]
      exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg (lam j)) k)
  have hα₂_pow : Summable fun j ↦ |α₂ j| / |lam j| ^ m := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hα
    by_cases h1 : 1 < lam j
    · simp only [α₂, h1, ↓reduceIte]
      have hpow_le : |lam j| ^ k ≤ |lam j| ^ m := by
        rw [abs_of_pos (hlam j), ← Real.rpow_natCast (lam j) m]
        exact Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil k)
      exact div_le_div_of_nonneg_left (abs_nonneg _)
        (Real.rpow_pos_of_pos (abs_pos.mpr (hlam j).ne') k) hpow_le
    · simp only [α₂, h1, ↓reduceIte, abs_zero, zero_div]
      exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg (lam j)) k)
  let β : ℕ → ℝ := fun j ↦ α₂ j / (-lam j) ^ m
  have hβ : Summable fun j ↦ |β j| :=
    hα₂_pow.congr fun j ↦ by simp only [β, abs_div, abs_pow, abs_neg]
  have han_deriv : AnalyticOnNhd ℝ (iteratedDeriv m (expDirichletSeries β lam)) (Set.Ioi 0) := by
    rw [iteratedDeriv_eq_iterate]
    exact (analyticOnNhd_expDirichletSeries_of_abs_summable hfin hβ).iterated_deriv m
  have han₂ : AnalyticOnNhd ℝ (expDirichletSeries α₂ lam) (Set.Ioi 0) :=
    han_deriv.congr isOpen_Ioi fun t ht ↦
      iteratedDeriv_expDirichletSeries_div_pow_eq hlam hα₂_pow ht
  refine (han₁.add han₂).congr isOpen_Ioi fun t ht ↦ ?_
  have hs₁ := summable_expDirichletSeries_of_abs_summable hfin hα₁ (le_of_lt ht)
  have hs₂ := summable_expDirichletSeries_of_div_rpow_summable hlam hk hα₂_rpow ht
  have hadd : α₁ + α₂ = α := by
    ext j; simp only [Pi.add_apply, α₁, α₂]
    by_cases h1 : lam j ≤ 1 <;> simp [h1, lt_of_not_ge]
  rw [Pi.add_apply, ← expDirichletSeries_add hs₁ hs₂, hadd]

end DivRpowSummable

/-! ### Uniqueness and identity theorems -/

section Uniqueness

private theorem summable_shifted_div_rpow {α lam : ℕ → ℝ} {k : ℝ}
    (hlam : StrictMono lam) (hk : 0 ≤ k) (hα : Summable fun j ↦ |α j| / |lam j| ^ k) :
    Summable fun j ↦ |α j| / |lam j - lam 0 + 1| ^ k := by
  let lam' : ℕ → ℝ := fun j ↦ lam j - lam 0 + 1
  have hlam'_ge : ∀ j, 1 ≤ lam' j := fun j ↦ by
    have := hlam.monotone (Nat.zero_le j); dsimp [lam']; linarith
  by_cases hpos : ∃ J : ℕ, 0 < lam J
  · obtain ⟨J, hJ⟩ := hpos
    let M : ℝ := max 1 (lam 0)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 (lam 0))
    refine Summable.of_norm_bounded_eventually_nat (hα.mul_left (M ^ k)) ?_
    refine (Filter.eventually_ge_atTop J).mono fun j hj ↦ ?_
    have hlj_pos : 0 < lam j := lt_of_lt_of_le hJ (hlam.monotone hj)
    have hlj_le : lam j ≤ M * lam' j := by
      by_cases hl0 : lam 0 ≤ 1
      · exact (show lam j ≤ lam' j by dsimp [lam']; linarith).trans
          (le_mul_of_one_le_left (by linarith [hlam'_ge j]) (le_max_left 1 (lam 0)))
      · have hl0_gt : 1 < lam 0 := lt_of_not_ge hl0
        have h1 : lam j ≤ lam 0 * lam' j := by
          have hge1 := hlam'_ge j; dsimp [lam'] at hge1 ⊢; nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (lam 0))
          (by linarith [hlam'_ge j]))
    have hpow_le : |lam j| ^ k ≤ M ^ k * |lam' j| ^ k := by
      rw [abs_of_pos hlj_pos, abs_of_pos (by linarith [hlam'_ge j]),
        ← Real.mul_rpow hM_pos.le (by linarith [hlam'_ge j])]
      exact Real.rpow_le_rpow hlj_pos.le hlj_le hk
    have hpow_pos : 0 < |lam j| ^ k := Real.rpow_pos_of_pos (abs_pos.mpr hlj_pos.ne') k
    have hpow'_pos : 0 < |lam' j| ^ k :=
      Real.rpow_pos_of_pos (abs_pos.mpr (by linarith [hlam'_ge j])) k
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      |α j| / |lam' j| ^ k = M ^ k * (|α j| / (M ^ k * |lam' j| ^ k)) := by
        field_simp [(Real.rpow_pos_of_pos hM_pos k).ne', hpow'_pos.ne']
      _ ≤ M ^ k * (|α j| / |lam j| ^ k) := by gcongr
  · push Not at hpos
    have hlt_zero : ∀ j : ℕ, lam j < 0 := fun j ↦
      lt_of_lt_of_le (hlam (Nat.lt_succ_self j)) (hpos _)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      (hα.mul_left (|lam 0| ^ k))
    have hlam_abs : |lam j| ≤ |lam 0| := by
      have h0j : lam 0 ≤ lam j := hlam.monotone (Nat.zero_le j)
      rw [abs_of_neg (hlt_zero j), abs_of_neg (hlt_zero 0)]; linarith
    have hpow_le : |lam j| ^ k ≤ |lam 0| ^ k := Real.rpow_le_rpow (abs_nonneg _) hlam_abs hk
    have hpow_pos : 0 < |lam j| ^ k := Real.rpow_pos_of_pos (abs_pos.mpr (hlt_zero j).ne) k
    have hpow'_ge : 1 ≤ |lam' j| ^ k := by
      rw [abs_of_pos (by linarith [hlam'_ge j])]; exact Real.one_le_rpow (hlam'_ge j) hk
    calc
      |α j| / |lam' j| ^ k ≤ |α j| := div_le_self (abs_nonneg _) hpow'_ge
      _ = |lam j| ^ k * (|α j| / |lam j| ^ k) := by field_simp [hpow_pos.ne']
      _ ≤ |lam 0| ^ k * (|α j| / |lam j| ^ k) := by gcongr

/-- If a real exponential Dirichlet series with strictly increasing frequencies and weighted
summable coefficients vanishes on $(0, T)$ for some $T > 0$, then all coefficients vanish. -/
theorem eq_zero_of_expDirichletSeries_eq_zero_on_Ioo {α lam : ℕ → ℝ} {k T : ℝ}
    (hlam : StrictMono lam) (hk : 0 ≤ k) (hα : Summable fun j ↦ |α j| / |lam j| ^ k)
    (hT : 0 < T) (hzero : ∀ t ∈ Set.Ioo 0 T, expDirichletSeries α lam t = 0) :
    ∀ j, α j = 0 := by
  let lam' : ℕ → ℝ := fun j ↦ lam j - lam 0 + 1
  have hlam'_strict : StrictMono lam' := fun i j hij ↦ by dsimp [lam']; linarith [hlam hij]
  have hlam'_pos : ∀ j, 0 < lam' j := fun j ↦ by
    dsimp [lam']; linarith [hlam.monotone (Nat.zero_le j)]
  have hα' : Summable fun j ↦ |α j| / |lam' j| ^ k := summable_shifted_div_rpow hlam hk hα
  have hzero' : ∀ t ∈ Set.Ioo 0 T, expDirichletSeries α lam' t = 0 := fun t ht ↦ by
    have heq := exp_mul_expDirichletSeries α lam (lam 0 - 1) t
    rw [show (fun j ↦ lam j - (lam 0 - 1)) = lam' from funext fun j ↦ by dsimp [lam']; ring]
      at heq
    rw [← heq, hzero t ht, mul_zero]
  have han := analyticOnNhd_expDirichletSeries_of_div_rpow_summable hlam'_pos hk hα'
  have hev : expDirichletSeries α lam' =ᶠ[𝓝 (T / 2)] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (⟨half_pos hT, half_lt_self hT⟩ : T / 2 ∈ Set.Ioo 0 T)] with t ht
    exact hzero' t ht
  have hall_zero : ∀ t ∈ Set.Ioi (0 : ℝ), expDirichletSeries α lam' t = 0 :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi (half_pos hT) hev
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let δ : ℝ := lam' (n + 1) - lam' n
    have hδ : 0 < δ := sub_pos.mpr (hlam'_strict (Nat.lt_succ_self n))
    have hsum1 := summable_abs_expDirichletSeries_of_div_rpow_summable hlam'_pos hk hα' zero_lt_one
    have hsum1_shift :
        Summable fun m : ℕ ↦ |α (m + (n + 1)) * Real.exp (-lam' (m + (n + 1)) * 1)| :=
      hsum1.comp_injective (add_left_injective (n + 1))
    let C : ℝ := Real.exp (lam' n) *
      ∑' m : ℕ, |α (m + (n + 1)) * Real.exp (-lam' (m + (n + 1)) * 1)|
    have hbound : ∀ t : ℝ, 1 ≤ t → |α n| ≤ Real.exp (-δ * (t - 1)) * C := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have h0 : expDirichletSeries α (fun j ↦ lam' j - lam' n) t = 0 := by
        rw [← exp_mul_expDirichletSeries, hall_zero t ht_pos, mul_zero]
      have hsumm_t : Summable fun j ↦ α j * Real.exp (-(lam' j - lam' n) * t) := by
        have hbase := summable_expDirichletSeries_of_div_rpow_summable hlam'_pos hk hα' ht_pos
        refine (hbase.mul_left (Real.exp (lam' n * t))).congr fun j ↦ ?_
        rw [show Real.exp (lam' n * t) * (α j * Real.exp (-lam' j * t)) =
            α j * (Real.exp (-lam' j * t) * Real.exp (lam' n * t)) by ring, ← Real.exp_add]
        congr 2; ring
      have hsplit := hsumm_t.sum_add_tsum_nat_add (n + 1)
      rw [expDirichletSeries_def] at h0; rw [h0] at hsplit
      have hfin_sum : ∑ j ∈ Finset.range (n + 1), α j * Real.exp (-(lam' j - lam' n) * t) =
          α n := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        · simp
        · intro j hj; rw [ih j (Finset.mem_range.mp hj), zero_mul]
      rw [hfin_sum] at hsplit
      have hαn_eq : α n =
          -∑' m : ℕ, α (m + (n + 1)) * Real.exp (-(lam' (m + (n + 1)) - lam' n) * t) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hm_le : ∀ m : ℕ,
          ‖α (m + (n + 1)) * Real.exp (-(lam' (m + (n + 1)) - lam' n) * t)‖ ≤
            (Real.exp (-δ * (t - 1)) * Real.exp (lam' n)) *
              |α (m + (n + 1)) * Real.exp (-lam' (m + (n + 1)) * 1)| := fun m ↦ by
        have hmono : δ ≤ lam' (m + (n + 1)) - lam' n := by
          have := hlam'_strict.monotone (show n + 1 ≤ m + (n + 1) by omega)
          dsimp [δ]; linarith
        have hexp_le : Real.exp (-(lam' (m + (n + 1)) - lam' n) * t) ≤
            Real.exp (-δ * (t - 1) + lam' n) * Real.exp (-lam' (m + (n + 1)) * 1) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have ht1 : 0 ≤ t - 1 := sub_nonneg.mpr ht; nlinarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
          abs_of_pos (Real.exp_pos _)]
        calc
          |α (m + (n + 1))| * Real.exp (-(lam' (m + (n + 1)) - lam' n) * t)
              ≤ |α (m + (n + 1))| *
                  (Real.exp (-δ * (t - 1) + lam' n) * Real.exp (-lam' (m + (n + 1)) * 1)) :=
                mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
          _ = (Real.exp (-δ * (t - 1)) * Real.exp (lam' n)) *
                  (|α (m + (n + 1))| * Real.exp (-lam' (m + (n + 1)) * 1)) := by
                rw [Real.exp_add]; ring
      have hgeom_sum := hsum1_shift.mul_left (Real.exp (-δ * (t - 1)) * Real.exp (lam' n))
      have hnorm_sum : Summable fun m : ℕ ↦
          ‖α (m + (n + 1)) * Real.exp (-(lam' (m + (n + 1)) - lam' n) * t)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hm_le hgeom_sum
      calc
        |α n| = ‖∑' m : ℕ, α (m + (n + 1)) * Real.exp (-(lam' (m + (n + 1)) - lam' n) * t)‖ := by
                rw [hαn_eq, abs_neg, ← Real.norm_eq_abs]
        _ ≤ ∑' m : ℕ, ‖α (m + (n + 1)) * Real.exp (-(lam' (m + (n + 1)) - lam' n) * t)‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' m : ℕ, (Real.exp (-δ * (t - 1)) * Real.exp (lam' n)) *
              |α (m + (n + 1)) * Real.exp (-lam' (m + (n + 1)) * 1)| :=
              hnorm_sum.tsum_le_tsum hm_le hgeom_sum
        _ = Real.exp (-δ * (t - 1)) * C := by rw [tsum_mul_left]; dsimp [C]; ring
    have htend_rhs : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-δ * (t - 1)) * C)
        Filter.atTop (𝓝 0) := by
      have heq : (fun t : ℝ ↦ Real.exp (-δ * (t - 1)) * C) =
          fun t : ℝ ↦ Real.exp (-δ * t) * (Real.exp δ * C) := by
        ext t; rw [show -δ * (t - 1) = -δ * t + δ by ring, Real.exp_add]; ring
      rw [heq]
      simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr hδ) Filter.tendsto_id)).mul_const (Real.exp δ * C)
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs
      ((Filter.eventually_ge_atTop 1).mono hbound))

/-- If a real exponential Dirichlet series with strictly increasing frequencies and weighted
summable coefficients vanishes on $(0, T]$ for some $T > 0$, then all coefficients vanish. -/
theorem eq_zero_of_expDirichletSeries_eq_zero_on_Ioc {α lam : ℕ → ℝ} {k T : ℝ}
    (hlam : StrictMono lam) (hk : 0 ≤ k) (hα : Summable fun j ↦ |α j| / |lam j| ^ k)
    (hT : 0 < T) (hzero : ∀ t ∈ Set.Ioc 0 T, expDirichletSeries α lam t = 0) :
    ∀ j, α j = 0 :=
  eq_zero_of_expDirichletSeries_eq_zero_on_Ioo hlam hk hα hT fun t ht ↦
    hzero t ⟨ht.1, ht.2.le⟩

/-- If a real exponential Dirichlet series with strictly increasing frequencies and weighted
summable coefficients vanishes on $[0, T]$ for some $T > 0$, then all coefficients vanish. -/
theorem eq_zero_of_expDirichletSeries_eq_zero_on_Icc {α lam : ℕ → ℝ} {k T : ℝ}
    (hlam : StrictMono lam) (hk : 0 ≤ k) (hα : Summable fun j ↦ |α j| / |lam j| ^ k)
    (hT : 0 < T) (hzero : ∀ t ∈ Set.Icc 0 T, expDirichletSeries α lam t = 0) :
    ∀ j, α j = 0 :=
  eq_zero_of_expDirichletSeries_eq_zero_on_Ioo hlam hk hα hT fun t ht ↦
    hzero t ⟨ht.1.le, ht.2.le⟩

end Uniqueness

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and boundary sharpness witness at $t = 0$: for $\lambda_j = j + 1$,
$\alpha_j = 1$, and $k = 2$, the weighted sum $\sum_j |\alpha_j| / |\lambda_j|^2$ converges while
the Dirichlet series diverges at $t = 0$. -/
theorem not_summable_expDirichletSeries_zero_of_div_sq_summable :
    let lam : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
    let α : ℕ → ℝ := fun _ ↦ 1
    (∀ j, 0 < lam j) ∧
      Summable (fun j ↦ |α j| / |lam j| ^ (2 : ℝ)) ∧
      ¬ Summable (fun j ↦ α j * Real.exp (-lam j * 0)) := by
  intro lam α
  refine ⟨fun j ↦ by positivity, ?_, ?_⟩
  · simpa [lam, α] using (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  · intro hsum
    have hconst : Filter.Tendsto (fun j : ℕ ↦ α j * Real.exp (-lam j * 0))
        Filter.atTop (𝓝 1) := by simp [α]
    exact one_ne_zero (tendsto_nhds_unique hconst hsum.tendsto_atTop_zero)

/-- Sharpness witness for strict monotonicity: without `StrictMono lam`, nonzero coefficients can
yield an identically zero exponential Dirichlet series. -/
theorem exists_ne_zero_expDirichletSeries_eq_zero_without_strictMono :
    ∃ α lam : ℕ → ℝ, (∀ j, 0 < lam j) ∧
      Summable (fun j ↦ |α j| / |lam j| ^ (0 : ℝ)) ∧
      ¬ StrictMono lam ∧ α ≠ 0 ∧ ∀ t : ℝ, expDirichletSeries α lam t = 0 := by
  let α : ℕ → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then -1 else 0
  let lam : ℕ → ℝ := fun _ ↦ 1
  refine ⟨α, lam, fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_⟩
  · exact (summable_of_ne_finset_zero (f := fun j : ℕ ↦ if j < 2 then |α j| else 0)
      (s := Finset.range 2) fun j hj ↦ by simp [Finset.mem_range.not.mp hj]).congr
      fun j ↦ by rcases j with _ | _ | j <;> simp [α, lam]
  · exact fun hsm ↦ lt_irrefl (1 : ℝ) (hsm (zero_lt_one : (0 : ℕ) < 1))
  · exact fun h0 ↦ by simpa [α] using congrFun h0 0
  · intro t
    rw [expDirichletSeries_def, tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, α, lam]
    · intro j hj
      have hj2 : 2 ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
      simp [α, show j ≠ 0 by omega, show j ≠ 1 by omega]

end Witnesses

end PaperLib.Real
