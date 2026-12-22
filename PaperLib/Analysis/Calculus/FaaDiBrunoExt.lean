module

public import PaperLib.Combinatorics.Enumerative.ExponentialBellExt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential Faà di Bruno Formula and Iterated Derivatives of Square Roots

This module establishes the real-analytic exponential Faà di Bruno formula expressing the $n$-th
iterated derivative of a composition $t \mapsto \exp(u(t))$ as $\exp(u(\theta))$ times the complete
exponential Bell polynomial $B_n(u^{(1)}(\theta), \dots, u^{(n)}(\theta))$, together with the
resulting general and low-order derivative formulas for $t \mapsto \sqrt{f(t)}$ at points where
$f(\theta) > 0$.

## Main declarations

- `Real.iteratedDeriv_exp_comp`, `Real.iteratedDeriv_exp_comp_of_le`:
  exponential Faà di Bruno formula for `t ↦ Real.exp (u t)` under `ContDiffAt ℝ n u θ`.
- `Real.iteratedDeriv_sqrt_eq_mul_completeExpBell`, `Real.iteratedDeriv_sqrt_one`,
  `Real.iteratedDeriv_sqrt_two`, `Real.iteratedDeriv_sqrt_three`,
  `Real.iteratedDeriv_sqrt_one_eq_div`, `Real.iteratedDeriv_sqrt_two_eq_div`,
  `Real.iteratedDeriv_sqrt_three_eq_div`:
  log-derivative Bell expansion and explicit rational formulas for the first three derivatives of
  `t ↦ Real.sqrt (f t)` when `0 < f θ`.

## References

* Sunder Ram Krishnan, *Improving Cramér-Rao Bound And Its Variants: An Extrinsic Geometry
  Perspective*, arXiv:2509.17886 (2025) (source licensed under CC BY 4.0).
-/

public section

open Combinatorics
open scoped Topology

namespace Real

/-- Exponential Faà di Bruno formula: if `u : ℝ → ℝ` is $n$-times continuously differentiable at
`θ`, then
$$\frac{d^n}{d\theta^n}\exp\bigl(u(\theta)\bigr)
  = \exp\bigl(u(\theta)\bigr)\, B_n\bigl(u^{(1)}(\theta), \dots, u^{(n)}(\theta)\bigr).$$ -/
theorem iteratedDeriv_exp_comp {u : ℝ → ℝ} {θ : ℝ} {n : ℕ} (hu : ContDiffAt ℝ n u θ) :
    iteratedDeriv n (fun t ↦ Real.exp (u t)) θ =
      Real.exp (u θ) * completeExpBell n (fun r ↦ iteratedDeriv r u θ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [iteratedDeriv_succ']
      have hu_ev : ∀ᶠ t in 𝓝 θ, ContDiffAt ℝ (n + 1 : ℕ) u t := hu.eventually (by simp)
      have hderiv_ev : deriv (fun s ↦ Real.exp (u s)) =ᶠ[𝓝 θ]
          fun t ↦ deriv u t * Real.exp (u t) := by
        filter_upwards [hu_ev] with t ht
        have hdiff : DifferentiableAt ℝ u t := ht.differentiableAt (by simp)
        rw [(hdiff.hasDerivAt.exp).deriv, mul_comm]
      rw [hderiv_ev.iteratedDeriv_eq n]
      have hdu : ContDiffAt ℝ n (deriv u) θ := hu.derivWithin (by norm_cast)
      have hexp : ContDiffAt ℝ n (fun t ↦ Real.exp (u t)) θ :=
        (hu.of_le (by exact_mod_cast Nat.le_succ n)).exp
      rw [iteratedDeriv_fun_mul hdu hexp]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * iteratedDeriv j (deriv u) θ *
            iteratedDeriv (n - j) (fun t ↦ Real.exp (u t)) θ =
          Real.exp (u θ) *
            ((n.choose j : ℝ) * iteratedDeriv (j + 1) u θ *
              completeExpBell (n - j) (fun r ↦ iteratedDeriv r u θ)) := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hnj : n - j < n + 1 := by omega
        have hunj : ContDiffAt ℝ (n - j : ℕ) u θ :=
          hu.of_le (by exact_mod_cast (by omega : n - j ≤ n + 1))
        rw [← congrFun (iteratedDeriv_succ' (n := j) (f := u)) θ, ih (n - j) hnj hunj]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        ← completeExpBell_succ (x := fun r ↦ iteratedDeriv r u θ)]

/-- Exponential Faà di Bruno formula at order `k ≤ n`. -/
theorem iteratedDeriv_exp_comp_of_le {u : ℝ → ℝ} {θ : ℝ} {n k : ℕ}
    (hu : ContDiffAt ℝ n u θ) (hk : k ≤ n) :
    iteratedDeriv k (fun t ↦ Real.exp (u t)) θ =
      Real.exp (u θ) * completeExpBell k (fun r ↦ iteratedDeriv r u θ) :=
  iteratedDeriv_exp_comp (hu.of_le (by exact_mod_cast hk))

private lemma sqrt_eq_exp_half_log {y : ℝ} (hy : 0 < y) :
    Real.sqrt y = Real.exp ((1 / 2 : ℝ) * Real.log y) := by
  rw [Real.sqrt_eq_iff_mul_self_eq hy.le (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf
  exact (Real.exp_log hy).symm

/-- Higher-order derivatives of $\sqrt{f}$ via the exponential Faà di Bruno formula: if `f` is
$n$-times continuously differentiable at `θ` and `0 < f θ`, then
$$\frac{d^n}{d\theta^n}\sqrt{f(\theta)}
  = \sqrt{f(\theta)}\, B_n\!\left(\tfrac{1}{2} (\log f)^{(1)}(\theta), \dots,
      \tfrac{1}{2} (\log f)^{(n)}(\theta)\right).$$ -/
theorem iteratedDeriv_sqrt_eq_mul_completeExpBell {f : ℝ → ℝ} {θ : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f θ) (hpos : 0 < f θ) :
    iteratedDeriv n (fun t ↦ Real.sqrt (f t)) θ =
      Real.sqrt (f θ) *
        completeExpBell n (fun r ↦ (1 / 2 : ℝ) * iteratedDeriv r (fun t ↦ Real.log (f t)) θ) := by
  have hpos_ev : ∀ᶠ t in 𝓝 θ, 0 < f t := hf.continuousAt.eventually (lt_mem_nhds hpos)
  have hsqrt_ev : (fun t ↦ Real.sqrt (f t)) =ᶠ[𝓝 θ]
      fun t ↦ Real.exp ((1 / 2 : ℝ) * Real.log (f t)) :=
    hpos_ev.mono fun t ht ↦ sqrt_eq_exp_half_log ht
  rw [hsqrt_ev.iteratedDeriv_eq n]
  have hu : ContDiffAt ℝ n (fun t ↦ (1 / 2 : ℝ) * Real.log (f t)) θ :=
    contDiffAt_const.mul (hf.log hpos.ne')
  rw [iteratedDeriv_exp_comp hu, ← sqrt_eq_exp_half_log hpos]
  congr 1
  refine completeExpBell_congr fun r _ _ ↦ ?_
  exact iteratedDeriv_const_mul_field (1 / 2 : ℝ) (fun t ↦ Real.log (f t))

/-- First-order derivative of $\sqrt{f}$ in log-derivative form. -/
theorem iteratedDeriv_sqrt_one {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContDiffAt ℝ 1 f θ) (hpos : 0 < f θ) :
    iteratedDeriv 1 (fun t ↦ Real.sqrt (f t)) θ =
      Real.sqrt (f θ) * ((1 / 2 : ℝ) * iteratedDeriv 1 (fun t ↦ Real.log (f t)) θ) := by
  rw [iteratedDeriv_sqrt_eq_mul_completeExpBell hf hpos, completeExpBell_one]

/-- Second-order derivative of $\sqrt{f}$ in log-derivative form. -/
theorem iteratedDeriv_sqrt_two {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContDiffAt ℝ 2 f θ) (hpos : 0 < f θ) :
    iteratedDeriv 2 (fun t ↦ Real.sqrt (f t)) θ =
      Real.sqrt (f θ) *
        ((1 / 4 : ℝ) * iteratedDeriv 1 (fun t ↦ Real.log (f t)) θ ^ 2 +
          (1 / 2 : ℝ) * iteratedDeriv 2 (fun t ↦ Real.log (f t)) θ) := by
  rw [iteratedDeriv_sqrt_eq_mul_completeExpBell hf hpos, completeExpBell_two]
  ring

/-- Third-order derivative of $\sqrt{f}$ in log-derivative form. -/
theorem iteratedDeriv_sqrt_three {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContDiffAt ℝ 3 f θ) (hpos : 0 < f θ) :
    iteratedDeriv 3 (fun t ↦ Real.sqrt (f t)) θ =
      Real.sqrt (f θ) *
        ((1 / 8 : ℝ) * iteratedDeriv 1 (fun t ↦ Real.log (f t)) θ ^ 3 +
          (3 / 4 : ℝ) * iteratedDeriv 1 (fun t ↦ Real.log (f t)) θ *
            iteratedDeriv 2 (fun t ↦ Real.log (f t)) θ +
          (1 / 2 : ℝ) * iteratedDeriv 3 (fun t ↦ Real.log (f t)) θ) := by
  rw [iteratedDeriv_sqrt_eq_mul_completeExpBell hf hpos, completeExpBell_three]
  ring

private lemma iteratedDeriv_one_log_comp {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContDiffAt ℝ 1 f θ) (hpos : 0 < f θ) :
    iteratedDeriv 1 (fun t ↦ Real.log (f t)) θ = iteratedDeriv 1 f θ / f θ := by
  rw [iteratedDeriv_one, iteratedDeriv_one, deriv.log (hf.differentiableAt (by simp)) hpos.ne']

private lemma iteratedDeriv_two_log_comp {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContDiffAt ℝ 2 f θ) (hpos : 0 < f θ) :
    iteratedDeriv 2 (fun t ↦ Real.log (f t)) θ =
      (iteratedDeriv 2 f θ * f θ - iteratedDeriv 1 f θ ^ 2) / f θ ^ 2 := by
  have hpos_ev : ∀ᶠ t in 𝓝 θ, 0 < f t := hf.continuousAt.eventually (lt_mem_nhds hpos)
  have hf_ev : ∀ᶠ t in 𝓝 θ, ContDiffAt ℝ 2 f t := hf.eventually (by simp)
  have hderiv_ev : deriv (fun s ↦ Real.log (f s)) =ᶠ[𝓝 θ] fun t ↦ deriv f t / f t := by
    filter_upwards [hpos_ev, hf_ev] with t ht_pos ht_cd
    exact deriv.log (ht_cd.differentiableAt (by simp)) ht_pos.ne'
  rw [iteratedDeriv_succ', iteratedDeriv_one, hderiv_ev.deriv_eq]
  have hdf : DifferentiableAt ℝ (deriv f) θ :=
    (hf.derivWithin (m := 1) (by norm_cast)).differentiableAt (by simp)
  have hf1 : DifferentiableAt ℝ f θ := hf.differentiableAt (by simp)
  rw [deriv_fun_div hdf hf1 hpos.ne',
    show deriv (deriv f) θ = iteratedDeriv 2 f θ by rw [iteratedDeriv_succ, iteratedDeriv_one],
    ← iteratedDeriv_one]
  ring

private lemma iteratedDeriv_three_log_comp {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContDiffAt ℝ 3 f θ) (hpos : 0 < f θ) :
    iteratedDeriv 3 (fun t ↦ Real.log (f t)) θ =
      (iteratedDeriv 3 f θ * f θ ^ 2 -
          3 * iteratedDeriv 1 f θ * iteratedDeriv 2 f θ * f θ +
          2 * iteratedDeriv 1 f θ ^ 3) / f θ ^ 3 := by
  have hpos_ev : ∀ᶠ t in 𝓝 θ, 0 < f t := hf.continuousAt.eventually (lt_mem_nhds hpos)
  have hf_ev : ∀ᶠ t in 𝓝 θ, ContDiffAt ℝ 3 f t := hf.eventually (by simp)
  have h2_ev : iteratedDeriv 2 (fun s ↦ Real.log (f s)) =ᶠ[𝓝 θ]
      fun t ↦ (iteratedDeriv 2 f t * f t - iteratedDeriv 1 f t ^ 2) / f t ^ 2 := by
    filter_upwards [hpos_ev, hf_ev] with t ht_pos ht_cd
    exact iteratedDeriv_two_log_comp (ht_cd.of_le (by norm_cast)) ht_pos
  rw [iteratedDeriv_succ, h2_ev.deriv_eq]
  have hf0 : DifferentiableAt ℝ f θ := hf.differentiableAt (by simp)
  have hf1 : DifferentiableAt ℝ (iteratedDeriv 1 f) θ := by
    rw [iteratedDeriv_one]
    exact (hf.derivWithin (m := 2) (by norm_cast)).differentiableAt (by simp)
  have hf2 : DifferentiableAt ℝ (iteratedDeriv 2 f) θ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : ContDiffAt ℝ 2 (deriv f) θ := hf.derivWithin (m := 2) (by norm_cast)
    exact (h1.derivWithin (m := 1) (by norm_cast)).differentiableAt (by simp)
  have hnum : DifferentiableAt ℝ
      (fun t ↦ iteratedDeriv 2 f t * f t - iteratedDeriv 1 f t ^ 2) θ :=
    (hf2.fun_mul hf0).fun_sub (hf1.fun_pow 2)
  have hden : DifferentiableAt ℝ (fun t ↦ f t ^ 2) θ := hf0.fun_pow 2
  rw [deriv_fun_div hnum hden (pow_ne_zero 2 hpos.ne')]
  have hd_num : deriv (fun t ↦ iteratedDeriv 2 f t * f t - iteratedDeriv 1 f t ^ 2) θ =
      iteratedDeriv 3 f θ * f θ + iteratedDeriv 2 f θ * iteratedDeriv 1 f θ -
        2 * iteratedDeriv 1 f θ * iteratedDeriv 2 f θ := by
    rw [deriv_fun_sub (hf2.fun_mul hf0) (hf1.fun_pow 2), deriv_fun_mul hf2 hf0,
      deriv_fun_pow hf1 2]
    rw [← congrFun (iteratedDeriv_succ (n := 2) (f := f)) θ,
      ← congrFun (iteratedDeriv_succ (n := 1) (f := f)) θ, ← iteratedDeriv_one]
    ring
  have hd_den : deriv (fun t ↦ f t ^ 2) θ = 2 * f θ * iteratedDeriv 1 f θ := by
    rw [deriv_fun_pow hf0 2, ← iteratedDeriv_one]; ring
  rw [hd_num, hd_den]
  field_simp [hpos.ne']
  ring

/-- First-order derivative of $\sqrt{f}$ in terms of $f'$ and $\sqrt{f}$. -/
theorem iteratedDeriv_sqrt_one_eq_div {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContDiffAt ℝ 1 f θ) (hpos : 0 < f θ) :
    iteratedDeriv 1 (fun t ↦ Real.sqrt (f t)) θ =
      iteratedDeriv 1 f θ / (2 * Real.sqrt (f θ)) := by
  rw [iteratedDeriv_sqrt_one hf hpos, iteratedDeriv_one_log_comp hf hpos]
  have hsq : Real.sqrt (f θ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hpos.ne', hsq]
  rw [Real.sq_sqrt hpos.le, mul_comm]

/-- Second-order derivative of $\sqrt{f}$ in terms of $f, f', f''$. -/
theorem iteratedDeriv_sqrt_two_eq_div {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContDiffAt ℝ 2 f θ) (hpos : 0 < f θ) :
    iteratedDeriv 2 (fun t ↦ Real.sqrt (f t)) θ =
      (2 * f θ * iteratedDeriv 2 f θ - iteratedDeriv 1 f θ ^ 2) /
        (4 * f θ * Real.sqrt (f θ)) := by
  rw [iteratedDeriv_sqrt_two hf hpos,
    iteratedDeriv_one_log_comp (hf.of_le (by norm_cast)) hpos,
    iteratedDeriv_two_log_comp hf hpos]
  have hsq : Real.sqrt (f θ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hpos.ne', hsq]
  rw [Real.sq_sqrt hpos.le]
  ring

/-- Third-order derivative of $\sqrt{f}$ in terms of $f, f', f'', f'''$. -/
theorem iteratedDeriv_sqrt_three_eq_div {f : ℝ → ℝ} {θ : ℝ}
    (hf : ContDiffAt ℝ 3 f θ) (hpos : 0 < f θ) :
    iteratedDeriv 3 (fun t ↦ Real.sqrt (f t)) θ =
      (4 * f θ ^ 2 * iteratedDeriv 3 f θ -
          6 * f θ * iteratedDeriv 1 f θ * iteratedDeriv 2 f θ +
          3 * iteratedDeriv 1 f θ ^ 3) /
        (8 * f θ ^ 2 * Real.sqrt (f θ)) := by
  rw [iteratedDeriv_sqrt_three hf hpos,
    iteratedDeriv_one_log_comp (hf.of_le (by norm_cast)) hpos,
    iteratedDeriv_two_log_comp (hf.of_le (by norm_cast)) hpos,
    iteratedDeriv_three_log_comp hf hpos]
  have hsq : Real.sqrt (f θ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hpos.ne', hsq]
  rw [Real.sq_sqrt hpos.le]
  ring

end Real
