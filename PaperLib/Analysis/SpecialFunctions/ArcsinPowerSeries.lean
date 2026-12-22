module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Maclaurin Power Series of the Squared Arcsine Function

This module establishes the closed-form Maclaurin series expansion of $\arcsin^2(x)$ on the
full closed interval $[-1, 1]$,
$$
  \arcsin^2(x) = \sum_{n=0}^{\infty} \frac{2^{2n+1}}{(n + 1)^2 \binom{2n + 2}{n + 1}}\,x^{2n+2},
$$
together with coefficient uniqueness and Euler's central-binomial series evaluations at
$x = 1/2$ and $x = 1$.

## Main declarations

* `Real.arcsinSqCoeff`, `Real.arcsinSqCoeff_def`, `Real.arcsinSqCoeff_apply`,
  `Real.arcsinSqCoeff_zero`, `Real.arcsinSqCoeff_pos`, `Real.arcsinSqCoeff_recurrence`,
  `Real.summable_arcsinSqCoeff`: the even Maclaurin coefficients of $\arcsin^2$, their
  two-term recurrence, and absolute summability via the Wallis central-binomial bound.
* `Real.hasSum_arcsin_sq`, `Real.tsum_arcsin_sq`: Maclaurin series identity for $\arcsin^2(x)$
  on $[-1, 1]$.
* `Real.arcsinSqCoeff_unique`: uniqueness of even power-series coefficients for $\arcsin^2$ on
  any neighborhood of $0$.
* `Real.hasSum_inv_sq_mul_centralBinom`, `Real.hasSum_four_pow_div_sq_mul_centralBinom`:
  Euler's series evaluations $\sum_{n=0}^{\infty} \frac{1}{(n+1)^2 \binom{2n+2}{n+1}} = \pi^2/18$
  and $\sum_{n=0}^{\infty} \frac{4^{n+1}}{(n+1)^2 \binom{2n+2}{n+1}} = \pi^2/2$.

## References

* Daniel Appelo, Jeffrey W. Banks, William D. Henshaw, Donald W. Schwendeman, *An Optimal O(N)
  Helmholtz Solver for Complex Geometry using WaveHoltz and Overset Grids*, arXiv:2504.03074
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace Real

/-- The $(n + 1)$-st even Maclaurin coefficient
$c_n = \frac{2^{2n+1}}{(n+1)^2 \binom{2n+2}{n+1}}$ of $\arcsin^2(x)$. -/
noncomputable def arcsinSqCoeff (n : ℕ) : ℝ :=
  2 ^ (2 * n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1).centralBinom : ℝ))

theorem arcsinSqCoeff_def :
    arcsinSqCoeff = fun n ↦
      2 ^ (2 * n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1).centralBinom : ℝ)) := by rfl

theorem arcsinSqCoeff_apply (n : ℕ) :
    arcsinSqCoeff n =
      2 ^ (2 * n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1).centralBinom : ℝ)) := by rfl

/-- The leading coefficient `arcsinSqCoeff 0` equals $1$. -/
theorem arcsinSqCoeff_zero : arcsinSqCoeff 0 = 1 := by
  rw [arcsinSqCoeff_apply]
  norm_num [Nat.centralBinom]

/-- Every coefficient `arcsinSqCoeff n` is strictly positive. -/
theorem arcsinSqCoeff_pos (n : ℕ) : 0 < arcsinSqCoeff n := by
  rw [arcsinSqCoeff_apply]
  have h1 : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h2 : (0 : ℝ) < (n + 1).centralBinom := Nat.cast_pos.mpr (Nat.centralBinom_pos (n + 1))
  exact div_pos (by positivity) (mul_pos (pow_pos h1 2) h2)

/-- Two-term recurrence $(2n + 4)(2n + 3) c_{n+1} = 4(n + 1)^2 c_n$ for the Maclaurin
coefficients of $\arcsin^2$. -/
theorem arcsinSqCoeff_recurrence (n : ℕ) :
    (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) * arcsinSqCoeff (n + 1) =
      4 * ((n : ℝ) + 1) ^ 2 * arcsinSqCoeff n := by
  rw [arcsinSqCoeff_apply, arcsinSqCoeff_apply]
  have hcb_nat : (n + 1 + 1) * (n + 1 + 1).centralBinom =
      2 * (2 * (n + 1) + 1) * (n + 1).centralBinom := by
    simpa [Nat.mul_comm] using Nat.succ_mul_centralBinom_succ (n + 1)
  have hcb : (((n : ℝ) + 1 + 1) * ((n + 1 + 1).centralBinom : ℝ)) =
      2 * (2 * (n : ℝ) + 3) * ((n + 1).centralBinom : ℝ) := by
    have h := congr_arg (Nat.cast (R := ℝ)) hcb_nat
    push_cast at h
    linarith
  have hcb1 : ((n + 1).centralBinom : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero (n + 1))
  have hcb2 : ((n + 1 + 1).centralBinom : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero (n + 1 + 1))
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (2 * (n + 1) + 1) = 4 * (2 : ℝ) ^ (2 * n + 1) := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]; ring
  push_cast
  rw [hpow]
  field_simp [hcb1, hcb2, hn1, hn2]
  linear_combination -((n : ℝ) + 1 + 1) * hcb

/-- The Maclaurin coefficients `arcsinSqCoeff` are bounded above by $1$. -/
private lemma arcsinSqCoeff_le_one (n : ℕ) : arcsinSqCoeff n ≤ 1 := by
  induction n with
  | zero => rw [arcsinSqCoeff_zero]
  | succ n ih =>
    have hrec := arcsinSqCoeff_recurrence n
    have hpos : (0 : ℝ) < (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) := by positivity
    have hle : 4 * ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) := by nlinarith
    have h1 : (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) * arcsinSqCoeff (n + 1) ≤
        (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) * 1 := by
      rw [hrec]
      nlinarith [arcsinSqCoeff_pos n]
    exact le_of_mul_le_mul_left h1 hpos

/-- Absolute summability of the Maclaurin coefficients `arcsinSqCoeff`. -/
theorem summable_arcsinSqCoeff : Summable arcsinSqCoeff := by
  have hbase : Summable (fun n : ℕ ↦ (Real.sqrt (2 * Real.pi) / 2) *
      (((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (-(3 / 2 : ℝ)))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
    exact (hp.comp_injective Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ le_of_lt (arcsinSqCoeff_pos n)) ?_ hbase
  intro n
  rw [arcsinSqCoeff_apply]
  have hwallis := Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom (n + 1)
  have hm_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * (((n + 1 : ℕ) : ℝ) + 1 / 2)) := by
    have : (0 : ℝ) < Real.pi * (((n + 1 : ℕ) : ℝ) + 1 / 2) := by positivity
    exact Real.sqrt_pos.mpr this
  have hcb_pos : (0 : ℝ) < (n + 1).centralBinom := Nat.cast_pos.mpr (Nat.centralBinom_pos (n + 1))
  have hpow : (2 : ℝ) ^ (2 * n + 1) = (4 : ℝ) ^ (n + 1) / 2 := by
    have h4 : (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (2 * (n + 1)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [h4, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
    ring
  have hstep1 : 2 ^ (2 * n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1).centralBinom : ℝ)) ≤
      Real.sqrt (Real.pi * (((n + 1 : ℕ) : ℝ) + 1 / 2)) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [hpow]
    have hmul : (4 : ℝ) ^ (n + 1) ≤
        ((n + 1).centralBinom : ℝ) * Real.sqrt (Real.pi * (((n + 1 : ℕ) : ℝ) + 1 / 2)) :=
      le_of_lt ((div_lt_iff₀ hsqrt_pos).mp hwallis)
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hm_pos]
  have hstep2 : Real.sqrt (Real.pi * (((n + 1 : ℕ) : ℝ) + 1 / 2)) ≤
      Real.sqrt (2 * Real.pi) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    nlinarith [Real.pi_pos]
  have hstep3 : Real.sqrt ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 =
      ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2, ← Real.rpow_sub hm_pos]
    norm_num
  calc
    2 ^ (2 * n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1).centralBinom : ℝ))
        ≤ Real.sqrt (Real.pi * (((n + 1 : ℕ) : ℝ) + 1 / 2)) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
          hstep1
    _ ≤ (Real.sqrt (2 * Real.pi) * Real.sqrt ((n + 1 : ℕ) : ℝ)) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hstep2 (by positivity)
    _ = (Real.sqrt (2 * Real.pi) / 2) * (Real.sqrt ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
          ring
    _ = (Real.sqrt (2 * Real.pi) / 2) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [hstep3]

/-- Summability of the power-series terms of $\arcsin^2(x)$ for $|x| \le 1$. -/
private lemma summable_arcsinSq_term {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun n : ℕ ↦ arcsinSqCoeff n * x ^ (2 * n + 2)) := by
  refine Summable.of_norm_bounded summable_arcsinSqCoeff (fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (arcsinSqCoeff_pos n), abs_pow]
  exact mul_le_of_le_one_right (le_of_lt (arcsinSqCoeff_pos n)) (pow_le_one₀ (abs_nonneg x) hx)

/-- Summability of polynomial-weighted geometric series on $[0, 1)$. -/
private lemma summable_poly_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * r ^ (2 * n)) := by
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine summable_of_ne_finset_zero (s := {0}) (fun n hn ↦ ?_)
    have hn0 : n ≠ 0 := by simpa using hn
    have h2n : 2 * n ≠ 0 := by omega
    simp [zero_pow h2n]
  · have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr_zero
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hnorm : ‖r ^ 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hr2_pos]
      exact hr2_lt
    have h := (summable_pow_mul_geometric_of_norm_lt_one k hnorm).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (h.mul_left (1 / r ^ 2))
    have hpow : r ^ (2 * n) = (1 / r ^ 2) * (r ^ 2) ^ (n + 1) := by
      rw [pow_mul, pow_succ']
      field_simp [hr2_pos.ne']
      ring
    rw [hpow]
    exact le_of_eq (by dsimp only [Function.comp_apply]; rw [Nat.succ_eq_add_one]; ring)

/-- Any function with zero derivative throughout $(-1, 1)$ and vanishing at $0$ is identically $0$
on $(-1, 1)$. -/
private lemma eq_zero_on_Ioo_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f 0 t) (hf0 : f 0 = 0) :
    ∀ t ∈ Ioo (-1 : ℝ) 1, f t = 0 := by
  intro t ht
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Icc t 0) := fun y hy ↦
      (hf y ⟨lt_of_lt_of_le ht.1 hy.1,
        lt_of_le_of_lt hy.2 zero_lt_one⟩).continuousAt.continuousWithinAt
    have hd : ∀ y ∈ Ioo t 0, HasDerivAt f 0 y := fun y hy ↦
      hf y ⟨lt_trans ht.1 hy.1, lt_trans hy.2 zero_lt_one⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont hd
    have hne : (0 : ℝ) - t ≠ 0 := by linarith
    have hsub : f 0 - f t = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith
  · exact hf0
  · have hcont : ContinuousOn f (Icc 0 t) := fun y hy ↦
      (hf y ⟨lt_of_lt_of_le (by norm_num) hy.1,
        lt_of_le_of_lt hy.2 ht.2⟩).continuousAt.continuousWithinAt
    have hd : ∀ y ∈ Ioo 0 t, HasDerivAt f 0 y := fun y hy ↦
      hf y ⟨lt_trans (by norm_num) hy.1, lt_trans hy.2 ht.2⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hgt hcont hd
    have hne : t - (0 : ℝ) ≠ 0 := by linarith
    have hsub : f t - f 0 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith

/-- First and second termwise derivatives of the $\arcsin^2$ Maclaurin series on $(-1, 1)$. -/
private lemma hasDerivAt_arcsinSq_series {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t ↦ ∑' n : ℕ, arcsinSqCoeff n * t ^ (2 * n + 2))
      (∑' n : ℕ, (2 * (n : ℝ) + 2) * arcsinSqCoeff n * x ^ (2 * n + 1)) x ∧
    HasDerivAt (fun t ↦ ∑' n : ℕ, (2 * (n : ℝ) + 2) * arcsinSqCoeff n * t ^ (2 * n + 1))
      (∑' n : ℕ, (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * arcsinSqCoeff n * x ^ (2 * n)) x := by
  set r := (|x| + 1) / 2 with hr_def
  have hax_lt : |x| < 1 := abs_lt.mpr hx
  have hr0 : 0 ≤ r := by linarith [abs_nonneg x]
  have hr1 : r < 1 := by linarith
  have hxr : |x| < r := by linarith
  have hball_mem : x ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq] using hxr
  have h1_bound : Summable (fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ) * r ^ (2 * n)) := by
    simpa [pow_one, mul_assoc] using (summable_poly_geom hr0 hr1 1).mul_left 2
  have h2_bound : Summable (fun n : ℕ ↦ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (2 * n)) := by
    simpa [mul_assoc] using (summable_poly_geom hr0 hr1 2).mul_left 4
  have hS1 : HasDerivAt (fun t ↦ ∑' n : ℕ, arcsinSqCoeff n * t ^ (2 * n + 2))
      (∑' n : ℕ, (2 * (n : ℝ) + 2) * arcsinSqCoeff n * x ^ (2 * n + 1)) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n t ↦ arcsinSqCoeff n * t ^ (2 * n + 2))
      (g' := fun n t ↦ (2 * (n : ℝ) + 2) * arcsinSqCoeff n * t ^ (2 * n + 1))
      (u := fun n ↦ 2 * ((n + 1 : ℕ) : ℝ) * r ^ (2 * n))
      h1_bound Metric.isOpen_ball (convex_ball 0 r).isPreconnected ?_ ?_ hball_mem ?_ hball_mem
    · intro n y _
      have hd := (hasDerivAt_pow (2 * n + 2) y).const_mul (arcsinSqCoeff n)
      convert hd using 1
      push_cast; ring
    · intro n y hy
      have hyr : |y| ≤ r := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hy)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (arcsinSqCoeff_pos n),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)]
      have hpow_le : |y| ^ (2 * n + 1) ≤ r ^ (2 * n) := by
        calc
          |y| ^ (2 * n + 1) ≤ r ^ (2 * n + 1) := pow_le_pow_left₀ (abs_nonneg y) hyr _
          _ = r ^ (2 * n) * r := pow_succ r (2 * n)
          _ ≤ r ^ (2 * n) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr1) (pow_nonneg hr0 _)
          _ = r ^ (2 * n) := mul_one _
      have hc1 : arcsinSqCoeff n ≤ 1 := arcsinSqCoeff_le_one n
      have h2n : 2 * (n : ℝ) + 2 = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h2n]
      have hnn : 0 ≤ arcsinSqCoeff n := le_of_lt (arcsinSqCoeff_pos n)
      calc
        2 * ((n + 1 : ℕ) : ℝ) * arcsinSqCoeff n * |y| ^ (2 * n + 1)
            ≤ 2 * ((n + 1 : ℕ) : ℝ) * 1 * r ^ (2 * n) := by gcongr
        _ = 2 * ((n + 1 : ℕ) : ℝ) * r ^ (2 * n) := by ring
    · exact summable_arcsinSq_term (le_of_lt hax_lt)
  have hS2 : HasDerivAt (fun t ↦ ∑' n : ℕ, (2 * (n : ℝ) + 2) * arcsinSqCoeff n * t ^ (2 * n + 1))
      (∑' n : ℕ, (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * arcsinSqCoeff n * x ^ (2 * n)) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n t ↦ (2 * (n : ℝ) + 2) * arcsinSqCoeff n * t ^ (2 * n + 1))
      (g' := fun n t ↦ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * arcsinSqCoeff n * t ^ (2 * n))
      (u := fun n ↦ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (2 * n))
      h2_bound Metric.isOpen_ball (convex_ball 0 r).isPreconnected ?_ ?_ hball_mem ?_ hball_mem
    · intro n y _
      have hd := (hasDerivAt_pow (2 * n + 1) y).const_mul ((2 * (n : ℝ) + 2) * arcsinSqCoeff n)
      convert hd using 1
      push_cast; ring
    · intro n y hy
      have hyr : |y| ≤ r := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hy)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (arcsinSqCoeff_pos n),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)]
      have hpow_le : |y| ^ (2 * n) ≤ r ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg y) hyr _
      have hc1 : arcsinSqCoeff n ≤ 1 := arcsinSqCoeff_le_one n
      have hnn : 0 ≤ arcsinSqCoeff n := le_of_lt (arcsinSqCoeff_pos n)
      have hcoeff : (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      calc
        (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * arcsinSqCoeff n * |y| ^ (2 * n)
            ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * 1 * r ^ (2 * n) := by gcongr
        _ = 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (2 * n) := by ring
    · refine Summable.of_norm_bounded h1_bound (fun n ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (arcsinSqCoeff_pos n),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)]
      have hpow_le : |x| ^ (2 * n + 1) ≤ r ^ (2 * n) := by
        calc
          |x| ^ (2 * n + 1) ≤ r ^ (2 * n + 1) := pow_le_pow_left₀ (abs_nonneg x) (le_of_lt hxr) _
          _ = r ^ (2 * n) * r := pow_succ r (2 * n)
          _ ≤ r ^ (2 * n) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr1) (pow_nonneg hr0 _)
          _ = r ^ (2 * n) := mul_one _
      have h2n : 2 * (n : ℝ) + 2 = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      have hc1 : arcsinSqCoeff n ≤ 1 := arcsinSqCoeff_le_one n
      have hnn : 0 ≤ arcsinSqCoeff n := le_of_lt (arcsinSqCoeff_pos n)
      rw [h2n]
      calc
        2 * ((n + 1 : ℕ) : ℝ) * arcsinSqCoeff n * |x| ^ (2 * n + 1)
            ≤ 2 * ((n + 1 : ℕ) : ℝ) * 1 * r ^ (2 * n) := by gcongr
        _ = 2 * ((n + 1 : ℕ) : ℝ) * r ^ (2 * n) := by ring
  exact ⟨hS1, hS2⟩

/-- Maclaurin power series expansion of $\arcsin^2(x)$ on $[-1, 1]$:
$\arcsin^2(x) = \sum_{n=0}^{\infty} \frac{2^{2n+1}}{(n+1)^2 \binom{2n+2}{n+1}} x^{2n+2}$. -/
theorem hasSum_arcsin_sq {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ arcsinSqCoeff n * x ^ (2 * n + 2)) (Real.arcsin x ^ 2) := by
  let S : ℝ → ℝ := fun t ↦ ∑' n : ℕ, arcsinSqCoeff n * t ^ (2 * n + 2)
  let S₁ : ℝ → ℝ := fun t ↦ ∑' n : ℕ, (2 * (n : ℝ) + 2) * arcsinSqCoeff n * t ^ (2 * n + 1)
  let S₂ : ℝ → ℝ := fun t ↦
    ∑' n : ℕ, (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * arcsinSqCoeff n * t ^ (2 * n)
  have hS_eq_on_Ioo : EqOn S (fun t ↦ Real.arcsin t ^ 2) (Ioo (-1 : ℝ) 1) := by
    have hg_eq : ∀ t ∈ Ioo (-1 : ℝ) 1, Real.sqrt (1 - t ^ 2) * S₁ t - 2 * Real.arcsin t = 0 := by
      let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t ^ 2) * S₁ t - 2 * Real.arcsin t
      have hg_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt g 0 t := by
        intro t ht
        have ht1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr ht1
        have hsqrt_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
        have hsqrt_sq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (le_of_lt ht1)
        have hd_sqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2))
            (-t / Real.sqrt (1 - t ^ 2)) t := by
          have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t := by
            have hsub := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
            convert hsub using 1
            ring
          have h2 := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt ht1))
          have hfun : (fun u : ℝ ↦ (1 - u ^ 2) ^ (1 / 2 : ℝ)) =
              (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) := by
            ext u; exact (Real.sqrt_eq_rpow _).symm
          rw [hfun] at h2
          convert h2 using 1
          have hrpow : (1 - t ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - t ^ 2))⁻¹ := by
            rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt ht1),
              ← Real.sqrt_eq_rpow]
          rw [hrpow]
          ring
        have hd_S1 := (hasDerivAt_arcsinSq_series ht).2
        have hd_asin : HasDerivAt (fun u : ℝ ↦ 2 * Real.arcsin u)
            (2 / Real.sqrt (1 - t ^ 2)) t := by
          have h := (Real.hasDerivAt_arcsin (x := t) (by linarith [ht.1])
            (by linarith [ht.2])).const_mul 2
          convert h using 1
          ring
        have hode : (1 - t ^ 2) * S₂ t - t * S₁ t = 2 := by
          have hat_lt : |t| < 1 := abs_lt.mpr ht
          have hsum1 : Summable (fun n : ℕ ↦
              (2 * (n : ℝ) + 2) * arcsinSqCoeff n * t ^ (2 * n + 1)) := by
            refine Summable.of_norm_bounded
              ((summable_poly_geom (abs_nonneg t) hat_lt 1).mul_left 2) (fun n ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (arcsinSqCoeff_pos n),
              abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)]
            have hpow : |t| ^ (2 * n + 1) ≤ |t| ^ (2 * n) := by
              rw [pow_succ]
              exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) _) (le_of_lt hat_lt)
            have h2n : 2 * (n : ℝ) + 2 = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
            have hc1 : arcsinSqCoeff n ≤ 1 := arcsinSqCoeff_le_one n
            have hnn : 0 ≤ arcsinSqCoeff n := le_of_lt (arcsinSqCoeff_pos n)
            rw [h2n]
            calc
              2 * ((n + 1 : ℕ) : ℝ) * arcsinSqCoeff n * |t| ^ (2 * n + 1)
                  ≤ 2 * ((n + 1 : ℕ) : ℝ) * 1 * |t| ^ (2 * n) := by gcongr
              _ = 2 * (((n + 1 : ℕ) : ℝ) ^ 1 * |t| ^ (2 * n)) := by ring
          have hsum2 : Summable (fun n : ℕ ↦
              (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * arcsinSqCoeff n * t ^ (2 * n)) := by
            refine Summable.of_norm_bounded
              ((summable_poly_geom (abs_nonneg t) hat_lt 2).mul_left 4) (fun n ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
              abs_of_pos (arcsinSqCoeff_pos n),
              abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2),
              abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)]
            have hcoeff : (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
              push_cast; nlinarith
            have hc1 : arcsinSqCoeff n ≤ 1 := arcsinSqCoeff_le_one n
            have hnn : 0 ≤ arcsinSqCoeff n := le_of_lt (arcsinSqCoeff_pos n)
            calc
              (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * arcsinSqCoeff n * |t| ^ (2 * n)
                  ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * 1 * |t| ^ (2 * n) := by gcongr
              _ = 4 * (((n + 1 : ℕ) : ℝ) ^ 2 * |t| ^ (2 * n)) := by ring
          have hS2_split : S₂ t = 2 + ∑' n : ℕ,
              (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) * arcsinSqCoeff (n + 1) * t ^ (2 * n + 2) := by
            dsimp only [S₂]
            rw [hsum2.tsum_eq_zero_add]
            congr 1
            · rw [arcsinSqCoeff_zero]; norm_num
            · congr 1; ext n; push_cast; ring
          have hsub : t ^ 2 * S₂ t + t * S₁ t =
              ∑' n : ℕ, 4 * ((n : ℝ) + 1) ^ 2 * arcsinSqCoeff n * t ^ (2 * n + 2) := by
            dsimp only [S₁, S₂]
            rw [← tsum_mul_left, ← tsum_mul_left,
              ← (hsum2.mul_left (t ^ 2)).tsum_add (hsum1.mul_left t)]
            congr 1; ext n; ring
          have hmatch : ∑' n : ℕ,
              (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 3) * arcsinSqCoeff (n + 1) * t ^ (2 * n + 2) =
              ∑' n : ℕ, 4 * ((n : ℝ) + 1) ^ 2 * arcsinSqCoeff n * t ^ (2 * n + 2) := by
            congr 1; ext n
            rw [arcsinSqCoeff_recurrence n]
          have hsplit : (1 - t ^ 2) * S₂ t - t * S₁ t = S₂ t - (t ^ 2 * S₂ t + t * S₁ t) := by ring
          rw [hsplit, hsub, hS2_split, hmatch]
          ring
        have hd_g : HasDerivAt g
            ((-t / Real.sqrt (1 - t ^ 2)) * S₁ t + Real.sqrt (1 - t ^ 2) * S₂ t -
              2 / Real.sqrt (1 - t ^ 2)) t := (hd_sqrt.mul hd_S1).sub hd_asin
        convert hd_g using 1
        field_simp [hsqrt_ne]
        rw [hsqrt_sq]
        linarith
      have hg0 : g 0 = 0 := by
        dsimp only [g, S₁]
        simp
      exact eq_zero_on_Ioo_of_hasDerivAt_zero hg_deriv hg0
    let h : ℝ → ℝ := fun t ↦ S t - Real.arcsin t ^ 2
    have hh_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt h 0 t := by
      intro t ht
      have ht1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hsqrt_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht1)
      have hS1_eq : S₁ t = 2 * Real.arcsin t / Real.sqrt (1 - t ^ 2) := by
        have hg := hg_eq t ht
        field_simp [hsqrt_ne]
        linarith
      have hd_S := (hasDerivAt_arcsinSq_series ht).1
      have hd_asin2 : HasDerivAt (fun u : ℝ ↦ Real.arcsin u ^ 2)
          (2 * Real.arcsin t / Real.sqrt (1 - t ^ 2)) t := by
        have h1 := (Real.hasDerivAt_arcsin (x := t) (by linarith [ht.1])
          (by linarith [ht.2])).pow 2
        convert h1 using 1
        ring
      have hd_h := hd_S.sub hd_asin2
      convert hd_h using 1
      linarith
    have hh0 : h 0 = 0 := by
      dsimp only [h, S]
      simp
    intro t ht
    exact sub_eq_zero.mp (eq_zero_on_Ioo_of_hasDerivAt_zero hh_deriv hh0 t ht)
  have hS_cont : ContinuousOn S (Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := arcsinSqCoeff)
      (fun n ↦ (continuous_const.mul (continuous_pow (2 * n + 2))).continuousOn)
      summable_arcsinSqCoeff (fun n t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (arcsinSqCoeff_pos n), abs_pow]
    exact mul_le_of_le_one_right (le_of_lt (arcsinSqCoeff_pos n))
      (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht))
  have hasin_cont : ContinuousOn (fun t ↦ Real.arcsin t ^ 2) (Icc (-1 : ℝ) 1) :=
    (Real.continuous_arcsin.pow 2).continuousOn
  have hS_eq : S x = Real.arcsin x ^ 2 :=
    hS_eq_on_Ioo.of_subset_closure hS_cont hasin_cont Ioo_subset_Icc_self
      (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]) (abs_le.mp hx)
  rw [← hS_eq]
  exact (summable_arcsinSq_term hx).hasSum

/-- Value of the Maclaurin series of $\arcsin^2(x)$ on $[-1, 1]$. -/
theorem tsum_arcsin_sq {x : ℝ} (hx : |x| ≤ 1) :
    ∑' n : ℕ, arcsinSqCoeff n * x ^ (2 * n + 2) = Real.arcsin x ^ 2 :=
  (hasSum_arcsin_sq hx).tsum_eq

/-- Uniqueness of even power-series coefficients representing $\arcsin^2(x)$ on a neighborhood
of $0$. -/
theorem arcsinSqCoeff_unique {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ x, |x| < δ → HasSum (fun n : ℕ ↦ a n * x ^ (2 * n + 2)) (Real.arcsin x ^ 2)) :
    ∀ n, a n = arcsinSqCoeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    set r := min (δ / 2) (1 / 2) with hr_def
    have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
    have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hr_lt_one : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ha_r := ha r (by rw [abs_of_pos hr_pos]; exact hr_lt_δ)
    have ha_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, |a k * r ^ (2 * k + 2)| ≤ M := by
      have htend : Tendsto (fun k ↦ a k * r ^ (2 * k + 2)) atTop (𝓝 0) :=
        ha_r.summable.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
      refine ⟨1 + ∑ k ∈ Finset.range N, |a k * r ^ (2 * k + 2)|, by positivity, fun k ↦ ?_⟩
      by_cases hk : k < N
      · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hk
        have hle := Finset.single_le_sum (f := fun j ↦ |a j * r ^ (2 * j + 2)|)
          (fun j _ ↦ abs_nonneg _) hmem
        linarith
      · have hlt := hN k (not_lt.mp hk)
        rw [Real.dist_eq, sub_zero] at hlt
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, |a j * r ^ (2 * j + 2)| :=
          Finset.sum_nonneg (fun j _ ↦ abs_nonneg _)
        linarith
    obtain ⟨M, hM0, hM⟩ := ha_bdd
    have hdiff_bound : ∀ x : ℝ, 0 < x → x ≤ r / 2 →
        |a n - arcsinSqCoeff n| ≤
          ((M + 1) / r ^ (2 * n + 2)) * (2 * (x / r) ^ 2) := by
      intro x hx0 hxr
      have hx_lt_δ : |x| < δ := by
        rw [abs_of_pos hx0]; linarith
      have hx_le_one : |x| ≤ 1 := by
        rw [abs_of_pos hx0]; linarith
      have h1 := (ha x hx_lt_δ).tsum_eq
      have h2 := tsum_arcsin_sq hx_le_one
      have hsum_a := (ha x hx_lt_δ).summable
      have hsum_c := summable_arcsinSq_term hx_le_one
      have hsplit_a := hsum_a.sum_add_tsum_nat_add (n + 1)
      have hsplit_c := hsum_c.sum_add_tsum_nat_add (n + 1)
      have hprefix : ∑ k ∈ Finset.range n, a k * x ^ (2 * k + 2) =
          ∑ k ∈ Finset.range n, arcsinSqCoeff k * x ^ (2 * k + 2) := by
        refine Finset.sum_congr rfl (fun k hk ↦ ?_)
        rw [ih k (Finset.mem_range.mp hk)]
      have htail_eq : (a n - arcsinSqCoeff n) * x ^ (2 * n + 2) =
          (∑' k : ℕ, arcsinSqCoeff (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)) -
          (∑' k : ℕ, a (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)) := by
        rw [Finset.sum_range_succ, hprefix] at hsplit_a
        rw [Finset.sum_range_succ] at hsplit_c
        linarith
      have hq_pos : 0 < (x / r) ^ 2 := by positivity
      have hq_le : (x / r) ^ 2 ≤ 1 / 4 := by
        have hxr' : x / r ≤ 1 / 2 := by rw [div_le_iff₀ hr_pos]; linarith
        nlinarith [div_nonneg (le_of_lt hx0) (le_of_lt hr_pos)]
      have hgeom : Summable (fun k : ℕ ↦ ((x / r) ^ 2) ^ (k + 1)) :=
        (summable_geometric_of_lt_one (le_of_lt hq_pos) (by linarith)).comp_injective
          Nat.succ_injective
      have hgeom_val : ∑' k : ℕ, ((x / r) ^ 2) ^ (k + 1) =
          (x / r) ^ 2 * (1 - (x / r) ^ 2)⁻¹ := by
        have hfun : (fun k : ℕ ↦ ((x / r) ^ 2) ^ (k + 1)) =
            fun k : ℕ ↦ (x / r) ^ 2 * ((x / r) ^ 2) ^ k :=
          funext fun k ↦ pow_succ' _ k
        rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hq_pos) (by linarith)]
      have htail_a : |∑' k : ℕ, a (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)| ≤
          M * (x / r) ^ (2 * n + 2) * (∑' k : ℕ, ((x / r) ^ 2) ^ (k + 1)) := by
        have hle_term : ∀ k : ℕ,
            ‖a (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)‖ ≤
              M * (x / r) ^ (2 * n + 2) * ((x / r) ^ 2) ^ (k + 1) := by
          intro k
          rw [Real.norm_eq_abs]
          have hfac_nn : 0 ≤ (x / r) ^ (2 * n + 2) * ((x / r) ^ 2) ^ (k + 1) := by positivity
          have hrewrite : a (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2) =
              (a (k + (n + 1)) * r ^ (2 * (k + (n + 1)) + 2)) *
                ((x / r) ^ (2 * n + 2) * ((x / r) ^ 2) ^ (k + 1)) := by
            have hr_ne : r ≠ 0 := ne_of_gt hr_pos
            have hexp : (2 * n + 2) + 2 * (k + 1) = 2 * (k + (n + 1)) + 2 := by ring
            rw [← pow_mul (x / r) 2 (k + 1), ← pow_add, hexp, div_pow]
            field_simp [hr_ne]
          rw [hrewrite, abs_mul, abs_of_nonneg hfac_nn]
          have hstep := mul_le_mul_of_nonneg_right (hM (k + (n + 1))) hfac_nn
          linarith
        have hbd := norm_tsum_le_tsum_norm (hsum_a.comp_injective (add_left_injective (n + 1))).norm
        rw [Real.norm_eq_abs] at hbd
        calc
          |∑' k : ℕ, a (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)|
              ≤ ∑' k : ℕ, ‖a (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)‖ := hbd
          _ ≤ ∑' k : ℕ, M * (x / r) ^ (2 * n + 2) * ((x / r) ^ 2) ^ (k + 1) :=
              (hsum_a.comp_injective (add_left_injective (n + 1))).norm.tsum_le_tsum hle_term
                (hgeom.mul_left _)
          _ = M * (x / r) ^ (2 * n + 2) * ∑' k : ℕ, ((x / r) ^ 2) ^ (k + 1) := tsum_mul_left
      have htail_c : |∑' k : ℕ, arcsinSqCoeff (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)| ≤
          1 * (x / r) ^ (2 * n + 2) * (∑' k : ℕ, ((x / r) ^ 2) ^ (k + 1)) := by
        have hle_term : ∀ k : ℕ,
            ‖arcsinSqCoeff (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)‖ ≤
              1 * (x / r) ^ (2 * n + 2) * ((x / r) ^ 2) ^ (k + 1) := by
          intro k
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (arcsinSqCoeff_pos _), abs_pow,
            abs_of_pos hx0]
          have hc1 : arcsinSqCoeff (k + (n + 1)) ≤ 1 := arcsinSqCoeff_le_one _
          have hnn : 0 ≤ arcsinSqCoeff (k + (n + 1)) := le_of_lt (arcsinSqCoeff_pos _)
          have hr_le : x ^ (2 * (k + (n + 1)) + 2) ≤
              (x / r) ^ (2 * n + 2) * ((x / r) ^ 2) ^ (k + 1) := by
            have hxle : x ≤ x / r := le_div_self (le_of_lt hx0) hr_pos (le_of_lt hr_lt_one)
            have hexp : (2 * n + 2) + 2 * (k + 1) = 2 * (k + (n + 1)) + 2 := by ring
            rw [← pow_mul, ← pow_add, hexp]
            exact pow_le_pow_left₀ (le_of_lt hx0) hxle _
          calc
            arcsinSqCoeff (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)
                ≤ 1 * ((x / r) ^ (2 * n + 2) * ((x / r) ^ 2) ^ (k + 1)) := by gcongr
            _ = 1 * (x / r) ^ (2 * n + 2) * ((x / r) ^ 2) ^ (k + 1) := by ring
        have hbd := norm_tsum_le_tsum_norm (hsum_c.comp_injective (add_left_injective (n + 1))).norm
        rw [Real.norm_eq_abs] at hbd
        calc
          |∑' k : ℕ, arcsinSqCoeff (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)|
              ≤ ∑' k : ℕ, ‖arcsinSqCoeff (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)‖ := hbd
          _ ≤ ∑' k : ℕ, 1 * (x / r) ^ (2 * n + 2) * ((x / r) ^ 2) ^ (k + 1) :=
              (hsum_c.comp_injective (add_left_injective (n + 1))).norm.tsum_le_tsum hle_term
                (hgeom.mul_left _)
          _ = 1 * (x / r) ^ (2 * n + 2) * ∑' k : ℕ, ((x / r) ^ 2) ^ (k + 1) := tsum_mul_left
      have hinv : (1 - (x / r) ^ 2)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      have hgeom_le : ∑' k : ℕ, ((x / r) ^ 2) ^ (k + 1) ≤ 2 * (x / r) ^ 2 := by
        rw [hgeom_val]
        nlinarith
      have hcomb : |a n - arcsinSqCoeff n| * x ^ (2 * n + 2) ≤
          (M + 1) * (x / r) ^ (2 * n + 2) * (2 * (x / r) ^ 2) := by
        have h1' : |a n - arcsinSqCoeff n| * x ^ (2 * n + 2) =
            |(a n - arcsinSqCoeff n) * x ^ (2 * n + 2)| := by
          rw [abs_mul, abs_of_pos (pow_pos hx0 _)]
        rw [h1', htail_eq]
        calc
          |(∑' k : ℕ, arcsinSqCoeff (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)) -
              (∑' k : ℕ, a (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2))|
              ≤ |∑' k : ℕ, arcsinSqCoeff (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)| +
                |∑' k : ℕ, a (k + (n + 1)) * x ^ (2 * (k + (n + 1)) + 2)| := abs_sub _ _
          _ ≤ (M + 1) * (x / r) ^ (2 * n + 2) * (∑' k : ℕ, ((x / r) ^ 2) ^ (k + 1)) := by
              linarith
          _ ≤ (M + 1) * (x / r) ^ (2 * n + 2) * (2 * (x / r) ^ 2) :=
              mul_le_mul_of_nonneg_left hgeom_le (by positivity)
      have hcancel : (M + 1) * (x / r) ^ (2 * n + 2) * (2 * (x / r) ^ 2) =
          (((M + 1) / r ^ (2 * n + 2)) * (2 * (x / r) ^ 2)) * x ^ (2 * n + 2) := by
        rw [div_pow]; ring
      rw [hcancel] at hcomb
      exact le_of_mul_le_mul_right hcomb (pow_pos hx0 _)
    have hzero : |a n - arcsinSqCoeff n| ≤ 0 := by
      by_contra hlt
      push Not at hlt
      set C := (M + 1) / r ^ (2 * n + 2)
      have hC_pos : 0 < C := by positivity
      let ε := min (r / 2) (r * Real.sqrt (|a n - arcsinSqCoeff n| / (4 * C)))
      have hε_pos : 0 < ε := lt_min (half_pos hr_pos)
        (mul_pos hr_pos (Real.sqrt_pos.mpr (by positivity)))
      have hε_le1 : ε ≤ r / 2 := min_le_left _ _
      have hε_le2 : ε ≤ r * Real.sqrt (|a n - arcsinSqCoeff n| / (4 * C)) := min_le_right _ _
      have hbound : |a n - arcsinSqCoeff n| ≤ C * (2 * (ε / r) ^ 2) :=
        hdiff_bound ε hε_pos hε_le1
      have hsq : (ε / r) ^ 2 ≤ |a n - arcsinSqCoeff n| / (4 * C) := by
        have h1 : ε / r ≤ Real.sqrt (|a n - arcsinSqCoeff n| / (4 * C)) := by
          rw [div_le_iff₀ hr_pos]; linarith
        calc
          (ε / r) ^ 2 ≤ Real.sqrt (|a n - arcsinSqCoeff n| / (4 * C)) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (le_of_lt hε_pos) (le_of_lt hr_pos)) h1 2
          _ = |a n - arcsinSqCoeff n| / (4 * C) := Real.sq_sqrt (by positivity)
      have hcontra : C * (2 * (ε / r) ^ 2) ≤ |a n - arcsinSqCoeff n| / 2 := by
        calc
          C * (2 * (ε / r) ^ 2) ≤ C * (2 * (|a n - arcsinSqCoeff n| / (4 * C))) := by gcongr
          _ = |a n - arcsinSqCoeff n| / 2 := by field_simp [ne_of_gt hC_pos]; ring
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- Euler's central-binomial series $\sum_{n=0}^{\infty} \frac{1}{(n+1)^2 \binom{2n+2}{n+1}} =
\frac{\pi^2}{18}$, obtained from `Real.hasSum_arcsin_sq` at $x = 1/2$. -/
theorem hasSum_inv_sq_mul_centralBinom :
    HasSum (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1).centralBinom : ℝ)))
      (Real.pi ^ 2 / 18) := by
  have h := (hasSum_arcsin_sq (x := (1 / 2 : ℝ)) (by norm_num)).mul_left 2
  have hasin : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hasin] at h
  convert h using 1
  · ext n
    rw [arcsinSqCoeff_apply, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
    have hpow : (2 : ℝ) ^ (2 * n + 2) = 2 * (2 : ℝ) ^ (2 * n + 1) := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, pow_succ]; ring
    have hne : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
    rw [hpow]
    field_simp [hne]
  · ring

/-- Endpoint central-binomial series $\sum_{n=0}^{\infty} \frac{4^{n+1}}{(n+1)^2 \binom{2n+2}{n+1}}
= \frac{\pi^2}{2}$, obtained from `Real.hasSum_arcsin_sq` at $x = 1$. -/
theorem hasSum_four_pow_div_sq_mul_centralBinom :
    HasSum (fun n : ℕ ↦ (4 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1).centralBinom : ℝ)))
      (Real.pi ^ 2 / 2) := by
  have h := (hasSum_arcsin_sq (x := (1 : ℝ)) (by norm_num)).mul_left 2
  rw [Real.arcsin_one] at h
  convert h using 1
  · ext n
    rw [arcsinSqCoeff_apply, one_pow, mul_one]
    have hpow : (4 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ (2 * n + 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
        show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
      ring
    rw [hpow]
    ring
  · ring

end Real
