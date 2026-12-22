module

public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Effective Finite-$n$ Bounds and Asymptotic Expansions for Central Binomial Coefficients

This module develops effective finite-$n$ rational sandwich bounds and multi-term asymptotic
expansions for the normalized central binomial sequence
$$c_n := \frac{\binom{2n}{n}}{4^n} \sqrt{\pi n} \qquad (n \in \mathbb{N}),$$
extending the Wallis/Elkies inequalities of `PaperLib.Combinatorics.Enumerative.CentralBinomial`.

Defining the fourth-order rational envelopes
$$L_n := 1 - \frac{1}{4n} + \frac{1}{32 n^2} + \frac{1}{128 n^3} - \frac{1}{16 n^4}, \qquad
  U_n := 1 - \frac{1}{4n} + \frac{1}{32 n^2} + \frac{1}{128 n^3} + \frac{1}{16 n^4},$$
we establish by a one-step monotonicity comparison on $L_n / c_n^2$ and $U_n / c_n^2$ that
$L_n < c_n^2 < U_n$ holds for every $n \ge 1$. Squaring the third-order polynomial approximation
$R_n := 1 - \frac{1}{8n} + \frac{1}{128 n^2} + \frac{5}{1024 n^3}$ and dividing by $c_n + R_n > 3/2$
yields the effective bound $|c_n - R_n| \le \frac{1}{16 n^4}$ for all $n \ge 1$, from which we
derive asymptotic $O$-expansions for $c_n^2$, $c_n$, $\binom{2n}{n} / 4^n$, and
$2(2n+1)\binom{2n}{n} / 4^n = 2 \cdot 4^{-n} (2n+1)! / (n!)^2$.

## Main declarations

- `Nat.centralBinomNorm`, `Nat.centralBinomNorm_def`, `Nat.centralBinomNorm_zero`,
  `Nat.centralBinomNorm_pos`, `Nat.centralBinomNorm_lt_one`,
  `Nat.sqrt_div_lt_centralBinomNorm`, `Nat.tendsto_centralBinomNorm`,
  `Nat.centralBinomNorm_sq_tendsto`, `Nat.centralBinomNorm_sq_succ`:
  normalized central binomial sequence $c_n$, Wallis sandwich, limit $c_n \to 1$, and recurrence.
- `Nat.centralBinomLowerPoly`, `Nat.centralBinomLowerPoly_def`,
  `Nat.centralBinomUpperPoly`, `Nat.centralBinomUpperPoly_def`,
  `Nat.centralBinomLowerPoly_pos`, `Nat.centralBinomUpperPoly_pos`,
  `Nat.centralBinomLowerPoly_lt_centralBinomNorm_sq`,
  `Nat.centralBinomNorm_sq_lt_centralBinomUpperPoly`,
  `Nat.sqrt_centralBinomLowerPoly_lt_centralBinomNorm`,
  `Nat.centralBinomNorm_lt_sqrt_centralBinomUpperPoly`:
  effective finite-$n$ lower and upper bounds $L_n < c_n^2 < U_n$ and square-root envelopes.
- `Nat.abs_centralBinomNorm_sq_sub_le`, `Nat.isBigO_centralBinomNorm_sq_expansion`,
  `Nat.abs_centralBinomNorm_sub_le`, `Nat.isBigO_centralBinomNorm_expansion`,
  `Nat.isBigO_centralBinom_div_four_pow_expansion`:
  effective error bounds and asymptotic expansions to $O(n^{-4})$ and $O(n^{-9/2})$.
- `Nat.two_mul_succ_centralBinom_div_four_pow_eq`,
  `Nat.isBigO_two_mul_succ_centralBinom_asymptotics`:
  factorial identity and four-term asymptotic expansion of $2(2n+1)\binom{2n}{n}/4^n$ to
  $O(n^{-7/2})$.
- `Nat.centralBinomAsymptotics_witnesses`: concrete finite-$n$ sharpness and boundary witnesses.

## References

* Shalosh B. Ekhad, Doron Zeilberger, *Experimenting with Standard Young Tableaux*,
  arXiv:2303.17023 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter
open scoped Nat Topology

namespace Nat

/-! ### Normalized central binomial sequence and Wallis limit -/

/-- The normalized central binomial coefficient
$c_n = \frac{\binom{2n}{n}}{4^n} \sqrt{\pi n}$. -/
noncomputable def centralBinomNorm (n : ℕ) : ℝ :=
  (n.centralBinom : ℝ) / 4 ^ n * Real.sqrt (Real.pi * n)

/-- Definitional expansion of `Nat.centralBinomNorm`. -/
theorem centralBinomNorm_def (n : ℕ) :
    centralBinomNorm n = (n.centralBinom : ℝ) / 4 ^ n * Real.sqrt (Real.pi * n) :=
  rfl

/-- At `n = 0`, `Nat.centralBinomNorm 0 = 0`. -/
@[simp, grind =]
theorem centralBinomNorm_zero : centralBinomNorm 0 = 0 := by
  simp [centralBinomNorm_def]

/-- For every `n ≥ 1`, `Nat.centralBinomNorm n` is strictly positive. -/
theorem centralBinomNorm_pos {n : ℕ} (hn : 1 ≤ n) : 0 < centralBinomNorm n := by
  rw [centralBinomNorm_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hcb_pos : (0 : ℝ) < n.centralBinom := Nat.cast_pos.2 n.centralBinom_pos
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  positivity

/-- Sharp upper bound `Nat.centralBinomNorm n < 1` for every `n ≥ 1`. -/
theorem centralBinomNorm_lt_one {n : ℕ} (hn : 1 ≤ n) : centralBinomNorm n < 1 := by
  rw [centralBinomNorm_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * n) := Real.sqrt_pos.2 (mul_pos Real.pi_pos hn_pos)
  have hup := (lt_div_iff₀ hsqrt_pos).1 (centralBinom_lt_four_pow_div_sqrt_pi_mul hn)
  have h4_pos : (0 : ℝ) < 4 ^ n := by positivity
  rw [div_mul_eq_mul_div, div_lt_one h4_pos]
  exact hup

/-- Sharp lower Wallis bound $\sqrt{n / (n + 1 / 2)} < c_n$ for every `n ≥ 1`. -/
theorem sqrt_div_lt_centralBinomNorm {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((n : ℝ) / (n + 1 / 2)) < centralBinomNorm n := by
  rw [centralBinomNorm_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_pin : 0 < Real.sqrt (Real.pi * n) := Real.sqrt_pos.2 (mul_pos hpi_pos hn_pos)
  have hlow := four_pow_div_sqrt_pi_mul_lt_centralBinom n
  have hratio : Real.sqrt ((n : ℝ) / (n + 1 / 2)) =
      Real.sqrt (Real.pi * n) / Real.sqrt (Real.pi * (n + 1 / 2)) := by
    rw [← Real.sqrt_div (mul_pos hpi_pos hn_pos).le]
    congr 1; field_simp [hpi_pos.ne']
  have hfac : 0 < Real.sqrt (Real.pi * n) / 4 ^ n := _root_.div_pos hsqrt_pin (by positivity)
  have hlt := mul_lt_mul_of_pos_left hlow hfac
  have hlhs : Real.sqrt (Real.pi * n) / 4 ^ n * ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n + 1 / 2))) =
      Real.sqrt (Real.pi * n) / Real.sqrt (Real.pi * (n + 1 / 2)) := by
    field_simp [(by positivity : (4 : ℝ) ^ n ≠ 0)]
  rw [hratio, ← hlhs, show (n.centralBinom : ℝ) / 4 ^ n * Real.sqrt (Real.pi * n) =
    Real.sqrt (Real.pi * n) / 4 ^ n * (n.centralBinom : ℝ) by ring]
  exact hlt

/-- The normalized central binomial sequence satisfies `Nat.centralBinomNorm n → 1`
as `n → ∞`. -/
theorem tendsto_centralBinomNorm :
    Tendsto centralBinomNorm atTop (𝓝 1) := by
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / (n + 1 / 2))) atTop (𝓝 1) := by
    have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (2 * (n : ℝ))) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    rw [add_zero] at hden
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1 / 2)) atTop (𝓝 1) :=
      (inv_one (G := ℝ) ▸ hden.inv₀ one_ne_zero).congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
        field_simp [hn_pos.ne'])
    simpa only [Real.sqrt_one] using hinv.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsqrt_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn; exact (sqrt_div_lt_centralBinomNorm hn).le
  · filter_upwards [eventually_ge_atTop 1] with n hn; exact (centralBinomNorm_lt_one hn).le

/-- The squared normalized central binomial sequence satisfies `centralBinomNorm n ^ 2 → 1`
as `n → ∞`. -/
theorem centralBinomNorm_sq_tendsto :
    Tendsto (fun n : ℕ ↦ centralBinomNorm n ^ 2) atTop (𝓝 1) := by
  simpa only [one_pow] using tendsto_centralBinomNorm.pow 2

/-- One-step quadratic recurrence $4n(n+1) c_{n+1}^2 = (2n+1)^2 c_n^2$ for every
`n ≥ 1`. -/
theorem centralBinomNorm_sq_succ {n : ℕ} (hn : 1 ≤ n) :
    4 * (n : ℝ) * ((n : ℝ) + 1) * centralBinomNorm (n + 1) ^ 2 =
      (2 * (n : ℝ) + 1) ^ 2 * centralBinomNorm n ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcb_succ : ((n + 1).centralBinom : ℝ) =
      (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * (n.centralBinom : ℝ) * 2 := by
    have hreal : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; linarith
  rw [centralBinomNorm_def, centralBinomNorm_def, mul_pow, div_pow, mul_pow, div_pow,
    Real.sq_sqrt (mul_pos hpi_pos hn_pos).le, Real.sq_sqrt (by positivity)]
  push_cast
  have hpow : ((4 : ℝ) ^ (n + 1)) ^ 2 = 16 * ((4 : ℝ) ^ n) ^ 2 := by
    rw [pow_succ 4 n, mul_pow]; ring
  rw [hpow, hcb_succ]
  field_simp [(by positivity : (4 : ℝ) ^ n ≠ 0), (by positivity : (n : ℝ) + 1 ≠ 0)]; ring

/-! ### Effective finite-$n$ polynomial bounds on $c_n^2$ and $c_n$ -/

/-- Fourth-order lower rational envelope for $c_n^2$:
$L_n = 1 - \frac{1}{4n} + \frac{1}{32 n^2} + \frac{1}{128 n^3} - \frac{1}{16 n^4}$. -/
noncomputable def centralBinomLowerPoly (n : ℕ) : ℝ :=
  1 - 1 / (4 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 2) +
    1 / (128 * (n : ℝ) ^ 3) - 1 / (16 * (n : ℝ) ^ 4)

/-- Definitional expansion of `Nat.centralBinomLowerPoly`. -/
theorem centralBinomLowerPoly_def (n : ℕ) :
    centralBinomLowerPoly n =
      1 - 1 / (4 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 2) +
        1 / (128 * (n : ℝ) ^ 3) - 1 / (16 * (n : ℝ) ^ 4) :=
  rfl

/-- Fourth-order upper rational envelope for $c_n^2$:
$U_n = 1 - \frac{1}{4n} + \frac{1}{32 n^2} + \frac{1}{128 n^3} + \frac{1}{16 n^4}$. -/
noncomputable def centralBinomUpperPoly (n : ℕ) : ℝ :=
  1 - 1 / (4 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 2) +
    1 / (128 * (n : ℝ) ^ 3) + 1 / (16 * (n : ℝ) ^ 4)

/-- Definitional expansion of `Nat.centralBinomUpperPoly`. -/
theorem centralBinomUpperPoly_def (n : ℕ) :
    centralBinomUpperPoly n =
      1 - 1 / (4 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 2) +
        1 / (128 * (n : ℝ) ^ 3) + 1 / (16 * (n : ℝ) ^ 4) :=
  rfl

private lemma nine_sixteenths_lt_lowerPoly {n : ℕ} (hn : 1 ≤ n) :
    (9 / 16 : ℝ) < centralBinomLowerPoly n := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h1 : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h2 : 1 / (16 * (n : ℝ) ^ 4) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ zero_le_one hn1 4]
  have h3 : 0 < 1 / (32 * (n : ℝ) ^ 2) := by positivity
  have h4 : 0 < 1 / (128 * (n : ℝ) ^ 3) := by positivity
  rw [centralBinomLowerPoly_def]; linarith

/-- For every `n ≥ 1`, `Nat.centralBinomLowerPoly n > 9 / 16 > 0`. -/
theorem centralBinomLowerPoly_pos {n : ℕ} (hn : 1 ≤ n) : 0 < centralBinomLowerPoly n :=
  lt_trans (by norm_num) (nine_sixteenths_lt_lowerPoly hn)

/-- For every `n ≥ 1`, `Nat.centralBinomUpperPoly n > 0`. -/
theorem centralBinomUpperPoly_pos {n : ℕ} (hn : 1 ≤ n) : 0 < centralBinomUpperPoly n := by
  have hdiff : centralBinomUpperPoly n - centralBinomLowerPoly n = 1 / (8 * (n : ℝ) ^ 4) := by
    rw [centralBinomUpperPoly_def, centralBinomLowerPoly_def]; ring
  linarith [centralBinomLowerPoly_pos hn, show (0 : ℝ) ≤ 1 / (8 * (n : ℝ) ^ 4) by positivity]

private lemma lowerPoly_step_pos {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n : ℝ) + 1) ^ 2 * centralBinomLowerPoly n <
      4 * (n : ℝ) * ((n : ℝ) + 1) * centralBinomLowerPoly (n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hid : 4 * (n : ℝ) * ((n : ℝ) + 1) * centralBinomLowerPoly (n + 1) -
      (2 * (n : ℝ) + 1) ^ 2 * centralBinomLowerPoly n =
      (123 * (n : ℝ) ^ 4 + 185 * (n : ℝ) ^ 3 + 141 * (n : ℝ) ^ 2 + 55 * (n : ℝ) + 8) /
        (128 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 3) := by
    rw [centralBinomLowerPoly_def, centralBinomLowerPoly_def]; push_cast
    field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  rw [← sub_pos, hid]
  exact _root_.div_pos (by positivity :
    (0 : ℝ) < 123 * (n : ℝ) ^ 4 + 185 * (n : ℝ) ^ 3 + 141 * (n : ℝ) ^ 2 + 55 * (n : ℝ) + 8)
    (by positivity)

private lemma upperPoly_step_neg {n : ℕ} (hn : 1 ≤ n) :
    4 * (n : ℝ) * ((n : ℝ) + 1) * centralBinomUpperPoly (n + 1) <
      (2 * (n : ℝ) + 1) ^ 2 * centralBinomUpperPoly n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hid : (2 * (n : ℝ) + 1) ^ 2 * centralBinomUpperPoly n -
      4 * (n : ℝ) * ((n : ℝ) + 1) * centralBinomUpperPoly (n + 1) =
      (133 * (n : ℝ) ^ 4 + 215 * (n : ℝ) ^ 3 + 163 * (n : ℝ) ^ 2 + 57 * (n : ℝ) + 8) /
        (128 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 3) := by
    rw [centralBinomUpperPoly_def, centralBinomUpperPoly_def]; push_cast
    field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  rw [← sub_pos, hid]
  exact _root_.div_pos (by positivity :
    (0 : ℝ) < 133 * (n : ℝ) ^ 4 + 215 * (n : ℝ) ^ 3 + 163 * (n : ℝ) ^ 2 + 57 * (n : ℝ) + 8)
    (by positivity)

private lemma ratio_step_lt {a b : ℕ → ℝ} {k : ℕ}
    (hc1 : 0 < centralBinomNorm (k + 1) ^ 2) (hc2 : 0 < centralBinomNorm (k + 2) ^ 2)
    (hstep : (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * a (k + 1) <
      4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) * b (k + 2)) :
    a (k + 1) / centralBinomNorm (k + 1) ^ 2 < b (k + 2) / centralBinomNorm (k + 2) ^ 2 := by
  have hrec := centralBinomNorm_sq_succ (Nat.succ_le_succ (Nat.zero_le k))
  have h1 : (0 : ℝ) < 4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by positivity
  rw [div_lt_div_iff₀ hc1 hc2]
  have hmul := mul_lt_mul_of_pos_right hstep (mul_pos hc1 hc2)
  have hlhs : 4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) * centralBinomNorm (k + 2) ^ 2 *
      (a (k + 1) * centralBinomNorm (k + 2) ^ 2) =
      (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * a (k + 1) *
        (centralBinomNorm (k + 1) ^ 2 * centralBinomNorm (k + 2) ^ 2) := by
    rw [show (k + 1 : ℕ) + 1 = k + 2 from rfl] at hrec
    linear_combination (a (k + 1) * centralBinomNorm (k + 2) ^ 2) * hrec
  have hrhs : 4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) * centralBinomNorm (k + 2) ^ 2 *
      (b (k + 2) * centralBinomNorm (k + 1) ^ 2) =
      4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) * b (k + 2) *
        (centralBinomNorm (k + 1) ^ 2 * centralBinomNorm (k + 2) ^ 2) := by ring
  exact lt_of_mul_lt_mul_left (by linarith) (mul_pos h1 hc2).le

private lemma tendsto_inv_nat_mul (c : ℝ) (hc : 0 < c) (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ 1 / (c * (n : ℝ) ^ p)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (((tendsto_pow_atTop (by omega : p ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)

private lemma tendsto_poly_core (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (4 * (n : ℝ) ^ 1) + 1 / (32 * (n : ℝ) ^ 2) +
      1 / (128 * (n : ℝ) ^ 3) + s * (1 / (16 * (n : ℝ) ^ 4))) atTop (𝓝 1) := by
  have hlim :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (4 * (n : ℝ) ^ 1) + 1 / (32 * (n : ℝ) ^ 2) +
        1 / (128 * (n : ℝ) ^ 3) + s * (1 / (16 * (n : ℝ) ^ 4)))
        atTop (𝓝 (1 - 0 + 0 + 0 + s * 0)) :=
    (((tendsto_const_nhds.sub (tendsto_inv_nat_mul 4 (by norm_num) 1 le_rfl)).add
      (tendsto_inv_nat_mul 32 (by norm_num) 2 (by decide))).add
      (tendsto_inv_nat_mul 128 (by norm_num) 3 (by decide))).add
      (tendsto_const_nhds.mul (tendsto_inv_nat_mul 16 (by norm_num) 4 (by decide)))
  simpa only [sub_zero, add_zero, mul_zero] using hlim

/-- Sharp fourth-order lower bound $L_n < c_n^2$ for every `n ≥ 1`. -/
theorem centralBinomLowerPoly_lt_centralBinomNorm_sq {n : ℕ} (hn : 1 ≤ n) :
    centralBinomLowerPoly n < centralBinomNorm n ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmono :
      StrictMono (fun j : ℕ ↦ centralBinomLowerPoly (j + 1) / centralBinomNorm (j + 1) ^ 2) :=
    strictMono_nat_of_lt_succ fun j ↦ ratio_step_lt
      (pow_pos (centralBinomNorm_pos (Nat.succ_le_succ (Nat.zero_le j))) 2)
      (pow_pos (centralBinomNorm_pos (Nat.succ_le_succ (Nat.zero_le (j + 1)))) 2)
      (lowerPoly_step_pos (Nat.succ_le_succ (Nat.zero_le j)))
  have hL_lim : Tendsto centralBinomLowerPoly atTop (𝓝 1) :=
    (tendsto_poly_core (-1)).congr fun j ↦ by
      rw [centralBinomLowerPoly_def, pow_one]; ring
  have hlim : Tendsto (fun j : ℕ ↦ centralBinomLowerPoly (j + 1) / centralBinomNorm (j + 1) ^ 2)
      atTop (𝓝 1) := by
    have hdiv := (hL_lim.comp (tendsto_add_atTop_nat 1)).div
      (centralBinomNorm_sq_tendsto.comp (tendsto_add_atTop_nat 1)) one_ne_zero
    rw [div_one] at hdiv; exact hdiv.congr fun _ ↦ rfl
  have hle : centralBinomLowerPoly (k + 2) / centralBinomNorm (k + 2) ^ 2 ≤ 1 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with j hj; exact hmono.monotone hj
  exact (div_lt_one (pow_pos (centralBinomNorm_pos hn) 2)).1
    ((hmono (Nat.lt_succ_self k)).trans_le hle)

/-- Sharp fourth-order upper bound $c_n^2 < U_n$ for every `n ≥ 1`. -/
theorem centralBinomNorm_sq_lt_centralBinomUpperPoly {n : ℕ} (hn : 1 ≤ n) :
    centralBinomNorm n ^ 2 < centralBinomUpperPoly n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hanti :
      StrictAnti (fun j : ℕ ↦ centralBinomUpperPoly (j + 1) / centralBinomNorm (j + 1) ^ 2) := by
    refine strictAnti_nat_of_succ_lt fun j ↦ ?_
    have hk1 := Nat.succ_le_succ (Nat.zero_le j)
    have hk2 := Nat.succ_le_succ (Nat.zero_le (j + 1))
    have hc1 : 0 < centralBinomNorm (j + 1) ^ 2 := pow_pos (centralBinomNorm_pos hk1) 2
    have hc2 : 0 < centralBinomNorm (j + 2) ^ 2 := pow_pos (centralBinomNorm_pos hk2) 2
    have hrec := centralBinomNorm_sq_succ hk1
    have hstep := upperPoly_step_neg hk1
    have h1 : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) := by positivity
    rw [div_lt_div_iff₀ hc2 hc1]
    have hmul := mul_lt_mul_of_pos_right hstep (mul_pos hc1 hc2)
    have hrhs : 4 * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) * centralBinomNorm (j + 2) ^ 2 *
        (centralBinomUpperPoly (j + 1) * centralBinomNorm (j + 2) ^ 2) =
        (2 * ((j + 1 : ℕ) : ℝ) + 1) ^ 2 * centralBinomUpperPoly (j + 1) *
          (centralBinomNorm (j + 1) ^ 2 * centralBinomNorm (j + 2) ^ 2) := by
      rw [show (j + 1 : ℕ) + 1 = j + 2 from rfl] at hrec
      linear_combination (centralBinomUpperPoly (j + 1) * centralBinomNorm (j + 2) ^ 2) * hrec
    have hlhs : 4 * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) * centralBinomNorm (j + 2) ^ 2 *
        (centralBinomUpperPoly (j + 2) * centralBinomNorm (j + 1) ^ 2) =
        4 * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) * centralBinomUpperPoly (j + 2) *
          (centralBinomNorm (j + 1) ^ 2 * centralBinomNorm (j + 2) ^ 2) := by ring
    exact lt_of_mul_lt_mul_left (by linarith) (mul_pos h1 hc2).le
  have hU_lim : Tendsto centralBinomUpperPoly atTop (𝓝 1) :=
    (tendsto_poly_core 1).congr fun j ↦ by
      rw [centralBinomUpperPoly_def, pow_one]; ring
  have hlim : Tendsto (fun j : ℕ ↦ centralBinomUpperPoly (j + 1) / centralBinomNorm (j + 1) ^ 2)
      atTop (𝓝 1) := by
    have hdiv := (hU_lim.comp (tendsto_add_atTop_nat 1)).div
      (centralBinomNorm_sq_tendsto.comp (tendsto_add_atTop_nat 1)) one_ne_zero
    rw [div_one] at hdiv; exact hdiv.congr fun _ ↦ rfl
  have hle : 1 ≤ centralBinomUpperPoly (k + 2) / centralBinomNorm (k + 2) ^ 2 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with j hj; exact hanti.antitone hj
  exact (one_lt_div (pow_pos (centralBinomNorm_pos hn) 2)).1
    (hle.trans_lt (hanti (Nat.lt_succ_self k)))

/-- Sharp fourth-order square-root lower bound $\sqrt{L_n} < c_n$ for every `n ≥ 1`. -/
theorem sqrt_centralBinomLowerPoly_lt_centralBinomNorm {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (centralBinomLowerPoly n) < centralBinomNorm n := by
  simpa only [Real.sqrt_sq (centralBinomNorm_pos hn).le] using
    Real.sqrt_lt_sqrt (centralBinomLowerPoly_pos hn).le
      (centralBinomLowerPoly_lt_centralBinomNorm_sq hn)

/-- Sharp fourth-order square-root upper bound $c_n < \sqrt{U_n}$ for every `n ≥ 1`. -/
theorem centralBinomNorm_lt_sqrt_centralBinomUpperPoly {n : ℕ} (hn : 1 ≤ n) :
    centralBinomNorm n < Real.sqrt (centralBinomUpperPoly n) := by
  simpa only [Real.sqrt_sq (centralBinomNorm_pos hn).le] using
    Real.sqrt_lt_sqrt (sq_nonneg _) (centralBinomNorm_sq_lt_centralBinomUpperPoly hn)

/-! ### Effective error bounds and multi-term asymptotic expansions -/

/-- Effective fourth-order error bound for $c_n^2$: for every `n ≥ 1`,
$|c_n^2 - (1 - \frac{1}{4n} + \frac{1}{32 n^2} + \frac{1}{128 n^3})| \le \frac{1}{16 n^4}$. -/
theorem abs_centralBinomNorm_sq_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |centralBinomNorm n ^ 2 -
        (1 - 1 / (4 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 2) + 1 / (128 * (n : ℝ) ^ 3))| ≤
      1 / (16 * (n : ℝ) ^ 4) := by
  have hL := centralBinomLowerPoly_lt_centralBinomNorm_sq hn
  have hU := centralBinomNorm_sq_lt_centralBinomUpperPoly hn
  rw [centralBinomLowerPoly_def] at hL; rw [centralBinomUpperPoly_def] at hU
  rw [abs_le]; constructor <;> linarith

private lemma rpow_neg_four (n : ℕ) (hn : (0 : ℝ) < n) :
    (n : ℝ) ^ (-4 : ℝ) = ((n : ℝ) ^ 4)⁻¹ := by
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le, Real.rpow_natCast]

/-- Asymptotic expansion of $c_n^2$ to $O(n^{-4})$ as $n \to \infty$. -/
theorem isBigO_centralBinomNorm_sq_expansion :
    (fun n : ℕ ↦ centralBinomNorm n ^ 2 -
        (1 - 1 / (4 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 2) + 1 / (128 * (n : ℝ) ^ 3)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℝ)) := by
  refine IsBigO.of_bound (1 / 16) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    rpow_neg_four n hn_pos]
  calc
    |centralBinomNorm n ^ 2 -
        (1 - 1 / (4 * (n : ℝ)) + 1 / (32 * (n : ℝ) ^ 2) + 1 / (128 * (n : ℝ) ^ 3))|
      ≤ 1 / (16 * (n : ℝ) ^ 4) := abs_centralBinomNorm_sq_sub_le hn
    _ = 1 / 16 * ((n : ℝ) ^ 4)⁻¹ := by ring

private noncomputable def centralBinomApprox (n : ℕ) : ℝ :=
  1 - 1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3)

/-- Effective fourth-order error bound for $c_n$: for every `n ≥ 1`,
$|c_n - (1 - \frac{1}{8n} + \frac{1}{128 n^2} + \frac{5}{1024 n^3})| \le \frac{1}{16 n^4}$. -/
theorem abs_centralBinomNorm_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |centralBinomNorm n -
        (1 - 1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3))| ≤
      1 / (16 * (n : ℝ) ^ 4) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hL := centralBinomLowerPoly_lt_centralBinomNorm_sq hn
  have hU := centralBinomNorm_sq_lt_centralBinomUpperPoly hn
  have hsub_low : centralBinomApprox n ^ 2 - centralBinomLowerPoly n =
      (64320 * (n : ℝ) ^ 2 + 80 * (n : ℝ) + 25) / (1048576 * (n : ℝ) ^ 6) := by
    rw [centralBinomApprox, centralBinomLowerPoly_def]; field_simp [hn_pos.ne']; ring
  have hsub_up : centralBinomUpperPoly n - centralBinomApprox n ^ 2 =
      (66752 * (n : ℝ) ^ 2 - 80 * (n : ℝ) - 25) / (1048576 * (n : ℝ) ^ 6) := by
    rw [centralBinomApprox, centralBinomUpperPoly_def]; field_simp [hn_pos.ne']; ring
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1_le_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hlow_b : centralBinomApprox n ^ 2 - centralBinomLowerPoly n ≤ 1 / (15 * (n : ℝ) ^ 4) := by
    rw [hsub_low, div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : (64320 * (n : ℝ) ^ 2 + 80 * (n : ℝ) + 25) * 15 ≤ 1048576 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hup_b : centralBinomUpperPoly n - centralBinomApprox n ^ 2 ≤ 1 / (15 * (n : ℝ) ^ 4) := by
    rw [hsub_up, div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : (66752 * (n : ℝ) ^ 2 - 80 * (n : ℝ) - 25) * 15 ≤ 1048576 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsq_bound : |centralBinomNorm n ^ 2 - centralBinomApprox n ^ 2| ≤ 1 / (15 * (n : ℝ) ^ 4) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hR_ge : 7 / 8 ≤ centralBinomApprox n := by
    have h18 : 1 / (8 * (n : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h2 : 0 ≤ 1 / (128 * (n : ℝ) ^ 2) := by positivity
    have h3 : 0 ≤ 5 / (1024 * (n : ℝ) ^ 3) := by positivity
    rw [centralBinomApprox]; linarith
  have hc_gt : (3 / 4 : ℝ) < centralBinomNorm n := by
    have hsq : (3 / 4 : ℝ) ^ 2 < centralBinomNorm n ^ 2 := by
      linarith [nine_sixteenths_lt_lowerPoly hn]
    exact lt_of_pow_lt_pow_left₀ 2 (centralBinomNorm_pos hn).le hsq
  have hsum_gt : (3 / 2 : ℝ) < centralBinomNorm n + centralBinomApprox n := by linarith
  have hdiv :
      |centralBinomNorm n - centralBinomApprox n| * (centralBinomNorm n + centralBinomApprox n) =
        |centralBinomNorm n ^ 2 - centralBinomApprox n ^ 2| := by
    rw [show centralBinomNorm n ^ 2 - centralBinomApprox n ^ 2 =
      (centralBinomNorm n - centralBinomApprox n) *
        (centralBinomNorm n + centralBinomApprox n) by ring,
      abs_mul, abs_of_pos (by linarith : 0 < centralBinomNorm n + centralBinomApprox n)]
  have hle_sum :
      |centralBinomNorm n - centralBinomApprox n| * (3 / 2 : ℝ) ≤ 1 / (15 * (n : ℝ) ^ 4) := by
    calc |centralBinomNorm n - centralBinomApprox n| * (3 / 2 : ℝ)
      _ ≤ |centralBinomNorm n - centralBinomApprox n| *
          (centralBinomNorm n + centralBinomApprox n) :=
          mul_le_mul_of_nonneg_left hsum_gt.le (abs_nonneg _)
      _ = |centralBinomNorm n ^ 2 - centralBinomApprox n ^ 2| := hdiv
      _ ≤ 1 / (15 * (n : ℝ) ^ 4) := hsq_bound
  have hnum : (1 / (15 * (n : ℝ) ^ 4)) / (3 / 2) ≤ 1 / (16 * (n : ℝ) ^ 4) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  change |centralBinomNorm n - centralBinomApprox n| ≤ 1 / (16 * (n : ℝ) ^ 4)
  exact le_trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)).2 hle_sum) hnum

/-- Asymptotic expansion of $c_n$ to $O(n^{-4})$ as $n \to \infty$. -/
theorem isBigO_centralBinomNorm_expansion :
    (fun n : ℕ ↦ centralBinomNorm n -
        (1 - 1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℝ)) := by
  refine IsBigO.of_bound (1 / 16) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    rpow_neg_four n hn_pos]
  calc |centralBinomNorm n -
        (1 - 1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3))|
    _ ≤ 1 / (16 * (n : ℝ) ^ 4) := abs_centralBinomNorm_sub_le hn
    _ = 1 / 16 * ((n : ℝ) ^ 4)⁻¹ := by ring

/-- Asymptotic expansion of the normalized central binomial coefficient $\binom{2n}{n} / 4^n$:
$$\frac{\binom{2n}{n}}{4^n} = \frac{1}{\sqrt{\pi n}} \left(1 - \frac{1}{8n} + \frac{1}{128 n^2}
  + \frac{5}{1024 n^3}\right) + O(n^{-9/2}).$$ -/
theorem isBigO_centralBinom_div_four_pow_expansion :
    (fun n : ℕ ↦ (n.centralBinom : ℝ) / 4 ^ n -
        (1 / Real.sqrt (Real.pi * n)) *
          (1 - 1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-9 / 2 : ℝ)) := by
  refine IsBigO.of_bound (1 / (16 * Real.sqrt Real.pi)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_pin : 0 < Real.sqrt (Real.pi * n) := Real.sqrt_pos.2 (mul_pos hpi_pos hn_pos)
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi_pos
  have hsqrt_n : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hdiff : (n.centralBinom : ℝ) / 4 ^ n -
      (1 / Real.sqrt (Real.pi * n)) * centralBinomApprox n =
      (centralBinomNorm n - centralBinomApprox n) / Real.sqrt (Real.pi * n) := by
    rw [centralBinomNorm_def]; field_simp [hsqrt_pin.ne']
  have hrpow : (n : ℝ) ^ (-9 / 2 : ℝ) = ((n : ℝ) ^ 4 * Real.sqrt n)⁻¹ := by
    rw [show (-9 / 2 : ℝ) = (-4 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hn_pos,
      rpow_neg_four n hn_pos, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow, mul_inv]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), hrpow]
  change |(n.centralBinom : ℝ) / 4 ^ n -
      (1 / Real.sqrt (Real.pi * n)) * centralBinomApprox n| ≤
    1 / (16 * Real.sqrt Real.pi) * ((n : ℝ) ^ 4 * Real.sqrt n)⁻¹
  rw [hdiff, abs_div, abs_of_pos hsqrt_pin, Real.sqrt_mul hpi_pos.le]
  calc |centralBinomNorm n - centralBinomApprox n| / (Real.sqrt Real.pi * Real.sqrt n)
    _ ≤ (1 / (16 * (n : ℝ) ^ 4)) / (Real.sqrt Real.pi * Real.sqrt n) :=
        div_le_div_of_nonneg_right (abs_centralBinomNorm_sub_le hn)
          (mul_pos hsqrt_pi hsqrt_n).le
    _ = 1 / (16 * Real.sqrt Real.pi) * ((n : ℝ) ^ 4 * Real.sqrt n)⁻¹ := by
        field_simp [hsqrt_pi.ne', hsqrt_n.ne', hn_pos.ne']

/-- Exact factorial identity linking $2(2n+1)\binom{2n}{n}/4^n$ and
$2 \cdot 4^{-n} (2n+1)!/(n!)^2$. -/
theorem two_mul_succ_centralBinom_div_four_pow_eq (n : ℕ) :
    2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) / 4 ^ n =
      2 * (4 : ℝ) ^ (-(n : ℤ)) * (((2 * n + 1)! : ℝ) / (n ! : ℝ) ^ 2) := by
  have hfac_nat : n.centralBinom * n ! * n ! = (2 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n zero_lt_two)
    rwa [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hfac_succ :
      ((2 * n + 1)! : ℝ) = (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) * (n ! : ℝ) ^ 2 := by
    have h3 : ((2 * n + 1)! : ℝ) =
        (2 * (n : ℝ) + 1) * ((n.centralBinom : ℝ) * (n ! : ℝ) * (n ! : ℝ)) := by
      exact_mod_cast (by rw [Nat.factorial_succ (2 * n), hfac_nat] :
        (2 * n + 1)! = (2 * n + 1) * (n.centralBinom * n ! * n !))
    linarith [show (2 * (n : ℝ) + 1) * ((n.centralBinom : ℝ) * (n ! : ℝ) * (n ! : ℝ)) =
      (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) * (n ! : ℝ) ^ 2 by ring]
  have h4z : (4 : ℝ) ^ (-(n : ℤ)) = (4 ^ n : ℝ)⁻¹ := zpow_neg (4 : ℝ) n ▸ by norm_cast
  rw [hfac_succ, h4z]
  field_simp [Nat.cast_ne_zero.2 n.factorial_ne_zero, (by positivity : (4 : ℝ) ^ n ≠ 0)]

private lemma rpow_half_sub_nat {n : ℕ} (hn : (0 : ℝ) < n) (k : ℕ) :
    (n : ℝ) ^ ((1 / 2 : ℝ) - (k : ℝ)) = Real.sqrt n / (n : ℝ) ^ k := by
  rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_neg hn.le, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Four-term asymptotic expansion for
$2(2n+1)\binom{2n}{n}/4^n = 2 \cdot 4^{-n} (2n+1)!/(n!)^2$:
$$2(2n+1)\frac{\binom{2n}{n}}{4^n} =
  \frac{4}{\sqrt{\pi}} n^{1/2} + \frac{3}{2\sqrt{\pi}} n^{-1/2}
  - \frac{7}{32\sqrt{\pi}} n^{-3/2} + \frac{9}{256\sqrt{\pi}} n^{-5/2} + O(n^{-7/2}).$$ -/
theorem isBigO_two_mul_succ_centralBinom_asymptotics :
    (fun n : ℕ ↦ 2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) / 4 ^ n -
        (4 / Real.sqrt Real.pi * (n : ℝ) ^ (1 / 2 : ℝ) +
          3 / (2 * Real.sqrt Real.pi) * (n : ℝ) ^ (-1 / 2 : ℝ) -
          7 / (32 * Real.sqrt Real.pi) * (n : ℝ) ^ (-3 / 2 : ℝ) +
          9 / (256 * Real.sqrt Real.pi) * (n : ℝ) ^ (-5 / 2 : ℝ)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-7 / 2 : ℝ)) := by
  refine IsBigO.of_bound (1 / (2 * Real.sqrt Real.pi)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi_pos
  have hsqrt_n : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hp12 : (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt n := (Real.sqrt_eq_rpow n).symm
  have hpm12 : (n : ℝ) ^ (-1 / 2 : ℝ) = Real.sqrt n / (n : ℝ) := by
    rw [show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - ((1 : ℕ) : ℝ) by norm_num,
      rpow_half_sub_nat hn_pos 1, pow_one]
  have hpm32 : (n : ℝ) ^ (-3 / 2 : ℝ) = Real.sqrt n / (n : ℝ) ^ 2 := by
    rw [show (-3 / 2 : ℝ) = (1 / 2 : ℝ) - ((2 : ℕ) : ℝ) by norm_num, rpow_half_sub_nat hn_pos 2]
  have hpm52 : (n : ℝ) ^ (-5 / 2 : ℝ) = Real.sqrt n / (n : ℝ) ^ 3 := by
    rw [show (-5 / 2 : ℝ) = (1 / 2 : ℝ) - ((3 : ℕ) : ℝ) by norm_num, rpow_half_sub_nat hn_pos 3]
  have hpm72 : (n : ℝ) ^ (-7 / 2 : ℝ) = Real.sqrt n / (n : ℝ) ^ 4 := by
    rw [show (-7 / 2 : ℝ) = (1 / 2 : ℝ) - ((4 : ℕ) : ℝ) by norm_num, rpow_half_sub_nat hn_pos 4]
  have hcb_eq : 2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) / 4 ^ n =
      (2 * Real.sqrt n / Real.sqrt Real.pi) * ((2 + 1 / (n : ℝ)) * centralBinomNorm n) := by
    rw [centralBinomNorm_def, Real.sqrt_mul hpi_pos.le]
    field_simp [hsqrt_pi.ne', hsqrt_n.ne', hn_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]; ring
  have hmain_eq :
      4 / Real.sqrt Real.pi * (n : ℝ) ^ (1 / 2 : ℝ) +
        3 / (2 * Real.sqrt Real.pi) * (n : ℝ) ^ (-1 / 2 : ℝ) -
        7 / (32 * Real.sqrt Real.pi) * (n : ℝ) ^ (-3 / 2 : ℝ) +
        9 / (256 * Real.sqrt Real.pi) * (n : ℝ) ^ (-5 / 2 : ℝ) =
        (2 * Real.sqrt n / Real.sqrt Real.pi) *
          (2 + 3 / (4 * (n : ℝ)) - 7 / (64 * (n : ℝ) ^ 2) + 9 / (512 * (n : ℝ) ^ 3)) := by
    rw [hp12, hpm12, hpm32, hpm52]; field_simp [hsqrt_pi.ne', hn_pos.ne']; ring
  have hid :
      (2 + 1 / (n : ℝ)) * centralBinomNorm n -
        (2 + 3 / (4 * (n : ℝ)) - 7 / (64 * (n : ℝ) ^ 2) + 9 / (512 * (n : ℝ) ^ 3)) =
        (2 + 1 / (n : ℝ)) * (centralBinomNorm n - centralBinomApprox n) +
          5 / (1024 * (n : ℝ) ^ 4) := by
    rw [centralBinomApprox]; field_simp [hn_pos.ne']; ring
  have hcore : |(2 + 1 / (n : ℝ)) * (centralBinomNorm n - centralBinomApprox n) +
      5 / (1024 * (n : ℝ) ^ 4)| ≤ 1 / (4 * (n : ℝ) ^ 4) := by
    have h2n_le : 2 + 1 / (n : ℝ) ≤ 3 := by
      have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 (Nat.one_le_cast.2 hn)
      linarith
    have h2 : |(2 + 1 / (n : ℝ)) * (centralBinomNorm n - centralBinomApprox n)| ≤
        3 * (1 / (16 * (n : ℝ) ^ 4)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 + 1 / (n : ℝ))]
      exact mul_le_mul h2n_le (abs_centralBinomNorm_sub_le hn) (abs_nonneg _) (by norm_num)
    have h3 : |5 / (1024 * (n : ℝ) ^ 4)| = 5 / (1024 * (n : ℝ) ^ 4) := abs_of_pos (by positivity)
    have h4 : 3 * (1 / (16 * (n : ℝ) ^ 4)) + 5 / (1024 * (n : ℝ) ^ 4) ≤
        1 / (4 * (n : ℝ) ^ 4) := by
      have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
      calc 3 * (1 / (16 * (n : ℝ) ^ 4)) + 5 / (1024 * (n : ℝ) ^ 4)
        _ = (197 / 1024) / (n : ℝ) ^ 4 := by ring
        _ ≤ (1 / 4) / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right (by norm_num) hn4.le
        _ = 1 / (4 * (n : ℝ) ^ 4) := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hfac_pos : 0 < 2 * Real.sqrt n / Real.sqrt Real.pi :=
    _root_.div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hsqrt_n) hsqrt_pi
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), hcb_eq, hmain_eq,
    ← mul_sub, hid, abs_mul, abs_of_pos hfac_pos, hpm72]
  calc 2 * Real.sqrt n / Real.sqrt Real.pi *
        |(2 + 1 / (n : ℝ)) * (centralBinomNorm n - centralBinomApprox n) +
          5 / (1024 * (n : ℝ) ^ 4)|
    _ ≤ 2 * Real.sqrt n / Real.sqrt Real.pi * (1 / (4 * (n : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left hcore hfac_pos.le
    _ = 1 / (2 * Real.sqrt Real.pi) * (Real.sqrt n / (n : ℝ) ^ 4) := by
        field_simp [hsqrt_pi.ne', hn_pos.ne']; ring

/-! ### Concrete small-$n$ sharpness and boundary witnesses -/

/-- Concrete finite-$n$ witnesses showing the fourth-order bounds at $n = 1, 2$ and the
failure of the $n \ge 1$ lower bound at $n = 0$. -/
theorem centralBinomAsymptotics_witnesses :
    ((93 / 128 : ℝ) < centralBinomNorm 1 ^ 2 ∧ centralBinomNorm 1 ^ 2 < 109 / 128) ∧
      ((901 / 1024 : ℝ) < centralBinomNorm 2 ^ 2 ∧ centralBinomNorm 2 ^ 2 < 909 / 1024) ∧
      centralBinomLowerPoly 0 = 1 ∧
      centralBinomNorm 0 ^ 2 < centralBinomLowerPoly 0 := by
  have hL1 : centralBinomLowerPoly 1 = 93 / 128 := by rw [centralBinomLowerPoly_def]; norm_num
  have hU1 : centralBinomUpperPoly 1 = 109 / 128 := by rw [centralBinomUpperPoly_def]; norm_num
  have hL2 : centralBinomLowerPoly 2 = 901 / 1024 := by rw [centralBinomLowerPoly_def]; norm_num
  have hU2 : centralBinomUpperPoly 2 = 909 / 1024 := by rw [centralBinomUpperPoly_def]; norm_num
  have hL0 : centralBinomLowerPoly 0 = 1 := by rw [centralBinomLowerPoly_def]; norm_num
  refine ⟨⟨hL1 ▸ centralBinomLowerPoly_lt_centralBinomNorm_sq le_rfl,
      hU1 ▸ centralBinomNorm_sq_lt_centralBinomUpperPoly le_rfl⟩,
    ⟨hL2 ▸ centralBinomLowerPoly_lt_centralBinomNorm_sq (by decide),
      hU2 ▸ centralBinomNorm_sq_lt_centralBinomUpperPoly (by decide)⟩,
    hL0, ?_⟩
  rw [hL0, centralBinomNorm_zero]; norm_num

end Nat
