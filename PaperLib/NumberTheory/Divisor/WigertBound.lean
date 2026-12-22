module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.NatDivisors

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Multiplicative and Wigert Upper Bounds on the Divisor Function

This module establishes explicit, fully effective upper bounds on the natural-number divisor-count
function `n.divisors.card` (`τ(n)`):

1. For every `ε > 0` and every `n : ℕ`, `(n.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * n ^ ε`
   with explicit constant `divisorRpowBoundConst ε = ((2 ^ ε) / (2 ^ ε - 1)) ^ (⌊2 ^ (1 / ε)⌋₊ + 1)`
   via prime-power multiplicativity and Bernoulli's inequality.
2. Optimizing `ε = (3 / 4) / log (log x)` yields an effective Wigert-type sub-polynomial bound
   `(x.divisors.card : ℝ) ≤ exp ((4 / 5) * log x / log (log x))` for all `x ≥ wigertThreshold`
   (`⌈exp (exp 400)⌉₊`), together with the global all-`x ≥ 3` bound with constant `400`, proved
   under standard Lean axioms.

## Main definitions

* `PaperLib.Nat.divisorRpowBoundConst`: explicit multiplicative constant
  `((2 ^ ε) / (2 ^ ε - 1)) ^ (⌊2 ^ (1 / ε)⌋₊ + 1)` for the `O_ε(n ^ ε)` divisor bound.
* `PaperLib.Nat.wigertThreshold`, `PaperLib.Nat.wigertGlobalConst`: explicit threshold
  `⌈exp (exp 400)⌉₊` and global constant `400` for effective Wigert divisor bounds.

## Main results

* `PaperLib.Nat.divisorRpowBoundConst_pos`: strict positivity of `divisorRpowBoundConst ε` for
  `0 < ε`.
* `PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`: for all `0 < ε` and `x : ℕ`,
  `(x.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (x : ℝ) ^ ε`.
* `PaperLib.Nat.card_divisors_le_exp_four_fifths_log_div_log_log`: effective Wigert bound
  `(x.divisors.card : ℝ) ≤ exp ((4 / 5) * log x / log (log x))` for `x ≥ wigertThreshold`.
* `PaperLib.Nat.card_divisors_le_exp_global`: global Wigert-type bound
  `(x.divisors.card : ℝ) ≤ exp (400 * log x / log (log x))` for all `x ≥ 3`.

## References

* Severin Wigert, *Sur l'ordre de grandeur du nombre des diviseurs d'un entier*, Arkiv för
  Matematik, Astronomi och Fysik 3 (1907), no. 18, 1–9.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th edition, Oxford
  University Press, 2008, ISBN 978-0-19-921986-5, Section 18.1, Theorem 315.
* Chris Umans, Siki Wang, *A number-theoretic conjecture implying faster algorithms for
  polynomial factorization and integer factorization*, arXiv:2511.10851 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Nat

/-! ### Explicit `O_ε(x ^ ε)` Multiplicative Divisor Bound -/

/-- Explicit multiplicative constant `((2 ^ ε) / (2 ^ ε - 1)) ^ (⌊2 ^ (1 / ε)⌋₊ + 1)` bounding
`x.divisors.card / x ^ ε` across all `x : ℕ` for any `ε > 0`. -/
noncomputable def divisorRpowBoundConst (ε : ℝ) : ℝ :=
  ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1)

/-- Power-expression characterization of `divisorRpowBoundConst`. -/
theorem divisorRpowBoundConst_eq_pow (ε : ℝ) :
    divisorRpowBoundConst ε =
      ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) := by rfl

/-- For every `0 < ε`, `1 ≤ divisorRpowBoundConst ε`. -/
theorem one_le_divisorRpowBoundConst {ε : ℝ} (hε : 0 < ε) : 1 ≤ divisorRpowBoundConst ε := by
  have h2ε : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hbase : 1 ≤ (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) :=
    (one_le_div (by linarith)).mpr (by linarith)
  exact one_le_pow₀ hbase

/-- For every `0 < ε`, `0 < divisorRpowBoundConst ε`. -/
theorem divisorRpowBoundConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < divisorRpowBoundConst ε :=
  lt_of_lt_of_le zero_lt_one (one_le_divisorRpowBoundConst hε)

private lemma prime_factor_divisor_term_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ≤
      (if p ≤ ⌊(2 : ℝ) ^ (1 / ε)⌋₊ then (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) else 1) *
        (((p ^ k : ℕ) : ℝ) ^ ε) := by
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := _root_.Nat.cast_nonneg p
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpk_rpow : (((p ^ k : ℕ) : ℝ) ^ ε) = ((p : ℝ) ^ ε) ^ k := by
    rw [_root_.Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_nn,
      mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
  rw [hpk_rpow]
  split_ifs with hle
  · have h2ε_gt1 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
    have hsub_pos : 0 < (2 : ℝ) ^ ε - 1 := by linarith
    have hbern := one_add_mul_le_pow (a := (2 : ℝ) ^ ε - 1) (by linarith) (k + 1)
    rw [show 1 + ((2 : ℝ) ^ ε - 1) = (2 : ℝ) ^ ε by ring, pow_succ'] at hbern
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) * ((2 : ℝ) ^ ε) ^ k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsub_pos]
      linarith
    have hpow_le : ((2 : ℝ) ^ ε) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
      pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) k
    exact hk_le.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  · rw [one_mul]
    have hp_gt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) :=
      (_root_.Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (by omega : _ + 1 ≤ p))
    have hpε_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_gt.le hε.le
    have hk2 : k + 1 ≤ 2 ^ k := _root_.Nat.succ_le_of_lt _root_.Nat.lt_two_pow_self
    calc ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk2
      _ = (2 : ℝ) ^ k := by push_cast; rfl
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) hpε_ge2 k

/-- Explicit multiplicative divisor bound: for every `ε > 0` and every `x : ℕ`,
`(x.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (x : ℝ) ^ ε`. -/
theorem card_divisors_le_divisorRpowBoundConst_mul_rpow {ε : ℝ} (hε : 0 < ε) (x : ℕ) :
    (x.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (x : ℝ) ^ ε := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [Real.zero_rpow hε.ne']
  · rw [_root_.Nat.card_divisors hx0]
    change (((∏ p ∈ x.primeFactors, (x.factorization p + 1) : ℕ) : ℝ)) ≤ _
    let M : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊
    let c : ℕ → ℝ := fun p ↦ if p ≤ M then (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) else 1
    have hprod_le :
        (∏ p ∈ x.primeFactors, ((x.factorization p + 1 : ℕ) : ℝ)) ≤
          (∏ p ∈ x.primeFactors, c p) *
            ∏ p ∈ x.primeFactors, (((p ^ x.factorization p : ℕ) : ℝ) ^ ε) := by
      rw [← Finset.prod_mul_distrib]
      gcongr with p hp
      exact prime_factor_divisor_term_le hε (_root_.Nat.prime_of_mem_primeFactors hp)
        (x.factorization p)
    have hx_rpow :
        (∏ p ∈ x.primeFactors, (((p ^ x.factorization p : ℕ) : ℝ) ^ ε)) = (x : ℝ) ^ ε := by
      have hprod_pow : ∀ s : Finset ℕ,
          (∏ p ∈ s, (((p ^ x.factorization p : ℕ) : ℝ) ^ ε)) =
            (∏ p ∈ s, ((p ^ x.factorization p : ℕ) : ℝ)) ^ ε := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [Real.one_rpow]
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons, ih,
            Real.mul_rpow (_root_.Nat.cast_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ _root_.Nat.cast_nonneg _)]
      rw [hprod_pow, ← _root_.Nat.cast_prod]
      congr 2
      rw [← _root_.Nat.support_factorization x]
      exact _root_.Nat.prod_factorization_pow_eq_self hx0
    have hc_le : (∏ p ∈ x.primeFactors, c p) ≤ divisorRpowBoundConst ε := by
      have h2ε_gt1 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
      have hbase : 1 ≤ (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) :=
        (one_le_div (by linarith)).mpr (by linarith)
      have hite : (∏ p ∈ x.primeFactors, c p) =
          ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (x.primeFactors.filter (· ≤ M)).card := by
        dsimp [c]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hcard_le : (x.primeFactors.filter (· ≤ M)).card ≤ M + 1 := by
        have hsub : x.primeFactors.filter (· ≤ M) ⊆ Finset.range (M + 1) := fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.mpr (_root_.Nat.lt_succ_of_le hp.2)
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (M + 1))
      rw [hite, divisorRpowBoundConst]
      exact pow_le_pow_right₀ hbase hcard_le
    calc ((∏ p ∈ x.primeFactors, (x.factorization p + 1) : ℕ) : ℝ)
        = ∏ p ∈ x.primeFactors, ((x.factorization p + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (∏ p ∈ x.primeFactors, c p) * (x : ℝ) ^ ε := by rwa [hx_rpow] at hprod_le
      _ ≤ divisorRpowBoundConst ε * (x : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (_root_.Nat.cast_nonneg x) ε)

/-! ### Effective Wigert Divisor Upper Bounds -/

/-- Explicit threshold `X₀ := ⌈exp (exp 400)⌉₊` above which the divisor-counting function obeys
`τ(x) ≤ exp ((4 / 5) * log x / log (log x))`. -/
noncomputable def wigertThreshold : ℕ := ⌈Real.exp (Real.exp 400)⌉₊

/-- Ceiling-exponential characterization of `wigertThreshold`. -/
theorem wigertThreshold_eq : wigertThreshold = ⌈Real.exp (Real.exp 400)⌉₊ := by rfl

/-- Strict positivity of `wigertThreshold`. -/
@[simp]
theorem wigertThreshold_pos : 0 < wigertThreshold := by
  exact _root_.Nat.ceil_pos.mpr (Real.exp_pos _)

/-- Explicit constant `C_wig := 400` for the global all-`x ≥ 3` Wigert-type divisor bound
`τ(x) ≤ exp (C_wig * log x / log (log x))`. -/
def wigertGlobalConst : ℝ := 400

/-- Numerical value of `wigertGlobalConst`. -/
theorem wigertGlobalConst_eq : wigertGlobalConst = 400 := by rfl

/-- Strict positivity of `wigertGlobalConst`. -/
@[simp]
theorem wigertGlobalConst_pos : 0 < wigertGlobalConst := by
  rw [wigertGlobalConst_eq]; norm_num

private lemma log_log_ge_400_of_ge_wigertThreshold {x : ℕ} (hx : wigertThreshold ≤ x) :
    (400 : ℝ) ≤ Real.log (Real.log (x : ℝ)) := by
  have hx_ge : Real.exp (Real.exp 400) ≤ (x : ℝ) :=
    (_root_.Nat.le_ceil _).trans (by exact_mod_cast hx)
  have hlogx : Real.exp 400 ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hx_ge; rwa [Real.log_exp] at this
  have := Real.log_le_log (Real.exp_pos _) hlogx; rwa [Real.log_exp] at this

private lemma rpow_le_exp_div_of_large {u : ℝ} (hu : 400 ≤ u) :
    Real.log (divisorRpowBoundConst ((3 / 4 : ℝ) / u)) ≤
      (1 / 20 : ℝ) * Real.exp u / u := by
  set ε : ℝ := (3 / 4 : ℝ) / u
  have hu_pos : 0 < u := by linarith
  have hε_pos : 0 < ε := by positivity
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog2_gt : 69 / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2ε_ge : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.add_one_le_exp (Real.log 2 * ε)]
  have h2ε_gt1 : 1 < (2 : ℝ) ^ ε := by
    have : 0 < ε * Real.log 2 := by positivity
    linarith
  have hratio_le : (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) ≤ 4 * u := by
    rw [div_le_iff₀ (by linarith : 0 < (2 : ℝ) ^ ε - 1)]
    have hlow : (1 / 2 : ℝ) / u ≤ (2 : ℝ) ^ ε - 1 := by
      have h1 : (1 / 2 : ℝ) / u ≤ ((3 / 4 : ℝ) * Real.log 2) / u :=
        div_le_div_of_nonneg_right (by linarith) hu_pos.le
      have h2 : ((3 / 4 : ℝ) * Real.log 2) / u = ε * Real.log 2 := by dsimp [ε]; ring
      linarith
    have h4u : 4 * u * ((1 / 2 : ℝ) / u) = 2 := by field_simp [hu_pos.ne']; norm_num
    have h2ε_le2 : (2 : ℝ) ^ ε ≤ 2 := by
      have hε1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one hu_pos]; linarith
      calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
        _ = 2 := Real.rpow_one 2
    have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 4 * u)
    linarith
  have hP_le : ((⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.exp ((14 / 15 : ℝ) * u) := by
    have hpow : (2 : ℝ) ^ (1 / ε) ≤ Real.exp ((14 / 15 : ℝ) * u) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      rw [show 1 / ε = (4 / 3 : ℝ) * u by dsimp [ε]; rw [one_div_div]; ring]; nlinarith
    have hfloor := _root_.Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / ε))
    have hexp1 : (1 : ℝ) ≤ Real.exp ((14 / 15 : ℝ) * u) := Real.one_le_exp (by positivity)
    push_cast; linarith
  have hlog_ratio : Real.log ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ≤ 4 * u := by
    calc Real.log ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ≤ Real.log (4 * u) :=
          Real.log_le_log (div_pos (by positivity) (by linarith)) hratio_le
      _ ≤ 4 * u - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ 4 * u := by linarith
  have hC_log : Real.log (divisorRpowBoundConst ε) ≤
      8 * u * Real.exp ((14 / 15 : ℝ) * u) := by
    rw [divisorRpowBoundConst_eq_pow, Real.log_pow]
    have hbase_nn : 0 ≤ Real.log ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) := by
      apply Real.log_nonneg; rw [one_le_div (by linarith : 0 < (2 : ℝ) ^ ε - 1)]; linarith
    calc ((⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1 : ℕ) : ℝ) * Real.log ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1))
        ≤ (2 * Real.exp ((14 / 15 : ℝ) * u)) * (4 * u) :=
          mul_le_mul hP_le hlog_ratio hbase_nn (by positivity)
      _ = 8 * u * Real.exp ((14 / 15 : ℝ) * u) := by ring
  have hexp_gap : 160 * u ^ 2 ≤ Real.exp ((1 / 15 : ℝ) * u) := by
    have h1 := Real.pow_div_factorial_le_exp (x := (1 / 15 : ℝ) * u) (by positivity) 10
    have hnum : (160 : ℝ) * ((15 : ℝ) ^ 10 * ((_root_.Nat.factorial 10 : ℕ) : ℝ)) ≤
        (400 : ℝ) ^ 8 := by norm_num [_root_.Nat.factorial]
    have hu8 : (400 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu 8
    have hden_pos : (0 : ℝ) < (15 : ℝ) ^ 10 * ((_root_.Nat.factorial 10 : ℕ) : ℝ) := by positivity
    have hpoly : 160 * u ^ 2 ≤ ((1 / 15 : ℝ) * u) ^ 10 / ((_root_.Nat.factorial 10 : ℕ) : ℝ) := by
      have hrhs : ((1 / 15 : ℝ) * u) ^ 10 / ((_root_.Nat.factorial 10 : ℕ) : ℝ) =
          u ^ 2 * u ^ 8 / ((15 : ℝ) ^ 10 * ((_root_.Nat.factorial 10 : ℕ) : ℝ)) := by ring
      rw [hrhs, le_div_iff₀ hden_pos]
      have hprod := mul_le_mul_of_nonneg_left (hnum.trans hu8) (sq_nonneg u)
      linarith
    exact hpoly.trans h1
  refine hC_log.trans ?_
  rw [le_div_iff₀ hu_pos,
    show Real.exp u = Real.exp ((1 / 15 : ℝ) * u) * Real.exp ((14 / 15 : ℝ) * u) by
      rw [← Real.exp_add]; congr 1; ring]
  have := mul_le_mul_of_nonneg_right hexp_gap (Real.exp_nonneg ((14 / 15 : ℝ) * u))
  linarith

/-- Uniform Wigert-type divisor bound across `x ≤ M'` for `M' ≥ wigertThreshold`:
`(x.divisors.card : ℝ) ≤ exp ((4 / 5) * log M' / log (log M'))`. -/
theorem card_divisors_le_exp_of_le {x M' : ℕ} (hxM' : x ≤ M')
    (hM' : wigertThreshold ≤ M') :
    (x.divisors.card : ℝ) ≤
      Real.exp ((4 / 5 : ℝ) * Real.log (M' : ℝ) / Real.log (Real.log (M' : ℝ))) := by
  have hu : (400 : ℝ) ≤ Real.log (Real.log (M' : ℝ)) := log_log_ge_400_of_ge_wigertThreshold hM'
  set u : ℝ := Real.log (Real.log (M' : ℝ))
  have hM'_ge : Real.exp (Real.exp 400) ≤ (M' : ℝ) :=
    (_root_.Nat.le_ceil _).trans (by exact_mod_cast hM')
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hM'_ge
  have hlog_pos : 0 < Real.log (M' : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hM'_ge
    rw [Real.log_exp] at h1; linarith [Real.exp_pos (400 : ℝ)]
  set ε : ℝ := (3 / 4 : ℝ) / u
  have hε_pos : 0 < ε := by positivity
  have hC_bound : divisorRpowBoundConst ε ≤
      Real.exp ((1 / 20 : ℝ) * Real.log (M' : ℝ) / u) := by
    calc divisorRpowBoundConst ε = Real.exp (Real.log (divisorRpowBoundConst ε)) :=
          (Real.exp_log (divisorRpowBoundConst_pos hε_pos)).symm
      _ ≤ Real.exp ((1 / 20 : ℝ) * Real.exp u / u) :=
          Real.exp_le_exp.mpr (rpow_le_exp_div_of_large hu)
      _ ≤ Real.exp ((1 / 20 : ℝ) * Real.log (M' : ℝ) / u) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_log hlog_pos).le (by norm_num)) (by linarith))
  have hx_rpow : (x : ℝ) ^ ε ≤ Real.exp ((3 / 4 : ℝ) * Real.log (M' : ℝ) / u) := by
    calc (x : ℝ) ^ ε ≤ (M' : ℝ) ^ ε :=
          Real.rpow_le_rpow (_root_.Nat.cast_nonneg x) (by exact_mod_cast hxM') hε_pos.le
      _ = Real.exp ((3 / 4 : ℝ) * Real.log (M' : ℝ) / u) := by
          rw [Real.rpow_def_of_pos hM'_pos]; congr 1; dsimp [ε]; ring
  calc (x.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (x : ℝ) ^ ε :=
        card_divisors_le_divisorRpowBoundConst_mul_rpow hε_pos x
    _ ≤ Real.exp ((1 / 20 : ℝ) * Real.log (M' : ℝ) / u) *
          Real.exp ((3 / 4 : ℝ) * Real.log (M' : ℝ) / u) :=
        mul_le_mul hC_bound hx_rpow (by positivity) (by positivity)
    _ = Real.exp ((4 / 5 : ℝ) * Real.log (M' : ℝ) / u) := by rw [← Real.exp_add]; congr 1; ring

/-- Explicit Wigert divisor bound for `x ≥ wigertThreshold`:
`(x.divisors.card : ℝ) ≤ Real.exp ((4 / 5) * Real.log x / Real.log (Real.log x))`. -/
theorem card_divisors_le_exp_four_fifths_log_div_log_log {x : ℕ} (hx : wigertThreshold ≤ x) :
    (x.divisors.card : ℝ) ≤
      Real.exp ((4 / 5 : ℝ) * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
  card_divisors_le_exp_of_le (le_refl x) hx

/-- Global all-`x ≥ 3` Wigert-type divisor bound with explicit constant `wigertGlobalConst = 400`:
`(x.divisors.card : ℝ) ≤ Real.exp (wigertGlobalConst * Real.log x / Real.log (Real.log x))`. -/
theorem card_divisors_le_exp_global {x : ℕ} (hx : 3 ≤ x) :
    (x.divisors.card : ℝ) ≤
      Real.exp (wigertGlobalConst * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogx_gt1 : (1 : ℝ) < Real.log (x : ℝ) := by
    have hx3_r : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have h1 := Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3) hx3_r)
    rwa [Real.log_exp] at h1
  have hloglog_pos : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos hlogx_gt1
  by_cases hge : wigertThreshold ≤ x
  · refine (card_divisors_le_exp_four_fifths_log_div_log_log hge).trans ?_
    apply Real.exp_le_exp.mpr; rw [wigertGlobalConst_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.log_natCast_nonneg x)) hloglog_pos.le
  · have hlt : (x : ℝ) < Real.exp (Real.exp 400) :=
      _root_.Nat.lt_ceil.mp (by rw [← wigertThreshold_eq]; omega)
    have hlogx_lt : Real.log (x : ℝ) < Real.exp 400 := by
      have h1 := Real.log_lt_log hx_pos hlt; rwa [Real.log_exp] at h1
    have hloglog_lt : Real.log (Real.log (x : ℝ)) < 400 := by
      have h1 := Real.log_lt_log (by linarith) hlogx_lt; rwa [Real.log_exp] at h1
    have hcard_le_x : (x.divisors.card : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast _root_.Nat.card_divisors_le_self x
    have hratio : Real.log (x : ℝ) ≤
        wigertGlobalConst * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)) := by
      rw [wigertGlobalConst_eq, le_div_iff₀ hloglog_pos]; nlinarith
    calc (x.divisors.card : ℝ) ≤ (x : ℝ) := hcard_le_x
      _ = Real.exp (Real.log (x : ℝ)) := (Real.exp_log hx_pos).symm
      _ ≤ Real.exp (wigertGlobalConst * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
          Real.exp_le_exp.mpr hratio

end PaperLib.Nat
