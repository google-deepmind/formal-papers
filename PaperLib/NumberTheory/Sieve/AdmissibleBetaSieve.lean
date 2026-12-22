/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Sieve.BetaSieveLemma

import PaperLib.NumberTheory.EulerProduct.MeisselMertens

/-!
# Elementary Mertens Dimension Criterion and Admissible Beta-Sieve Fundamental Lemma

This module establishes two general tools for Rosser--Iwaniec beta-sieves, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Elementary Mertens sieve-dimension criterion**: using the refined second Mertens estimate, we
   bound prime reciprocal sums $\sum_{w \le p \le z} 1/p$ and deduce
   `Nat.IsOneSidedSieveDimension` from an upper bound $(1 - g(p))^{-1} \le 1 + \kappa/p + C/p^2$
   with explicit constant $K = \exp(\kappa (30 / \log 2 + 1/2) + C)$.
2. **Admissible beta-sieve Fundamental Lemma**: for any $\beta > 1$ satisfying the
   Friedlander--Iwaniec admissibility condition
   $\kappa \log((\beta + 1)/(\beta - 1)) \le 2 \log(9/7)$ and any $s \ge \beta + 1$,
   the beta-sieve local-density sum approximates $\prod_{p \mid P} (1 - g(p))$ within
   $450 \exp(\beta + 1 - s) K^5 \prod_{p \mid P} (1 - g(p))$, together with the sufficient
   admissibility criteria $\kappa \ge 2, \beta \ge 4\kappa$ and $\kappa = 2, \beta \ge 8$.

## Main results

- `Nat.sum_inv_primes_filter_le_of_meisselMertens`,
  `Nat.isOneSidedSieveDimension_of_inv_one_sub_le`
- `Nat.abs_sum_divisors_betaSieveWeight_mul_sub_prod_le_of_admissible`,
  `Nat.sum_divisors_betaSieveWeight_true_mul_le_of_admissible`,
  `Nat.le_sum_divisors_betaSieveWeight_false_mul_of_admissible`
- `Nat.admissible_of_four_mul_le_of_two_le`, `Nat.admissible_of_kappa_eq_two_of_eight_le`

## References

* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory* (2015), American
  Mathematical Society, Graduate Studies in Mathematics 163, `doi:10.1090/gsm/163`.
* H. Iwaniec, *Rosser's sieve* (1980), Acta Arithmetica 36, 171-202,
  `doi:10.4064/aa-36-2-171-202`.
* J. Friedlander and H. Iwaniec, *Opera de Cribro* (2010), American Mathematical Society Colloquium
  Publications 57, `doi:10.1090/coll/057`.
* G. Greaves, *Sieves in Number Theory* (2001), Springer, `doi:10.1007/978-3-662-04658-6`.
* John B. Friedlander, *A weaker but simpler sieve inequality*, arXiv:2607.05707 (2026) (source
  licensed under CC BY 4.0).

## Tags

sieve theory, beta-sieve, fundamental lemma, Mertens estimates, sieve dimension
-/

public section

namespace Nat

/-! ### Elementary Mertens Sieve-Dimension Criterion -/

/-- Quantitative upper bound on the prime reciprocal sum $\sum_{w \le p \le z} 1/p$ for
$2 \le w \le z$, deduced from the refined second Mertens estimate. -/
theorem sum_inv_primes_filter_le_of_meisselMertens {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ w ≤ (p : ℝ)), (1 / (p : ℝ))) ≤
      Real.log (Real.log z / Real.log w) + 30 / Real.log 2 + 1 / 2 := by
  have hw0 : 0 ≤ w := by linarith
  have hz : 2 ≤ z := hw.trans hwz
  have hfloor_w : 2 ≤ ⌊w⌋₊ := Nat.le_floor hw
  -- Step 1: cover primes in `[w, z]` by `{⌊w⌋₊} ∪ (primesLE ⌊z⌋₊ \ primesLE ⌊w⌋₊)`.
  let S := (Finset.Icc 1 ⌊z⌋₊).filter fun p : ℕ ↦ p.Prime ∧ w ≤ (p : ℝ)
  have hsub : S ⊆ insert ⌊w⌋₊ (Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hp_prime, hwp⟩
    have hp_memz : p ∈ Nat.primesLE ⌊z⌋₊ :=
      Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hpI).2, hp_prime⟩
    by_cases hpw : p ∈ Nat.primesLE ⌊w⌋₊
    · have hle_fl : p ≤ ⌊w⌋₊ := (Nat.mem_primesLE.mp hpw).1
      have hge_fl : ⌊w⌋₊ ≤ p := by exact_mod_cast (Nat.floor_le hw0).trans hwp
      rw [show p = ⌊w⌋₊ by omega]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hp_memz, hpw⟩)
  have hnot_mem : ⌊w⌋₊ ∉ Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊ := by
    intro h
    rcases Finset.mem_sdiff.mp h with ⟨hz_mem, hw_nmem⟩
    exact hw_nmem (Nat.mem_primesLE.mpr ⟨le_rfl, (Nat.mem_primesLE.mp hz_mem).2⟩)
  have hsdiff :
      (∑ p ∈ Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊, (1 / (p : ℝ))) =
        EulerProduct.mertensSecondSum z - EulerProduct.mertensSecondSum w := by
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq]
    exact eq_sub_of_add_eq (Finset.sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hwz)))
  have hsum_le :
      (∑ p ∈ S, (1 / (p : ℝ))) ≤
        1 / (⌊w⌋₊ : ℝ) + (EulerProduct.mertensSecondSum z - EulerProduct.mertensSecondSum w) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq ?_
    rw [Finset.sum_insert hnot_mem, hsdiff]
  -- Step 2: apply the refined second Mertens bound at `w` and `z`.
  have hinv_fl : (1 / (⌊w⌋₊ : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hfloor_w)
  have hz_m :=
    (abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hz)).2
  have hw_m :=
    (abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hw)).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hlogz : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz
  have hlogw_pos : 0 < Real.log w := hlog2.trans_le hlogw
  have hlogz_pos : 0 < Real.log z := hlog2.trans_le hlogz
  have h15w : 15 / Real.log w ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) hlog2 hlogw
  have h15z : 15 / Real.log z ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) hlog2 hlogz
  have hdiff :
      EulerProduct.mertensSecondSum z - EulerProduct.mertensSecondSum w ≤
        Real.log (Real.log z / Real.log w) + 30 / Real.log 2 := by
    rw [Real.log_div hlogz_pos.ne' hlogw_pos.ne']
    have h30 : 15 / Real.log 2 + 15 / Real.log 2 = 30 / Real.log 2 := by ring
    linarith
  dsimp only [S] at hsum_le
  linarith

private lemma sum_one_div_sq_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    (∑ p ∈ S, (1 / (p : ℝ) ^ 2)) ≤ 1 := by
  let N : ℕ := max 2 (S.sup id)
  have hsub : S ⊆ Finset.Ico 2 (N + 1) := fun p hp ↦
    Finset.mem_Ico.mpr
      ⟨hS p hp, Nat.lt_succ_of_le ((Finset.le_sup (f := id) hp).trans (le_max_right _ _))⟩
  have htele :
      (∑ n ∈ Finset.Ico 2 (N + 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) = 1 - 1 / (N : ℝ) := by
    have hsum := Finset.sum_Ico_sub (fun n : ℕ ↦ -(1 / ((n : ℝ) - 1))) (show 2 ≤ N + 1 by omega)
    have hcongr :
        (∑ n ∈ Finset.Ico 2 (N + 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) =
          ∑ n ∈ Finset.Ico 2 (N + 1), (-(1 / (((n + 1 : ℕ) : ℝ) - 1)) - -(1 / ((n : ℝ) - 1))) :=
      Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
    rw [hcongr, hsum]
    push_cast
    ring
  have hle_tele :
      (∑ p ∈ S, (1 / (p : ℝ) ^ 2)) ≤
        ∑ n ∈ Finset.Ico 2 (N + 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ hn1.ne' hn0.ne', one_mul, mul_one,
      show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hn1 hn0) (by nlinarith)
  rw [htele] at hle_tele
  linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

/-- Elementary Mertens criterion for `Nat.IsOneSidedSieveDimension`: if $g$ is multiplicative on
divisors of $P$, satisfies $0 \le g(p) < 1$ on prime factors of $P$, and satisfies
$(1 - g(p))^{-1} \le 1 + \kappa / p + C / p^2$, then $g$ has one-sided sieve dimension $\kappa$
with explicit constant $K = \exp(\kappa (30 / \log 2 + 1/2) + C)$. -/
theorem isOneSidedSieveDimension_of_inv_one_sub_le {P : ℕ} {g : ℕ → ℝ} {κ C : ℝ}
    (hκ : 0 < κ) (hC : 0 ≤ C) (hm : IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1)
    (hle : ∀ p ∈ P.primeFactors, (1 - g p)⁻¹ ≤ 1 + κ / (p : ℝ) + C / (p : ℝ) ^ 2) :
    IsOneSidedSieveDimension P g κ (Real.exp (κ * (30 / Real.log 2 + 1 / 2) + C)) := by
  have hK : 1 ≤ Real.exp (κ * (30 / Real.log 2 + 1 / 2) + C) :=
    Real.one_le_exp (by positivity)
  refine ⟨hκ, hK, hm, hgp, fun w z hw hwz ↦ ?_⟩
  let S := P.primeFactors.filter fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z
  -- Step 1: majorize `(1 - g p)⁻¹` by `exp(κ / p + C / p^2)` on `S`.
  have hprod_exp :
      (∏ p ∈ S, (1 - g p)⁻¹) ≤ Real.exp (∑ p ∈ S, (κ / (p : ℝ) + C / (p : ℝ) ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hpP := (Finset.mem_filter.mp hp).1
      exact inv_nonneg.mpr (sub_pos.mpr (hgp p hpP).2).le
    · have hpP := (Finset.mem_filter.mp hp).1
      have hexp := Real.add_one_le_exp (κ / (p : ℝ) + C / (p : ℝ) ^ 2)
      linarith [hle p hpP]
  -- Step 2: bound `∑ 1/p` via Mertens and `∑ 1/p^2 ≤ 1` via telescoping.
  have hS_sub :
      S ⊆ (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ w ≤ (p : ℝ)) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpP, hwp, hpz⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hpP
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, Nat.le_floor hpz.le⟩, hp_prime, hwp⟩
  have hsum1 :
      (∑ p ∈ S, (1 / (p : ℝ))) ≤
        Real.log (Real.log z / Real.log w) + 30 / Real.log 2 + 1 / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans
      (sum_inv_primes_filter_le_of_meisselMertens hw hwz)
  have hsum2 : (∑ p ∈ S, (1 / (p : ℝ) ^ 2)) ≤ 1 :=
    sum_one_div_sq_le_one fun p hp ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  -- Step 3: combine the linear and quadratic sums and exponentiate.
  have hsum_comb :
      (∑ p ∈ S, (κ / (p : ℝ) + C / (p : ℝ) ^ 2)) ≤
        (κ * (30 / Real.log 2 + 1 / 2) + C) + κ * Real.log (Real.log z / Real.log w) := by
    have hrew :
        (∑ p ∈ S, (κ / (p : ℝ) + C / (p : ℝ) ^ 2)) =
          κ * (∑ p ∈ S, (1 / (p : ℝ))) + C * (∑ p ∈ S, (1 / (p : ℝ) ^ 2)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ by ring)
        (Finset.sum_congr rfl fun p _ ↦ by ring)
    rw [hrew]
    have hm1 := mul_le_mul_of_nonneg_left hsum1 hκ.le
    have hm2 := mul_le_mul_of_nonneg_left hsum2 hC
    linarith
  have hdiv_pos : 0 < Real.log z / Real.log w :=
    _root_.div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
  refine hprod_exp.trans ((Real.exp_le_exp.mpr hsum_comb).trans_eq ?_)
  rw [Real.exp_add, show κ * Real.log (Real.log z / Real.log w) =
    Real.log (Real.log z / Real.log w) * κ by ring, Real.exp_mul, Real.exp_log hdiv_pos]

/-! ### Admissible Beta-Sieve Fundamental Lemma -/

private lemma exp_sub_one_mul_exp_bound (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

private lemma exp_sub_one_mul_pow_div_factorial_le_five {X : ℝ} (hX : 0 ≤ X) (m : ℕ) :
    (Real.exp X - 1) * X ^ m / (m.factorial : ℝ) ≤
      (13 / 4 : ℝ) * (13 / 48 : ℝ) ^ m * Real.exp (5 * X) := by
  have hm_bern : (m : ℝ) + 1 ≤ 13 * (13 / 12 : ℝ) ^ m := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 12) m
    norm_num at h
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 13 / 12) (n := m)]
  have hpow_fac := Real.pow_div_factorial_le_exp (4 * X) (by positivity) (m + 1)
  have hstep1 :
      (Real.exp X - 1) * X ^ m / (m.factorial : ℝ) ≤
        (X ^ (m + 1) / (m.factorial : ℝ)) * Real.exp X := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (Real.exp X - 1) * X ^ m
        ≤ (X * Real.exp X) * X ^ m :=
          mul_le_mul_of_nonneg_right (exp_sub_one_mul_exp_bound X) (pow_nonneg hX m)
      _ = X ^ (m + 1) * Real.exp X := by rw [_root_.pow_succ']; ring
  have hstep2 :
      X ^ (m + 1) / (m.factorial : ℝ) =
        ((m : ℝ) + 1) * (1 / 4 : ℝ) ^ (m + 1) *
          ((4 * X) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow 4 X (m + 1),
      one_div, inv_pow]
    have h4ne : (4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have hm1ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h4ne, hm1ne]
  have hstep3 : ((m : ℝ) + 1) * (1 / 4 : ℝ) ^ (m + 1) ≤ (13 / 4 : ℝ) * (13 / 48 : ℝ) ^ m := by
    calc ((m : ℝ) + 1) * (1 / 4 : ℝ) ^ (m + 1)
        ≤ (13 * (13 / 12 : ℝ) ^ m) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m) := by
          rw [_root_.pow_succ']
          exact mul_le_mul_of_nonneg_right hm_bern (by positivity)
      _ = (13 / 4 : ℝ) * ((13 / 12 * (1 / 4) : ℝ) ^ m) := by rw [mul_pow]; ring
      _ = (13 / 4 : ℝ) * (13 / 48 : ℝ) ^ m := by norm_num
  calc (Real.exp X - 1) * X ^ m / (m.factorial : ℝ)
      ≤ (X ^ (m + 1) / (m.factorial : ℝ)) * Real.exp X := hstep1
    _ = ((m : ℝ) + 1) * (1 / 4 : ℝ) ^ (m + 1) *
          ((4 * X) ^ (m + 1) / ((m + 1).factorial : ℝ)) * Real.exp X := by rw [hstep2]
    _ ≤ ((13 / 4 : ℝ) * (13 / 48 : ℝ) ^ m) * Real.exp (4 * X) * Real.exp X := by gcongr
    _ = (13 / 4 : ℝ) * (13 / 48 : ℝ) ^ m * Real.exp (5 * X) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

private lemma thirteen_div_forty_eight_pow_le_exp_neg (m : ℕ) :
    (13 / 48 : ℝ) ^ m ≤ Real.exp (-(m : ℝ)) := by
  have hq : (3 / 4 : ℝ) ^ 4 ≤ Real.exp (-1) := by
    have h := pow_le_pow_left₀ (by norm_num)
      (show (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) by linarith [Real.add_one_le_exp (-1 / 4)]) 4
    rwa [← Real.exp_natCast_mul, show (4 : ℕ) * (-1 / 4 : ℝ) = -1 by norm_num] at h
  have h13 : (13 / 48 : ℝ) ≤ Real.exp (-1) := le_trans (by norm_num) hq
  have hp := pow_le_pow_left₀ (by norm_num) h13 m
  rwa [← Real.exp_natCast_mul, show (m : ℕ) * (-1 : ℝ) = -(m : ℝ) by ring] at hp

private lemma geom_sum_le_one_div_one_sub' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  simpa [one_div, tsum_geometric_of_lt_one hr0 hr1] using
    (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range N) fun _ _ ↦ pow_nonneg hr0 _

private lemma admissible_series_le {K : ℝ} (hK : 1 ≤ K) (ms M : ℕ) :
    (∑ j ∈ Finset.range M,
      (Real.exp (Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ)) - 1) *
        (Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ)) ^ (ms + 2 * j) /
          ((ms + 2 * j).factorial : ℝ)) ≤
      450 * Real.exp (-(ms : ℝ)) * K ^ 5 := by
  have hK_pos : 0 < K := by linarith
  set r : ℝ := (13 / 48 : ℝ) ^ 2 * (9 / 7 : ℝ) ^ 10
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ 91 / 100 := by simp only [r]; norm_num
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le (by norm_num)
  have hterm :
      ∀ j : ℕ,
        (Real.exp (Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ)) - 1) *
          (Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ)) ^ (ms + 2 * j) /
            ((ms + 2 * j).factorial : ℝ) ≤
          (13 / 4 : ℝ) * K ^ 5 * (9 / 7 : ℝ) ^ 10 * (13 / 48 : ℝ) ^ ms * r ^ j := fun j ↦ by
    have hXj : 0 ≤ Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ) :=
      add_nonneg (Real.log_nonneg hK) (by positivity)
    refine (exp_sub_one_mul_pow_div_factorial_le_five hXj (ms + 2 * j)).trans (le_of_eq ?_)
    have hexp :
        Real.exp (5 * (Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ))) =
          K ^ 5 * ((9 / 7 : ℝ) ^ 10 * ((9 / 7 : ℝ) ^ 10) ^ j) := by
      rw [show 5 * (Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ)) =
          (5 : ℕ) * Real.log K + ((10 + 10 * j : ℕ) : ℝ) * Real.log (9 / 7) by push_cast; ring,
        Real.exp_add, Real.exp_natCast_mul, Real.exp_log hK_pos, Real.exp_natCast_mul,
        Real.exp_log (by norm_num), _root_.pow_add, _root_.pow_mul]
    rw [hexp, _root_.pow_add, _root_.pow_mul]
    have hj_pow : ((13 / 48 : ℝ) ^ 2) ^ j * ((9 / 7 : ℝ) ^ 10) ^ j = r ^ j := by
      rw [← mul_pow]
    calc (13 / 4 : ℝ) * ((13 / 48 : ℝ) ^ ms * ((13 / 48 : ℝ) ^ 2) ^ j) *
          (K ^ 5 * ((9 / 7 : ℝ) ^ 10 * ((9 / 7 : ℝ) ^ 10) ^ j))
        = (13 / 4 : ℝ) * K ^ 5 * (9 / 7 : ℝ) ^ 10 * (13 / 48 : ℝ) ^ ms *
            (((13 / 48 : ℝ) ^ 2) ^ j * ((9 / 7 : ℝ) ^ 10) ^ j) := by ring
      _ = (13 / 4 : ℝ) * K ^ 5 * (9 / 7 : ℝ) ^ 10 * (13 / 48 : ℝ) ^ ms * r ^ j := by rw [hj_pow]
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (geom_sum_le_one_div_one_sub' hr_nn hr_lt1 M)
    (by positivity)).trans ?_
  have hgeom : 1 / (1 - r) ≤ 100 / 9 := by
    rw [div_le_div_iff₀ (by simp only [r]; norm_num : 0 < 1 - r) (by norm_num)]
    simp only [r]
    norm_num
  have hconst : (13 / 4 : ℝ) * (9 / 7 : ℝ) ^ 10 * (100 / 9) ≤ 450 := by norm_num
  have hexp_ms := thirteen_div_forty_eight_pow_le_exp_neg ms
  calc (13 / 4 : ℝ) * K ^ 5 * (9 / 7 : ℝ) ^ 10 * (13 / 48 : ℝ) ^ ms * (1 / (1 - r))
      ≤ ((13 / 4 : ℝ) * (9 / 7 : ℝ) ^ 10 * (100 / 9)) * Real.exp (-(ms : ℝ)) * K ^ 5 := by
        rw [show (13 / 4 : ℝ) * K ^ 5 * (9 / 7 : ℝ) ^ 10 * (13 / 48 : ℝ) ^ ms * (1 / (1 - r)) =
            ((13 / 4 : ℝ) * (9 / 7 : ℝ) ^ 10 * (1 / (1 - r))) * (13 / 48 : ℝ) ^ ms *
              K ^ 5 by ring]
        gcongr
    _ ≤ 450 * Real.exp (-(ms : ℝ)) * K ^ 5 := by gcongr

private lemma mul_log_le_of_isBetaSieveStoppedPair {upper : Bool} {D β z s : ℝ} {a p : ℕ}
    (hD_pos : 0 < D) (hz_pos : 0 < z) (hβ1 : 1 < β) (hD : z ^ s ≤ D)
    (hstop : IsBetaSieveStoppedPair upper D β a p) (j : ℕ) (h2j : 2 * j ≤ a.primeFactors.card)
    (hqz : ∀ q ∈ a.primeFactors, (q : ℝ) < z) :
    ((β - 1) / (β + 1)) ^ j * (s - ((a.primeFactors.card - 2 * j : ℕ) : ℝ)) * Real.log z ≤
      (β + 1) * Real.log (p : ℝ) := by
  have hrec := log_le_of_isBetaSieveDivisor_active_parity hD_pos hz_pos hβ1 j
    hstop.1 hstop.2.2.1 h2j hqz
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hstop.1.1.ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hstop.2.1.pos
  have hlog_stop : Real.log D ≤ Real.log (a : ℝ) + (β + 1) * Real.log (p : ℝ) := by
    have h := Real.log_le_log hD_pos hstop.2.2.2
    rwa [Real.log_mul ha_pos.ne' (Real.rpow_pos_of_pos hp_pos _).ne', Real.log_rpow hp_pos] at h
  have hlogD_ge : s * Real.log z ≤ Real.log D := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hz_pos s) hD
    rwa [Real.log_rpow hz_pos] at h
  have hγ_nn : 0 ≤ ((β - 1) / (β + 1)) ^ j := by positivity
  linarith [mul_le_mul_of_nonneg_left hlogD_ge hγ_nn]

private lemma prod_primeFactors_gt_dvd' {P : ℕ} (hP : Squarefree P) (p : ℕ) :
    (∏ q ∈ P.primeFactors with p < q, q) ∣ P := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hP]
  exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

private lemma nonneg_of_isOneSidedSieveDimension_of_dvd' {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) {a : ℕ} (haP : a ∣ P) : 0 ≤ g a := by
  rw [hdim.2.2.1.eq_prod_primeFactors hP haP]
  exact Finset.prod_nonneg fun q hq ↦ (hdim.2.2.2.1 q (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP, hP.ne_zero⟩)).1

private lemma log_ratio_cutoff_le_of_admissible {κ K z s β : ℝ} (hκ : 0 < κ) (hz : 2 ≤ z)
    (hβ1 : 1 < β) (hadm : κ * Real.log ((β + 1) / (β - 1)) ≤ 2 * Real.log (9 / 7))
    (ms j : ℕ) (hlo : β - 1 ≤ s - (ms : ℝ))
    (huj1 : ((β - 1) / (β + 1)) ^ j * (s - (ms : ℝ)) / (β + 1) < 1) :
    Real.log K +
        κ * Real.log (Real.log z / Real.log (max 2 (z ^ (((β - 1) / (β + 1)) ^ j *
          (s - (ms : ℝ)) / (β + 1))))) ≤
      Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ) := by
  have hz1 : 1 < z := by linarith
  have hz_pos : 0 < z := by linarith
  have hs_ms_pos : 0 < s - (ms : ℝ) := by linarith
  set γ := (β - 1) / (β + 1)
  set uj := γ ^ j * (s - (ms : ℝ)) / (β + 1)
  have huj_pos : 0 < uj := by positivity
  let w := max 2 (z ^ uj)
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith [le_max_left (2 : ℝ) (z ^ uj)])
  have hratio_le : Real.log z / Real.log w ≤ 1 / uj := by
    rw [div_le_div_iff₀ hlogw_pos huj_pos, one_mul, mul_comm]
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos hz_pos uj) (le_max_right 2 (z ^ uj))
    rwa [Real.log_rpow hz_pos] at h2
  have hinv_uj_le : 1 / uj ≤ ((β + 1) / (β - 1)) ^ (j + 1) := by
    have hinv_eq : 1 / uj = ((β + 1) / (s - (ms : ℝ))) * ((β + 1) / (β - 1)) ^ j := by
      have h2 : β + 1 ≠ 0 := by linarith
      have h3 : s - (ms : ℝ) ≠ 0 := hs_ms_pos.ne'
      simp only [uj, γ, div_pow]
      field_simp [h2, h3]
    rw [hinv_eq, _root_.pow_succ']
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by linarith) (by linarith) hlo) (by positivity)
  have hlog_inv_uj : κ * Real.log (1 / uj) ≤ 2 * Real.log (9 / 7) * (j + 1 : ℝ) := by
    calc κ * Real.log (1 / uj)
        ≤ κ * Real.log (((β + 1) / (β - 1)) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (one_div_pos.mpr huj_pos) hinv_uj_le) hκ.le
      _ = (j + 1 : ℝ) * (κ * Real.log ((β + 1) / (β - 1))) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ (j + 1 : ℝ) * (2 * Real.log (9 / 7)) :=
          mul_le_mul_of_nonneg_left hadm (by positivity)
      _ = 2 * Real.log (9 / 7) * (j + 1 : ℝ) := by ring
  have hl := Real.log_le_log (_root_.div_pos (Real.log_pos hz1) hlogw_pos) hratio_le
  linarith [mul_le_mul_of_nonneg_left hl hκ.le]

private lemma betaSieve_stoppedPair_slice_le_of_admissible (upper : Bool) {P : ℕ}
    (hP : Squarefree P) {g : ℕ → ℝ} {κ K z s D β : ℝ} (hdim : IsOneSidedSieveDimension P g κ K)
    (hz : 2 ≤ z) (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hβ1 : 1 < β) (hD : z ^ s ≤ D)
    (hadm : κ * Real.log ((β + 1) / (β - 1)) ≤ 2 * Real.log (9 / 7)) (ms j : ℕ)
    (hlo : β - 1 ≤ s - (ms : ℝ)) :
    (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
      ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
        IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) ≤
    (∏ q ∈ P.primeFactors, (1 - g q)) *
      ((Real.exp (Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ)) - 1) *
        (Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ)) ^ (ms + 2 * j) /
          ((ms + 2 * j).factorial : ℝ)) := by
  have hκ : 0 < κ := hdim.1
  have hK : 1 ≤ K := hdim.2.1
  have hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1 := hdim.2.2.2.1
  set VP := ∏ q ∈ P.primeFactors, (1 - g q)
  have hVP_nn : 0 ≤ VP := Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le
  have hz1 : 1 < z := by linarith
  have hz_pos : 0 < z := by linarith
  have hD_pos : 0 < D := (Real.rpow_pos_of_pos hz_pos s).trans_le hD
  let Qgt : ℕ → ℕ := fun p ↦ ∏ q ∈ P.primeFactors with p < q, q
  set γ := (β - 1) / (β + 1)
  set uj := γ ^ j * (s - (ms : ℝ)) / (β + 1)
  -- Step 1: establish the prime cutoff `uj * log z ≤ log p` on active stopped pairs.
  have hinner_zero :
      ∀ p ∈ P.primeFactors, ¬ (uj * Real.log z ≤ Real.log (p : ℝ)) →
        (∑ a ∈ (Qgt p).divisors with
          IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) = 0 :=
    fun p _ hnot_le ↦ Finset.sum_eq_zero fun a ha ↦ False.elim <| hnot_le <| by
      rcases Finset.mem_filter.mp ha with ⟨haQ, hstop, hcj⟩
      have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd' hP p)
      have hlog := mul_log_le_of_isBetaSieveStoppedPair hD_pos hz_pos hβ1 hD hstop j (by omega)
        fun q hq ↦ hpz q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans haP, hP.ne_zero⟩)
      rw [show a.primeFactors.card - 2 * j = ms by omega] at hlog
      rw [show uj * Real.log z = γ ^ j * (s - (ms : ℝ)) * Real.log z / (β + 1) by
        simp only [uj]; ring]
      exact (div_le_iff₀ (by linarith)).mpr (by change γ ^ j * _ * _ ≤ _ at hlog; linarith)
  set Xj := Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ)
  have hXj_nn : 0 ≤ Xj := add_nonneg (Real.log_nonneg hK) (by positivity)
  by_cases huj1 : 1 ≤ uj
  -- Step 2: when `1 ≤ uj`, every slice vanishes.
  · rw [Finset.sum_eq_zero fun p hpP ↦ by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hpP).pos
      rw [hinner_zero p hpP (by
        linarith [Real.log_lt_log hp_pos (hpz p hpP),
          le_mul_of_one_le_left (Real.log_pos hz1).le huj1]), mul_zero]]
    exact mul_nonneg hVP_nn (div_nonneg (mul_nonneg (by linarith [Real.add_one_le_exp Xj])
      (pow_nonneg hXj_nn _)) (by positivity))
  -- Step 3: when `uj < 1`, restrict to `p ≥ w := max 2 (z ^ uj)` and apply sieve dimension.
  · have huj1' : uj < 1 := lt_of_not_ge huj1
    let w := max 2 (z ^ uj)
    have hw2 : 2 ≤ w := le_max_left 2 _
    have hwz : w ≤ z := max_le hz (by
      conv_rhs => rw [← Real.rpow_one z]
      exact Real.rpow_le_rpow_of_exponent_le hz1.le huj1'.le)
    have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
    have hlog_ratio_Xj : Real.log K + κ * Real.log (Real.log z / Real.log w) ≤ Xj :=
      log_ratio_cutoff_le_of_admissible hκ hz hβ1 hadm ms j hlo huj1'
    have hprod_Xj : K * (Real.log z / Real.log w) ^ κ ≤ Real.exp Xj := by
      have hdiv_pos : 0 < Real.log z / Real.log w := _root_.div_pos (Real.log_pos hz1) hlogw_pos
      rw [show K * (Real.log z / Real.log w) ^ κ =
          Real.exp (Real.log K + κ * Real.log (Real.log z / Real.log w)) by
        rw [Real.exp_add, Real.exp_log (by linarith), mul_comm κ, Real.exp_mul,
          Real.exp_log hdiv_pos]]
      exact Real.exp_le_exp.mpr hlog_ratio_Xj
    have hvanish :
        (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
          ∑ a ∈ (Qgt p).divisors with
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) =
          ∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)), g p *
            (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
            ∑ a ∈ (Qgt p).divisors with
              IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpP hnot ↦ ?_
      have hpw : (p : ℝ) < w := lt_of_not_ge fun hge ↦ hnot (Finset.mem_filter.mpr ⟨hpP, hge⟩)
      have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hpP).two_le
      rw [hinner_zero p hpP fun hlow ↦ not_le_of_gt hpw (max_le hp2 (by
        rw [Real.rpow_def_of_pos hz_pos, ← Real.exp_log (by linarith : (0 : ℝ) < p)]
        exact Real.exp_le_exp.mpr (by linarith))), mul_zero]
    have hp_restrict :
        (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
          ∑ a ∈ (Qgt p).divisors with
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) ≤
          (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
            g p * ∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
            (Xj ^ (ms + 2 * j) / ((ms + 2 * j).factorial : ℝ)) := by
      rw [hvanish, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp_flt ↦ ?_
      rcases Finset.mem_filter.mp hp_flt with ⟨hpP, hwp⟩
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hgp p hpP).1 (Finset.prod_nonneg fun q hq ↦
        (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
      have hQgt_pf : (Qgt p).primeFactors = P.primeFactors.filter (p < ·) :=
        Nat.primeFactors_prod fun _ hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have ha_mult := sum_divisors_card_primeFactors_le_pow_div_factorial
        (hP.squarefree_of_dvd (prod_primeFactors_gt_dvd' hP p))
        (hdim.2.2.1.mono_dvd (prod_primeFactors_gt_dvd' hP p))
        (fun q hq ↦ (hgp q (Finset.mem_filter.mp (hQgt_pf ▸ hq)).1).1) (ms + 2 * j)
      have hsum_q_le : (∑ q ∈ (Qgt p).primeFactors, g q) ≤ Xj := by
        rw [hQgt_pf]
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
            hwp.trans (Nat.cast_le.mpr (Finset.mem_filter.mp hq).2.le)⟩)
          fun q hq _ ↦ (hgp q (Finset.mem_filter.mp hq).1).1).trans
          ((sum_primeFactors_ge_le_of_isOneSidedSieveDimension hdim hpz hw2 hwz).trans
            hlog_ratio_Xj)
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
          (Finset.mem_filter.mp ha).2.2⟩)
        fun a ha _ ↦ nonneg_of_isOneSidedSieveDimension_of_dvd' hP hdim
          ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1).trans
            (prod_primeFactors_gt_dvd' hP p))).trans (ha_mult.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun q hq ↦
          (hgp q (Finset.mem_filter.mp (hQgt_pf ▸ hq)).1).1) hsum_q_le _) (by positivity)))
    have htele' := (sum_mul_prod_lt_ge_le_of_isOneSidedSieveDimension hdim hpz hw2 hwz).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hprod_Xj 1) hVP_nn)
    exact hp_restrict.trans ((mul_le_mul_of_nonneg_right htele'
      (div_nonneg (pow_nonneg hXj_nn _) (by positivity))).trans_eq (by ring))

/-- Master Buchstab-error bound for the Rosser--Iwaniec beta-sieve at any admissible parameter
$\beta > 1$ satisfying $\kappa \log((\beta + 1)/(\beta - 1)) \le 2 \log(9/7)$ and
$s \ge \beta + 1$: the local-density sum approximates $\prod_{p \mid P} (1 - g(p))$ within
$450 \exp(\beta + 1 - s) K^5 \prod_{p \mid P} (1 - g(p))$. -/
theorem abs_sum_divisors_betaSieveWeight_mul_sub_prod_le_of_admissible (upper : Bool) {P : ℕ}
    (hP : Squarefree P) {g : ℕ → ℝ} {κ K z s D β : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hβ1 : 1 < β) (hs : β + 1 ≤ s) (hD : z ^ s ≤ D)
    (hadm : κ * Real.log ((β + 1) / (β - 1)) ≤ 2 * Real.log (9 / 7)) :
    |(∑ d ∈ P.divisors, betaSieveWeight upper P D β d * g d) -
      (∏ p ∈ P.primeFactors, (1 - g p))| ≤
      450 * Real.exp (β + 1 - s) * K ^ 5 * ∏ p ∈ P.primeFactors, (1 - g p) := by
  have hK : 1 ≤ K := hdim.2.1
  have hg : IsMultiplicativeOnDivisors P g := hdim.2.2.1
  have hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1 := hdim.2.2.2.1
  have hz_pos : 0 < z := by linarith
  have hD_pos : 0 < D := (Real.rpow_pos_of_pos hz_pos s).trans_le hD
  -- Step 1: rewrite the sieve error via the Buchstab boundary identity.
  rw [sum_divisors_betaSieveWeight_mul_sub_prod hP D β hg, abs_mul,
    show |(if upper then (1 : ℝ) else -1)| = 1 by cases upper <;> norm_num, one_mul]
  let Qgt : ℕ → ℕ := fun p ↦ ∏ q ∈ P.primeFactors with p < q, q
  rw [abs_of_nonneg (Finset.sum_nonneg fun p hpP ↦ mul_nonneg (mul_nonneg (hgp p hpP).1
    (Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
    (Finset.sum_nonneg fun a ha ↦ nonneg_of_isOneSidedSieveDimension_of_dvd' hP hdim
      ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1).trans
        (prod_primeFactors_gt_dvd' hP p))))]
  -- Step 2: determine the minimal active prime-factor cardinality `ms` and verify `s - ms ≥ β - 1`.
  let par : ℕ := if upper then 0 else 1
  let k₀ : ℕ := if s < (par : ℝ) + (β + 1) then 0 else ⌊(s - (β + 1) - (par : ℝ)) / 2⌋₊ + 1
  let ms : ℕ := 2 * k₀ + par
  have hms_gt : s < (ms : ℝ) + (β + 1) := by
    simp only [ms, k₀]
    split_ifs <;> push_cast
    · linarith
    · linarith [Nat.lt_floor_add_one ((s - (β + 1) - (par : ℝ)) / 2)]
  have hneg_ms_le : -(ms : ℝ) ≤ β + 1 - s := by linarith
  have hk₀_min : ∀ k < k₀, (2 * (k : ℝ) + (par : ℝ)) + (β + 1) ≤ s := fun k hk ↦ by
    simp only [k₀] at hk
    split_ifs at hk with hlt
    · omega
    · linarith [(Nat.cast_le.mpr (show k ≤ ⌊(s - (β + 1) - (par : ℝ)) / 2⌋₊ by omega)).trans
        (Nat.floor_le (div_nonneg (by linarith) (by norm_num)))]
  have hlo : β - 1 ≤ s - (ms : ℝ) := by
    by_cases hk0 : k₀ = 0
    · have hpar1 : par = 1 := by
        by_contra hpar0
        have hup : upper = true := by cases upper <;> simp [par] at hpar0 ⊢
        simp only [k₀, par, hup, ↓reduceIte, Nat.cast_zero, zero_add] at hk0
        split_ifs at hk0 with hlt
        linarith
      have hms1 : ms = 1 := by simp [ms, hk0, hpar1]
      rw [hms1, Nat.cast_one]
      linarith
    · have hprev := hk₀_min (k₀ - 1) (by omega)
      have hms_eq : (ms : ℝ) = 2 * ((k₀ - 1 : ℕ) : ℝ) + (par : ℝ) + 2 := by
        simp only [ms]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Nat.pos_of_ne_zero hk0),
          Nat.cast_one]
        ring
      linarith
  have hno_small :
      ∀ p ∈ P.primeFactors, ∀ a ∈ (Qgt p).divisors,
        IsBetaSieveStoppedPair upper D β a p → ms ≤ a.primeFactors.card :=
    fun p hpP a haQ hstop ↦ by
      by_contra hlt_ms
      have hpar_a := hstop.2.2.1
      obtain ⟨k, hk_eq⟩ : ∃ k, a.primeFactors.card = 2 * k + par := by
        cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, par] at hpar_a ⊢ <;>
          rcases hpar_a with ⟨k, hk⟩ <;> exact ⟨k, by omega⟩
      have hle_s := hk₀_min k (by simp only [ms] at hlt_ms; omega)
      have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd' hP p)
      have hlog0 := mul_log_le_of_isBetaSieveStoppedPair hD_pos hz_pos hβ1 hD hstop 0
        (Nat.zero_le _) fun q hq ↦ hpz q (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP,
            hP.ne_zero⟩)
      simp only [_root_.pow_zero, one_mul, mul_zero, tsub_zero] at hlog0
      have hlt_log : (β + 1) * Real.log (p : ℝ) < (β + 1) * Real.log z :=
        mul_lt_mul_of_pos_left (Real.log_lt_log (by exact_mod_cast hstop.2.1.pos) (hpz p hpP))
          (by linarith)
      have hcard_r : (a.primeFactors.card : ℝ) + (β + 1) ≤ s := by
        rw [hk_eq]
        push_cast
        exact hle_s
      nlinarith [Real.log_pos (by linarith : 1 < z)]
  -- Step 3: decompose stopped pairs by `ω(a) = ms + 2j` and apply the slice bound.
  let M := P.primeFactors.card + 1
  have hcard_decomp :
      ∀ p ∈ P.primeFactors,
        (∑ a ∈ (Qgt p).divisors with IsBetaSieveStoppedPair upper D β a p, g a) ≤
          ∑ j ∈ Finset.range M, ∑ a ∈ (Qgt p).divisors with
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a :=
    fun p hpP ↦ by
      have hsub :
          ((Qgt p).divisors.filter fun a ↦ IsBetaSieveStoppedPair upper D β a p) ⊆
            (Finset.range M).biUnion fun j ↦ (Qgt p).divisors.filter fun a ↦
              IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haQ, hstop⟩
        have hge := hno_small p hpP a haQ hstop
        have hpar_a := hstop.2.2.1
        obtain ⟨j, hj_eq⟩ : ∃ j, a.primeFactors.card = ms + 2 * j := by
          cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, ms, par] at hpar_a hge ⊢ <;>
            rcases hpar_a with ⟨k, hk⟩ <;> exact ⟨k - k₀, by omega⟩
        have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd' hP p)
        have hcard_le : a.primeFactors.card ≤ P.primeFactors.card :=
          Finset.card_le_card fun q hq ↦ Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP,
              hP.ne_zero⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by simp only [M]; omega),
          Finset.mem_filter.mpr ⟨haQ, hstop, hj_eq⟩⟩
      rw [← Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun a h1 h2 ↦ hne
        (by have e1 := (Finset.mem_filter.mp h1).2.2; have e2 := (Finset.mem_filter.mp h2).2.2
            omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦ by
        rcases Finset.mem_biUnion.mp ha with ⟨_, _, ha'⟩
        exact nonneg_of_isOneSidedSieveDimension_of_dvd' hP hdim
          ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha').1).trans
            (prod_primeFactors_gt_dvd' hP p))
  have hswap :
      (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
        ∑ a ∈ (Qgt p).divisors with IsBetaSieveStoppedPair upper D β a p, g a) ≤
        ∑ j ∈ Finset.range M, ∑ p ∈ P.primeFactors,
          g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
            ∑ a ∈ (Qgt p).divisors with
              IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a := by
    rw [← Finset.sum_comm]
    refine Finset.sum_le_sum fun p hpP ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcard_decomp p hpP)
      (mul_nonneg (hgp p hpP).1 (Finset.prod_nonneg fun q hq ↦
        (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
  -- Step 4: sum the slice bounds via `admissible_series_le` and `-ms ≤ β + 1 - s`.
  set VP := ∏ q ∈ P.primeFactors, (1 - g q)
  have hVP_nn : 0 ≤ VP := Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le
  refine hswap.trans ((Finset.sum_le_sum fun j _ ↦
    betaSieve_stoppedPair_slice_le_of_admissible upper hP hdim hz hpz hβ1 hD hadm ms j hlo).trans
    ?_)
  rw [← Finset.mul_sum]
  have hser :
      (∑ j ∈ Finset.range M,
        (Real.exp (Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ)) - 1) *
          (Real.log K + 2 * Real.log (9 / 7) * (j + 1 : ℝ)) ^ (ms + 2 * j) /
            ((ms + 2 * j).factorial : ℝ)) ≤
        450 * Real.exp (β + 1 - s) * K ^ 5 :=
    (admissible_series_le hK ms M).trans (by gcongr)
  exact (mul_le_mul_of_nonneg_left hser hVP_nn).trans_eq (by ring)

/-- Admissible Fundamental Lemma of the Beta-Sieve (upper local-density upper bound). -/
theorem sum_divisors_betaSieveWeight_true_mul_le_of_admissible {P : ℕ} (hP : Squarefree P)
    {g : ℕ → ℝ} {κ K z s D β : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hβ1 : 1 < β) (hs : β + 1 ≤ s) (hD : z ^ s ≤ D)
    (hadm : κ * Real.log ((β + 1) / (β - 1)) ≤ 2 * Real.log (9 / 7)) :
    ∑ d ∈ P.divisors, betaSieveWeight true P D β d * g d ≤
      (1 + 450 * Real.exp (β + 1 - s) * K ^ 5) * ∏ p ∈ P.primeFactors, (1 - g p) := by
  linarith [(abs_le.mp (abs_sum_divisors_betaSieveWeight_mul_sub_prod_le_of_admissible true hP
    hdim hz hpz hβ1 hs hD hadm)).2]

/-- Admissible Fundamental Lemma of the Beta-Sieve (lower local-density lower bound). -/
theorem le_sum_divisors_betaSieveWeight_false_mul_of_admissible {P : ℕ} (hP : Squarefree P)
    {g : ℕ → ℝ} {κ K z s D β : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hβ1 : 1 < β) (hs : β + 1 ≤ s) (hD : z ^ s ≤ D)
    (hadm : κ * Real.log ((β + 1) / (β - 1)) ≤ 2 * Real.log (9 / 7)) :
    (1 - 450 * Real.exp (β + 1 - s) * K ^ 5) * (∏ p ∈ P.primeFactors, (1 - g p)) ≤
      ∑ d ∈ P.divisors, betaSieveWeight false P D β d * g d := by
  linarith [(abs_le.mp (abs_sum_divisors_betaSieveWeight_mul_sub_prod_le_of_admissible false hP
    hdim hz hpz hβ1 hs hD hadm)).1]

private lemma log_le_sub_inv_div_two {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ (t - t⁻¹) / 2 := by
  let ϕ : ℝ → ℝ := fun u ↦ (u - u⁻¹) / 2 - Real.log u
  have hcont : ContinuousOn ϕ (Set.Ici 1) := by
    have hinv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.Ici 1) :=
      continuousOn_inv₀.mono fun u (hu : (1 : ℝ) ≤ u) ↦ (zero_lt_one.trans_le hu).ne'
    have hlog : ContinuousOn Real.log (Set.Ici 1) :=
      Real.continuousOn_log.mono fun u (hu : (1 : ℝ) ≤ u) ↦ (zero_lt_one.trans_le hu).ne'
    exact ((continuousOn_id.sub hinv).div_const 2).sub hlog
  have hderiv :
      ∀ u ∈ interior (Set.Ici (1 : ℝ)),
        HasDerivWithinAt ϕ ((1 + u⁻¹ ^ 2) / 2 - u⁻¹) (interior (Set.Ici (1 : ℝ))) u := by
    intro u hu
    rw [interior_Ici] at hu
    have hu0 : u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
    have hd1 : HasDerivAt (fun x : ℝ ↦ (x - x⁻¹) / 2) ((1 + u⁻¹ ^ 2) / 2) u := by
      simpa [sub_neg_eq_add] using ((hasDerivAt_id u).sub (hasDerivAt_inv hu0)).div_const 2
    exact (hd1.sub (Real.hasDerivAt_log hu0)).hasDerivWithinAt
  have hnn : ∀ u ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ (1 + u⁻¹ ^ 2) / 2 - u⁻¹ := fun u _ ↦ by
    nlinarith [sq_nonneg (1 - u⁻¹)]
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hcont hderiv hnn
  have hle := hmono (by norm_num : (1 : ℝ) ∈ Set.Ici 1) ht ht
  simp only [ϕ, inv_one, sub_self, zero_div, Real.log_one] at hle
  linarith

/-- Sufficient admissibility criterion: whenever $\kappa \ge 2$ and $\beta \ge 4\kappa$, one has
$\kappa \log((\beta + 1)/(\beta - 1)) \le 2 \log(9/7)$. -/
theorem admissible_of_four_mul_le_of_two_le {κ β : ℝ} (hκ : 2 ≤ κ) (hβ : 4 * κ ≤ β) :
    κ * Real.log ((β + 1) / (β - 1)) ≤ 2 * Real.log (9 / 7) := by
  -- Step 1: check continuity and derivative of `x ↦ x * log ((4x + 1)/(4x - 1))` on `[2, ∞)`.
  let f : ℝ → ℝ := fun x ↦ x * Real.log ((4 * x + 1) / (4 * x - 1))
  have hcont : ContinuousOn f (Set.Ici 2) := by
    refine continuousOn_id.mul (Real.continuousOn_log.comp ?_ fun x (hx : (2 : ℝ) ≤ x) ↦ ?_)
    · exact ContinuousOn.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
        ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
        fun x (hx : (2 : ℝ) ≤ x) ↦ (show (0 : ℝ) < 4 * x - 1 by linarith).ne'
    · exact (_root_.div_pos (by linarith) (by linarith)).ne'
  have hderiv :
      ∀ x ∈ interior (Set.Ici (2 : ℝ)),
        HasDerivWithinAt f
          (Real.log ((4 * x + 1) / (4 * x - 1)) - 8 * x / (16 * x ^ 2 - 1))
          (interior (Set.Ici (2 : ℝ))) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx2 : 2 < x := hx
    have hnum_pos : 0 < 4 * x + 1 := by linarith
    have hden_pos : 0 < 4 * x - 1 := by linarith
    have hq_pos : 0 < (4 * x + 1) / (4 * x - 1) := _root_.div_pos hnum_pos hden_pos
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t + 1) 4 x := by
      simpa using ((hasDerivAt_id x).const_mul 4).add_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ 4 * t - 1) 4 x := by
      simpa using ((hasDerivAt_id x).const_mul 4).sub_const 1
    have hq : HasDerivAt (fun t : ℝ ↦ (4 * t + 1) / (4 * t - 1)) (-8 / (4 * x - 1) ^ 2) x := by
      refine (h1.div h2 hden_pos.ne').congr_deriv ?_
      ring
    have hl :
        HasDerivAt (fun t : ℝ ↦ Real.log ((4 * t + 1) / (4 * t - 1)))
          (-8 / (16 * x ^ 2 - 1)) x := by
      refine (hq.log hq_pos.ne').congr_deriv ?_
      rw [show 16 * x ^ 2 - 1 = (4 * x + 1) * (4 * x - 1) by ring]
      field_simp [hnum_pos.ne', hden_pos.ne']
    refine (((hasDerivAt_id x).mul hl).congr_deriv ?_).hasDerivWithinAt
    simp only [id_eq, one_mul]
    ring
  -- Step 2: deduce antitonicity on `[2, ∞)` from `log t ≤ (t - t⁻¹) / 2`.
  have hnp :
      ∀ x ∈ interior (Set.Ici (2 : ℝ)),
        Real.log ((4 * x + 1) / (4 * x - 1)) - 8 * x / (16 * x ^ 2 - 1) ≤ 0 := by
    intro x hx
    rw [interior_Ici] at hx
    have hx2 : 2 < x := hx
    have hge1 : 1 ≤ (4 * x + 1) / (4 * x - 1) := (one_le_div (by linarith)).mpr (by linarith)
    have hid :
        8 * x / (16 * x ^ 2 - 1) =
          ((4 * x + 1) / (4 * x - 1) - ((4 * x + 1) / (4 * x - 1))⁻¹) / 2 := by
      have hne1 : 4 * x + 1 ≠ 0 := by linarith
      have hne2 : 4 * x - 1 ≠ 0 := by linarith
      rw [show 16 * x ^ 2 - 1 = (4 * x + 1) * (4 * x - 1) by ring]
      field_simp [hne1, hne2]
      ring
    linarith [log_le_sub_inv_div_two hge1]
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 2) hcont hderiv hnp
  have hfκ : f κ ≤ 2 * Real.log (9 / 7) := by
    have hle := hanti (by norm_num : (2 : ℝ) ∈ Set.Ici 2) hκ hκ
    simpa [f, show (4 * (2 : ℝ) + 1) / (4 * (2 : ℝ) - 1) = 9 / 7 by norm_num] using hle
  -- Step 3: conclude by monotonicity in `β ≥ 4 * κ`.
  have hfrac : (β + 1) / (β - 1) ≤ (4 * κ + 1) / (4 * κ - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hpos_frac : 0 < (β + 1) / (β - 1) := _root_.div_pos (by linarith) (by linarith)
  have hlog_le : Real.log ((β + 1) / (β - 1)) ≤ Real.log ((4 * κ + 1) / (4 * κ - 1)) :=
    Real.log_le_log hpos_frac hfrac
  exact (mul_le_mul_of_nonneg_left hlog_le (by linarith)).trans hfκ

/-- Sufficient admissibility criterion at sieve dimension $\kappa = 2$: for every $\beta \ge 8$,
$2 \log((\beta + 1)/(\beta - 1)) \le 2 \log(9/7)$. -/
theorem admissible_of_kappa_eq_two_of_eight_le {β : ℝ} (hβ : 8 ≤ β) :
    (2 : ℝ) * Real.log ((β + 1) / (β - 1)) ≤ 2 * Real.log (9 / 7) :=
  admissible_of_four_mul_le_of_two_le le_rfl (by linarith)

-- Joint non-vacuity sanity check on `P = 2`, `g(2) = 1 / 2`, `κ = 2`, `β = 8`, `z = 3`, `s = 9`.
example :
    ∃ (K : ℝ), 1 ≤ K ∧
      |(∑ d ∈ (2 : ℕ).divisors,
          betaSieveWeight true 2 ((3 : ℝ) ^ (9 : ℝ)) 8 d *
            (if d = 1 then 1 else if d = 2 then (1 / 2 : ℝ) else 0)) -
        ∏ p ∈ (2 : ℕ).primeFactors,
          (1 - (if p = 1 then 1 else if p = 2 then (1 / 2 : ℝ) else 0))| ≤
        450 * Real.exp (8 + 1 - 9) * K ^ 5 *
          ∏ p ∈ (2 : ℕ).primeFactors,
            (1 - (if p = 1 then 1 else if p = 2 then (1 / 2 : ℝ) else 0)) := by
  let g : ℕ → ℝ := fun d ↦ if d = 1 then 1 else if d = 2 then 1 / 2 else 0
  have hm : IsMultiplicativeOnDivisors 2 g := by
    refine ⟨by simp [g], fun a b ha hb hcop ↦ ?_⟩
    have ha' : a = 1 ∨ a = 2 := by
      simpa [show (2 : ℕ).divisors = {1, 2} by decide] using Nat.mem_divisors.mpr ⟨ha, by decide⟩
    have hb' : b = 1 ∨ b = 2 := by
      simpa [show (2 : ℕ).divisors = {1, 2} by decide] using Nat.mem_divisors.mpr ⟨hb, by decide⟩
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · simp [g]
    · simp [g]
    · simp [g]
    · exact absurd hcop (by decide)
  have hgp : ∀ p ∈ (2 : ℕ).primeFactors, 0 ≤ g p ∧ g p < 1 := by
    intro p hp
    rw [Nat.prime_two.primeFactors, Finset.mem_singleton] at hp
    subst hp
    simp only [g]
    norm_num
  have hle : ∀ p ∈ (2 : ℕ).primeFactors, (1 - g p)⁻¹ ≤ 1 + 2 / (p : ℝ) + 0 / (p : ℝ) ^ 2 := by
    intro p hp
    rw [Nat.prime_two.primeFactors, Finset.mem_singleton] at hp
    subst hp
    simp only [g]
    norm_num
  have hdim := isOneSidedSieveDimension_of_inv_one_sub_le zero_lt_two le_rfl hm hgp hle
  refine ⟨Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 0), hdim.2.1,
    abs_sum_divisors_betaSieveWeight_mul_sub_prod_le_of_admissible true
      (Nat.prime_two.squarefree) hdim (by norm_num) ?_ (by norm_num) (by norm_num) le_rfl
      (admissible_of_kappa_eq_two_of_eight_le le_rfl)⟩
  intro p hp
  rw [Nat.prime_two.primeFactors, Finset.mem_singleton] at hp
  subst hp
  norm_num

end Nat
