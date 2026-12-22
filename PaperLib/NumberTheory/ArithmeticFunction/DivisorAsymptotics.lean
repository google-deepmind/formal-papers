/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Primorial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-!
# Pointwise Asymptotics of Prime-Factor Counts and the Divisor Function

Elementary, unconditional pointwise bounds and maximal-order asymptotics for $\Omega(N)$
(`ArithmeticFunction.cardFactors`), $\omega(N) = \#N.\mathrm{primeFactors}$, and
$\log \tau(N) = \log(\#N.\mathrm{divisors})$, together with Chebyshev--primorial optimality lower
bounds and shifted prime-exponent product envelopes. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* **Base-$2$ prime-factor bounds**: `Nat.two_pow_cardFactors_le`,
  `Nat.cardFactors_le_log_div_log_two`, `Nat.cardFactors_two_pow_eq_log_div_log_two`,
  `Nat.not_cardFactors_isBigO_log_div_log_log`,
  `Nat.two_pow_card_primeFactors_le_prod_primeFactors`, `Nat.two_pow_card_primeFactors_le_self`,
  and `Nat.card_primeFactors_le_log_div_log_two`.
* **Maximal order of $\omega(N)$**: `Nat.card_primeFactors_le_three_mul_log_div_log_log`,
  `Nat.not_card_primeFactors_le_mul_log_div_log_log_two`,
  `Nat.eventually_card_primeFactors_le_one_add_mul_log_div_log_log`,
  `Nat.card_primeFactors_isBigO_log_div_log_log`, and `Nat.card_primeFactors_isLittleO_log`.
* **Hardy--Wright Theorem 317 (Wigert's bound) and primorial optimality**:
  `Nat.log_card_divisors_eq_sum_primeFactors`,
  `Nat.log_card_divisors_le_eight_mul_log_div_log_log`,
  `Nat.not_log_card_divisors_le_mul_log_div_log_log_two`,
  `Nat.eventually_log_card_divisors_le_log_two_add_mul_log_div_log_log`,
  `Nat.log_card_divisors_isBigO_log_div_log_log`, `Nat.log_card_divisors_isLittleO_log`,
  `Nat.half_mul_log_div_log_log_le_card_primeFactors_primorial`,
  `Nat.log_two_div_two_mul_log_div_log_log_le_log_card_divisors_primorial`,
  `Nat.not_card_primeFactors_isLittleO_log_div_log_log`, and
  `Nat.not_log_card_divisors_isLittleO_log_div_log_log`.
* **Prime-exponent products and sub-polynomial envelopes**:
  `Nat.prod_primeFactors_factorization_le_card_divisors`,
  `Nat.prod_primeFactors_factorization_add_le`,
  `Nat.prod_primeFactors_factorization_add_le_pow_mul_card_divisors`,
  `Nat.card_primeFactors_add_log_divisors_isBigO_log_div_log_log`,
  `Nat.card_primeFactors_add_log_divisors_isLittleO_log`,
  `Nat.tendsto_card_primeFactors_add_log_divisors_div_log`,
  `Nat.pow_card_primeFactors_mul_card_divisors_le_rpow_div_log_log`,
  `Nat.eventually_pow_card_primeFactors_mul_card_divisors_pow_le_rpow`,
  `Nat.exists_pos_pow_card_primeFactors_mul_card_divisors_pow_le_mul_rpow`,
  `Nat.exists_pos_mul_rpow_neg_le_inv_primeFactors_mul_divisors_pow`, and
  `Nat.exists_pos_mul_rpow_neg_le_inv_primeFactors_mul_divisors`.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, Theorem 317, `doi:10.1093/oso/9780199219858.001.0001`.
* S. Ramanujan, *Highly Composite Numbers*, Proc. London Math. Soc. **s2-14** (1915), 347–409,
  `doi:10.1112/plms/s2_14.1.347`.
* R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge University Press, 1988,
  `doi:10.1017/cbo9780511566004`.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  `doi:10.1007/978-3-662-28579-4`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., American
  Mathematical Society, 2015, `doi:10.1090/gsm/163`.
* Manik Dhar, *The Kakeya Set Conjecture for $\mathbb{Z}/N\mathbb{Z}$ for general $N$*,
  arXiv:2110.14889 (2021) (source licensed under CC BY 4.0).

## Tags

prime factors, divisor function, Wigert bound, Hardy-Wright Theorem 317, primorial
-/

public section

open Filter Finset Asymptotics

namespace Nat

/-! ### Internal Real-Logarithm and Threshold-Splitting Helpers -/

private lemma factorization_pos_of_mem_primeFactors {N p : ℕ} (hp : p ∈ N.primeFactors) :
    0 < N.factorization p :=
  (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.mem_primeFactors.mp hp).2.1

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr
    (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hx)

private lemma mul_log_two_div_log_log_two_neg {c : ℝ} (hc : 0 < c) :
    c * Real.log (2 : ℝ) / Real.log (Real.log (2 : ℝ)) < 0 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  exact div_neg_of_pos_of_neg (mul_pos hc hlog2)
    (Real.log_neg hlog2 (lt_trans Real.log_two_lt_d9 (by norm_num)))

private lemma log_le_half_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' two_ne_zero] at h1
  linarith [Real.log_two_lt_d9]

private lemma sqrt_mul_log_le_of_one_lt {L : ℝ} (hL : 1 < L) :
    Real.sqrt L * Real.log L ≤ L := by
  have hL_pos : 0 < L := zero_lt_one.trans hL
  set s := Real.sqrt L
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hL_pos
  have hll_le : Real.log L ≤ s := by
    linarith [Real.log_sqrt hL_pos.le, log_le_half_of_pos hs_pos]
  exact (mul_le_mul_of_nonneg_left hll_le hs_pos.le).trans_eq (Real.mul_self_sqrt hL_pos.le)

private lemma sqrt_mul_sq_log_le_four_mul_of_one_lt {L : ℝ} (hL : 1 < L) :
    Real.sqrt L * (Real.log L) ^ 2 ≤ 4 * L := by
  have hL_pos : 0 < L := zero_lt_one.trans hL
  set s := Real.sqrt L
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hL_pos
  set t := Real.sqrt s
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
  have hll_le : Real.log L ≤ 2 * t := by
    linarith [Real.log_sqrt hL_pos.le, Real.log_sqrt hs_pos.le, log_le_half_of_pos ht_pos]
  have hsq : (Real.log L) ^ 2 ≤ 4 * s :=
    (pow_le_pow_left₀ (Real.log_pos hL).le hll_le 2).trans_eq
      (by rw [mul_pow, sq t, Real.mul_self_sqrt hs_pos.le]; ring)
  exact (mul_le_mul_of_nonneg_left hsq hs_pos.le).trans_eq
    (by rw [← mul_left_comm, Real.mul_self_sqrt hL_pos.le])

private lemma card_filter_primeFactors_le_real (N : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ((N.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ X).card : ℝ) ≤ X := by
  have hsub : (N.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ X) ⊆ Finset.Icc 1 ⌊X⌋₊ := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le,
      Nat.le_floor (Finset.mem_filter.mp hp).2⟩
  exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc]))).trans
    (Nat.floor_le hX)

private lemma card_primeFactors_le_add_log_div_log {N : ℕ} (hN : 1 ≤ N) {X : ℝ} (hX : 1 < X) :
    (N.primeFactors.card : ℝ) ≤ X + Real.log (N : ℝ) / Real.log X := by
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX
  set S₁ := N.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ X
  set S₂ := N.primeFactors.filter fun p : ℕ ↦ ¬ (p : ℝ) ≤ X
  have hsplit : (N.primeFactors.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (fun p : ℕ ↦ (p : ℝ) ≤ X)).symm
  have hS₂ : (S₂.card : ℝ) * Real.log X ≤ Real.log (N : ℝ) := by
    calc
      (S₂.card : ℝ) * Real.log X = ∑ _p ∈ S₂, Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S₂, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp ↦
          Real.log_le_log hX_pos (not_le.mp (Finset.mem_filter.mp hp).2).le
      _ = Real.log (∏ p ∈ S₂, (p : ℝ)) := (Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero).symm
      _ ≤ Real.log (N : ℝ) := by
          have hdvd : (∏ p ∈ S₂, p) ∣ N :=
            (Finset.prod_dvd_prod_of_subset S₂ N.primeFactors id (Finset.filter_subset _ _)).trans
              (Nat.prod_primeFactors_dvd N)
          have hpos : 0 < ∏ p ∈ S₂, p := Finset.prod_pos fun p hp ↦
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
          rw [← Nat.cast_prod]
          exact Real.log_le_log (Nat.cast_pos.mpr hpos)
            (by exact_mod_cast Nat.le_of_dvd hN hdvd)
  rw [hsplit]
  exact _root_.add_le_add (card_filter_primeFactors_le_real N hX_pos.le : (S₁.card : ℝ) ≤ X)
    ((le_div_iff₀ hlogX_pos).mpr hS₂)

private lemma log_div_log_log_isLittleO_log :
    (fun N : ℕ ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) =o[atTop]
      fun N : ℕ ↦ Real.log (N : ℝ) := by
  refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN hlog0
    exact absurd hlog0 (Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)).ne'
  · refine (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hL : 0 < Real.log (N : ℝ) :=
      zero_lt_one.trans (one_lt_log_of_three_le (by exact_mod_cast hN))
    simp only [Function.comp_apply]
    rw [div_div, mul_comm (Real.log (Real.log (N : ℝ))), ← div_div, div_self hL.ne', one_div]

private lemma div_log_mono_of_three_le {u v : ℝ} (hu : 3 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hlog_u : 1 < Real.log u := one_lt_log_of_three_le hu
  have hlog_v : 0 < Real.log v := (zero_lt_one.trans hlog_u).trans_le (Real.log_le_log hu_pos huv)
  have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at h1
  have h2 : v / u - 1 ≤ (v / u - 1) * Real.log u :=
    le_mul_of_one_le_right (_root_.sub_nonneg.mpr ((one_le_div hu_pos).mpr huv)) hlog_u.le
  rw [div_le_div_iff₀ (zero_lt_one.trans hlog_u) hlog_v]
  have h4 := mul_le_mul_of_nonneg_left (by linarith : Real.log v ≤ v / u * Real.log u) hu_pos.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hu_pos.ne'] at h4

private lemma not_isLittleO_log_div_log_log_of_primorial_ge {f : ℕ → ℝ} (hf_nn : ∀ n, 7 ≤ n →
    0 ≤ f (primorial n)) {c : ℝ} (hc : 0 < c) (hlo : ∀ n, 7 ≤ n →
    c * Real.log (primorial n : ℝ) / Real.log (Real.log (primorial n : ℝ)) ≤ f (primorial n)) :
    ¬ (f =o[atTop] fun N ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
  intro ho
  have htend : Tendsto primorial atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_primorial_self) tendsto_id
  have hcomp := htend.eventually (ho.def (half_pos hc))
  obtain ⟨n, hn7, hsmall⟩ := (eventually_ge_atTop 7 |>.and hcomp).exists
  have hp3 : 3 ≤ primorial n := (by decide : 3 ≤ primorial 7).trans (primorial_mono hn7)
  have hL1 : 1 < Real.log (primorial n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast hp3)
  have hratio_pos : 0 < Real.log (primorial n : ℝ) / Real.log (Real.log (primorial n : ℝ)) :=
    _root_.div_pos (zero_lt_one.trans hL1) (Real.log_pos hL1)
  rw [Real.norm_of_nonneg (hf_nn n hn7), Real.norm_of_nonneg hratio_pos.le] at hsmall
  have hlo_n := hlo n hn7
  rw [mul_div_assoc] at hlo_n
  nlinarith

/-! ### Base-$2$ Logarithmic Bounds on $\Omega(N)$ and $\omega(N)$ -/

section PrimeFactorLogBounds

/-- For every integer $N \ge 1$, the total number of prime factors $\Omega(N)$ counted with
multiplicity satisfies $2^{\Omega(N)} \le N$. -/
theorem two_pow_cardFactors_le {N : ℕ} (hN : 1 ≤ N) :
    2 ^ ArithmeticFunction.cardFactors N ≤ N := by
  have hN0 : N ≠ 0 := by omega
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, N.support_factorization,
    ← Finset.prod_pow_eq_pow_sum]
  exact (Finset.prod_le_prod fun p hp ↦
    Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _).trans_eq
    (Nat.prod_primeFactors_pow_factorization hN0).symm

/-- For every integer $N \ge 1$, the total prime-factor multiplicity $\Omega(N)$ satisfies
$\Omega(N) \le \log N / \log 2$. -/
theorem cardFactors_le_log_div_log_two {N : ℕ} (hN : 1 ≤ N) :
    (ArithmeticFunction.cardFactors N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  have hpow : (2 : ℝ) ^ ArithmeticFunction.cardFactors N ≤ (N : ℝ) := by
    exact_mod_cast two_pow_cardFactors_le hN
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow

/-- Along powers of $2$, the inequality $\Omega(N) \le \log N / \log 2$ holds with equality: for
every $k \in \mathbb{N}$, $\Omega(2^k) = \log(2^k) / \log 2$. -/
theorem cardFactors_two_pow_eq_log_div_log_two (k : ℕ) :
    (ArithmeticFunction.cardFactors (2 ^ k) : ℝ) = Real.log ((2 ^ k : ℕ) : ℝ) / Real.log 2 := by
  rw [ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- In contrast to $\omega(N)$, the total prime-factor multiplicity $\Omega(N)$ is not
$O(\log N / \log \log N)$ as $N \to \infty$, because $\Omega(2^k) = k$ along powers of $2$. -/
theorem not_cardFactors_isBigO_log_div_log_log :
    ¬ ((fun N : ℕ ↦ (ArithmeticFunction.cardFactors N : ℝ)) =O[atTop]
        fun N ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
  intro hO
  obtain ⟨C, _, hC⟩ := (hO.comp_tendsto (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hlim : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) * Real.log 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two))
  obtain ⟨k, hk2, hk_bound, hk_large⟩ := (eventually_ge_atTop 2 |>.and (hC.and
    (hlim.eventually_gt_atTop (C * Real.log 2)))).exists
  simp only [Function.comp_apply, ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hk_bound
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hll_pos : 0 < Real.log ((k : ℝ) * Real.log 2) := Real.log_pos (by
    have hk2_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    nlinarith [Real.log_two_gt_d9])
  rw [Real.norm_of_nonneg hk_pos.le, Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc, le_div_iff₀ hll_pos] at hk_bound
  linarith [le_of_mul_le_mul_left (by linarith : (k : ℝ) * Real.log ((k : ℝ) * Real.log 2) ≤
    (k : ℝ) * (C * Real.log 2)) hk_pos]

/-- For every natural number $N$, $2^{\omega(N)} \le \prod_{p \in N.\mathrm{primeFactors}} p$. -/
theorem two_pow_card_primeFactors_le_prod_primeFactors (N : ℕ) :
    2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le

/-- For every integer $N \ge 1$, $2^{\omega(N)} \le N$. -/
theorem two_pow_card_primeFactors_le_self {N : ℕ} (hN : 1 ≤ N) :
    2 ^ N.primeFactors.card ≤ N :=
  (two_pow_card_primeFactors_le_prod_primeFactors N).trans
    (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))

/-- For every integer $N \ge 1$, the number of distinct prime factors $\omega(N)$ satisfies
$\omega(N) \le \log N / \log 2$. -/
theorem card_primeFactors_le_log_div_log_two {N : ℕ} (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have hle : N.primeFactors.card ≤ ArithmeticFunction.cardFactors N := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, N.support_factorization,
      Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp ↦
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (N.support_factorization.symm ▸ hp))
  exact (Nat.cast_le.mpr hle).trans (cardFactors_le_log_div_log_two hN)

end PrimeFactorLogBounds

/-! ### Maximal Order of $\omega(N)$ -/

section DistinctPrimeFactorAsymptotics

/-- Explicit uniform upper bound on the number of distinct prime factors: for every integer
$N \ge 3$, $\omega(N) \le 3 \log N / \log \log N$. -/
theorem card_primeFactors_le_three_mul_log_div_log_log {N : ℕ} (hN : 3 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 3 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  set L : ℝ := Real.log (N : ℝ)
  have hL1 : 1 < L := one_lt_log_of_three_le (by exact_mod_cast hN)
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hll_pos : 0 < Real.log L := Real.log_pos hL1
  have hs1 : 1 < Real.sqrt L := (by norm_num : (1 : ℝ) = Real.sqrt 1) ▸ Real.sqrt_lt_sqrt
    zero_le_one hL1
  have hmain := card_primeFactors_le_add_log_div_log (by omega : 1 ≤ N) hs1
  have hs_le : Real.sqrt L ≤ L / Real.log L :=
    (le_div_iff₀ hll_pos).mpr (sqrt_mul_log_le_of_one_lt hL1)
  have hdiv_eq : L / Real.log (Real.sqrt L) = 2 * L / Real.log L := by
    rw [Real.log_sqrt hL_pos.le]; field_simp [hll_pos.ne']
  linarith [show L / Real.log L + 2 * L / Real.log L = 3 * L / Real.log L by ring]

/-- Threshold sharpness of $N \ge 3$ for $\omega(N)$: for every positive constant $c > 0$, the bound
$\omega(2) \le c \log 2 / \log \log 2$ fails because $0 < \log 2 < 1$ makes $\log \log 2 < 0$. -/
theorem not_card_primeFactors_le_mul_log_div_log_log_two {c : ℝ} (hc : 0 < c) :
    ¬ (((2 : ℕ).primeFactors.card : ℝ) ≤ c * Real.log (2 : ℝ) / Real.log (Real.log (2 : ℝ))) := by
  rw [Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton, Nat.cast_one]
  linarith [mul_log_two_div_log_log_two_neg hc]

/-- Sharp asymptotic upper bound on $\omega(N)$: for every $\varepsilon > 0$, eventually as
$N \to \infty$, $\omega(N) \le (1 + \varepsilon) \log N / \log \log N$. -/
theorem eventually_card_primeFactors_le_one_add_mul_log_div_log_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (N.primeFactors.card : ℝ) ≤ (1 + ε) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  let η : ℝ := ε / (2 + ε)
  have hη_pos : 0 < η := by positivity
  have h1η_eq : 1 - η = 2 / (2 + ε) := by dsimp [η]; field_simp; ring
  have h1η_pos : 0 < 1 - η := by rw [h1η_eq]; positivity
  have hinv_eq : (1 - η)⁻¹ = 1 + ε / 2 := by rw [h1η_eq, inv_div]; field_simp
  have hsmall_lim : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ η)
      atTop (nhds 0) :=
    ((isLittleO_log_rpow_atTop hη_pos).tendsto_div_nhds_zero).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3,
    hsmall_lim.eventually (gt_mem_nhds (half_pos hε))] with N hN3 hsmall
  set L : ℝ := Real.log (N : ℝ)
  have hL1 : 1 < L := one_lt_log_of_three_le (by exact_mod_cast hN3)
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hll_pos : 0 < Real.log L := Real.log_pos hL1
  set X : ℝ := L ^ (1 - η)
  have hmain := card_primeFactors_le_add_log_div_log (by omega : 1 ≤ N)
    (Real.one_lt_rpow hL1 h1η_pos)
  have hX_le : X ≤ (ε / 2) * (L / Real.log L) := by
    have hpow : X * L ^ η = L := by
      dsimp [X]; rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
    have hX_eq : X = (Real.log L / L ^ η) * (L / Real.log L) := by
      field_simp [hll_pos.ne', (Real.rpow_pos_of_pos hL_pos η).ne']; nlinarith [hpow]
    exact hX_eq ▸ mul_le_mul_of_nonneg_right (le_of_lt hsmall) (by positivity)
  have hdiv_eq : L / Real.log X = (1 + ε / 2) * (L / Real.log L) := by
    dsimp [X]; rw [Real.log_rpow hL_pos, ← hinv_eq]; field_simp [h1η_pos.ne', hll_pos.ne']
  linarith [show (ε / 2) * (L / Real.log L) + (1 + ε / 2) * (L / Real.log L) =
    (1 + ε) * L / Real.log L by ring]

/-- Landau big-$O$ bound on the distinct prime-factor count:
$\omega(N) = O(\log N / \log \log N)$ as $N \to \infty$. -/
theorem card_primeFactors_isBigO_log_div_log_log :
    (fun N : ℕ ↦ (N.primeFactors.card : ℝ)) =O[atTop]
      fun N ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) :=
    Real.log_pos (one_lt_log_of_three_le (by exact_mod_cast hN))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
  exact card_primeFactors_le_three_mul_log_div_log_log hN

/-- Landau little-$o$ bound on the distinct prime-factor count:
$\omega(N) = o(\log N)$ as $N \to \infty$. -/
theorem card_primeFactors_isLittleO_log :
    (fun N : ℕ ↦ (N.primeFactors.card : ℝ)) =o[atTop] fun N ↦ Real.log (N : ℝ) :=
  card_primeFactors_isBigO_log_div_log_log.trans_isLittleO log_div_log_log_isLittleO_log

end DistinctPrimeFactorAsymptotics

/-! ### Hardy--Wright Theorem 317 and Primorial Optimality -/

section DivisorCountAsymptotics

/-- Logarithmic prime-factor sum formula for the divisor-counting function: for every nonzero
natural number $N$, $\log \tau(N) = \sum_{p \in N.\mathrm{primeFactors}} \log(v_p(N) + 1)$. -/
theorem log_card_divisors_eq_sum_primeFactors {N : ℕ} (hN : N ≠ 0) :
    Real.log (N.divisors.card : ℝ) =
      ∑ p ∈ N.primeFactors, Real.log (N.factorization p + 1 : ℝ) := by
  rw [Nat.card_divisors hN, Nat.cast_prod, Real.log_prod fun p _ ↦ by positivity]
  simp only [Nat.cast_add, Nat.cast_one]

private lemma log_factorization_add_one_le_three_halves_log_log {N p : ℕ}
    (hp : p ∈ N.primeFactors) (hL4 : 4 < Real.log (N : ℝ)) :
    Real.log (N.factorization p + 1 : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) := by
  set L : ℝ := Real.log (N : ℝ)
  set e : ℕ := N.factorization p
  have hN0 : N ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hpow_le : (2 : ℝ) ^ e ≤ N :=
    (pow_le_pow_left₀ zero_le_two
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le : (2 : ℝ) ≤ p)
      e).trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.ordProj_dvd N p))
  have he_log : (e : ℝ) * Real.log 2 ≤ L := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow_le
  have he1_le : (e + 1 : ℝ) ≤ 2 * L := by nlinarith [Real.log_two_gt_d9]
  have hlog_e1 : Real.log (e + 1 : ℝ) ≤ Real.log 2 + Real.log L :=
    (Real.log_le_log (by positivity) he1_le).trans_eq (Real.log_mul two_ne_zero (by linarith))
  have hlog4 : 2 * Real.log 2 ≤ Real.log L := by
    have h := Real.log_le_log (by norm_num) hL4.le
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h
    norm_num at h; exact h
  linarith

private lemma log_card_divisors_sub_mul_log_le {N : ℕ} (hN0 : N ≠ 0) {X : ℝ} (hX : 1 < X) :
    Real.log (N.divisors.card : ℝ) - (Real.log 2 / Real.log X) * Real.log (N : ℝ) ≤
      ∑ p ∈ N.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < X),
        Real.log (N.factorization p + 1 : ℝ) := by
  set δ : ℝ := Real.log 2 / Real.log X
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX
  have hδ_nn : 0 ≤ δ := (_root_.div_pos (Real.log_pos one_lt_two) hlogX_pos).le
  have hlogN : Real.log (N : ℝ) =
      ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hN_eq : (N : ℝ) = ∏ p ∈ N.primeFactors, (p : ℝ) ^ N.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN0]
      push_cast; rfl
    rw [hN_eq, Real.log_prod fun p hp ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    exact Finset.sum_congr rfl fun p _ ↦ Real.log_pow _ _
  rw [log_card_divisors_eq_sum_primeFactors hN0, hlogN, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p : ℕ ↦ (p : ℝ) < X)]
  have h1 : ∑ p ∈ N.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < X),
      (Real.log (N.factorization p + 1 : ℝ) - δ * ((N.factorization p : ℝ) * Real.log (p : ℝ))) ≤
      ∑ p ∈ N.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < X),
        Real.log (N.factorization p + 1 : ℝ) := Finset.sum_le_sum fun p _ ↦
    sub_le_self _ (mul_nonneg hδ_nn
      (mul_nonneg (Nat.cast_nonneg (N.factorization p)) (Real.log_natCast_nonneg p)))
  have h2 : ∑ p ∈ N.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) < X),
      (Real.log (N.factorization p + 1 : ℝ) - δ * ((N.factorization p : ℝ) * Real.log (p : ℝ))) ≤
      0 := Finset.sum_nonpos fun p hp ↦ by
    have hlog_p : Real.log 2 ≤ δ * Real.log (p : ℝ) := by
      calc
        Real.log 2 = δ * Real.log X := by
          dsimp only [δ]; exact (div_mul_cancel₀ _ hlogX_pos.ne').symm
        _ ≤ δ * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left
            (Real.log_le_log hX_pos (not_lt.mp (Finset.mem_filter.mp hp).2)) hδ_nn
    have he_pow : (N.factorization p + 1 : ℝ) ≤ (2 : ℝ) ^ N.factorization p := by
      exact_mod_cast Nat.lt_two_pow_self
    have hlog_e : Real.log (N.factorization p + 1 : ℝ) ≤ (N.factorization p : ℝ) * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) he_pow
    have hmul : (N.factorization p : ℝ) * Real.log 2 ≤
        δ * ((N.factorization p : ℝ) * Real.log (p : ℝ)) := by
      rw [← mul_left_comm]; exact mul_le_mul_of_nonneg_left hlog_p (Nat.cast_nonneg _)
    linarith
  linarith

private lemma log_card_divisors_le_of_four_lt_log {N : ℕ} (hN0 : N ≠ 0)
    (hL4 : 4 < Real.log (N : ℝ)) {X : ℝ} (hX : 1 < X) :
    Real.log (N.divisors.card : ℝ) ≤
      (Real.log 2 / Real.log X) * Real.log (N : ℝ) +
        (3 / 2 : ℝ) * X * Real.log (Real.log (N : ℝ)) := by
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
  have hdiff := log_card_divisors_sub_mul_log_le hN0 hX
  set S₁ := N.primeFactors.filter fun p : ℕ ↦ (p : ℝ) < X
  have hS₁_card : (S₁.card : ℝ) ≤ X :=
    (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.le⟩)).trans
      (card_filter_primeFactors_le_real N hX_pos.le)
  have hS₁_sum : ∑ p ∈ S₁, Real.log (N.factorization p + 1 : ℝ) ≤
      (3 / 2 : ℝ) * X * Real.log (Real.log (N : ℝ)) := by
    calc
      ∑ p ∈ S₁, Real.log (N.factorization p + 1 : ℝ)
        ≤ ∑ _p ∈ S₁, (3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) := Finset.sum_le_sum fun p hp ↦
            log_factorization_add_one_le_three_halves_log_log (Finset.mem_filter.mp hp).1 hL4
      _ = (S₁.card : ℝ) * ((3 / 2 : ℝ) * Real.log (Real.log (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X * ((3 / 2 : ℝ) * Real.log (Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hS₁_card (by positivity)
      _ = (3 / 2 : ℝ) * X * Real.log (Real.log (N : ℝ)) := by ring
  linarith

/-- Explicit uniform upper bound on $\log \tau(N)$ (effective Hardy--Wright Theorem 317): for every
integer $N \ge 3$, $\log \tau(N) \le 8 \log N / \log \log N$. -/
theorem log_card_divisors_le_eight_mul_log_div_log_log {N : ℕ} (hN : 3 ≤ N) :
    Real.log (N.divisors.card : ℝ) ≤
      8 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  -- Step 1: Set threshold `s = √(log N) > 1` and bound `(log 2 / log s) * log N ≤ 2 * L / log L`.
  have hN0 : N ≠ 0 := by omega
  set L : ℝ := Real.log (N : ℝ)
  have hL1 : 1 < L := one_lt_log_of_three_le (by exact_mod_cast hN)
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hll_pos : 0 < Real.log L := Real.log_pos hL1
  set s : ℝ := Real.sqrt L
  have hs1 : 1 < s := (by norm_num : (1 : ℝ) = Real.sqrt 1) ▸ Real.sqrt_lt_sqrt zero_le_one hL1
  have hδL : (Real.log 2 / Real.log s) * L ≤ 2 * L / Real.log L := by
    rw [Real.log_sqrt hL_pos.le, div_div_eq_mul_div, mul_comm (Real.log 2), div_mul_eq_mul_div]
    gcongr; linarith [Real.log_two_lt_d9]
  -- Step 2: Case-split on `L ≤ 4` (no primes `< s ≤ 2`) vs `4 < L`.
  rcases le_or_gt L 4 with hL4 | hL4
  · have hdiff := log_card_divisors_sub_mul_log_le hN0 hs1
    have hS₁_empty : N.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < s) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hp
      have hs2 : s ≤ 2 :=
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] : Real.sqrt 4 = 2) ▸
          Real.sqrt_le_sqrt hL4
      exact hs2.trans (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    rw [hS₁_empty, Finset.sum_empty] at hdiff
    have h28 : 2 * L / Real.log L ≤ 8 * L / Real.log L := by gcongr; norm_num
    linarith
  · have hmain := log_card_divisors_le_of_four_lt_log hN0 hL4 hs1
    have hs_ll : s * Real.log L ≤ 4 * L / Real.log L :=
      (le_div_iff₀ hll_pos).mpr
        (by rw [mul_assoc, ← sq]; exact sqrt_mul_sq_log_le_four_mul_of_one_lt hL1)
    have h6 : (3 / 2 : ℝ) * s * Real.log L ≤ 6 * L / Real.log L := by
      calc
        (3 / 2 : ℝ) * s * Real.log L = (3 / 2 : ℝ) * (s * Real.log L) := by ring
        _ ≤ (3 / 2 : ℝ) * (4 * L / Real.log L) := mul_le_mul_of_nonneg_left hs_ll (by norm_num)
        _ = 6 * L / Real.log L := by ring
    linarith [show 2 * L / Real.log L + 6 * L / Real.log L = 8 * L / Real.log L by ring]

/-- Threshold sharpness of $N \ge 3$ for $\log \tau(N)$: for every positive constant $c > 0$, the
bound $\log \tau(2) \le c \log 2 / \log \log 2$ fails because $\tau(2) = 2$ while
$\log \log 2 < 0$. -/
theorem not_log_card_divisors_le_mul_log_div_log_log_two {c : ℝ} (hc : 0 < c) :
    ¬ Real.log (((2 : ℕ).divisors.card : ℝ)) ≤
        c * Real.log (2 : ℝ) / Real.log (Real.log (2 : ℝ)) := by
  have hd2 : ((2 : ℕ).divisors.card : ℝ) = 2 := by rw [Nat.Prime.divisors Nat.prime_two]; norm_num
  rw [hd2]
  linarith [Real.log_pos one_lt_two, mul_log_two_div_log_log_two_neg hc]

/-- **Hardy--Wright Theorem 317** (Wigert's sharp upper bound): for every $\varepsilon > 0$,
eventually as $N \to \infty$,
$\log \tau(N) \le (\log 2 + \varepsilon) \log N / \log \log N$. -/
theorem eventually_log_card_divisors_le_log_two_add_mul_log_div_log_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.log (N.divisors.card : ℝ) ≤
        (Real.log 2 + ε) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  -- Step 1: Choose `η = (ε / 2) / (log 2 + ε / 2)` so `log 2 / (1 - η) = log 2 + ε / 2`.
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let η : ℝ := (ε / 2) / (Real.log 2 + ε / 2)
  have hη_pos : 0 < η := by positivity
  have h1η_eq : 1 - η = Real.log 2 / (Real.log 2 + ε / 2) := by
    dsimp only [η]; field_simp; ring
  have h1η_pos : 0 < 1 - η := by rw [h1η_eq]; positivity
  have hlog2_div : Real.log 2 / (1 - η) = Real.log 2 + ε / 2 := by
    rw [h1η_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hlog2_pos.ne']
  have hlog_gt4 : ∀ᶠ N : ℕ in atTop, 4 < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 4
  have hsmall_lim : Tendsto
      (fun N : ℕ ↦ 2 * ((Real.log (Real.log (N : ℝ))) ^ (2 : ℝ) / (Real.log (N : ℝ)) ^ η))
      atTop (nhds 0) := by
    simpa using (((isLittleO_log_rpow_rpow_atTop 2 hη_pos).tendsto_div_nhds_zero).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 2
  filter_upwards [eventually_ge_atTop 3, hlog_gt4,
    hsmall_lim.eventually (gt_mem_nhds (half_pos hε))] with N hN3 hL4 hsmall
  -- Step 2: Apply `log_card_divisors_le_of_four_lt_log` at threshold `X = (log N)^(1 - η)`.
  set L : ℝ := Real.log (N : ℝ)
  have hL_pos : 0 < L := by linarith
  have hll_pos : 0 < Real.log L := Real.log_pos (by linarith)
  set X : ℝ := L ^ (1 - η)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hL_pos _
  have hmain := log_card_divisors_le_of_four_lt_log (by omega : N ≠ 0) hL4
    (Real.one_lt_rpow (by linarith : 1 < L) h1η_pos)
  have h1 : (Real.log 2 / Real.log X) * L = (Real.log 2 + ε / 2) * (L / Real.log L) := by
    dsimp only [X]; rw [Real.log_rpow hL_pos, ← hlog2_div]; field_simp [h1η_pos.ne', hll_pos.ne']
  have h2 : (3 / 2 : ℝ) * X * Real.log L ≤ (ε / 2) * (L / Real.log L) := by
    have hpow : X * L ^ η = L := by
      dsimp only [X]; rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
    have hX_eq : 2 * X * Real.log L =
        (2 * ((Real.log L) ^ (2 : ℝ) / L ^ η)) * (L / Real.log L) := by
      rw [Real.rpow_two]; field_simp [hll_pos.ne', (Real.rpow_pos_of_pos hL_pos η).ne']
      nlinarith [hpow]
    have h32 : (3 / 2 : ℝ) * X * Real.log L ≤ 2 * X * Real.log L := by nlinarith
    exact h32.trans (hX_eq ▸ mul_le_mul_of_nonneg_right (le_of_lt hsmall) (by positivity))
  linarith [show (Real.log 2 + ε / 2) * (L / Real.log L) + (ε / 2) * (L / Real.log L) =
    (Real.log 2 + ε) * L / Real.log L by ring]

/-- **Hardy--Wright Theorem 317** in Landau big-$O$ form:
$\log \tau(N) = O(\log N / \log \log N)$ as $N \to \infty$. -/
theorem log_card_divisors_isBigO_log_div_log_log :
    (fun N : ℕ ↦ Real.log (N.divisors.card : ℝ)) =O[atTop]
      fun N ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hN1 : 1 ≤ N.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) :=
    Real.log_pos (one_lt_log_of_three_le (by exact_mod_cast hN))
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hN1)),
    Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
  exact log_card_divisors_le_eight_mul_log_div_log_log hN

/-- Landau little-$o$ form of Hardy--Wright Theorem 317:
$\log \tau(N) = o(\log N)$ as $N \to \infty$. -/
theorem log_card_divisors_isLittleO_log :
    (fun N : ℕ ↦ Real.log (N.divisors.card : ℝ)) =o[atTop] fun N ↦ Real.log (N : ℝ) :=
  log_card_divisors_isBigO_log_div_log_log.trans_isLittleO log_div_log_log_isLittleO_log

/-- Chebyshev--primorial lower bound on $\omega(N)$: for every $n \ge 7$, the primorial
$n\# = \mathrm{primorial}\ n$ satisfies
$\frac{1}{2} \frac{\log(n\#)}{\log \log(n\#)} \le \omega(n\#)$. -/
theorem half_mul_log_div_log_log_le_card_primeFactors_primorial {n : ℕ} (hn : 7 ≤ n) :
    (1 / 2 : ℝ) * Real.log (primorial n : ℝ) / Real.log (Real.log (primorial n : ℝ)) ≤
      ((primorial n).primeFactors.card : ℝ) := by
  -- Step 1: Bound `3 ≤ log (n#) / (2 log 2) ≤ n` via `64 ≤ n# ≤ 4^n`.
  have hp7 : 64 ≤ primorial n := (by decide : 64 ≤ primorial 7).trans (primorial_mono hn)
  set P := primorial n
  set L : ℝ := Real.log (P : ℝ)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hL_ge : 6 * Real.log 2 ≤ L := by
    have hle := Real.log_le_log (by norm_num) (by exact_mod_cast hp7 : (64 : ℝ) ≤ P)
    rwa [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at hle
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hu3 : 3 ≤ L / (2 * Real.log 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hL_le : L ≤ (2 * Real.log 2) * (n : ℝ) := by
    have h4 : ((4 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (2 * n) := by push_cast; rw [pow_mul]; norm_num
    have hle := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos n))
      (by exact_mod_cast primorial_le_four_pow n : (P : ℝ) ≤ ((4 ^ n : ℕ) : ℝ))
    rw [h4, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hle; linarith
  -- Step 2: Apply monotonicity of `u ↦ u / log u` and Chebyshev's lower bound on `π(n) = ω(n#)`.
  have hmono := div_log_mono_of_three_le hu3
    ((div_le_iff₀ (by positivity)).mpr (by linarith : L ≤ (n : ℝ) * (2 * Real.log 2)))
  have hlog_u_pos : 0 < Real.log (L / (2 * Real.log 2)) :=
    zero_lt_one.trans (one_lt_log_of_three_le hu3)
  have hlog_u_le : Real.log (L / (2 * Real.log 2)) ≤ Real.log L :=
    Real.log_le_log (by linarith) (_root_.div_le_self hL_pos.le (by linarith [Real.log_two_gt_d9]))
  have hll_pos : 0 < Real.log L := hlog_u_pos.trans_le hlog_u_le
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    zero_lt_one.trans (one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ n)))
  have hpi_div : Real.log 2 * ((n : ℝ) / Real.log (n : ℝ)) ≤
      ((primorial n).primeFactors.card : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hlogn_pos, mul_comm (Real.log 2), primeFactors_primorial,
      primesLE_card_eq_primeCounting]
    exact (Chebyshev.psi_ge_of_seven_le hn).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  calc
    (1 / 2 : ℝ) * L / Real.log L
      = Real.log 2 * ((L / (2 * Real.log 2)) / Real.log L) := by
          field_simp [hlog2_pos.ne', hll_pos.ne']
    _ ≤ Real.log 2 * ((L / (2 * Real.log 2)) / Real.log (L / (2 * Real.log 2))) := by gcongr
    _ ≤ Real.log 2 * ((n : ℝ) / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hmono hlog2_pos.le
    _ ≤ ((primorial n).primeFactors.card : ℝ) := hpi_div

/-- Chebyshev--primorial lower bound on $\log \tau(N)$ (lower half of Hardy--Wright Theorem 317 up
to Chebyshev's constant $1 / 2$): for every $n \ge 7$,
$\frac{\log 2}{2} \frac{\log(n\#)}{\log \log(n\#)} \le \log \tau(n\#)$. -/
theorem log_two_div_two_mul_log_div_log_log_le_log_card_divisors_primorial {n : ℕ} (hn : 7 ≤ n) :
    (Real.log 2 / 2) * Real.log (primorial n : ℝ) / Real.log (Real.log (primorial n : ℝ)) ≤
      Real.log ((primorial n).divisors.card : ℝ) := by
  have hdiv_eq : (primorial n).divisors.card = 2 ^ (primorial n).primeFactors.card := by
    rw [Nat.card_divisors (primorial_ne_zero n)]
    have h1 : ∀ p ∈ (primorial n).primeFactors, (primorial n).factorization p + 1 = 2 := by
      intro p hp
      have hle := (Nat.squarefree_iff_factorization_le_one (primorial_ne_zero n)).mp
        (squarefree_primorial n) p
      have hpos := factorization_pos_of_mem_primeFactors hp
      omega
    rw [Finset.prod_congr rfl h1, Finset.prod_const]
  rw [hdiv_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h := mul_le_mul_of_nonneg_right
    (half_mul_log_div_log_log_le_card_primeFactors_primorial hn) (Real.log_pos one_lt_two).le
  linarith [show ((1 / 2 : ℝ) * Real.log (primorial n : ℝ) /
      Real.log (Real.log (primorial n : ℝ))) * Real.log 2 =
      (Real.log 2 / 2) * Real.log (primorial n : ℝ) /
        Real.log (Real.log (primorial n : ℝ)) by ring]

/-- Optimality of the order $\log N / \log \log N$ for $\omega(N)$: $\omega(N)$ is not
$o(\log N / \log \log N)$ as $N \to \infty$. -/
theorem not_card_primeFactors_isLittleO_log_div_log_log :
    ¬ ((fun N : ℕ ↦ (N.primeFactors.card : ℝ)) =o[atTop]
        fun N ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
  not_isLittleO_log_div_log_log_of_primorial_ge (fun _ _ ↦ Nat.cast_nonneg _) (by norm_num)
    fun _ hn ↦ half_mul_log_div_log_log_le_card_primeFactors_primorial hn

/-- Optimality of the order $\log N / \log \log N$ in Hardy--Wright Theorem 317: $\log \tau(N)$ is
not $o(\log N / \log \log N)$ as $N \to \infty$. -/
theorem not_log_card_divisors_isLittleO_log_div_log_log :
    ¬ ((fun N : ℕ ↦ Real.log (N.divisors.card : ℝ)) =o[atTop]
        fun N ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
  not_isLittleO_log_div_log_log_of_primorial_ge
    (fun n _ ↦ Real.log_nonneg (by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (primorial_ne_zero n)⟩))
    (_root_.div_pos (Real.log_pos one_lt_two) two_pos)
    fun _ hn ↦ log_two_div_two_mul_log_div_log_log_le_log_card_divisors_primorial hn

end DivisorCountAsymptotics

/-! ### Prime-Exponent Products and Sub-Polynomial Divisor-Factor Envelopes -/

section PrimeExponentProductBounds

/-- For every nonzero natural number $N$, the product of its positive prime-factor exponents is
bounded by its divisor count: $\prod_{p \in N.\mathrm{primeFactors}} v_p(N) \le \tau(N)$. -/
theorem prod_primeFactors_factorization_le_card_divisors {N : ℕ} (hN : N ≠ 0) :
    ∏ p ∈ N.primeFactors, N.factorization p ≤ N.divisors.card := by
  rw [Nat.card_divisors hN]
  exact Finset.prod_le_prod fun p _ ↦ Nat.le_succ (N.factorization p)

/-- For every natural number $N$ and shift $c \in \mathbb{N}$,
$\prod_{p \in N.\mathrm{primeFactors}} (v_p(N) + c)
  \le (c + 1)^{\omega(N)} \prod_{p \in N.\mathrm{primeFactors}} v_p(N)$. -/
theorem prod_primeFactors_factorization_add_le (N c : ℕ) :
    ∏ p ∈ N.primeFactors, (N.factorization p + c) ≤
      (c + 1) ^ N.primeFactors.card * ∏ p ∈ N.primeFactors, N.factorization p := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hk := factorization_pos_of_mem_primeFactors hp
  nlinarith

/-- For every nonzero natural number $N$ and shift $c \in \mathbb{N}$,
$\prod_{p \in N.\mathrm{primeFactors}} (v_p(N) + c) \le (c + 1)^{\omega(N)} \tau(N)$. -/
theorem prod_primeFactors_factorization_add_le_pow_mul_card_divisors {N : ℕ} (hN : N ≠ 0) (c : ℕ) :
    ∏ p ∈ N.primeFactors, (N.factorization p + c) ≤
      (c + 1) ^ N.primeFactors.card * N.divisors.card :=
  (prod_primeFactors_factorization_add_le N c).trans
    (Nat.mul_le_mul_left _ (prod_primeFactors_factorization_le_card_divisors hN))

/-- Every linear combination $A \omega(N) + B \log \tau(N)$ satisfies
$A \omega(N) + B \log \tau(N) = O(\log N / \log \log N)$ as $N \to \infty$. -/
theorem card_primeFactors_add_log_divisors_isBigO_log_div_log_log (A B : ℝ) :
    (fun N : ℕ ↦ A * (N.primeFactors.card : ℝ) + B * Real.log (N.divisors.card : ℝ)) =O[atTop]
      fun N ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
  (card_primeFactors_isBigO_log_div_log_log.const_mul_left A).add
    (log_card_divisors_isBigO_log_div_log_log.const_mul_left B)

/-- Every linear combination $A \omega(N) + B \log \tau(N)$ satisfies
$A \omega(N) + B \log \tau(N) = o(\log N)$ as $N \to \infty$. -/
theorem card_primeFactors_add_log_divisors_isLittleO_log (A B : ℝ) :
    (fun N : ℕ ↦ A * (N.primeFactors.card : ℝ) + B * Real.log (N.divisors.card : ℝ)) =o[atTop]
      fun N ↦ Real.log (N : ℝ) :=
  (card_primeFactors_add_log_divisors_isBigO_log_div_log_log A B).trans_isLittleO
    log_div_log_log_isLittleO_log

/-- Limit formulation of `Nat.card_primeFactors_add_log_divisors_isLittleO_log`: for all
$A, B \in \mathbb{R}$, $(A \omega(N) + B \log \tau(N)) / \log N \to 0$ as $N \to \infty$. -/
theorem tendsto_card_primeFactors_add_log_divisors_div_log (A B : ℝ) :
    Tendsto (fun N : ℕ ↦
      (A * (N.primeFactors.card : ℝ) + B * Real.log (N.divisors.card : ℝ)) / Real.log (N : ℝ))
      atTop (nhds 0) :=
  (card_primeFactors_add_log_divisors_isLittleO_log A B).tendsto_div_nhds_zero

/-- Explicit $N^{O(1 / \log \log N)}$ upper bound on $B^{\omega(N)} \tau(N)$: for every real
$B \ge 1$ and every integer $N \ge 3$,
$B^{\omega(N)} \tau(N) \le N^{(3 \log B + 8) / \log \log N}$. -/
theorem pow_card_primeFactors_mul_card_divisors_le_rpow_div_log_log {B : ℝ} (hB : 1 ≤ B) {N : ℕ}
    (hN : 3 ≤ N) :
    B ^ N.primeFactors.card * (N.divisors.card : ℝ) ≤
      (N : ℝ) ^ ((3 * Real.log B + 8) / Real.log (Real.log (N : ℝ))) := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdiv_pos : (0 : ℝ) < N.divisors.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) :=
    Real.log_pos (one_lt_log_of_three_le (by exact_mod_cast hN))
  have hlog_lhs : Real.log (B ^ N.primeFactors.card * (N.divisors.card : ℝ)) ≤
      Real.log (N : ℝ) * ((3 * Real.log B + 8) / Real.log (Real.log (N : ℝ))) := by
    rw [Real.log_mul (pow_ne_zero _ hB_pos.ne') hdiv_pos.ne', Real.log_pow]
    have hw := mul_le_mul_of_nonneg_left
      (card_primeFactors_le_three_mul_log_div_log_log hN) (Real.log_nonneg hB)
    have hd := log_card_divisors_le_eight_mul_log_div_log_log hN
    calc
      (N.primeFactors.card : ℝ) * Real.log B + Real.log (N.divisors.card : ℝ)
        ≤ Real.log B * (3 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) +
            8 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by linarith
      _ = Real.log (N : ℝ) * ((3 * Real.log B + 8) / Real.log (Real.log (N : ℝ))) := by
            field_simp [hll_pos.ne']
  rw [Real.rpow_def_of_pos hN_pos]
  exact (Real.exp_log (mul_pos (pow_pos hB_pos _) hdiv_pos)).symm.le.trans
    (Real.exp_le_exp.mpr hlog_lhs)

/-- Eventual sub-polynomial upper bound on $B^{\omega(N)} \tau(N)^k$: for every $B \ge 0$,
$k \in \mathbb{N}$, and $\varepsilon > 0$, eventually as $N \to \infty$,
$B^{\omega(N)} \tau(N)^k \le N^\varepsilon$. -/
theorem eventually_pow_card_primeFactors_mul_card_divisors_pow_le_rpow {B : ℝ} (hB : 0 ≤ B)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      B ^ N.primeFactors.card * (N.divisors.card : ℝ) ^ k ≤ (N : ℝ) ^ ε := by
  let M : ℝ := max B 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right B 1)
  have hlim := tendsto_card_primeFactors_add_log_divisors_div_log (Real.log M) (k : ℝ)
  filter_upwards [eventually_ge_atTop 3, hlim.eventually (gt_mem_nhds hε)] with N hN3 hlt
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL_pos : 0 < Real.log (N : ℝ) :=
    zero_lt_one.trans (one_lt_log_of_three_le (by exact_mod_cast hN3))
  have hdiv_pos : (0 : ℝ) < N.divisors.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
  have hlog_le : Real.log (M ^ N.primeFactors.card * (N.divisors.card : ℝ) ^ k) ≤
      Real.log (N : ℝ) * ε := by
    rw [Real.log_mul (pow_ne_zero _ hM_pos.ne') (pow_ne_zero _ hdiv_pos.ne'),
      Real.log_pow, Real.log_pow]
    linarith [(div_lt_iff₀ hL_pos).mp hlt]
  calc
    B ^ N.primeFactors.card * (N.divisors.card : ℝ) ^ k
      ≤ M ^ N.primeFactors.card * (N.divisors.card : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB (le_max_left B 1) _) (by positivity)
    _ = Real.exp (Real.log (M ^ N.primeFactors.card * (N.divisors.card : ℝ) ^ k)) :=
        (Real.exp_log (mul_pos (pow_pos hM_pos _) (pow_pos hdiv_pos _))).symm
    _ ≤ Real.exp (Real.log (N : ℝ) * ε) := Real.exp_le_exp.mpr hlog_le
    _ = (N : ℝ) ^ ε := (Real.rpow_def_of_pos hN_pos ε).symm

/-- Uniform all-$N \ge 1$ sub-polynomial upper bound on $B^{\omega(N)} \tau(N)^k$: for every
$B \ge 0$, $k \in \mathbb{N}$, and $\varepsilon > 0$, there exists $C > 0$ such that for all
$N \ge 1$, $B^{\omega(N)} \tau(N)^k \le C N^\varepsilon$. -/
theorem exists_pos_pow_card_primeFactors_mul_card_divisors_pow_le_mul_rpow {B : ℝ} (hB : 0 ≤ B)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      B ^ N.primeFactors.card * (N.divisors.card : ℝ) ^ k ≤ C * (N : ℝ) ^ ε := by
  let f : ℕ → ℝ := fun N ↦ B ^ N.primeFactors.card * (N.divisors.card : ℝ) ^ k
  have hf_nn : ∀ m : ℕ, 0 ≤ f m / (m : ℝ) ^ ε := fun m ↦ by dsimp only [f]; positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_pow_card_primeFactors_mul_card_divisors_pow_le_rpow hB k hε)
  let C : ℝ := 1 + ∑ m ∈ Finset.Ico 1 N₀, f m / (m : ℝ) ^ ε
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 1 N₀, f m / (m : ℝ) ^ ε :=
    Finset.sum_nonneg fun m _ ↦ hf_nn m
  refine ⟨C, by linarith, fun N hN1 ↦ ?_⟩
  have hN_rpow : 0 < (N : ℝ) ^ ε := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) ε
  rcases le_or_gt N₀ N with hge | hlt
  · exact (hN₀ N hge).trans (le_mul_of_one_le_left hN_rpow.le (by linarith))
  · have hterm := Finset.single_le_sum (f := fun m ↦ f m / (m : ℝ) ^ ε) (fun m _ ↦ hf_nn m)
      (Finset.mem_Ico.mpr ⟨hN1, hlt⟩)
    exact (div_le_iff₀ hN_rpow).mp (by linarith)

/-- Uniform all-$N \ge 1$ reciprocal sub-polynomial lower bound on
$(B^{\omega(N)} \tau(N)^k)^{-1}$: for every $B > 0$, $k \in \mathbb{N}$, and $\varepsilon > 0$,
there exists $C > 0$ such that for all $N \ge 1$,
$C N^{-\varepsilon} \le (B^{\omega(N)} \tau(N)^k)^{-1}$. -/
theorem exists_pos_mul_rpow_neg_le_inv_primeFactors_mul_divisors_pow {B : ℝ} (hB : 0 < B) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      C * (N : ℝ) ^ (-ε) ≤ (B ^ N.primeFactors.card * (N.divisors.card : ℝ) ^ k)⁻¹ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_pos_pow_card_primeFactors_mul_card_divisors_pow_le_mul_rpow hB.le k hε
  refine ⟨C₁⁻¹, inv_pos.mpr hC₁_pos, fun N hN1 ↦ ?_⟩
  have hdiv_pos : (0 : ℝ) < N.divisors.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
  have hinv := inv_anti₀ (mul_pos (pow_pos hB _) (pow_pos hdiv_pos _)) (hC₁ N hN1)
  rwa [mul_inv, ← Real.rpow_neg (Nat.cast_nonneg N)] at hinv

/-- Specialization of `Nat.exists_pos_mul_rpow_neg_le_inv_primeFactors_mul_divisors_pow` at
$k = 1$: for every $B > 0$ and $\varepsilon > 0$, there exists $C > 0$ such that for all
$N \ge 1$, $C N^{-\varepsilon} \le (B^{\omega(N)} \tau(N))^{-1}$. -/
theorem exists_pos_mul_rpow_neg_le_inv_primeFactors_mul_divisors {B : ℝ} (hB : 0 < B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      C * (N : ℝ) ^ (-ε) ≤ (B ^ N.primeFactors.card * (N.divisors.card : ℝ))⁻¹ := by
  simpa using exists_pos_mul_rpow_neg_le_inv_primeFactors_mul_divisors_pow hB 1 hε

end PrimeExponentProductBounds

end Nat
