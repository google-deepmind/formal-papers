module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Largest and Second-Largest Prime Factors of Primitive Non-Deficient and Odd Perfect Numbers

Unconditional elementary bounds on the greatest and second-greatest prime factors of primitive
non-deficient integers and odd perfect numbers, together with sharpness counterexamples and
Bertrand-postulate exponent optimality:
* **Primitive non-deficient bound**: every prime factor $p \mid n$ of a primitive non-deficient
  integer satisfies $p^2 < 2 n$, whence $P^+(n)^2 < 2 n$ and $P^+(n) < (2 n)^{1/2}$;
* **Concrete odd counterexample**: $9765 = 3^2 \cdot 5 \cdot 7 \cdot 31$ is odd and primitive
  non-deficient with $P^+(9765) = 31$, violating $P^+(n)^3 < 3 n$ ($29295 < 29791$);
* **Exponent optimality via Bertrand's postulate**: for $a \ge 1$ and prime
  $2^a < p < 2^{a + 1}$, the integer $2^a p$ is primitive non-deficient with $P^+(2^a p) = p$,
  yielding arbitrarily large primitive non-deficient integers with $n < P^+(n)^2$,
  $C n < P^+(n)^\alpha$ ($\alpha > 2$), and $C n^\theta < P^+(n)$ ($\theta < 1 / 2$);
* **Acquaah–Konyagin theorem (2012)**: for every odd perfect number $n$ and every prime factor
  $r \mid n$, $r^3 < 3 n$ (with core Euler-prime bound $q^2 < 3 m^2$ when $n = q m^2$), whence
  $P^+(n)^3 < 3 n$ and $P^+(n) < (3 n)^{1/3}$;
* **Zelinsky's second-largest prime factor bounds (2019)**: for every odd perfect number $n$ with
  largest prime factor $p_k = P^+(n)$ and second-largest prime factor $p_{k - 1}$,
  $(p_k p_{k - 1})^4 < 4 n^2 < 6 n^2$ (so $p_k p_{k - 1} < 4^{1/4} n^{1/2} < 6^{1/4} n^{1/2}$) and
  $p_{k - 1}^5 < 2 n$ (so $p_{k - 1} < (2 n)^{1/5}$).

## Main declarations

- `Nat.PrimitiveNonDeficient.prime_sq_lt_two_mul`,
  `Nat.PrimitiveNonDeficient.greatestPrimeFactor_sq_lt_two_mul`, `Nat.primitiveNonDeficient_9765`,
  `Nat.exists_odd_primitiveNonDeficient_three_mul_lt_greatestPrimeFactor_cube`.
- `Nat.primitiveNonDeficient_two_pow_mul_prime`, `Nat.greatestPrimeFactor_two_pow_mul_prime`,
  `Nat.exists_ge_primitiveNonDeficient_lt_greatestPrimeFactor_sq`,
  `Nat.exists_ge_primitiveNonDeficient_mul_lt_greatestPrimeFactor_rpow`,
  `Nat.exists_ge_primitiveNonDeficient_mul_rpow_lt_greatestPrimeFactor`.
- `Nat.Perfect.sq_lt_three_mul_sq_of_odd_eq_prime_mul_sq`,
  `Nat.Perfect.prime_cube_lt_three_mul_of_odd`,
  `Nat.Perfect.greatestPrimeFactor_cube_lt_three_mul`.
- `Nat.not_dvd_add_one_of_dvd_sq_add_add_one`,
  `Nat.Perfect.greatestPrimeFactor_mul_secondGreatestPrimeFactor_pow_four_lt_four_mul_sq`,
  `Nat.Perfect.secondGreatestPrimeFactor_pow_five_lt_two_mul`.

## References

* Joshua Zelinsky, *The sum of the reciprocals of the prime divisors of an odd perfect or odd
  primitive non-deficient number*, arXiv:2402.14234 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset
open scoped ArithmeticFunction.sigma

section PrivateHelpers

private lemma sigma_one_prime_eq {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hp 0

private lemma sigma_one_prime_sq_eq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hp 1,
    pow_one, sigma_one_prime_eq hp]; ring

private lemma sigma_one_two_pow (a : ℕ) : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  simpa using mul_pred_sigma_one_prime_pow prime_two a

private lemma coprime_two_of_odd {a : ℕ} (ha : Odd a) : (2 : ℕ).Coprime a :=
  prime_two.coprime_iff_not_dvd.mpr fun ⟨m, hm⟩ ↦ by rcases ha with ⟨k, rfl⟩; omega

private lemma one_le_fac {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (support_factorization n ▸ hp))

private lemma pow_dvd_of_le_fac {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hk : k ≤ n.factorization p) : p ^ k ∣ n :=
  (hp.pow_dvd_iff_le_factorization hn).mpr hk

private lemma coprime_sq_add_add_one {p : ℕ} (hp : p.Prime) : p.Coprime (p ^ 2 + p + 1) := by
  rw [← sigma_one_prime_sq_eq hp]; exact hp.coprime_sigma_one_pow 2

private lemma exists_mem_dvd_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.cons_induction with
  | empty => exact absurd (by simpa using hd) hq.not_dvd_one
  | cons a t _ ih =>
    rw [prod_cons] at hd
    rcases hq.dvd_mul.mp hd with ha | ht
    · exact ⟨a, mem_cons_self a t, ha⟩
    · obtain ⟨i, hi, hqi⟩ := ih ht; exact ⟨i, mem_cons_of_mem hi, hqi⟩

private lemma cast_lt_rpow_inv {a b k : ℕ} (hk : 0 < k) (h : a ^ k < b) :
    (a : ℝ) < (b : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  calc (a : ℝ) = ((a : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [← Real.rpow_mul ha, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    _ < (b : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_lt_rpow (Real.rpow_nonneg ha _)
        (by rw [Real.rpow_natCast]; exact_mod_cast h) (one_div_pos.mpr hk_pos)

private lemma pow_rpow_two_pow (a : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ x) ^ a = ((2 ^ a : ℕ) : ℝ) ^ x := by
  calc ((2 : ℝ) ^ x) ^ a = ((2 : ℝ) ^ x) ^ (a : ℝ) := (Real.rpow_natCast _ a).symm
    _ = (2 : ℝ) ^ (x * (a : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ ((a : ℝ) * x) := by rw [mul_comm]
    _ = ((2 : ℝ) ^ (a : ℝ)) ^ x := Real.rpow_mul (by norm_num) _ _
    _ = ((2 ^ a : ℕ) : ℝ) ^ x := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

private lemma mul_sigma_one_prime_pow_dvd {n p₁ p₂ : ℕ} (hp₁ : p₁ ∈ n.primeFactors)
    (hp₂ : p₂ ∈ n.primeFactors) (hne : p₁ ≠ p₂) :
    σ 1 (p₁ ^ n.factorization p₁) * σ 1 (p₂ ^ n.factorization p₂) ∣ σ 1 n := by
  rw [sigma_one_eq_prod_primeFactors (mem_primeFactors.mp hp₁).2.2]
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  simpa [Finset.prod_pair hne] using Finset.prod_dvd_prod_of_subset {p₁, p₂} n.primeFactors
    (fun p ↦ σ 1 (p ^ n.factorization p)) hsub

private lemma factorization_eq_two_mul_of_eq_pow_mul_sq {n q e m r : ℕ}
    (hq : q.Prime) (hcop : q.Coprime m) (he : 1 ≤ e) (hn : n = q ^ e * m ^ 2)
    (hr : r ∈ n.primeFactors) (hrq : r ≠ q) :
    r ∈ m.primeFactors ∧ n.factorization r = 2 * m.factorization r := by
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  have hr_m : r ∈ m.primeFactors := by
    have hmem : r ∈ insert q m.primeFactors := by
      rwa [← primeFactors_eq_insert_of_eq_prime_pow_mul_sq hq hcop (by omega) hn]
    simpa [hrq] using mem_insert.mp hmem
  refine ⟨hr_m, ?_⟩
  rw [hn, factorization_mul (pow_ne_zero e hq.ne_zero) (pow_ne_zero 2 hm0), add_apply,
    hq.factorization_pow, Finsupp.single_eq_of_ne hrq, zero_add, factorization_pow,
    smul_apply, smul_eq_mul]

private lemma factorization_eq_exp_of_eq_pow_mul_sq {n q e m : ℕ}
    (hq : q.Prime) (hcop : q.Coprime m) (hn : n = q ^ e * m ^ 2) : n.factorization q = e := by
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  have hnd : ¬ q ∣ m ^ 2 := fun hd ↦ hq.coprime_iff_not_dvd.mp hcop (hq.dvd_of_dvd_pow hd)
  rw [hn, factorization_mul (pow_ne_zero e hq.ne_zero) (pow_ne_zero 2 hm0), add_apply,
    hq.factorization_pow, Finsupp.single_eq_same, factorization_eq_zero_of_not_dvd hnd, add_zero]

private lemma sq_add_add_one_dvd_sigma_one_sq {m r : ℕ} (hm0 : m ≠ 0) (hr : r.Prime)
    (hfac : m.factorization r = 1) : r ^ 2 + r + 1 ∣ σ 1 (m ^ 2) := by
  have hr_m2 : r ∈ (m ^ 2).primeFactors := by
    rw [primeFactors_pow_succ]
    exact mem_primeFactors.mpr ⟨hr, (hr.dvd_iff_one_le_factorization hm0).mpr (by omega), hm0⟩
  have hdvd := sigma_one_prime_pow_factorization_dvd hr_m2
  have hfac2 : (m ^ 2).factorization r = 2 := by
    rw [factorization_pow, smul_apply, smul_eq_mul, hfac]
  rwa [hfac2, sigma_one_prime_sq_eq hr] at hdvd

private lemma prime_sq_mul_sq_add_add_one_dvd {n r : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hr : r ∈ n.primeFactors) (hfac : n.factorization r = 2) : r ^ 2 * (r ^ 2 + r + 1) ∣ n := by
  have hr_pr : r.Prime := prime_of_mem_primeFactors hr
  have hr_odd : Odd r := (odd_and_three_le_of_odd_of_mem_primeFactors ho hr).1
  have hsig_dvd : σ 1 (r ^ 2) ∣ 2 * n := by
    have hd := sigma_one_prime_pow_factorization_dvd hr; rwa [hfac, hp.sigma_one_eq_two_mul] at hd
  have hodd := odd_sigma_one_prime_pow_of_even hr_pr hr_odd (a := 2) (by decide)
  have hsig_n : σ 1 (r ^ 2) ∣ n := (coprime_two_of_odd hodd).symm.dvd_of_dvd_mul_left hsig_dvd
  rw [← sigma_one_prime_sq_eq hr_pr]
  exact ((hr_pr.coprime_sigma_one_pow 2).pow_left 2).mul_dvd_of_dvd_of_dvd
    (pow_dvd_of_le_fac hp.2.ne' hr_pr (by omega)) hsig_n

private lemma factorization_sq_apply (m r : ℕ) :
    (m ^ 2).factorization r = 2 * m.factorization r := by
  rw [factorization_pow, smul_apply, smul_eq_mul]

end PrivateHelpers

section PrimitiveNonDeficientBound

/-- Every prime factor $p$ of a primitive non-deficient natural number $n$ satisfies $p^2 < 2 n$. -/
theorem PrimitiveNonDeficient.prime_sq_lt_two_mul {n p : ℕ} (hn : n.PrimitiveNonDeficient)
    (hp : p ∈ n.primeFactors) : p ^ 2 < 2 * n := by
  have hp_pr : p.Prime := prime_of_mem_primeFactors hp
  set a := n.factorization p; have ha_pos : 1 ≤ a := one_le_fac hp
  have hexact : TauCeti.Nat.IsExactDivisor (p ^ a) n := TauCeti.Nat.isExactDivisor_primePow
  set m := n / p ^ a
  have hn_eq : n = p ^ a * m := (Nat.mul_div_cancel' hexact.dvd).symm
  have hm_pos : 0 < m := by
    by_contra! h0; rw [Nat.le_zero.mp h0, mul_zero] at hn_eq; exact hn.ne_zero hn_eq
  have hm_mem : m ∈ n.properDivisors := mem_properDivisors.mpr
    ⟨⟨p ^ a, by linarith⟩,
      hn_eq ▸ lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp_pr.one_lt (by omega))⟩
  have hm_def : σ 1 m < 2 * m :=
    deficient_iff_sigma_one_lt_two_mul.mp (hn.deficient_of_mem_properDivisors hm_mem)
  have hn_ge : 2 * n ≤ σ 1 n := by
    have hnd := hn.not_deficient; rwa [deficient_iff_sigma_one_lt_two_mul, not_lt] at hnd
  have hmul_lt : 2 * (p - 1) * p ^ a * m < p ^ a * (p * σ 1 m) := by
    have h1 : (p - 1) * (2 * (p ^ a * m)) ≤ (p ^ (a + 1) - 1) * σ 1 m := by
      rw [← mul_pred_sigma_one_prime_pow hp_pr a]
      calc (p - 1) * (2 * (p ^ a * m)) ≤ (p - 1) * σ 1 (p ^ a * m) :=
            Nat.mul_le_mul_left _ (hn_eq ▸ hn_ge)
        _ = (p - 1) * σ 1 (p ^ a) * σ 1 m := by rw [hexact.coprime.sigma_one_mul]; ring
    have hpow_pos : 1 ≤ p ^ (a + 1) := one_le_pow₀ hp_pr.one_le
    have h2 : (p ^ (a + 1) - 1) * σ 1 m < p ^ (a + 1) * σ 1 m :=
      Nat.mul_lt_mul_of_pos_right (by omega) (ArithmeticFunction.sigma_pos 1 m hm_pos.ne')
    have h3 : p ^ (a + 1) * σ 1 m = p ^ a * (p * σ 1 m) := by rw [pow_succ]; ring
    have h4 : (p - 1) * (2 * (p ^ a * m)) = 2 * (p - 1) * p ^ a * m := by ring
    omega
  have hcancel : 2 * (p - 1) * m < p * σ 1 m :=
    Nat.lt_of_mul_lt_mul_left (a := p ^ a) (by linarith)
  have hle_m : p * σ 1 m ≤ p * (2 * m - 1) := Nat.mul_le_mul_left p (by omega)
  have hp_lt : p < 2 * m := by
    have := Nat.sub_add_cancel hp_pr.one_le; have := Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)
    nlinarith
  calc p ^ 2 = p * p := sq p
    _ < p * (2 * m) := Nat.mul_lt_mul_of_pos_left hp_lt hp_pr.pos
    _ = 2 * (p * m) := by ring
    _ ≤ 2 * (p ^ a * m) := Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right m ((pow_one p).symm.trans_le (Nat.pow_le_pow_right hp_pr.pos ha_pos)))
    _ = 2 * n := by rw [hn_eq]

/-- For every primitive non-deficient natural number $n$, $P^+(n)^2 < 2 n$. -/
theorem PrimitiveNonDeficient.greatestPrimeFactor_sq_lt_two_mul {n : ℕ}
    (hn : n.PrimitiveNonDeficient) : n.greatestPrimeFactor ^ 2 < 2 * n :=
  hn.prime_sq_lt_two_mul (greatestPrimeFactor_mem_primeFactors hn.two_le)

/-- Real fractional-power form of the largest prime factor bound for primitive non-deficient
integers: $P^+(n) < (2 n)^{1 / 2}$. -/
theorem PrimitiveNonDeficient.cast_greatestPrimeFactor_lt_two_mul_rpow {n : ℕ}
    (hn : n.PrimitiveNonDeficient) :
    (n.greatestPrimeFactor : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 2) := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    cast_lt_rpow_inv (k := 2) (by decide) hn.greatestPrimeFactor_sq_lt_two_mul

/-- Concrete parity witness: $9765 = 3^2 \cdot 5 \cdot 7 \cdot 31$ is odd. -/
theorem odd_9765 : Odd 9765 := ⟨4882, rfl⟩

private lemma prime_31 : Nat.Prime 31 := by decide

private lemma primeFactors_9765 : (9765 : ℕ).primeFactors = {3, 5, 7, 31} := by
  rw [show (9765 : ℕ) = 3 ^ 2 * (5 * (7 * 31)) by norm_num,
    primeFactors_mul (by norm_num) (by norm_num), primeFactors_prime_pow (by decide) prime_three,
    primeFactors_mul (by norm_num) (by norm_num), prime_five.primeFactors,
    primeFactors_mul (by norm_num) (by norm_num), prime_seven.primeFactors, prime_31.primeFactors]
  ext x; simp only [mem_union, mem_singleton, mem_insert]

/-- The odd integer $9765 = 3^2 \cdot 5 \cdot 7 \cdot 31$ is primitive non-deficient:
$\sigma_1(9765) = 19968 \ge 19530 = 2 \cdot 9765$, while every prime quotient $9765 / p$
($p \in \{3, 5, 7, 31\}$) is deficient. -/
theorem primitiveNonDeficient_9765 : (9765 : ℕ).PrimitiveNonDeficient := by
  have h3 := sigma_one_prime_eq prime_three; have h32 := sigma_one_prime_sq_eq prime_three
  have h5 := sigma_one_prime_eq prime_five; have h7 := sigma_one_prime_eq prime_seven
  have h31 := sigma_one_prime_eq prime_31
  rw [primitiveNonDeficient_iff_div_primeFactors]
  refine ⟨(not_deficient_iff_two_le_abundancyIndex (by decide)).mp ?_, fun p hp ↦ ?_⟩
  · rw [deficient_iff_sigma_one_lt_two_mul, not_lt,
      show (9765 : ℕ) = 3 ^ 2 * (5 * (7 * 31)) by norm_num,
      (by decide : (3 ^ 2 : ℕ).Coprime (5 * (7 * 31))).sigma_one_mul,
      (by decide : (5 : ℕ).Coprime (7 * 31)).sigma_one_mul,
      (by decide : (7 : ℕ).Coprime 31).sigma_one_mul, h32, h5, h7, h31]; norm_num
  · rw [primeFactors_9765] at hp; simp only [mem_insert, mem_singleton] at hp
    rw [deficient_iff_sigma_one_lt_two_mul]
    rcases hp with rfl | rfl | rfl | rfl
    · rw [show (9765 / 3 : ℕ) = 3 * (5 * (7 * 31)) by norm_num,
        (by decide : (3 : ℕ).Coprime (5 * (7 * 31))).sigma_one_mul,
        (by decide : (5 : ℕ).Coprime (7 * 31)).sigma_one_mul,
        (by decide : (7 : ℕ).Coprime 31).sigma_one_mul, h3, h5, h7, h31]; norm_num
    · rw [show (9765 / 5 : ℕ) = 3 ^ 2 * (7 * 31) by norm_num,
        (by decide : (3 ^ 2 : ℕ).Coprime (7 * 31)).sigma_one_mul,
        (by decide : (7 : ℕ).Coprime 31).sigma_one_mul, h32, h7, h31]; norm_num
    · rw [show (9765 / 7 : ℕ) = 3 ^ 2 * (5 * 31) by norm_num,
        (by decide : (3 ^ 2 : ℕ).Coprime (5 * 31)).sigma_one_mul,
        (by decide : (5 : ℕ).Coprime 31).sigma_one_mul, h32, h5, h31]; norm_num
    · rw [show (9765 / 31 : ℕ) = 3 ^ 2 * (5 * 7) by norm_num,
        (by decide : (3 ^ 2 : ℕ).Coprime (5 * 7)).sigma_one_mul,
        (by decide : (5 : ℕ).Coprime 7).sigma_one_mul, h32, h5, h7]; norm_num

/-- The greatest prime factor of $9765 = 3^2 \cdot 5 \cdot 7 \cdot 31$ is $31$. -/
theorem greatestPrimeFactor_9765 : (9765 : ℕ).greatestPrimeFactor = 31 := by
  rw [greatestPrimeFactor_eq_iff (by decide : 2 ≤ 9765), primeFactors_9765]
  refine ⟨by decide, fun q hq ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide

/-- Sharpness witness refuting the Acquaah–Konyagin cube bound for general odd primitive
non-deficient integers: $3 \cdot 9765 = 29295 < 29791 = P^+(9765)^3$. -/
theorem three_mul_lt_greatestPrimeFactor_cube_9765 :
    3 * 9765 < (9765 : ℕ).greatestPrimeFactor ^ 3 := by
  rw [greatestPrimeFactor_9765]; norm_num

/-- Fractional-power form of the `9765` counterexample:
$(3 \cdot 9765)^{1 / 3} < P^+(9765) = 31$. -/
theorem three_mul_9765_rpow_one_third_lt_greatestPrimeFactor :
    (3 * (9765 : ℝ)) ^ ((1 : ℝ) / 3) < ((9765 : ℕ).greatestPrimeFactor : ℝ) := by
  rw [greatestPrimeFactor_9765, one_div,
    Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- There exists an odd primitive non-deficient integer $n$ with $3 n < P^+(n)^3$
(showing that the Acquaah–Konyagin bound does not extend from odd perfect numbers to all odd
primitive non-deficient integers). -/
theorem exists_odd_primitiveNonDeficient_three_mul_lt_greatestPrimeFactor_cube :
    ∃ n : ℕ, Odd n ∧ n.PrimitiveNonDeficient ∧ 3 * n < n.greatestPrimeFactor ^ 3 :=
  ⟨9765, odd_9765, primitiveNonDeficient_9765, three_mul_lt_greatestPrimeFactor_cube_9765⟩

end PrimitiveNonDeficientBound

section BertrandExponentOptimality

/-- For every $a \ge 1$ and prime $p$ strictly between $2^a$ and $2^{a + 1}$, the integer $2^a p$
is primitive non-deficient. -/
theorem primitiveNonDeficient_two_pow_mul_prime {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hlt1 : 2 ^ a < p) (hlt2 : p < 2 ^ (a + 1)) : (2 ^ a * p).PrimitiveNonDeficient := by
  have h2a_ge : 2 ≤ 2 ^ a := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) ha)
  have hcop : (2 : ℕ).Coprime p := prime_two.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := (prime_dvd_prime_iff_eq prime_two hp).mp hd; omega
  have hpf : (2 ^ a * p).primeFactors = {2, p} := by
    rw [primeFactors_mul (pow_ne_zero a (by decide)) hp.ne_zero,
      primeFactors_prime_pow (by omega) prime_two, hp.primeFactors]
    ext x; simp only [mem_union, mem_singleton, mem_insert]
  have hpow_succ : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
  rw [primitiveNonDeficient_iff_div_primeFactors]
  refine ⟨(not_deficient_iff_two_le_abundancyIndex (mul_pos (pow_pos (by decide) a) hp.pos)).mp ?_,
    fun q hq ↦ ?_⟩
  · rw [deficient_iff_sigma_one_lt_two_mul, not_lt, (hcop.pow_left a).sigma_one_mul,
      sigma_one_two_pow, sigma_one_prime_eq hp]
    have := Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (a + 1)); nlinarith
  · rw [hpf] at hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · have hsplit : 2 ^ a * p = 2 * (2 ^ (a - 1) * p) := by
        conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ', mul_assoc]
      have hdiv : 2 ^ a * p / 2 = 2 ^ (a - 1) * p := by
        rw [hsplit, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [hdiv, deficient_iff_sigma_one_lt_two_mul, (hcop.pow_left (a - 1)).sigma_one_mul,
        sigma_one_two_pow, Nat.sub_add_cancel ha, sigma_one_prime_eq hp]
      have := Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ a); nlinarith
    · rw [Nat.mul_div_cancel _ hp.pos, deficient_iff_sigma_one_lt_two_mul, sigma_one_two_pow]
      omega

/-- For every natural exponent $a$ and prime $p$, the greatest prime factor of $2^a p$ is $p$. -/
theorem greatestPrimeFactor_two_pow_mul_prime (a : ℕ) {p : ℕ} (hp : p.Prime) :
    (2 ^ a * p).greatestPrimeFactor = p := by
  have h2a_pos : 1 ≤ 2 ^ a := one_le_pow₀ (by decide : 1 ≤ 2)
  rw [greatestPrimeFactor_eq_iff (by nlinarith [hp.two_le] : 2 ≤ 2 ^ a * p)]
  refine ⟨mem_primeFactors.mpr ⟨hp, dvd_mul_left p (2 ^ a), by nlinarith [hp.two_le]⟩,
    fun q hq ↦ ?_⟩
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  rcases hq_pr.dvd_mul.mp (dvd_of_mem_primeFactors hq) with h2 | hpq
  · exact (Nat.le_of_dvd (by decide) (hq_pr.dvd_of_dvd_pow h2)).trans hp.two_le
  · exact (prime_dvd_prime_iff_eq hq_pr hp).mp hpq ▸ le_rfl

private lemma exists_prime_between_two_pow {a : ℕ} (ha : 1 ≤ a) :
    ∃ p : ℕ, p.Prime ∧ 2 ^ a < p ∧ p < 2 ^ (a + 1) := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ a) (by positivity)
  have h2a_ge : 2 ≤ 2 ^ a := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) ha)
  have hle' : p ≤ 2 ^ (a + 1) := by rwa [pow_succ']
  have hne : p ≠ 2 ^ (a + 1) := fun heq ↦ by
    rw [heq, pow_succ'] at hp; exact Nat.not_prime_mul (by decide) (by omega) hp
  exact ⟨p, hp, hgt, lt_of_le_of_ne hle' hne⟩

private lemma exists_pnd_two_pow_mul (N : ℕ) {x : ℝ} (hx : 0 < x) (C : ℝ) :
    ∃ a p : ℕ, p.Prime ∧ N ≤ 2 ^ a * p ∧ (2 ^ a * p).PrimitiveNonDeficient ∧
      (2 ^ a * p).greatestPrimeFactor = p ∧ 2 ^ a < p ∧ C < ((2 ^ a : ℕ) : ℝ) ^ x := by
  have hr : 1 < (2 : ℝ) ^ x := Real.one_lt_rpow (by norm_num) hx
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ((2 : ℝ) ^ x - 1))
  set a := max (m + 1) (N + 1)
  have ha : 1 ≤ a := by omega
  obtain ⟨p, hp, hgt, hlt⟩ := exists_prime_between_two_pow ha
  have hbern : 1 + (a : ℝ) * ((2 : ℝ) ^ x - 1) ≤ ((2 : ℝ) ^ x) ^ a := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (2 : ℝ) ^ x - 1) a
    simpa [add_sub_cancel] using h
  have hCa : C < ((2 ^ a : ℕ) : ℝ) ^ x := by
    rw [← pow_rpow_two_pow a x]
    have hCm : C < (m : ℝ) * ((2 : ℝ) ^ x - 1) := (div_lt_iff₀ (sub_pos.mpr hr)).mp hm
    have hma : (m : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (by omega)
    nlinarith
  have ha_lt := a.lt_two_pow_self
  exact ⟨a, p, hp, (by omega : N ≤ 2 ^ a).trans (Nat.le_mul_of_pos_right (2 ^ a) hp.pos),
    primitiveNonDeficient_two_pow_mul_prime ha hp hgt hlt,
    greatestPrimeFactor_two_pow_mul_prime a hp, hgt, hCa⟩

/-- For every threshold $N \in \mathbb{N}$, there exists a primitive non-deficient integer
$n \ge N$ satisfying $n < P^+(n)^2$. -/
theorem exists_ge_primitiveNonDeficient_lt_greatestPrimeFactor_sq (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n.PrimitiveNonDeficient ∧ n < n.greatestPrimeFactor ^ 2 := by
  obtain ⟨a, p, hp, hN, hpnd, hgpf, hgt, _⟩ :=
    exists_pnd_two_pow_mul N (x := 1) (by norm_num) 0
  exact ⟨2 ^ a * p, hN, hpnd, by rw [hgpf, sq]; exact Nat.mul_lt_mul_of_pos_right hgt hp.pos⟩

/-- Exponent-$2$ optimality above any threshold $N$: for every $\alpha > 2$ and $C \in \mathbb{R}$,
there exists a primitive non-deficient integer $n \ge N$ with $C n < P^+(n)^\alpha$. -/
theorem exists_ge_primitiveNonDeficient_mul_lt_greatestPrimeFactor_rpow (N : ℕ) {α : ℝ}
    (hα : 2 < α) (C : ℝ) :
    ∃ n : ℕ, N ≤ n ∧ n.PrimitiveNonDeficient ∧
      C * (n : ℝ) < (n.greatestPrimeFactor : ℝ) ^ α := by
  obtain ⟨a, p, hp, hN, hpnd, hgpf, hgt, hCa⟩ :=
    exists_pnd_two_pow_mul N (x := α - 2) (by linarith) C
  set n := 2 ^ a * p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpnd.pos
  have hp_rpow : ((2 ^ a : ℕ) : ℝ) ^ (α - 2) < (p : ℝ) ^ (α - 2) :=
    Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hgt) (by linarith)
  have hn_lt_sq : (n : ℝ) < (p : ℝ) ^ (2 : ℝ) := by
    have hnat : n < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hgt hp.pos
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hnat
  refine ⟨n, hN, hpnd, ?_⟩
  rw [hgpf]
  calc C * (n : ℝ) < ((2 ^ a : ℕ) : ℝ) ^ (α - 2) * (n : ℝ) := mul_lt_mul_of_pos_right hCa hn_pos
    _ < (p : ℝ) ^ (α - 2) * (p : ℝ) ^ (2 : ℝ) :=
        _root_.mul_lt_mul'' hp_rpow hn_lt_sq (by positivity) hn_pos.le
    _ = (p : ℝ) ^ (α - 2 + 2) := (Real.rpow_add (by exact_mod_cast hp.pos) (α - 2) 2).symm
    _ = (p : ℝ) ^ α := by ring_nf

/-- Exponent-$2$ optimality of $P^+(n)^2 < 2 n$: for every $\alpha > 2$ and $C \in \mathbb{R}$,
there exists a primitive non-deficient integer $n$ with $C n < P^+(n)^\alpha$. -/
theorem exists_primitiveNonDeficient_mul_lt_greatestPrimeFactor_rpow {α : ℝ} (hα : 2 < α)
    (C : ℝ) :
    ∃ n : ℕ, n.PrimitiveNonDeficient ∧ C * (n : ℝ) < (n.greatestPrimeFactor : ℝ) ^ α := by
  obtain ⟨n, _, hpnd, hlt⟩ :=
    exists_ge_primitiveNonDeficient_mul_lt_greatestPrimeFactor_rpow 0 hα C
  exact ⟨n, hpnd, hlt⟩

/-- Reciprocal-exponent optimality above any threshold $N$: for every $\theta < 1 / 2$ and
$C \in \mathbb{R}$, there exists a primitive non-deficient integer $n \ge N$ with
$C n^\theta < P^+(n)$. -/
theorem exists_ge_primitiveNonDeficient_mul_rpow_lt_greatestPrimeFactor (N : ℕ) {θ : ℝ}
    (hθ : θ < 1 / 2) (C : ℝ) :
    ∃ n : ℕ, N ≤ n ∧ n.PrimitiveNonDeficient ∧ C * (n : ℝ) ^ θ < (n.greatestPrimeFactor : ℝ) := by
  set η := max θ 0
  have hη0 : 0 ≤ η := le_max_right _ _
  have hη_lt : η < 1 / 2 := max_lt hθ (by norm_num)
  obtain ⟨a, p, hp, hN, hpnd, hgpf, hgt, hCa⟩ :=
    exists_pnd_two_pow_mul N (x := 1 - 2 * η) (by linarith) (max C 1)
  set n := 2 ^ a * p
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpnd.pos
  have hn_le_sq : (n : ℝ) ≤ (p : ℝ) ^ (2 : ℝ) := by
    have hnat : n < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hgt hp.pos
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hnat.le
  have hn_η_le : (n : ℝ) ^ η ≤ (p : ℝ) ^ (2 * η) :=
    (Real.rpow_le_rpow (by positivity) hn_le_sq hη0).trans_eq
      (Real.rpow_mul (by positivity) 2 η).symm
  have hCp : max C 1 < (p : ℝ) ^ (1 - 2 * η) :=
    hCa.trans (Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hgt) (by linarith))
  refine ⟨n, hN, hpnd, ?_⟩
  rw [hgpf]
  calc C * (n : ℝ) ^ θ ≤ max C 1 * (n : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos (by linarith) θ).le
    _ ≤ max C 1 * (p : ℝ) ^ (2 * η) := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)).trans hn_η_le)
        (zero_le_one.trans (le_max_right _ _))
    _ < (p : ℝ) ^ (1 - 2 * η) * (p : ℝ) ^ (2 * η) :=
        mul_lt_mul_of_pos_right hCp (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _)
    _ = (p : ℝ) ^ (1 - 2 * η + 2 * η) := (Real.rpow_add (by exact_mod_cast hp.pos) _ _).symm
    _ = (p : ℝ) := by ring_nf; exact Real.rpow_one (p : ℝ)

/-- Reciprocal-exponent optimality of $P^+(n) < (2 n)^{1 / 2}$: for every $\theta < 1 / 2$ and
$C \in \mathbb{R}$, there exists a primitive non-deficient integer $n$ with
$C n^\theta < P^+(n)$. -/
theorem exists_primitiveNonDeficient_mul_rpow_lt_greatestPrimeFactor {θ : ℝ} (hθ : θ < 1 / 2)
    (C : ℝ) :
    ∃ n : ℕ, n.PrimitiveNonDeficient ∧ C * (n : ℝ) ^ θ < (n.greatestPrimeFactor : ℝ) := by
  obtain ⟨n, _, hpnd, hlt⟩ :=
    exists_ge_primitiveNonDeficient_mul_rpow_lt_greatestPrimeFactor 0 hθ C
  exact ⟨n, hpnd, hlt⟩

end BertrandExponentOptimality

section AcquaahKonyagin

private lemma euler_prime_half_equations {n q m : ℕ} (hp : n.Perfect) (hq : q.Prime)
    (hq4 : q % 4 = 1) (hcop : q.Coprime m) (hn : n = q * m ^ 2) :
    2 * ((q + 1) / 2) = q + 1 ∧ 0 < (q + 1) / 2 ∧
      σ 1 (m ^ 2) = σ 1 (m ^ 2) / q * q ∧ m ^ 2 = σ 1 (m ^ 2) / q * ((q + 1) / 2) ∧
      0 < σ 1 (m ^ 2) / q := by
  have h2h : 2 * ((q + 1) / 2) = q + 1 := by omega
  have hsig_eq : (q + 1) * σ 1 (m ^ 2) = 2 * (q * m ^ 2) := by
    have h1 := hp.sigma_one_eq_two_mul
    rwa [hn, (hcop.pow_right 2).sigma_one_mul, sigma_one_prime_eq hq] at h1
  have hhm : (q + 1) / 2 * σ 1 (m ^ 2) = q * m ^ 2 := by
    rw [← h2h, mul_assoc] at hsig_eq; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hsig_eq
  have hq_dvd : q ∣ σ 1 (m ^ 2) := by
    simpa using hp.prime_pow_dvd_sigma_one_sq_of_eq_prime_pow_mul_sq hq hcop
      (show n = q ^ 1 * m ^ 2 by simpa using hn)
  have hk_eq : σ 1 (m ^ 2) = σ 1 (m ^ 2) / q * q := (Nat.div_mul_cancel hq_dvd).symm
  have hm2_eq : m ^ 2 = σ 1 (m ^ 2) / q * ((q + 1) / 2) := Nat.eq_of_mul_eq_mul_left hq.pos <| by
    calc q * m ^ 2 = (q + 1) / 2 * σ 1 (m ^ 2) := hhm.symm
      _ = (q + 1) / 2 * (σ 1 (m ^ 2) / q * q) := by rw [← hk_eq]
      _ = q * (σ 1 (m ^ 2) / q * ((q + 1) / 2)) := by ring
  have hk_pos : 0 < σ 1 (m ^ 2) / q := by
    by_contra! h0; rw [Nat.le_zero.mp h0, zero_mul] at hm2_eq
    exact pow_ne_zero 2 (ne_zero_of_prime_of_coprime hq hcop) hm2_eq
  exact ⟨h2h, by have := hq.two_le; omega, hk_eq, hm2_eq, hk_pos⟩

private lemma pow_dvd_mul_pred_sub_one {p b c t q : ℕ} (hp : 3 ≤ p) (ht : 1 ≤ t)
    (hc : c ≤ 2 * b) (heq : (p - 1) * t * q + 1 = p ^ (2 * b + 1)) (hdvd : p ^ c ∣ q + 1) :
    p ^ c ∣ t * (p - 1) - 1 := by
  have htp1 : 1 ≤ t * (p - 1) := by simpa using Nat.mul_le_mul ht (by omega : 1 ≤ p - 1)
  have hq1 : ((p ^ c : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
  have hpow : ((p ^ c : ℕ) : ℤ) ∣ ((p ^ (2 * b + 1) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))
  have hcast_eq : ((p : ℤ) - 1) * (t : ℤ) * (q : ℤ) + 1 = ((p ^ (2 * b + 1) : ℕ) : ℤ) := by
    have h1 : (((p - 1) * t * q + 1 : ℕ) : ℤ) = ((p ^ (2 * b + 1) : ℕ) : ℤ) :=
      congr_arg Nat.cast heq
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one] at h1; exact h1
  have hcast_sub : ((t * (p - 1) - 1 : ℕ) : ℤ) = (t : ℤ) * ((p : ℤ) - 1) - 1 := by
    rw [Nat.cast_sub htp1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hid : ((t * (p - 1) - 1 : ℕ) : ℤ) =
      (t : ℤ) * ((p : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) - ((p ^ (2 * b + 1) : ℕ) : ℤ) := by
    rw [hcast_sub, ← hcast_eq, Nat.cast_add, Nat.cast_one]; ring
  have hsub_dvd : ((p ^ c : ℕ) : ℤ) ∣
      (t : ℤ) * ((p : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) - ((p ^ (2 * b + 1) : ℕ) : ℤ) :=
    _root_.dvd_sub (dvd_mul_of_dvd_right hq1 _) hpow
  exact Int.natCast_dvd_natCast.mp (hid.symm ▸ hsub_dvd)

private lemma two_mul_lt_three_mul_of_geom {p b c t q k : ℕ} (hp_pr : p.Prime) (hp_odd : Odd p)
    (hp3 : 3 ≤ p) (hq : 0 < q) (ht_pos : 1 ≤ t) (ht_odd : Odd t) (hc_le : c ≤ 2 * b)
    (hgeom_eq : (p - 1) * t * q + 1 = p ^ (2 * b + 1)) (htk_mul : t * p ^ (2 * b) ≤ k * p ^ c)
    (hpc_dvd : p ^ c ∣ q + 1) : 2 * q < 3 * k := by
  have hgeom_lt : (p - 1) * t * q < p * p ^ (2 * b) := by rw [pow_succ'] at hgeom_eq; omega
  rcases eq_or_ne c 0 with rfl | hc_ne0
  · rw [pow_zero, mul_one] at htk_mul
    have hpb_le_k : p ^ (2 * b) ≤ k := (Nat.le_mul_of_pos_left _ ht_pos).trans htk_mul
    have hsub_p := Nat.sub_add_cancel hp_pr.one_le
    have hmul_p : 2 * q * p < 3 * k * p := by
      have h1 : 2 * q * p ≤ 3 * (p - 1) * q := by nlinarith
      have h2 : 3 * (p - 1) * q ≤ 3 * ((p - 1) * t * q) := by
        have := Nat.le_mul_of_pos_left q ht_pos; nlinarith
      have h3 : 3 * ((p - 1) * t * q) < 3 * (p * p ^ (2 * b)) :=
        Nat.mul_lt_mul_of_pos_left hgeom_lt (by decide)
      have h4 : 3 * (p * p ^ (2 * b)) ≤ 3 * k * p := by
        rw [show 3 * (p * p ^ (2 * b)) = 3 * p ^ (2 * b) * p by ring]
        exact Nat.mul_le_mul_right p (Nat.mul_le_mul_left 3 hpb_le_k)
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul_p
  · have hdiv_sub := pow_dvd_mul_pred_sub_one hp3 ht_pos hc_le hgeom_eq hpc_dvd
    rcases (by omega : c = 1 ∨ 2 ≤ c) with rfl | hc2
    · rw [pow_one] at hdiv_sub htk_mul
      have htp1 : 1 ≤ t * (p - 1) := by simpa using Nat.mul_le_mul ht_pos (by omega : 1 ≤ p - 1)
      have hsum_tp : (t * (p - 1) - 1) + (t + 1) = t * p := by
        have := Nat.sub_add_cancel hp_pr.one_le; have := Nat.sub_add_cancel htp1; nlinarith
      have hp_dvd_t1 : p ∣ t + 1 :=
        (Nat.dvd_add_right hdiv_sub).mp (hsum_tp.symm ▸ dvd_mul_left p t)
      have h2_dvd_t1 : 2 ∣ t + 1 := by rcases ht_odd with ⟨u, rfl⟩; exact ⟨u + 1, by ring⟩
      have h2p_le : 2 * p ≤ t + 1 := Nat.le_of_dvd (Nat.succ_pos t)
        ((coprime_two_of_odd hp_odd).mul_dvd_of_dvd_of_dvd h2_dvd_t1 hp_dvd_t1)
      have : 2 * q < k := Nat.lt_of_mul_lt_mul_right (a := p ^ 2) <|
        calc 2 * q * p ^ 2 ≤ (p - 1) * q * p ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          _ ≤ (p - 1) * q * t ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
          _ = t * ((p - 1) * t * q) := by ring
          _ < t * (p * p ^ (2 * b)) := Nat.mul_lt_mul_of_pos_left hgeom_lt ht_pos
          _ = p * (t * p ^ (2 * b)) := by ring
          _ ≤ p * (k * p) := Nat.mul_le_mul_left p htk_mul
          _ = k * p ^ 2 := by ring
      omega
    · have htp_gt1 : 1 < t * (p - 1) := by
        have := Nat.mul_le_mul ht_pos (by omega : 2 ≤ p - 1); omega
      have hpc_lt : p ^ c < t * (p - 1) := by have := Nat.le_of_dvd (by omega) hdiv_sub; omega
      have hpc_q_lt : p ^ c * q < p * (p - 1) * k := Nat.lt_of_mul_lt_mul_left (a := p ^ c) <|
        calc p ^ c * (p ^ c * q) = (p ^ c) ^ 2 * q := by ring
          _ ≤ (t * (p - 1)) ^ 2 * q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hpc_lt.le 2)
          _ = t * (p - 1) * ((p - 1) * t * q) := by ring
          _ < t * (p - 1) * (p * p ^ (2 * b)) := Nat.mul_lt_mul_of_pos_left hgeom_lt (by omega)
          _ = p * (p - 1) * (t * p ^ (2 * b)) := by ring
          _ ≤ p * (p - 1) * (k * p ^ c) := Nat.mul_le_mul_left _ htk_mul
          _ = p ^ c * (p * (p - 1) * k) := by ring
      have hp_pred_lt : p * (p - 1) < p ^ 2 := by have := Nat.sub_add_cancel hp_pr.one_le; nlinarith
      have : q < k := Nat.lt_of_mul_lt_mul_left (a := p * (p - 1)) <|
        calc p * (p - 1) * q < p ^ 2 * q := Nat.mul_lt_mul_of_pos_right hp_pred_lt hq
          _ ≤ p ^ c * q := Nat.mul_le_mul_right q (Nat.pow_le_pow_right hp_pr.pos hc2)
          _ < p * (p - 1) * k := hpc_q_lt
      omega

/-- Core Acquaah–Konyagin estimate for odd perfect numbers with Euler exponent $e = 1$: if
$n = q m^2$ is odd perfect with $q$ prime, $q \equiv 1 \pmod 4$, and $\gcd(q, m) = 1$, then
$q^2 < 3 m^2$. -/
theorem Perfect.sq_lt_three_mul_sq_of_odd_eq_prime_mul_sq {n q m : ℕ}
    (hp : n.Perfect) (ho : Odd n) (hq : q.Prime) (hq4 : q % 4 = 1) (hcop : q.Coprime m)
    (hn : n = q * m ^ 2) : q ^ 2 < 3 * m ^ 2 := by
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  have hm_odd : Odd m := odd_of_odd_eq_pow_mul_sq ho (show n = q ^ 1 * m ^ 2 by simpa using hn)
  obtain ⟨h2h, hh_pos, hk_eq, hm2_eq, hk_pos⟩ := euler_prime_half_equations hp hq hq4 hcop hn
  set h := (q + 1) / 2; set k := σ 1 (m ^ 2) / q
  have hsig_prod : σ 1 (m ^ 2) = ∏ p ∈ m.primeFactors, σ 1 (p ^ (2 * m.factorization p)) := by
    rw [sq_eq_prod_primeFactors_pow hm0]
    exact sigma_one_prod_prime_pow (fun _ hx ↦ prime_of_mem_primeFactors hx) _
  have hq_dvd_prod : q ∣ ∏ p ∈ m.primeFactors, σ 1 (p ^ (2 * m.factorization p)) := by
    rw [← hsig_prod]; exact ⟨k, by rw [hk_eq, mul_comm]⟩
  obtain ⟨p, hp_mem, hq_dvd_p⟩ := exists_mem_dvd_of_prime_dvd_prod hq hq_dvd_prod
  have hp_pr : p.Prime := prime_of_mem_primeFactors hp_mem
  obtain ⟨hp_odd, hp3⟩ := odd_and_three_le_of_odd_of_mem_primeFactors hm_odd hp_mem
  set b := m.factorization p; set t := σ 1 (p ^ (2 * b)) / q
  have ht_eq : σ 1 (p ^ (2 * b)) = t * q := (Nat.div_mul_cancel hq_dvd_p).symm
  have ht_pos : 1 ≤ t := by
    by_contra! h0
    have := ArithmeticFunction.sigma_pos 1 (p ^ (2 * b)) (pow_ne_zero _ hp_pr.ne_zero)
    rw [Nat.le_zero.mp (by omega : t ≤ 0), zero_mul] at ht_eq; omega
  have hp_cop_t : p.Coprime t := by
    have hcop_sig := hp_pr.coprime_sigma_one_pow (2 * b)
    rw [ht_eq] at hcop_sig; exact hcop_sig.coprime_mul_right_right
  have ht_dvd_k : t ∣ k := by
    have hdvd_sig : σ 1 (p ^ (2 * b)) ∣ σ 1 (m ^ 2) := by
      rw [hsig_prod]; exact Finset.dvd_prod_of_mem _ hp_mem
    rw [ht_eq, hk_eq] at hdvd_sig; exact (Nat.mul_dvd_mul_iff_right hq.pos).mp hdvd_sig
  have ht_odd : Odd t := by
    have ho_sig := odd_sigma_one_prime_pow_of_even hp_pr hp_odd (even_two_mul b)
    rw [ht_eq] at ho_sig; exact ho_sig.of_dvd_nat (dvd_mul_right t q)
  have hgeom_eq : (p - 1) * t * q + 1 = p ^ (2 * b + 1) := by
    have h1 := mul_pred_sigma_one_prime_pow hp_pr (2 * b); rw [ht_eq] at h1
    linarith [Nat.sub_add_cancel (one_le_pow₀ hp_pr.one_le : 1 ≤ p ^ (2 * b + 1)),
      show (p - 1) * (t * q) = (p - 1) * t * q by ring]
  have hfac_split : k.factorization p + h.factorization p = 2 * b := by
    have h1 := congr_arg (fun x : ℕ ↦ x.factorization p) hm2_eq
    rw [factorization_sq_apply, factorization_mul hk_pos.ne' hh_pos.ne', add_apply] at h1
    omega
  set c := h.factorization p; have hc_le : c ≤ 2 * b := by omega
  have htk_le : t * p ^ (2 * b - c) ≤ k := Nat.le_of_dvd hk_pos
    ((hp_cop_t.pow_left (2 * b - c)).symm.mul_dvd_of_dvd_of_dvd ht_dvd_k
      (pow_dvd_of_le_fac hk_pos.ne' hp_pr (by omega)))
  have htk_mul : t * p ^ (2 * b) ≤ k * p ^ c := by
    calc t * p ^ (2 * b) = t * (p ^ (2 * b - c) * p ^ c) := by
            rw [← pow_add, Nat.sub_add_cancel hc_le]
      _ = (t * p ^ (2 * b - c)) * p ^ c := by ring
      _ ≤ k * p ^ c := Nat.mul_le_mul_right (p ^ c) htk_le
  have h2q_lt_3k := two_mul_lt_three_mul_of_geom hp_pr hp_odd hp3 hq.pos ht_pos ht_odd hc_le
    hgeom_eq htk_mul ((pow_dvd_of_le_fac hh_pos.ne' hp_pr le_rfl).trans ⟨2, by linarith⟩)
  calc q ^ 2 < q * (q + 1) := by nlinarith [hq.pos]
    _ = (2 * q) * h := by rw [← h2h]; ring
    _ < (3 * k) * h := Nat.mul_lt_mul_of_pos_right h2q_lt_3k hh_pos
    _ = 3 * (k * h) := by ring
    _ = 3 * m ^ 2 := by rw [← hm2_eq]

/-- **Acquaah–Konyagin theorem (2012)**: every prime factor $r$ of an odd perfect number $n$
satisfies $r^3 < 3 n$. -/
theorem Perfect.prime_cube_lt_three_mul_of_odd {n r : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hr : r ∈ n.primeFactors) : r ^ 3 < 3 * n := by
  obtain ⟨q, e, m, hq, hq4, he4, he1, hcop, hn⟩ := hp.exists_eq_prime_pow_mul_sq_of_odd ho
  have hr_pr : r.Prime := prime_of_mem_primeFactors hr
  by_cases hrq : r = q
  · subst hrq
    rcases (by omega : e = 1 ∨ 5 ≤ e) with rfl | he5
    · have hn1 : n = r * m ^ 2 := by simpa using hn
      calc r ^ 3 = r * r ^ 2 := by ring
        _ < r * (3 * m ^ 2) := Nat.mul_lt_mul_of_pos_left
            (hp.sq_lt_three_mul_sq_of_odd_eq_prime_mul_sq ho hq hq4 hcop hn1) hq.pos
        _ = 3 * n := by rw [hn1]; ring
    · have := Nat.le_of_dvd hp.2 ((pow_dvd_pow r he5).trans (hn ▸ dvd_mul_right (r ^ e) (m ^ 2)))
      have := Nat.pow_lt_pow_right hr_pr.one_lt (by decide : 3 < 5); omega
  · obtain ⟨hr_m, hfac⟩ := factorization_eq_two_mul_of_eq_pow_mul_sq hq hcop he1 hn hr hrq
    have := one_le_fac hr_m
    rcases (by omega : m.factorization r = 1 ∨ 2 ≤ m.factorization r) with hb1 | hb2
    · have := Nat.le_of_dvd hp.2 (prime_sq_mul_sq_add_add_one_dvd hp ho hr (by omega))
      have : r ^ 3 < r ^ 2 * (r ^ 2 + r + 1) :=
        calc r ^ 3 = r ^ 2 * r := by ring
          _ < r ^ 2 * (r ^ 2 + r + 1) :=
              Nat.mul_lt_mul_of_pos_left (by nlinarith [hr_pr.two_le]) (pow_pos hr_pr.pos 2)
      omega
    · have := Nat.le_of_dvd hp.2 (pow_dvd_of_le_fac hp.2.ne' hr_pr (by omega : 4 ≤ _))
      have := Nat.pow_lt_pow_right hr_pr.one_lt (by decide : 3 < 4); omega

/-- **Acquaah–Konyagin theorem (2012)**: the greatest prime factor of an odd perfect number $n$
satisfies $P^+(n)^3 < 3 n$. -/
theorem Perfect.greatestPrimeFactor_cube_lt_three_mul {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    n.greatestPrimeFactor ^ 3 < 3 * n :=
  hp.prime_cube_lt_three_mul_of_odd ho
    (greatestPrimeFactor_mem_primeFactors hp.primitiveNonDeficient.two_le)

/-- Real fractional-power form of the Acquaah–Konyagin theorem: for every odd perfect number $n$,
$P^+(n) < (3 n)^{1 / 3}$. -/
theorem Perfect.cast_greatestPrimeFactor_lt_three_mul_rpow {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    (n.greatestPrimeFactor : ℝ) < (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    cast_lt_rpow_inv (k := 3) (by decide) (hp.greatestPrimeFactor_cube_lt_three_mul ho)

end AcquaahKonyagin

section ZelinskyBounds

/-- If $r < q$ are primes with $r$ odd and $q \mid r^2 + r + 1$, then $r \nmid q + 1$. -/
theorem not_dvd_add_one_of_dvd_sq_add_add_one {r q : ℕ} (hr : r.Prime) (hro : Odd r)
    (hq : q.Prime) (hlt : r < q) (hdvd : q ∣ r ^ 2 + r + 1) : ¬ r ∣ q + 1 := by
  intro hr_dvd
  have hr3 : 3 ≤ r := by
    have : r ≠ 2 := fun h2 ↦ absurd (h2 ▸ hro) (by decide); have := hr.two_le; omega
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hq_ge : r + 2 ≤ q := by rcases hro with ⟨a, rfl⟩; rcases hqo with ⟨b, rfl⟩; omega
  obtain ⟨t, ht⟩ := hdvd
  have hsum_odd : Odd (r ^ 2 + r + 1) := by
    rcases hro with ⟨a, rfl⟩; exact ⟨2 * a ^ 2 + 3 * a + 1, by ring⟩
  have ht_odd : Odd t := (ht ▸ hsum_odd).of_dvd_nat (dvd_mul_left t q)
  have htq : t * q = r ^ 2 + r + 1 := by rw [mul_comm, ← ht]
  have hid : t * (q + 1) = r * (r + 1) + (t + 1) := by nlinarith
  have hr_dvd_t1 : r ∣ t + 1 :=
    (Nat.dvd_add_right (dvd_mul_right r (r + 1))).mp (hid ▸ dvd_mul_of_dvd_right hr_dvd t)
  have h2_dvd_t1 : 2 ∣ t + 1 := by rcases ht_odd with ⟨u, rfl⟩; exact ⟨u + 1, by ring⟩
  have h2r_le : 2 * r ≤ t + 1 := Nat.le_of_dvd (Nat.succ_pos t)
    ((coprime_two_of_odd hro).mul_dvd_of_dvd_of_dvd h2_dvd_t1 hr_dvd_t1)
  have hmul : (2 * r - 1) * (r + 2) ≤ t * q := Nat.mul_le_mul (by omega) hq_ge
  have hexp : (2 * r - 1) * (r + 2) + (r + 2) = 2 * r * (r + 2) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  nlinarith

/-- If $r < q$ are primes with $r$ odd and $q \mid r^2 + r + 1$, then $r \nmid (q + 1) / 2$. -/
theorem not_dvd_add_one_div_two_of_dvd_sq_add_add_one {r q : ℕ} (hr : r.Prime) (hro : Odd r)
    (hq : q.Prime) (hlt : r < q) (hdvd : q ∣ r ^ 2 + r + 1) : ¬ r ∣ (q + 1) / 2 := fun hd ↦ by
  have hqo : Odd q := hq.odd_of_ne_two (by have := hr.two_le; omega)
  have h2h : 2 * ((q + 1) / 2) = q + 1 := by rcases hqo with ⟨k, rfl⟩; omega
  exact not_dvd_add_one_of_dvd_sq_add_add_one hr hro hq hlt hdvd (hd.trans ⟨2, by linarith⟩)

private lemma extreme_primes_of_odd_perfect {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    n.greatestPrimeFactor ∈ n.primeFactors ∧ n.secondGreatestPrimeFactor ∈ n.primeFactors ∧
      n.greatestPrimeFactor.Prime ∧ n.secondGreatestPrimeFactor.Prime ∧
      n.secondGreatestPrimeFactor < n.greatestPrimeFactor ∧
      n.greatestPrimeFactor.Coprime n.secondGreatestPrimeFactor := by
  have h3 := three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex ho
    hp.abundancyIndex_eq_two.ge
  have hpk := greatestPrimeFactor_mem_primeFactors hp.primitiveNonDeficient.two_le
  have hr := secondGreatestPrimeFactor_mem_primeFactors (by omega : 2 ≤ n.primeFactors.card)
  have hpk_pr := prime_of_mem_primeFactors hpk; have hr_pr := prime_of_mem_primeFactors hr
  have hlt := secondGreatestPrimeFactor_lt_greatestPrimeFactor (by omega : 2 ≤ n.primeFactors.card)
  refine ⟨hpk, hr, hpk_pr, hr_pr, hlt, hpk_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_⟩
  have := (prime_dvd_prime_iff_eq hpk_pr hr_pr).mp hd; omega

private lemma cast_mul_lt_rpow_four {a b c n : ℕ} (h : (a * b) ^ 4 < c * n ^ 2) :
    (a : ℝ) * (b : ℝ) < (c : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have hcn : ((c * n ^ 2 : ℕ) : ℝ) = (c : ℝ) * (n : ℝ) ^ (2 : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast]; norm_num
  calc (a : ℝ) * (b : ℝ) = ((a * b : ℕ) : ℝ) := by rw [Nat.cast_mul]
    _ < ((c * n ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        simpa using cast_lt_rpow_inv (k := 4) (by decide) h
    _ = ((c : ℝ) * (n : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [hcn]
    _ = (c : ℝ) ^ ((1 : ℝ) / 4) * ((n : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.mul_rpow (Nat.cast_nonneg c) (Real.rpow_nonneg (Nat.cast_nonneg n) 2)
    _ = (c : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) / 4)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    _ = (c : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) := by norm_num

private lemma prod_pow_four_case_pk_eq_q {n pk m r : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hq : pk.Prime) (hq4 : pk % 4 = 1) (hcop : pk.Coprime m) (hn : n = pk * m ^ 2)
    (hr_mem : r ∈ m.primeFactors) (hr_odd : Odd r) (hr_lt_pk : r < pk) :
    (pk * r) ^ 4 < 4 * n ^ 2 := by
  have hr_pr : r.Prime := prime_of_mem_primeFactors hr_mem
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  have hm2_pos : 0 < m ^ 2 := pow_pos (pos_of_ne_zero hm0) 2
  have hAK := hp.sq_lt_three_mul_sq_of_odd_eq_prime_mul_sq ho hq hq4 hcop hn
  have hAK_le : r ^ 4 ≤ m ^ 2 → pk ^ 2 * r ^ 4 < 4 * m ^ 4 := fun hle ↦ by
    calc pk ^ 2 * r ^ 4 < (3 * m ^ 2) * r ^ 4 :=
          Nat.mul_lt_mul_of_pos_right hAK (pow_pos hr_pr.pos 4)
      _ ≤ (3 * m ^ 2) * m ^ 2 := Nat.mul_le_mul_left _ hle
      _ = 3 * m ^ 4 := by ring
      _ < 4 * m ^ 4 := by have := pow_pos (pos_of_ne_zero hm0) 4; omega
  have hb_pos : 1 ≤ m.factorization r := one_le_fac hr_mem
  have hcore : pk ^ 2 * r ^ 4 < 4 * m ^ 4 := by
    rcases (by omega : m.factorization r = 1 ∨ 2 ≤ m.factorization r) with hb1 | hb2
    · obtain ⟨h2h, _, hk_eq, hm2_eq, _⟩ := euler_prime_half_equations hp hq hq4 hcop hn
      have hsig_dvd : r ^ 2 + r + 1 ∣ σ 1 (m ^ 2) / pk * pk :=
        hk_eq ▸ sq_add_add_one_dvd_sigma_one_sq hm0 hr_pr hb1
      have hr2_dvd : r ^ 2 ∣ m ^ 2 :=
        pow_dvd_of_le_fac (pow_ne_zero 2 hm0) hr_pr (by rw [factorization_sq_apply]; omega)
      by_cases hpk_dvd : pk ∣ r ^ 2 + r + 1
      · have hndvd_h :=
          not_dvd_add_one_div_two_of_dvd_sq_add_add_one hr_pr hr_odd hq hr_lt_pk hpk_dvd
        have hh_dvd : (pk + 1) / 2 ∣ m ^ 2 := ⟨σ 1 (m ^ 2) / pk, hm2_eq.trans (mul_comm _ _)⟩
        have hr2h_le : r ^ 2 * ((pk + 1) / 2) ≤ m ^ 2 := Nat.le_of_dvd hm2_pos
          (((hr_pr.coprime_iff_not_dvd.mpr hndvd_h).pow_left 2).mul_dvd_of_dvd_of_dvd
            hr2_dvd hh_dvd)
        have hlt_2m2 : pk * r ^ 2 < 2 * m ^ 2 :=
          calc pk * r ^ 2 = r ^ 2 * pk := mul_comm _ _
            _ < r ^ 2 * (pk + 1) :=
                Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self pk) (pow_pos hr_pr.pos 2)
            _ = r ^ 2 * (2 * ((pk + 1) / 2)) := by conv_lhs => rw [← h2h]
            _ = 2 * (r ^ 2 * ((pk + 1) / 2)) := by ring
            _ ≤ 2 * m ^ 2 := Nat.mul_le_mul_left 2 hr2h_le
        calc pk ^ 2 * r ^ 4 = (pk * r ^ 2) ^ 2 := by ring
          _ < (2 * m ^ 2) ^ 2 := Nat.pow_lt_pow_left hlt_2m2 (by decide)
          _ = 4 * m ^ 4 := by ring
      · have hdvd_m2 : r ^ 2 + r + 1 ∣ m ^ 2 :=
          ((hq.coprime_iff_not_dvd.mpr hpk_dvd).symm.dvd_of_dvd_mul_right hsig_dvd).trans
            ⟨(pk + 1) / 2, hm2_eq⟩
        exact hAK_le <| calc r ^ 4 = r ^ 2 * r ^ 2 := by ring
          _ ≤ r ^ 2 * (r ^ 2 + r + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ m ^ 2 := Nat.le_of_dvd hm2_pos
              (((coprime_sq_add_add_one hr_pr).pow_left 2).mul_dvd_of_dvd_of_dvd hr2_dvd hdvd_m2)
    · exact hAK_le (Nat.le_of_dvd hm2_pos (pow_dvd_of_le_fac (pow_ne_zero 2 hm0) hr_pr
        (by rw [factorization_sq_apply]; omega)))
  calc (pk * r) ^ 4 = pk ^ 2 * (pk ^ 2 * r ^ 4) := by ring
    _ < pk ^ 2 * (4 * m ^ 4) := Nat.mul_lt_mul_of_pos_left hcore (pow_pos hq.pos 2)
    _ = 4 * n ^ 2 := by rw [hn]; ring

/-- **Zelinsky's product bound (2019), sharpened constant $4$**: for every odd perfect number $n$
with largest prime factor $p_k = P^+(n)$ and second-largest prime factor $p_{k - 1}$,
$(p_k p_{k - 1})^4 < 4 n^2$. -/
theorem Perfect.greatestPrimeFactor_mul_secondGreatestPrimeFactor_pow_four_lt_four_mul_sq
    {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    (n.greatestPrimeFactor * n.secondGreatestPrimeFactor) ^ 4 < 4 * n ^ 2 := by
  obtain ⟨hpk_mem, hr_mem, hpk_pr, hr_pr, hr_lt_pk, hcop_pr⟩ := extreme_primes_of_odd_perfect hp ho
  set pk := n.greatestPrimeFactor; set r := n.secondGreatestPrimeFactor
  have hn2_pos : 0 < n ^ 2 := sq_pos_of_pos hp.2
  by_cases hboth : 2 ≤ n.factorization pk ∧ 2 ≤ n.factorization r
  · have hle : (pk * r) ^ 2 ≤ n := by
      rw [mul_pow]; exact Nat.le_of_dvd hp.2 ((hcop_pr.pow 2 2).mul_dvd_of_dvd_of_dvd
        (pow_dvd_of_le_fac hp.2.ne' hpk_pr hboth.1) (pow_dvd_of_le_fac hp.2.ne' hr_pr hboth.2))
    have : (pk * r) ^ 4 ≤ n ^ 2 := by
      calc (pk * r) ^ 4 = ((pk * r) ^ 2) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · obtain ⟨q, e, m, hq, hq4, he4, he1, hcop, hn⟩ := hp.exists_eq_prime_pow_mul_sq_of_odd ho
    have hfac_ne : ∀ x ∈ n.primeFactors, x ≠ q → 2 ≤ n.factorization x := fun x hx hxq ↦ by
      obtain ⟨hx_m, hfac⟩ := factorization_eq_two_mul_of_eq_pow_mul_sq hq hcop he1 hn hx hxq
      have := one_le_fac hx_m; omega
    have hfac_q := factorization_eq_exp_of_eq_pow_mul_sq hq hcop hn
    have hcases : e = 1 ∧ (r = q ∨ pk = q) := by
      by_cases he1' : e = 1
      · refine ⟨he1', ?_⟩; by_contra hneither; push Not at hneither
        exact hboth ⟨hfac_ne pk hpk_mem hneither.2, hfac_ne r hr_mem hneither.1⟩
      · refine absurd ⟨?_, ?_⟩ hboth
        · by_cases h : pk = q
          · rw [h, hfac_q]; omega
          · exact hfac_ne pk hpk_mem h
        · by_cases h : r = q
          · rw [h, hfac_q]; omega
          · exact hfac_ne r hr_mem h
    rcases hcases with ⟨rfl, rfl | rfl⟩
    · obtain ⟨hpk_m, hfac_pk⟩ :=
        factorization_eq_two_mul_of_eq_pow_mul_sq hq hcop he1 hn hpk_mem hr_lt_pk.ne'
      have := one_le_fac hpk_m
      have hpk4_le : pk ^ 4 ≤ n := by
        rcases (by omega : m.factorization pk = 1 ∨ 2 ≤ m.factorization pk) with ha1 | ha2
        · calc pk ^ 4 = pk ^ 2 * pk ^ 2 := by ring
            _ ≤ pk ^ 2 * (pk ^ 2 + pk + 1) := Nat.mul_le_mul_left _ (by omega)
            _ ≤ n := Nat.le_of_dvd hp.2 (prime_sq_mul_sq_add_add_one_dvd hp ho hpk_mem (by omega))
        · exact Nat.le_of_dvd hp.2 (pow_dvd_of_le_fac hp.2.ne' hpk_pr (by omega))
      have hsq_lt : (pk * r) ^ 2 < n :=
        calc (pk * r) ^ 2 = pk ^ 2 * r ^ 2 := by ring
          _ < pk ^ 2 * pk ^ 2 := Nat.mul_lt_mul_of_pos_left
              (Nat.pow_lt_pow_left hr_lt_pk (by decide)) (pow_pos hpk_pr.pos 2)
          _ = pk ^ 4 := by ring
          _ ≤ n := hpk4_le
      have : (pk * r) ^ 4 < n ^ 2 := by
        calc (pk * r) ^ 4 = ((pk * r) ^ 2) ^ 2 := by ring
          _ < n ^ 2 := Nat.pow_lt_pow_left hsq_lt (by decide)
      omega
    · exact prod_pow_four_case_pk_eq_q hp ho hq hq4 hcop (by simpa using hn)
        (factorization_eq_two_mul_of_eq_pow_mul_sq hq hcop he1 hn hr_mem hr_lt_pk.ne).1
        (odd_and_three_le_of_odd_of_mem_primeFactors ho hr_mem).1 hr_lt_pk

/-- **Zelinsky's product bound (2019)**: for every odd perfect number $n$,
$(P^+(n) \cdot p_{k - 1})^4 < 6 n^2$. -/
theorem Perfect.greatestPrimeFactor_mul_secondGreatestPrimeFactor_pow_four_lt_six_mul_sq
    {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    (n.greatestPrimeFactor * n.secondGreatestPrimeFactor) ^ 4 < 6 * n ^ 2 :=
  (hp.greatestPrimeFactor_mul_secondGreatestPrimeFactor_pow_four_lt_four_mul_sq ho).trans
    (by have := sq_pos_of_pos hp.2; omega)

/-- Real fractional-power form of the sharpened Zelinsky product bound:
$P^+(n) \cdot p_{k - 1} < 4^{1 / 4} n^{1 / 2}$. -/
theorem Perfect.cast_greatestPrimeFactor_mul_secondGreatestPrimeFactor_lt_four_rpow
    {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    (n.greatestPrimeFactor : ℝ) * (n.secondGreatestPrimeFactor : ℝ) <
      (4 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  simpa [Nat.cast_ofNat] using cast_mul_lt_rpow_four
    (hp.greatestPrimeFactor_mul_secondGreatestPrimeFactor_pow_four_lt_four_mul_sq ho)

/-- Real fractional-power form of Zelinsky's product bound:
$P^+(n) \cdot p_{k - 1} < 6^{1 / 4} n^{1 / 2}$. -/
theorem Perfect.cast_greatestPrimeFactor_mul_secondGreatestPrimeFactor_lt_six_rpow
    {n : ℕ} (hp : n.Perfect) (ho : Odd n) :
    (n.greatestPrimeFactor : ℝ) * (n.secondGreatestPrimeFactor : ℝ) <
      (6 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  simpa [Nat.cast_ofNat] using cast_mul_lt_rpow_four
    (hp.greatestPrimeFactor_mul_secondGreatestPrimeFactor_pow_four_lt_six_mul_sq ho)

private lemma secondGreatest_case_both_ne {n pk r : ℕ} (hp : n.Perfect) (ho : Odd n)
    (hpk_mem : pk ∈ n.primeFactors) (hr_mem : r ∈ n.primeFactors)
    (hr_lt_pk : r < pk) (hfac_pk : n.factorization pk = 2) (hfac_r : n.factorization r = 2) :
    r ^ 5 < 2 * n := by
  have hpk_pr := prime_of_mem_primeFactors hpk_mem; have hr_pr := prime_of_mem_primeFactors hr_mem
  have hpk_odd := (odd_and_three_le_of_odd_of_mem_primeFactors ho hpk_mem).1
  have hr_odd := (odd_and_three_le_of_odd_of_mem_primeFactors ho hr_mem).1
  have hpk_ge : r + 2 ≤ pk := by rcases hr_odd with ⟨a, rfl⟩; rcases hpk_odd with ⟨b, rfl⟩; omega
  have hprod_dvd : (pk ^ 2 + pk + 1) * (r ^ 2 + r + 1) ∣ 2 * n := by
    have hd := mul_sigma_one_prime_pow_dvd hpk_mem hr_mem hr_lt_pk.ne'
    rwa [hfac_pk, hfac_r, hp.sigma_one_eq_two_mul, sigma_one_prime_sq_eq hpk_pr,
      sigma_one_prime_sq_eq hr_pr] at hd
  have hA_odd : Odd (pk ^ 2 + pk + 1) :=
    sigma_one_prime_sq_eq hpk_pr ▸ odd_sigma_one_prime_pow_of_even hpk_pr hpk_odd (by decide)
  have hB_odd : Odd (r ^ 2 + r + 1) :=
    sigma_one_prime_sq_eq hr_pr ▸ odd_sigma_one_prime_pow_of_even hr_pr hr_odd (by decide)
  have hAB_dvd_n : (pk ^ 2 + pk + 1) * (r ^ 2 + r + 1) ∣ n :=
    (coprime_two_of_odd (hA_odd.mul hB_odd)).symm.dvd_of_dvd_mul_left hprod_dvd
  have hA_ne : pk ^ 2 + pk + 1 ≠ 0 := by positivity
  have hB_ne : r ^ 2 + r + 1 ≠ 0 := by positivity
  have hA_fac : (pk ^ 2 + pk + 1).factorization pk = 0 :=
    factorization_eq_zero_of_not_dvd (hpk_pr.coprime_iff_not_dvd.mp (coprime_sq_add_add_one hpk_pr))
  have hB_lt : r ^ 2 + r + 1 < pk ^ 2 := by nlinarith
  have hB_fac_le : (r ^ 2 + r + 1).factorization pk ≤ 1 := by
    by_contra! hgt
    have := Nat.le_of_dvd (by positivity) (pow_dvd_of_le_fac hB_ne hpk_pr (by omega : 2 ≤ _))
    omega
  have hpkAB_dvd : pk * ((pk ^ 2 + pk + 1) * (r ^ 2 + r + 1)) ∣ n := by
    refine (Nat.factorization_le_iff_dvd (mul_ne_zero hpk_pr.ne_zero (mul_ne_zero hA_ne hB_ne))
      hp.2.ne').mp fun s ↦ ?_
    rw [factorization_mul hpk_pr.ne_zero (mul_ne_zero hA_ne hB_ne), add_apply,
      hpk_pr.factorization]
    by_cases hs : s = pk
    · subst hs; rw [Finsupp.single_eq_same, factorization_mul hA_ne hB_ne, add_apply,
        hA_fac, hfac_pk]; omega
    · rw [Finsupp.single_eq_of_ne hs, zero_add]
      exact (Nat.factorization_le_iff_dvd (mul_ne_zero hA_ne hB_ne) hp.2.ne').mpr hAB_dvd_n s
  have hle := Nat.le_of_dvd hp.2 hpkAB_dvd
  have h2 : r ^ 3 < pk * (pk ^ 2 + pk + 1) :=
    calc r ^ 3 < pk ^ 3 := Nat.pow_lt_pow_left hr_lt_pk (by decide)
      _ = pk * pk ^ 2 := by ring
      _ < pk * (pk ^ 2 + pk + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hpk_pr.pos
  have : r ^ 5 < pk * ((pk ^ 2 + pk + 1) * (r ^ 2 + r + 1)) :=
    calc r ^ 5 = r ^ 3 * r ^ 2 := by ring
      _ < (pk * (pk ^ 2 + pk + 1)) * (r ^ 2 + r + 1) := Nat.mul_lt_mul'' h2 (by omega)
      _ = pk * ((pk ^ 2 + pk + 1) * (r ^ 2 + r + 1)) := by ring
  omega

private lemma secondGreatest_case_pk_eq_q {n pk m r : ℕ} (hp : n.Perfect) (hq : pk.Prime)
    (hq4 : pk % 4 = 1) (hcop : pk.Coprime m) (hn : n = pk * m ^ 2)
    (hr_pr : r.Prime) (hr_odd : Odd r) (hr_lt_pk : r < pk) (hfac_r : m.factorization r = 1) :
    r ^ 5 < 2 * n := by
  have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
  obtain ⟨h2h, hh_pos, hk_eq, hm2_eq, hk_pos⟩ := euler_prime_half_equations hp hq hq4 hcop hn
  have hsig_dvd : r ^ 2 + r + 1 ∣ σ 1 (m ^ 2) / pk * pk :=
    hk_eq ▸ sq_add_add_one_dvd_sigma_one_sq hm0 hr_pr hfac_r
  have hcop_r_sig := coprime_sq_add_add_one hr_pr
  have hm2_fac : (m ^ 2).factorization r = 2 := by rw [factorization_sq_apply, hfac_r]
  by_cases hpk_dvd : pk ∣ r ^ 2 + r + 1
  · obtain ⟨t, ht⟩ := hpk_dvd
    have ht_dvd_k : t ∣ σ 1 (m ^ 2) / pk := (Nat.mul_dvd_mul_iff_right hq.pos).mp
      (by rwa [ht, mul_comm pk t] at hsig_dvd)
    have hndvd_h := not_dvd_add_one_div_two_of_dvd_sq_add_add_one hr_pr hr_odd hq hr_lt_pk ⟨t, ht⟩
    have hr2_dvd_k : r ^ 2 ∣ σ 1 (m ^ 2) / pk :=
      ((hr_pr.coprime_iff_not_dvd.mpr hndvd_h).pow_left 2).dvd_of_dvd_mul_right
        (hm2_eq ▸ pow_dvd_of_le_fac (pow_ne_zero 2 hm0) hr_pr (by omega))
    have hcop_rt : (r ^ 2).Coprime t := by
      rw [ht] at hcop_r_sig; exact hcop_r_sig.coprime_mul_left_right.pow_left 2
    have htr2_le : t * r ^ 2 ≤ σ 1 (m ^ 2) / pk :=
      Nat.le_of_dvd hk_pos (hcop_rt.symm.mul_dvd_of_dvd_of_dvd ht_dvd_k hr2_dvd_k)
    have h2n_ge : (r ^ 2 + r + 1) * r ^ 2 * (pk + 1) ≤ 2 * n :=
      calc (r ^ 2 + r + 1) * r ^ 2 * (pk + 1)
          = (pk * t) * r ^ 2 * (2 * ((pk + 1) / 2)) := by rw [ht, h2h]
        _ = 2 * pk * ((t * r ^ 2) * ((pk + 1) / 2)) := by ring
        _ ≤ 2 * pk * (σ 1 (m ^ 2) / pk * ((pk + 1) / 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htr2_le)
        _ = 2 * n := by rw [← hm2_eq, hn]; ring
    have h3 : r ^ 4 < (r ^ 2 + r + 1) * r ^ 2 :=
      calc r ^ 4 = r ^ 2 * r ^ 2 := by ring
        _ < (r ^ 2 + r + 1) * r ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hr_pr.pos 2)
    calc r ^ 5 = r ^ 4 * r := by ring
      _ < ((r ^ 2 + r + 1) * r ^ 2) * (pk + 1) := Nat.mul_lt_mul'' h3 (by omega)
      _ ≤ 2 * n := h2n_ge
  · have hdvd_k : r ^ 2 + r + 1 ∣ σ 1 (m ^ 2) / pk :=
      (hq.coprime_iff_not_dvd.mpr hpk_dvd).symm.dvd_of_dvd_mul_right hsig_dvd
    have hfac_split : (σ 1 (m ^ 2) / pk).factorization r + ((pk + 1) / 2).factorization r = 2 := by
      have h1 := congr_arg (fun x : ℕ ↦ x.factorization r) hm2_eq
      rw [hm2_fac, factorization_mul hk_pos.ne' hh_pos.ne', add_apply] at h1; omega
    set c := ((pk + 1) / 2).factorization r
    have hmul_le_k : r ^ (2 - c) * (r ^ 2 + r + 1) ≤ σ 1 (m ^ 2) / pk := Nat.le_of_dvd hk_pos
      ((hcop_r_sig.pow_left (2 - c)).mul_dvd_of_dvd_of_dvd
        (pow_dvd_of_le_fac hk_pos.ne' hr_pr (by omega)) hdvd_k)
    have h2n_ge : pk * (pk + 1) * r ^ (2 - c) * (r ^ 2 + r + 1) ≤ 2 * n :=
      calc pk * (pk + 1) * r ^ (2 - c) * (r ^ 2 + r + 1)
          = pk * (2 * ((pk + 1) / 2)) * r ^ (2 - c) * (r ^ 2 + r + 1) := by rw [h2h]
        _ = 2 * pk * ((r ^ (2 - c) * (r ^ 2 + r + 1)) * ((pk + 1) / 2)) := by ring
        _ ≤ 2 * pk * (σ 1 (m ^ 2) / pk * ((pk + 1) / 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmul_le_k)
        _ = 2 * n := by rw [← hm2_eq, hn]; ring
    rcases (by omega : c ≤ 1 ∨ c = 2) with hc1 | hc2
    · have hr_le : r ≤ r ^ (2 - c) :=
        (pow_one r).symm.trans_le (Nat.pow_le_pow_right hr_pr.pos (by omega : 1 ≤ 2 - c))
      have h2 : r ^ 3 < r ^ (2 - c) * (r ^ 2 + r + 1) :=
        calc r ^ 3 = r * r ^ 2 := by ring
          _ ≤ r ^ (2 - c) * r ^ 2 := Nat.mul_le_mul_right _ hr_le
          _ < r ^ (2 - c) * (r ^ 2 + r + 1) :=
              Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hr_pr.pos _)
      calc r ^ 5 = r ^ 2 * r ^ 3 := by ring
        _ < (pk * (pk + 1)) * (r ^ (2 - c) * (r ^ 2 + r + 1)) := Nat.mul_lt_mul'' (by nlinarith) h2
        _ = pk * (pk + 1) * r ^ (2 - c) * (r ^ 2 + r + 1) := by ring
        _ ≤ 2 * n := h2n_ge
    · have hr2_le_h := Nat.le_of_dvd hh_pos (pow_dvd_of_le_fac hh_pos.ne' hr_pr (by omega : 2 ≤ _))
      have hr2_lt_pk1 : r ^ 2 < pk + 1 := by have := pow_pos hr_pr.pos 2; omega
      rw [hc2, Nat.sub_self, pow_zero, mul_one] at h2n_ge
      calc r ^ 5 = r * r ^ 2 * r ^ 2 := by ring
        _ < pk * (pk + 1) * (r ^ 2 + r + 1) :=
            Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hr_lt_pk hr2_lt_pk1) (by omega)
        _ ≤ 2 * n := h2n_ge

private lemma secondGreatest_case_r_eq_q {n pk m r : ℕ} (hp : n.Perfect) (hq : r.Prime)
    (hq4 : r % 4 = 1) (hcop : r.Coprime m) (hn : n = r ^ 1 * m ^ 2)
    (hpk_mem : pk ∈ n.primeFactors) (hr_mem : r ∈ n.primeFactors) (hr_lt_pk : r < pk)
    (hfac_pk : n.factorization pk = 2) : r ^ 5 < 2 * n := by
  have hpk_pr := prime_of_mem_primeFactors hpk_mem
  have hfac_r := factorization_eq_exp_of_eq_pow_mul_sq hq hcop hn
  have hprod_dvd : (r + 1) * (pk ^ 2 + pk + 1) ∣ 2 * n := by
    have h1 := mul_sigma_one_prime_pow_dvd hr_mem hpk_mem hr_lt_pk.ne
    rwa [hfac_r, pow_one, hfac_pk, hp.sigma_one_eq_two_mul, sigma_one_prime_eq hq,
      sigma_one_prime_sq_eq hpk_pr] at h1
  set h := (r + 1) / 2; have h2h : 2 * h = r + 1 := by omega
  have hdvd_n : h * (pk ^ 2 + pk + 1) ∣ n := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    (show 2 * (h * (pk ^ 2 + pk + 1)) ∣ 2 * n by rwa [← mul_assoc, h2h])
  have hh_pos : 0 < h := by have := hq.two_le; omega
  have hcop_h : pk.Coprime h := hpk_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := Nat.le_of_dvd hh_pos hd; omega
  have hle_n : pk ^ 2 * (h * (pk ^ 2 + pk + 1)) ≤ n := Nat.le_of_dvd hp.2
    (((hcop_h.mul_right (coprime_sq_add_add_one hpk_pr)).pow_left 2).mul_dvd_of_dvd_of_dvd
      (pow_dvd_of_le_fac hp.2.ne' hpk_pr (by omega)) hdvd_n)
  have hle_2n : pk ^ 2 * (r + 1) * (pk ^ 2 + pk + 1) ≤ 2 * n :=
    calc pk ^ 2 * (r + 1) * (pk ^ 2 + pk + 1) = 2 * (pk ^ 2 * (h * (pk ^ 2 + pk + 1))) := by
          rw [← h2h]; ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hle_n
  have hr4_lt : r ^ 4 < pk ^ 2 * (pk ^ 2 + pk + 1) :=
    calc r ^ 4 < pk ^ 4 := Nat.pow_lt_pow_left hr_lt_pk (by decide)
      _ = pk ^ 2 * pk ^ 2 := by ring
      _ < pk ^ 2 * (pk ^ 2 + pk + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hpk_pr.pos 2)
  calc r ^ 5 = r * r ^ 4 := by ring
    _ < (r + 1) * (pk ^ 2 * (pk ^ 2 + pk + 1)) := Nat.mul_lt_mul'' (by omega) hr4_lt
    _ = pk ^ 2 * (r + 1) * (pk ^ 2 + pk + 1) := by ring
    _ ≤ 2 * n := hle_2n

/-- **Zelinsky's second-largest prime factor bound (2019)**: for every odd perfect number $n$ with
second-largest prime factor $p_{k - 1}$, $p_{k - 1}^5 < 2 n$. -/
theorem Perfect.secondGreatestPrimeFactor_pow_five_lt_two_mul {n : ℕ}
    (hp : n.Perfect) (ho : Odd n) : n.secondGreatestPrimeFactor ^ 5 < 2 * n := by
  obtain ⟨hpk_mem, hr_mem, hpk_pr, hr_pr, hr_lt_pk, hcop_pr⟩ := extreme_primes_of_odd_perfect hp ho
  set pk := n.greatestPrimeFactor; set r := n.secondGreatestPrimeFactor
  have hn_pos : 0 < n := hp.2
  obtain ⟨q, e, m, hq, hq4, he4, he1, hcop, hn⟩ := hp.exists_eq_prime_pow_mul_sq_of_odd ho
  by_cases hpk_q : pk = q
  · subst hpk_q
    rcases (by omega : e = 1 ∨ 5 ≤ e) with rfl | he5
    · have hn1 : n = pk * m ^ 2 := by simpa using hn
      have hr_m := (factorization_eq_two_mul_of_eq_pow_mul_sq hq hcop he1 hn hr_mem hr_lt_pk.ne).1
      have := one_le_fac hr_m
      rcases (by omega : m.factorization r = 1 ∨ 2 ≤ m.factorization r) with hb1 | hb2
      · exact secondGreatest_case_pk_eq_q hp hq hq4 hcop hn1 hr_pr
          (odd_and_three_le_of_odd_of_mem_primeFactors ho hr_mem).1 hr_lt_pk hb1
      · have hm0 : m ≠ 0 := ne_zero_of_prime_of_coprime hq hcop
        have hle := Nat.le_of_dvd hp.2 (hn1 ▸ mul_dvd_mul_left pk
          (pow_dvd_of_le_fac (k := 4) (pow_ne_zero 2 hm0) hr_pr
            (by rw [factorization_sq_apply]; omega)))
        have : r ^ 5 < pk * r ^ 4 :=
          calc r ^ 5 = r * r ^ 4 := by ring
            _ < pk * r ^ 4 := Nat.mul_lt_mul_of_pos_right hr_lt_pk (pow_pos hr_pr.pos 4)
        omega
    · have := Nat.le_of_dvd hp.2 ((pow_dvd_pow pk he5).trans (hn ▸ dvd_mul_right (pk ^ e) (m ^ 2)))
      have := Nat.pow_lt_pow_left hr_lt_pk (by decide : 5 ≠ 0); omega
  · by_cases hr_q : r = q
    · subst hr_q
      rcases (by omega : e = 1 ∨ 5 ≤ e) with rfl | he5
      · obtain ⟨hpk_m, hfac_pk⟩ :=
          factorization_eq_two_mul_of_eq_pow_mul_sq hq hcop he1 hn hpk_mem hpk_q
        have := one_le_fac hpk_m
        rcases (by omega : m.factorization pk = 1 ∨ 2 ≤ m.factorization pk) with ha1 | ha2
        · exact secondGreatest_case_r_eq_q hp hq hq4 hcop hn hpk_mem hr_mem hr_lt_pk (by omega)
        · have hle := Nat.le_of_dvd hp.2 ((hcop_pr.pow_left 4).mul_dvd_of_dvd_of_dvd
            (pow_dvd_of_le_fac hp.2.ne' hpk_pr (by omega)) (dvd_of_mem_primeFactors hr_mem))
          have : r ^ 5 < pk ^ 4 * r :=
            calc r ^ 5 = r ^ 4 * r := by ring
              _ < pk ^ 4 * r := Nat.mul_lt_mul_of_pos_right
                  (Nat.pow_lt_pow_left hr_lt_pk (by decide)) hq.pos
          omega
      · have := Nat.le_of_dvd hp.2 ((pow_dvd_pow r he5).trans (hn ▸ dvd_mul_right (r ^ e) (m ^ 2)))
        omega
    · obtain ⟨hpk_m, hfac_pk⟩ :=
        factorization_eq_two_mul_of_eq_pow_mul_sq hq hcop he1 hn hpk_mem hpk_q
      obtain ⟨hr_m, hfac_r⟩ :=
        factorization_eq_two_mul_of_eq_pow_mul_sq hq hcop he1 hn hr_mem hr_q
      have := one_le_fac hpk_m; have := one_le_fac hr_m
      rcases (by omega : m.factorization pk = 1 ∨ 2 ≤ m.factorization pk) with ha1 | ha2
      · rcases (by omega : m.factorization r = 1 ∨ 2 ≤ m.factorization r) with hb1 | hb2
        · exact secondGreatest_case_both_ne hp ho hpk_mem hr_mem hr_lt_pk (by omega) (by omega)
        · have hle := Nat.le_of_dvd hp.2 ((hcop_pr.pow 2 4).mul_dvd_of_dvd_of_dvd
            (pow_dvd_of_le_fac hp.2.ne' hpk_pr (by omega))
            (pow_dvd_of_le_fac hp.2.ne' hr_pr (by omega)))
          have : r ^ 5 < pk ^ 2 * r ^ 4 :=
            calc r ^ 5 = r * r ^ 4 := by ring
              _ < pk ^ 2 * r ^ 4 := Nat.mul_lt_mul_of_pos_right
                  (hr_lt_pk.trans (by nlinarith [hpk_pr.two_le])) (pow_pos hr_pr.pos 4)
          omega
      · have hle := Nat.le_of_dvd hp.2 ((hcop_pr.pow 4 2).mul_dvd_of_dvd_of_dvd
          (pow_dvd_of_le_fac hp.2.ne' hpk_pr (by omega))
          (pow_dvd_of_le_fac hp.2.ne' hr_pr (by omega)))
        have : r ^ 5 < pk ^ 4 * r ^ 2 :=
          calc r ^ 5 = r ^ 3 * r ^ 2 := by ring
            _ < pk ^ 4 * r ^ 2 := Nat.mul_lt_mul_of_pos_right
                ((Nat.pow_lt_pow_right hr_pr.one_lt (by decide : 3 < 4)).trans
                  (Nat.pow_lt_pow_left hr_lt_pk (by decide))) (pow_pos hr_pr.pos 2)
        omega

/-- Real fractional-power form of Zelinsky's second-largest prime factor bound: for every odd
perfect number $n$, $p_{k - 1} < (2 n)^{1 / 5}$. -/
theorem Perfect.cast_secondGreatestPrimeFactor_lt_two_mul_rpow {n : ℕ}
    (hp : n.Perfect) (ho : Odd n) :
    (n.secondGreatestPrimeFactor : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / 5) := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    cast_lt_rpow_inv (k := 5) (by decide) (hp.secondGreatestPrimeFactor_pow_five_lt_two_mul ho)

end ZelinskyBounds

end Nat
