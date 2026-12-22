module

public import PaperLib.NumberTheory.Prime.Mersenne.Wagstaff

/-!
# The Euclid–Euler Characterization of Even Perfect Numbers

This module formalizes the classical Euclid–Euler theorem characterizing even perfect numbers in
terms of Mersenne primes, building directly on `PaperLib.Nat.IsMersennePrimeExponent` and
Mathlib's `mersenne`, `Nat.Perfect`, and `ArithmeticFunction.sigma`.

All results are proved unconditionally under standard Lean axioms (`0` `sorry`,
`0` custom axioms).

## Main results

- `PaperLib.Nat.sigma_one_two_pow`: closed-form sum of divisors `σ 1 (2 ^ k) = mersenne (k + 1)`.
- `PaperLib.Nat.one_le_of_prime_mersenne_succ`, `PaperLib.Nat.perfect_two_pow_mul_mersenne`,
  `PaperLib.Nat.perfect_two_pow_sub_one_mul_mersenne`, `PaperLib.Nat.even_two_pow_mul_mersenne`,
  `PaperLib.Nat.even_two_pow_sub_one_mul_mersenne`: Euclid's sufficiency theorem showing that every
  Mersenne prime generates an even perfect number.
- `PaperLib.Nat.strictMono_two_pow_mul_mersenne`: strict monotonicity of
  `k ↦ 2 ^ k * mersenne (k + 1)`.
- `PaperLib.Nat.exists_eq_two_pow_mul_mersenne_of_even_perfect`,
  `PaperLib.Nat.exists_isMersennePrimeExponent_of_even_perfect`,
  `PaperLib.Nat.existsUnique_eq_two_pow_mul_mersenne_of_even_perfect`,
  `PaperLib.Nat.existsUnique_isMersennePrimeExponent_of_even_perfect`: Euler's necessity theorem
  (with uniqueness of the Mersenne parameter).
- `PaperLib.Nat.even_and_perfect_iff_exists_mersenne`,
  `PaperLib.Nat.even_and_perfect_iff_exists_isMersennePrimeExponent`: full Euclid–Euler
  characterization of even perfect numbers.
- `PaperLib.Nat.perfect_six`, `PaperLib.Nat.perfect_twenty_eight`,
  `PaperLib.Nat.not_perfect_twelve`, `PaperLib.Nat.not_perfect_two_pow_mul_mersenne_eleven`:
  concrete perfect and non-perfect witnesses, including `2 ^ 10 * (2 ^ 11 - 1)` demonstrating that
  primality of `2 ^ p - 1` cannot be weakened to primality of `p`.

## References

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, doi:10.1093/oso/9780199219858.001.0001.
- P. Ribenboim, *The New Book of Prime Number Records*, Springer, 1996,
  doi:10.1007/978-1-4612-0759-7.
* Karl Dilcher, Larry Ericksen, *Colored base-3 partitions, sequences of polynomials, and
  perfect numbers*, arXiv:2509.03147 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-! ### 1. Divisor Sum of Powers of Two and Euclid's Sufficiency Theorem -/

/-- The sum of the divisors of `2 ^ k` equals the `(k + 1)`-st Mersenne number
`mersenne (k + 1) = 2 ^ (k + 1) - 1`. -/
theorem sigma_one_two_pow (k : ℕ) : ArithmeticFunction.sigma 1 (2 ^ k) = mersenne (k + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, mersenne]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega

/-- **Euclid's theorem** (Mersenne-index form): if `mersenne (k + 1)` is prime, then
`2 ^ k * mersenne (k + 1)` is a perfect number. -/
theorem perfect_two_pow_mul_mersenne {k : ℕ} (hk : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  have hpos : 0 < 2 ^ k * mersenne (k + 1) := by positivity
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply]
  have hcop : (2 ^ k).Coprime (mersenne (k + 1)) :=
    (mersenne_odd.mpr (Nat.succ_ne_zero k)).coprime_two_left.pow_left k
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_two_pow, sigma_one_apply,
    hk.divisors, Finset.sum_pair hk.ne_one.symm, add_comm 1 (mersenne (k + 1)), succ_mersenne,
    pow_succ']
  ring

/-- **Euclid's theorem** (exponent form): if `p` is a Mersenne prime exponent, then
`2 ^ (p - 1) * (2 ^ p - 1)` is a perfect number. -/
theorem perfect_two_pow_sub_one_mul_mersenne {p : ℕ} (hp : IsMersennePrimeExponent p) :
    Nat.Perfect (2 ^ (p - 1) * (2 ^ p - 1)) := by
  have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp.prime.pos
  have hpr : (mersenne (p - 1 + 1)).Prime := by
    rw [hp_eq]
    exact isMersennePrimeExponent_iff_mersenne_prime.mp hp
  have hperf : Nat.Perfect (2 ^ (p - 1) * mersenne (p - 1 + 1)) :=
    perfect_two_pow_mul_mersenne hpr
  rwa [hp_eq, mersenne] at hperf

/-- If `mersenne (k + 1)` is prime, then `1 ≤ k`. -/
theorem one_le_of_prime_mersenne_succ {k : ℕ} (hk : (mersenne (k + 1)).Prime) : 1 ≤ k := by
  have hlt : 1 < k + 1 := one_lt_mersenne.mp hk.one_lt
  omega

/-- If `mersenne (k + 1)` is prime, then `2 ^ k * mersenne (k + 1)` is even. -/
theorem even_two_pow_mul_mersenne {k : ℕ} (hk : (mersenne (k + 1)).Prime) :
    Even (2 ^ k * mersenne (k + 1)) :=
  (even_two.pow_of_ne_zero (Nat.pos_iff_ne_zero.mp (one_le_of_prime_mersenne_succ hk))).mul_right _

/-- If `p` is a Mersenne prime exponent, then `2 ^ (p - 1) * (2 ^ p - 1)` is even. -/
theorem even_two_pow_sub_one_mul_mersenne {p : ℕ} (hp : IsMersennePrimeExponent p) :
    Even (2 ^ (p - 1) * (2 ^ p - 1)) := by
  have hne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.prime.one_lt
  exact (even_two.pow_of_ne_zero hne).mul_right _

/-! ### 2. Euler's Necessity Theorem and the Euclid–Euler Equivalence -/

/-- The Euclid–Euler map `k ↦ 2 ^ k * mersenne (k + 1)` is strictly increasing on `ℕ`. -/
theorem strictMono_two_pow_mul_mersenne :
    StrictMono (fun k : ℕ ↦ 2 ^ k * mersenne (k + 1)) := by
  intro a b hab
  have h1 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab
  have h2 : mersenne (a + 1) < mersenne (b + 1) :=
    mersenne_lt_mersenne.mpr (Nat.add_lt_add_right hab 1)
  exact Nat.mul_lt_mul_of_lt_of_lt h1 h2

/-- **Euler's theorem** (Mersenne-index form): every even perfect number `n` has the form
`2 ^ k * mersenne (k + 1)` for some `k` with `mersenne (k + 1)` prime. -/
theorem exists_eq_two_pow_mul_mersenne_of_even_perfect {n : ℕ} (he : Even n) (hp : n.Perfect) :
    ∃ k, (mersenne (k + 1)).Prime ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos : 0 < n := hp.2
  obtain ⟨k, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp only [pow_zero, one_mul] at he
    exact (Nat.not_even_iff_odd.mpr hm_odd) he
  have hsig : σ 1 (2 ^ k * m) = 2 * (2 ^ k * m) := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hp
  have hcop_2m : (2 ^ k).Coprime m := hm_odd.coprime_two_left.pow_left k
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop_2m, sigma_one_two_pow, ← mul_assoc,
    ← pow_succ'] at hsig
  have hcop_m2 : (mersenne (k + 1)).Coprime (2 ^ (k + 1)) :=
    (mersenne_odd.mpr (Nat.succ_ne_zero k)).coprime_two_right.pow_right (k + 1)
  obtain ⟨j, hm_eq⟩ := hcop_m2.dvd_of_dvd_mul_left (Dvd.intro (σ 1 m) hsig)
  have hsig_j : σ 1 m = 2 ^ (k + 1) * j := by
    have hmul : mersenne (k + 1) * σ 1 m = mersenne (k + 1) * (2 ^ (k + 1) * j) := by
      calc
        mersenne (k + 1) * σ 1 m = 2 ^ (k + 1) * m := hsig
        _ = 2 ^ (k + 1) * (mersenne (k + 1) * j) := by rw [hm_eq]
        _ = mersenne (k + 1) * (2 ^ (k + 1) * j) := by ring
    exact mul_left_cancel₀ (mersenne_pos.mpr (Nat.succ_pos k)).ne' hmul
  have hsum_j : ∑ d ∈ m.properDivisors, d = j := by
    have hadd : (∑ d ∈ m.properDivisors, d) + mersenne (k + 1) * j =
        j + mersenne (k + 1) * j := by
      calc
        (∑ d ∈ m.properDivisors, d) + mersenne (k + 1) * j
            = (∑ d ∈ m.properDivisors, d) + m := by rw [hm_eq]
        _ = σ 1 m := by rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        _ = 2 ^ (k + 1) * j := hsig_j
        _ = (mersenne (k + 1) + 1) * j := by rw [succ_mersenne]
        _ = j + mersenne (k + 1) * j := by ring
    exact add_right_cancel hadd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_odd.pos.ne'
  have hj_pos : 0 < j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    rw [hj_eq, mul_zero] at hm_eq
    omega
  have hj_one : j = 1 := by
    by_contra hj_ne
    have hj_gt : 1 < j := by omega
    have hM_gt : 1 < mersenne (k + 1) := one_lt_mersenne.mpr (by omega)
    have hj_lt_m : j < m := by
      rw [hm_eq]
      exact lt_mul_of_one_lt_left hj_pos hM_gt
    have h1_mem : 1 ∈ m.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨one_dvd m, hj_gt.trans hj_lt_m⟩
    have hj_mem : j ∈ m.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Dvd.intro_left (mersenne (k + 1)) hm_eq.symm, hj_lt_m⟩
    have hsub : {1, j} ⊆ m.properDivisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair : ∑ d ∈ ({1, j} : Finset ℕ), d = 1 + j := Finset.sum_pair hj_gt.ne
    have hle : ∑ d ∈ ({1, j} : Finset ℕ), d ≤ ∑ d ∈ m.properDivisors, d :=
      Finset.sum_le_sum_of_subset hsub
    omega
  have hm_prime : m.Prime := by
    rw [← Nat.sum_properDivisors_eq_one_iff_prime, hsum_j, hj_one]
  rw [hj_one, mul_one] at hm_eq
  exact ⟨k, hm_eq ▸ hm_prime, by rw [hm_eq]⟩

/-- **Euler's theorem** (exponent form): every even perfect number `n` has the form
`2 ^ (p - 1) * (2 ^ p - 1)` for some Mersenne prime exponent `p`. -/
theorem exists_isMersennePrimeExponent_of_even_perfect {n : ℕ} (he : Even n) (hp : n.Perfect) :
    ∃ p, IsMersennePrimeExponent p ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) := by
  obtain ⟨k, hk_prime, rfl⟩ := exists_eq_two_pow_mul_mersenne_of_even_perfect he hp
  refine ⟨k + 1, isMersennePrimeExponent_iff_mersenne_prime.mpr hk_prime, ?_⟩
  rw [Nat.add_sub_cancel, mersenne]

/-- Uniqueness refinement of Euler's theorem (Mersenne-index form): every even perfect number
determines a unique `k` such that `mersenne (k + 1)` is prime and `n = 2 ^ k * mersenne (k + 1)`. -/
theorem existsUnique_eq_two_pow_mul_mersenne_of_even_perfect {n : ℕ} (he : Even n)
    (hp : n.Perfect) : ∃! k, (mersenne (k + 1)).Prime ∧ n = 2 ^ k * mersenne (k + 1) := by
  obtain ⟨k, hk, rfl⟩ := exists_eq_two_pow_mul_mersenne_of_even_perfect he hp
  exact ⟨k, ⟨hk, rfl⟩, fun m ⟨_, hm⟩ ↦ (strictMono_two_pow_mul_mersenne.injective hm).symm⟩

/-- Uniqueness refinement of Euler's theorem (exponent form): every even perfect number admits a
unique Mersenne prime exponent `p` such that `n = 2 ^ (p - 1) * (2 ^ p - 1)`. -/
theorem existsUnique_isMersennePrimeExponent_of_even_perfect {n : ℕ} (he : Even n)
    (hp : n.Perfect) : ∃! p, IsMersennePrimeExponent p ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) := by
  obtain ⟨p, hp_exp, rfl⟩ := exists_isMersennePrimeExponent_of_even_perfect he hp
  refine ⟨p, ⟨hp_exp, rfl⟩, fun q ⟨hq_exp, hq_eq⟩ ↦ ?_⟩
  have hp_pos : 0 < p := hp_exp.prime.pos
  have hq_pos : 0 < q := hq_exp.prime.pos
  have hq_eq' :
      2 ^ (p - 1) * mersenne ((p - 1) + 1) = 2 ^ (q - 1) * mersenne ((q - 1) + 1) := by
    simpa only [mersenne, Nat.sub_add_cancel hp_pos, Nat.sub_add_cancel hq_pos] using hq_eq
  have hsub : p - 1 = q - 1 := strictMono_two_pow_mul_mersenne.injective hq_eq'
  omega

/-- **Euclid–Euler theorem** (Mersenne-index form): a natural number `n` is even and perfect if
and only if `n = 2 ^ k * mersenne (k + 1)` for some `k` with `mersenne (k + 1)` prime. -/
theorem even_and_perfect_iff_exists_mersenne {n : ℕ} :
    Even n ∧ n.Perfect ↔ ∃ k, (mersenne (k + 1)).Prime ∧ n = 2 ^ k * mersenne (k + 1) :=
  ⟨fun ⟨he, hp⟩ ↦ exists_eq_two_pow_mul_mersenne_of_even_perfect he hp,
   fun ⟨_, hk, h⟩ ↦ h ▸ ⟨even_two_pow_mul_mersenne hk, perfect_two_pow_mul_mersenne hk⟩⟩

/-- **Euclid–Euler theorem** (exponent form): a natural number `n` is even and perfect if and
only if `n = 2 ^ (p - 1) * (2 ^ p - 1)` for some Mersenne prime exponent `p`. -/
theorem even_and_perfect_iff_exists_isMersennePrimeExponent {n : ℕ} :
    Even n ∧ n.Perfect ↔ ∃ p, IsMersennePrimeExponent p ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) :=
  ⟨fun ⟨he, hp⟩ ↦ exists_isMersennePrimeExponent_of_even_perfect he hp,
   fun ⟨_, hp, h⟩ ↦
     h ▸ ⟨even_two_pow_sub_one_mul_mersenne hp, perfect_two_pow_sub_one_mul_mersenne hp⟩⟩

/-! ### 3. Explicit Perfect and Non-Perfect Witnesses -/

/-- Positive witness: `6 = 2 ^ 1 * (2 ^ 2 - 1)` is a perfect number. -/
theorem perfect_six : Nat.Perfect 6 := by
  simpa using perfect_two_pow_sub_one_mul_mersenne isMersennePrimeExponent_two

/-- Positive witness: `28 = 2 ^ 2 * (2 ^ 3 - 1)` is a perfect number. -/
theorem perfect_twenty_eight : Nat.Perfect 28 := by
  simpa using perfect_two_pow_sub_one_mul_mersenne isMersennePrimeExponent_three

/-- Negative witness: `12` is even, yet not perfect (`1 + 2 + 3 + 4 + 6 = 16 ≠ 12`). -/
theorem not_perfect_twelve : ¬ Nat.Perfect 12 := by
  decide

/-- Sharpness witness: `11` is prime, yet `2 ^ 10 * (2 ^ 11 - 1) = 2096128` is not perfect
because `2 ^ 11 - 1 = 2047 = 23 * 89` is composite. Thus primality of `2 ^ p - 1` cannot be
weakened to primality of `p`. -/
theorem not_perfect_two_pow_mul_mersenne_eleven : ¬ Nat.Perfect (2 ^ 10 * (2 ^ 11 - 1)) := by
  intro hperf
  have heven : Even (2 ^ 10 * (2 ^ 11 - 1)) := (even_two.pow_of_ne_zero (by decide)).mul_right _
  obtain ⟨p, hp, heq⟩ := exists_isMersennePrimeExponent_of_even_perfect heven hperf
  have hp_pos : 0 < p := hp.prime.pos
  have heq' : 2 ^ 10 * mersenne (10 + 1) = 2 ^ (p - 1) * mersenne ((p - 1) + 1) := by
    simpa only [mersenne, Nat.sub_add_cancel hp_pos] using heq
  have hsub : 10 = p - 1 := strictMono_two_pow_mul_mersenne.injective heq'
  have hp11 : p = 11 := by omega
  subst hp11
  exact not_isMersennePrimeExponent_eleven hp

end PaperLib.Nat

end
