module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Minkowski Numbers, Factorial Divisibility, and Set-Level GCD/LCM

This module establishes the arithmetic theory of the Minkowski numbers
$M(m) = \prod_{p} p^{e_p(m)}$ (OEIS A053657), where
$e_p(m) = \sum_{i = 0}^{\infty} \lfloor m / ((p - 1) p^i) \rfloor$ is the Minkowski $p$-adic
exponent, together with Legendre, multinomial, and wreath-product factorial divisibility bounds,
and a totalized-value-guarded API for greatest common divisors and least common multiples of
arbitrary sets of natural numbers.

## Main definitions

- `PaperLib.Nat.minkowskiExponent`: Minkowski $p$-adic exponent
  $e_p(m) = \sum_{i = 0}^{m} \lfloor m / ((p - 1) p^i) \rfloor$.
- `PaperLib.Nat.minkowskiNumber`: Minkowski number $M(m) = \prod_{p \le m + 1} p^{e_p(m)}$.
- `PaperLib.Nat.IsSetGcd`, `PaperLib.Nat.IsSetLcm`, `PaperLib.Nat.setLcm`: universal
  greatest-common-divisor and least-common-multiple predicates and `sInf`-based canonical LCM on
  `Set ℕ`.

## Main results

- `PaperLib.Nat.minkowskiExponent_eq_tsum`,
  `PaperLib.Nat.minkowskiExponent_eq_add_padicValNat_factorial`,
  `PaperLib.Nat.minkowskiExponent_mono`, `PaperLib.Nat.minkowskiExponent_add_le`:
  infinite-series form, Legendre-factorial decomposition, monotonicity, and superadditivity of
  $e_p(m)$.
- `PaperLib.Nat.minkowskiNumber_pos`, `PaperLib.Nat.factorization_minkowskiNumber`,
  `PaperLib.Nat.padicValNat_minkowskiNumber`, `PaperLib.Nat.minkowskiNumber_dvd_of_le`,
  `PaperLib.Nat.minkowskiNumber_mul_dvd`, `PaperLib.Nat.prime_dvd_minkowskiNumber_iff`:
  positivity, prime factorization, $p$-adic valuation formulas, concrete evaluations for
  $0 \le m \le 6$, even-index $2$-adic and $3$-adic formulas, divisibility monotonicity,
  supermultiplicativity, and prime-divisibility characterization.
- `PaperLib.Nat.padicValNat_factorial_eq_sub_sum_digits_div`,
  `PaperLib.Nat.padicValNat_factorial_le_div_pred`,
  `PaperLib.Nat.prod_factorial_dvd_factorial_of_sum_le`,
  `PaperLib.Nat.sum_padicValNat_factorial_le_of_sum_le`,
  `PaperLib.Nat.factorial_mul_pow_dvd_factorial_mul`,
  `PaperLib.Nat.prod_factorial_mul_pow_dvd_factorial`,
  `PaperLib.Nat.sum_padicValNat_factorial_add_mul_le`: Legendre, multinomial, and wreath-product
  factorial divisibility and $p$-adic valuation bounds.
- `PaperLib.Nat.setGcd_eq_sSup`, `PaperLib.Nat.isSetGcd_setGcd`,
  `PaperLib.Nat.setGcd_eq_of_isSetGcd`, `PaperLib.Nat.setGcd_pos_of_exists_ne_zero`,
  `PaperLib.Nat.setGcd_eq_of_padicValNat`: universal properties and local-to-global
  characterization of Mathlib's `Nat.setGcd`.
- `PaperLib.Nat.isSetLcm_setLcm`, `PaperLib.Nat.setLcm_eq_of_isSetLcm`,
  `PaperLib.Nat.dvd_setLcm`, `PaperLib.Nat.setLcm_dvd`, `PaperLib.Nat.setLcm_dvd_of_subset`,
  `PaperLib.Nat.padicValNat_setLcm_le`, `PaperLib.Nat.le_padicValNat_setLcm`,
  `PaperLib.Nat.setLcm_eq_of_padicValNat`: divisibility, monotonicity, positivity, and $p$-adic
  valuation characterizations of `PaperLib.Nat.setLcm`.

## References

- H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. **101**
  (1887), 196--202, DOI `10.1515/crll.1887.101.196`.
- J.-P. Serre, *Linear Representations of Finite Groups*, Springer, 1977,
  DOI `10.1007/978-1-4684-9458-7`.
- S. Friedland, *The maximal orders of finite subgroups in $\mathrm{GL}_n(\mathbb{Q})$*,
  Proc. Amer. Math. Soc. **125** (1997), no. 12, 3519--3526,
  DOI `10.1090/s0002-9939-97-04283-4`.
- H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer, 1993,
  DOI `10.1007/978-3-662-02945-9`.
-/

public section

open Finset

namespace PaperLib.Nat

open _root_.Nat

/-! ### Minkowski exponents and Minkowski numbers -/

/-- The Minkowski $p$-adic exponent $e_p(m) = \sum_{i = 0}^{m} \lfloor m / ((p - 1) p^i) \rfloor$.
For $p \ge 2$, every term with $i > m$ vanishes since $(p - 1) p^i \ge 2^i > m$, so this finite
sum agrees with the full infinite series $\sum_{i = 0}^{\infty} \lfloor m / ((p - 1) p^i) \rfloor$.
-/
@[expose] def minkowskiExponent (p m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), m / ((p - 1) * p ^ i)

/-- Definitional formula for `PaperLib.Nat.minkowskiExponent`. -/
theorem minkowskiExponent_def (p m : ℕ) :
    minkowskiExponent p m = ∑ i ∈ Finset.range (m + 1), m / ((p - 1) * p ^ i) :=
  rfl

@[simp, grind =]
theorem minkowskiExponent_zero_right (p : ℕ) : minkowskiExponent p 0 = 0 := by
  simp [minkowskiExponent_def]

/-- For $p \ge 2$ and $m + 1 < p$, every term of the Minkowski exponent vanishes. -/
theorem minkowskiExponent_eq_zero_of_lt {p m : ℕ} (hp : 2 ≤ p) (h : m + 1 < p) :
    minkowskiExponent p m = 0 := by
  rw [minkowskiExponent_def]
  refine Finset.sum_eq_zero fun i _ ↦ Nat.div_eq_of_lt ?_
  have hp1 : 1 ≤ p ^ i := Nat.one_le_pow i p (by omega)
  calc
    m < p - 1 := by omega
    _ = (p - 1) * 1 := (mul_one _).symm
    _ ≤ (p - 1) * p ^ i := Nat.mul_le_mul_left _ hp1

/-- For $p \ge 2$, the Minkowski exponent equals the infinite series
$\sum_{i = 0}^{\infty} \lfloor m / ((p - 1) p^i) \rfloor$ (with discrete topology on $\mathbb{N}$).
-/
theorem minkowskiExponent_eq_tsum {p m : ℕ} (hp : 2 ≤ p) :
    minkowskiExponent p m = ∑' i : ℕ, m / ((p - 1) * p ^ i) := by
  rw [minkowskiExponent_def]
  symm
  refine tsum_eq_sum fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  refine Nat.div_eq_of_lt ?_
  have hpow : m < p ^ i :=
    lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hi) (Nat.le_of_lt (Nat.lt_pow_self hp))
  calc
    m < p ^ i := hpow
    _ = 1 * p ^ i := (one_mul _).symm
    _ ≤ (p - 1) * p ^ i := Nat.mul_le_mul_right _ (by omega)

/-- For a prime $p$, the Minkowski exponent decomposes via Legendre's formula as
$e_p(m) = \lfloor m / (p - 1) \rfloor + v_p(\lfloor m / (p - 1) \rfloor!)$. -/
theorem minkowskiExponent_eq_add_padicValNat_factorial (p m : ℕ) [hp : Fact p.Prime] :
    minkowskiExponent p m = m / (p - 1) + padicValNat p (m / (p - 1))! := by
  set q := m / (p - 1)
  have hlog : Nat.log p q < m + 1 := by
    have hq : q ≤ m := Nat.div_le_self m (p - 1)
    by_cases hq0 : q = 0
    · simp [hq0]
    · exact lt_of_lt_of_le (Nat.log_lt_self p hq0) (by omega)
  rw [minkowskiExponent_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), pow_zero, mul_one,
    padicValNat_def, multiplicity_factorial hlog]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Nat.div_div_eq_div_mul]

/-- The Minkowski exponent is monotone in the degree $m$. -/
theorem minkowskiExponent_mono {p a b : ℕ} (h : a ≤ b) :
    minkowskiExponent p a ≤ minkowskiExponent p b := by
  rw [minkowskiExponent_def, minkowskiExponent_def]
  refine (Finset.sum_le_sum fun i _ ↦ Nat.div_le_div_right h).trans ?_
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

/-- The Minkowski exponent is superadditive in the degree $m$:
$e_p(a) + e_p(b) \le e_p(a + b)$. -/
theorem minkowskiExponent_add_le (p a b : ℕ) :
    minkowskiExponent p a + minkowskiExponent p b ≤ minkowskiExponent p (a + b) := by
  rw [minkowskiExponent_def, minkowskiExponent_def, minkowskiExponent_def]
  have hsum : ∀ k, k ≤ a + b →
      ∑ i ∈ Finset.range (k + 1), k / ((p - 1) * p ^ i) ≤
        ∑ i ∈ Finset.range (a + b + 1), k / ((p - 1) * p ^ i) := fun k hk ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hk))
  calc
    (∑ i ∈ Finset.range (a + 1), a / ((p - 1) * p ^ i)) +
        ∑ i ∈ Finset.range (b + 1), b / ((p - 1) * p ^ i)
      ≤ (∑ i ∈ Finset.range (a + b + 1), a / ((p - 1) * p ^ i)) +
        ∑ i ∈ Finset.range (a + b + 1), b / ((p - 1) * p ^ i) :=
          Nat.add_le_add (hsum a (Nat.le_add_right a b)) (hsum b (Nat.le_add_left b a))
    _ = ∑ i ∈ Finset.range (a + b + 1),
        (a / ((p - 1) * p ^ i) + b / ((p - 1) * p ^ i)) := by
          rw [← Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ Finset.range (a + b + 1), (a + b) / ((p - 1) * p ^ i) :=
          Finset.sum_le_sum fun i _ ↦ Nat.div_add_div_le_add_div

/-- The Minkowski number $M(m) = \prod_{p \le m + 1} p^{e_p(m)}$ (OEIS A053657), which equals
the least common multiple of the orders of all finite subgroups of $\mathrm{GL}_m(\mathbb{Q})$. -/
@[expose] def minkowskiNumber (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (m + 2)).filter Nat.Prime, p ^ minkowskiExponent p m

/-- Definitional formula for `PaperLib.Nat.minkowskiNumber`. -/
theorem minkowskiNumber_def (m : ℕ) :
    minkowskiNumber m =
      ∏ p ∈ (Finset.range (m + 2)).filter Nat.Prime, p ^ minkowskiExponent p m :=
  rfl

/-- Every Minkowski number is strictly positive. -/
theorem minkowskiNumber_pos (m : ℕ) : 0 < minkowskiNumber m := by
  rw [minkowskiNumber_def]
  exact Finset.prod_pos fun p hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos _

/-- Every Minkowski number is nonzero. -/
theorem minkowskiNumber_ne_zero (m : ℕ) : minkowskiNumber m ≠ 0 :=
  (minkowskiNumber_pos m).ne'

/-- For every prime $p$, the exponent of $p$ in the prime factorization of $M(m)$ is $e_p(m)$. -/
theorem factorization_minkowskiNumber {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (minkowskiNumber m).factorization p = minkowskiExponent p m := by
  rw [minkowskiNumber_def]
  have hne : ∀ q ∈ (Finset.range (m + 2)).filter Nat.Prime, q ^ minkowskiExponent q m ≠ 0 :=
    fun q hq ↦ pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero
  rw [Nat.factorization_prod_apply hne]
  by_cases hpm : p < m + 2
  · have hmem : p ∈ (Finset.range (m + 2)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpm, hp⟩
    rw [Finset.sum_eq_single p]
    · exact Nat.factorization_pow_self hp
    · intro q hq hqp
      have hqprime : q.Prime := (Finset.mem_filter.mp hq).2
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hqprime.factorization,
        Finsupp.single_eq_of_ne hqp.symm, mul_zero]
    · intro hnot
      exact (hnot hmem).elim
  · have hgt : m + 1 < p := by omega
    rw [minkowskiExponent_eq_zero_of_lt hp.two_le hgt]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hqmem := Finset.mem_filter.mp hq
    have hqp : q ≠ p := by
      have hqlt : q < m + 2 := Finset.mem_range.mp hqmem.1
      omega
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hqmem.2.factorization,
      Finsupp.single_eq_of_ne hqp.symm, mul_zero]

/-- For every prime $p$, the $p$-adic valuation of $M(m)$ equals the Minkowski exponent $e_p(m)$.
-/
@[simp, grind =]
theorem padicValNat_minkowskiNumber (p m : ℕ) [hp : Fact p.Prime] :
    padicValNat p (minkowskiNumber m) = minkowskiExponent p m := by
  rw [padicValNat_def, Nat.multiplicity_eq_factorization hp.out,
    factorization_minkowskiNumber hp.out m]

/-- Infinite-series formula for the $p$-adic valuation of $M(m)$. -/
theorem padicValNat_minkowskiNumber_eq_tsum (p m : ℕ) [hp : Fact p.Prime] :
    padicValNat p (minkowskiNumber m) = ∑' i : ℕ, m / ((p - 1) * p ^ i) := by
  rw [padicValNat_minkowskiNumber, minkowskiExponent_eq_tsum hp.out.two_le]

/-- Legendre-factorial formula for the $p$-adic valuation of $M(m)$:
$v_p(M(m)) = \lfloor m / (p - 1) \rfloor + v_p(\lfloor m / (p - 1) \rfloor!)$. -/
theorem padicValNat_minkowskiNumber_eq_add_factorial (p m : ℕ) [hp : Fact p.Prime] :
    padicValNat p (minkowskiNumber m) = m / (p - 1) + padicValNat p (m / (p - 1))! := by
  rw [padicValNat_minkowskiNumber, minkowskiExponent_eq_add_padicValNat_factorial]

/-! ### Concrete evaluations of small Minkowski numbers -/

@[simp, grind =]
theorem minkowskiNumber_zero : minkowskiNumber 0 = 1 := by
  decide

@[simp, grind =]
theorem minkowskiNumber_one : minkowskiNumber 1 = 2 := by
  decide

@[simp, grind =]
theorem minkowskiNumber_two : minkowskiNumber 2 = 24 := by
  decide

@[simp, grind =]
theorem minkowskiNumber_three : minkowskiNumber 3 = 48 := by
  decide

@[simp, grind =]
theorem minkowskiNumber_four : minkowskiNumber 4 = 5760 := by
  decide

@[simp, grind =]
theorem minkowskiNumber_five : minkowskiNumber 5 = 11520 := by
  decide

@[simp, grind =]
theorem minkowskiNumber_six : minkowskiNumber 6 = 2903040 := by
  decide

/-! ### Even-index 2-adic and 3-adic valuations -/

/-- Exact $2$-adic valuation of $M(2g)$: $v_2(M(2g)) = 3g + v_2(g!)$. -/
theorem padicValNat_two_minkowskiNumber_two_mul (g : ℕ) :
    padicValNat 2 (minkowskiNumber (2 * g)) = 3 * g + padicValNat 2 g ! := by
  rw [padicValNat_minkowskiNumber_eq_add_factorial 2 (2 * g)]
  simp only [Nat.reduceSub, Nat.div_one, padicValNat_def, multiplicity_factorial_mul]
  omega

/-- The $2$-adic valuation of $M(2g)$ coincides with that of $24^g g!$. -/
theorem padicValNat_two_minkowskiNumber_two_mul_eq_pow_24 (g : ℕ) :
    padicValNat 2 (minkowskiNumber (2 * g)) = padicValNat 2 (24 ^ g * g !) := by
  rw [padicValNat_two_minkowskiNumber_two_mul, padicValNat_def, padicValNat_def,
    Nat.multiplicity_mul (pow_ne_zero g (by decide)) (factorial_ne_zero g), Nat.multiplicity_pow]
  have h24 : multiplicity 2 24 = 3 := by
    have : 24 = 2 ^ 3 * 3 := by decide
    rw [this, multiplicity_base_pow_mul (by decide) (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide), zero_add]
  rw [h24, mul_comm g 3]

/-- Exact $3$-adic valuation of $M(2g)$: $v_3(M(2g)) = g + v_3(g!)$. -/
theorem padicValNat_three_minkowskiNumber_two_mul (g : ℕ) :
    padicValNat 3 (minkowskiNumber (2 * g)) = g + padicValNat 3 g ! := by
  rw [padicValNat_minkowskiNumber_eq_add_factorial 3 (2 * g)]
  simp only [Nat.reduceSub, Nat.mul_div_right g (by decide : 0 < 2)]

/-- The $3$-adic valuation of $M(2g)$ coincides with that of $24^g g!$. -/
theorem padicValNat_three_minkowskiNumber_two_mul_eq_pow_24 (g : ℕ) :
    padicValNat 3 (minkowskiNumber (2 * g)) = padicValNat 3 (24 ^ g * g !) := by
  rw [padicValNat_three_minkowskiNumber_two_mul, padicValNat_def, padicValNat_def,
    Nat.multiplicity_mul (pow_ne_zero g (by decide)) (factorial_ne_zero g), Nat.multiplicity_pow]
  have h24 : multiplicity 3 24 = 1 := by
    have : 24 = 3 ^ 1 * 8 := by decide
    rw [this, multiplicity_base_pow_mul (by decide) (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide), zero_add]
  rw [h24, mul_one]

/-! ### Divisibility structure and prime factors of Minkowski numbers -/

/-- Divisibility monotonicity: if $a \le b$, then $M(a) \mid M(b)$. -/
theorem minkowskiNumber_dvd_of_le {a b : ℕ} (h : a ≤ b) :
    minkowskiNumber a ∣ minkowskiNumber b := by
  rw [← Nat.factorization_le_iff_dvd (minkowskiNumber_ne_zero a) (minkowskiNumber_ne_zero b)]
  intro p
  by_cases hp : p.Prime
  · rw [factorization_minkowskiNumber hp a, factorization_minkowskiNumber hp b]
    exact minkowskiExponent_mono h
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Consecutive Minkowski numbers satisfy $M(b) \mid M(b + 1)$. -/
theorem minkowskiNumber_dvd_succ (b : ℕ) :
    minkowskiNumber b ∣ minkowskiNumber (b + 1) :=
  minkowskiNumber_dvd_of_le (Nat.le_succ b)

/-- Supermultiplicativity: $M(b) M(c) \mid M(b + c)$ for all $b, c \in \mathbb{N}$. -/
theorem minkowskiNumber_mul_dvd (b c : ℕ) :
    minkowskiNumber b * minkowskiNumber c ∣ minkowskiNumber (b + c) := by
  rw [← Nat.factorization_le_iff_dvd
    (mul_ne_zero (minkowskiNumber_ne_zero b) (minkowskiNumber_ne_zero c))
    (minkowskiNumber_ne_zero (b + c))]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (minkowskiNumber_ne_zero b) (minkowskiNumber_ne_zero c),
      add_apply, factorization_minkowskiNumber hp b, factorization_minkowskiNumber hp c,
      factorization_minkowskiNumber hp (b + c)]
    exact minkowskiExponent_add_le p b c
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- A prime $p$ divides $M(m)$ if and only if $p \le m + 1$. -/
theorem prime_dvd_minkowskiNumber_iff {p m : ℕ} (hp : p.Prime) :
    p ∣ minkowskiNumber m ↔ p ≤ m + 1 := by
  rw [hp.dvd_iff_one_le_factorization (minkowskiNumber_ne_zero m),
    factorization_minkowskiNumber hp m]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rw [minkowskiExponent_eq_zero_of_lt hp.two_le hlt] at h
    exact Nat.not_succ_le_zero 0 h
  · intro hle
    have : Fact p.Prime := ⟨hp⟩
    rw [minkowskiExponent_eq_add_padicValNat_factorial]
    have hdiv : 1 ≤ m / (p - 1) :=
      (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mpr (by omega)
    omega

/-- No prime strictly larger than $m + 1$ divides $M(m)$. -/
theorem not_dvd_minkowskiNumber_of_gt {p m : ℕ} (hp : p.Prime) (h : m + 1 < p) :
    ¬ p ∣ minkowskiNumber m := by
  rw [prime_dvd_minkowskiNumber_iff hp]
  omega

/-- Whenever $m + 1$ is prime, it divides $M(m)$ to exact power $1$. -/
theorem padicValNat_minkowskiNumber_succ_prime {m : ℕ} (h : (m + 1).Prime) :
    padicValNat (m + 1) (minkowskiNumber m) = 1 := by
  have : Fact (m + 1).Prime := ⟨h⟩
  rw [padicValNat_minkowskiNumber_eq_add_factorial (m + 1) m]
  have hm : m ≠ 0 := by
    have := h.two_le
    omega
  have hdiv : m / (m + 1 - 1) = 1 := by
    rw [Nat.add_sub_cancel]
    exact Nat.div_self (Nat.pos_of_ne_zero hm)
  rw [hdiv, Nat.factorial_one, padicValNat_def, multiplicity_one_right]

/-! ### Legendre, multinomial, and wreath-product factorial divisibility -/

/-- Legendre's base-$p$ digit-sum formula in exact quotient form: for every prime $p$ and
$N \in \mathbb{N}$, $v_p(N!) = (N - s_p(N)) / (p - 1)$. -/
theorem padicValNat_factorial_eq_sub_sum_digits_div (p : ℕ) [hp : Fact p.Prime] (N : ℕ) :
    padicValNat p N ! = (N - (p.digits N).sum) / (p - 1) := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hleg := Nat.sub_one_mul_padicValNat_factorial_add_sum_digits hp.out N
  have hsub : N - (p.digits N).sum = (p - 1) * padicValNat p N ! := by omega
  rw [hsub, Nat.mul_div_right _ hp1]

/-- Legendre's sharp upper bound on factorial valuations: for every prime $p$ and $N \ge 1$,
$v_p(N!) \le \lfloor (N - 1) / (p - 1) \rfloor$. -/
theorem padicValNat_factorial_le_div_pred (p : ℕ) [hp : Fact p.Prime] {N : ℕ} (hN : 1 ≤ N) :
    padicValNat p N ! ≤ (N - 1) / (p - 1) :=
  Nat.padicValNat_factorial_le_sub_one_div_sub_one hp.out hN

/-- Multinomial divisibility under a sum bound: if $\sum_{i \in s} f(i) \le N$, then
$\prod_{i \in s} f(i)! \mid N!$. -/
theorem prod_factorial_dvd_factorial_of_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {N : ℕ} (h : ∑ i ∈ s, f i ≤ N) :
    (∏ i ∈ s, (f i)!) ∣ N ! :=
  (Nat.prod_factorial_dvd_factorial_sum s f).trans (Nat.factorial_dvd_factorial h)

/-- $p$-adic valuation form of multinomial divisibility under a sum bound. -/
theorem sum_padicValNat_factorial_le_of_sum_le {ι : Type*} (p : ℕ) [hp : Fact p.Prime]
    (s : Finset ι) (f : ι → ℕ) {N : ℕ} (h : ∑ i ∈ s, f i ≤ N) :
    ∑ i ∈ s, padicValNat p (f i)! ≤ padicValNat p N ! := by
  have hdvd := prod_factorial_dvd_factorial_of_sum_le s f h
  have hprod_ne : (∏ i ∈ s, (f i)!) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ factorial_ne_zero (f i)
  have hle := (Nat.factorization_le_iff_dvd hprod_ne (factorial_ne_zero N)).mpr hdvd p
  rw [Nat.factorization_prod_apply fun i _ ↦ factorial_ne_zero (f i)] at hle
  simpa only [padicValNat_def, Nat.multiplicity_eq_factorization hp.out] using hle

/-- Wreath-product factorial divisibility: for $d \ge 1$ and every $k \in \mathbb{N}$,
$k! (d!)^k \mid (kd)!$ (corresponding to the subgroup $S_d \wr S_k \le S_{kd}$). -/
theorem factorial_mul_pow_dvd_factorial_mul {k d : ℕ} (hd : 1 ≤ d) :
    k ! * (d !) ^ k ∣ (k * d)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * d = k * d + d := Nat.succ_mul k d
    have hstep : (k + 1) * d ! * (k * d)! ∣ ((k + 1) * d)! := by
      have hbin : (k * d)! * (d - 1)! ∣ (k * d + (d - 1))! :=
        Nat.factorial_mul_factorial_dvd_factorial_add (k * d) (d - 1)
      have hpred : (k + 1) * d = (k * d + (d - 1)) + 1 := by omega
      have hd_eq : d ! = d * (d - 1)! := by
        cases d with
        | zero => omega
        | succ d' => exact Nat.factorial_succ d'
      have hlhs : (k + 1) * d ! * (k * d)! = (k + 1) * d * ((k * d)! * (d - 1)!) := by
        rw [hd_eq]
        ring
      rw [hlhs, hpred, Nat.factorial_succ, ← hpred]
      exact Nat.mul_dvd_mul_left ((k + 1) * d) hbin
    have hprod : (k + 1)! * (d !) ^ (k + 1) = (k + 1) * d ! * (k ! * (d !) ^ k) := by
      rw [Nat.factorial_succ, pow_succ]
      ring
    rw [hprod]
    exact (Nat.mul_dvd_mul_left ((k + 1) * d !) ih).trans hstep

/-- Partition-level wreath-product factorial divisibility: for a finite set $s \subseteq \mathbb{N}$
with $0 \notin s$ and $\sum_{i \in s} i \cdot f(i) \le N$,
$\prod_{i \in s} f(i)! (i!)^{f(i)} \mid N!$. -/
theorem prod_factorial_mul_pow_dvd_factorial (s : Finset ℕ) (f : ℕ → ℕ) {N : ℕ}
    (h0 : 0 ∉ s) (h : ∑ i ∈ s, i * f i ≤ N) :
    (∏ i ∈ s, (f i)! * (i !) ^ (f i)) ∣ N ! := by
  have h1 : (∏ i ∈ s, (f i)! * (i !) ^ (f i)) ∣ ∏ i ∈ s, (f i * i)! := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦ ?_
    have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr fun hiz ↦ h0 (hiz ▸ hi)
    exact factorial_mul_pow_dvd_factorial_mul hi1
  have h2 : (∏ i ∈ s, (f i * i)!) ∣ N ! := by
    refine prod_factorial_dvd_factorial_of_sum_le s (fun i ↦ f i * i) ?_
    simpa [mul_comm] using h
  exact h1.trans h2

/-- $p$-adic valuation form of partition-level wreath-product factorial divisibility. -/
theorem sum_padicValNat_factorial_add_mul_le (p : ℕ) [hp : Fact p.Prime]
    (s : Finset ℕ) (f : ℕ → ℕ) {N : ℕ} (h0 : 0 ∉ s) (h : ∑ i ∈ s, i * f i ≤ N) :
    ∑ i ∈ s, (padicValNat p (f i)! + f i * padicValNat p i !) ≤ padicValNat p N ! := by
  have hdvd := prod_factorial_mul_pow_dvd_factorial s f h0 h
  have hterm_ne : ∀ i ∈ s, (f i)! * (i !) ^ (f i) ≠ 0 :=
    fun i _ ↦ mul_ne_zero (factorial_ne_zero _) (pow_ne_zero _ (factorial_ne_zero _))
  have hprod_ne : (∏ i ∈ s, (f i)! * (i !) ^ (f i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hterm_ne
  have hle := (Nat.factorization_le_iff_dvd hprod_ne (factorial_ne_zero N)).mpr hdvd p
  rw [Nat.factorization_prod_apply hterm_ne] at hle
  have hterm : ∀ i ∈ s, ((f i)! * (i !) ^ (f i)).factorization p =
      padicValNat p (f i)! + f i * padicValNat p i ! := by
    intro i _
    rw [Nat.factorization_mul (factorial_ne_zero _) (pow_ne_zero _ (factorial_ne_zero _)),
      add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul,
      padicValNat_def, padicValNat_def, Nat.multiplicity_eq_factorization hp.out,
      Nat.multiplicity_eq_factorization hp.out]
  rw [Finset.sum_congr rfl hterm, ← Nat.multiplicity_eq_factorization hp.out, ← padicValNat_def]
    at hle
  exact hle

/-! ### Set-level GCD and LCM on `Set ℕ` -/

/-- Universal greatest-common-divisor predicate on `Set ℕ`: `d` divides every element of `S` and
is divisible by every common divisor of `S`. -/
def IsSetGcd (S : Set ℕ) (d : ℕ) : Prop :=
  (∀ x ∈ S, d ∣ x) ∧ ∀ c, (∀ x ∈ S, c ∣ x) → c ∣ d

/-- Characterization of `PaperLib.Nat.IsSetGcd`. -/
theorem isSetGcd_iff (S : Set ℕ) (d : ℕ) :
    IsSetGcd S d ↔ (∀ x ∈ S, d ∣ x) ∧ ∀ c, (∀ x ∈ S, c ∣ x) → c ∣ d :=
  Iff.rfl

/-- Uniqueness of the set-level greatest common divisor. -/
theorem IsSetGcd.eq_of_isSetGcd {S : Set ℕ} {d₁ d₂ : ℕ}
    (h₁ : IsSetGcd S d₁) (h₂ : IsSetGcd S d₂) : d₁ = d₂ :=
  Nat.dvd_antisymm (h₂.2 d₁ h₁.1) (h₁.2 d₂ h₂.1)

/-- When `S` contains a nonzero element, Mathlib's `Nat.setGcd S` coincides with the supremum
`sSup {d : ℕ | ∀ x ∈ S, d ∣ x}` of all common divisors of `S`. -/
theorem setGcd_eq_sSup {S : Set ℕ} (hS : ∃ x ∈ S, x ≠ 0) :
    Nat.setGcd S = sSup {d : ℕ | ∀ x ∈ S, d ∣ x} := by
  obtain ⟨x, hxS, hx0⟩ := hS
  have hne : {d : ℕ | ∀ y ∈ S, d ∣ y}.Nonempty := ⟨1, fun y _ ↦ one_dvd y⟩
  have hbdd : BddAbove {d : ℕ | ∀ y ∈ S, d ∣ y} :=
    ⟨x, fun d hd ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) (hd x hxS)⟩
  have hmem : Nat.setGcd S ∈ {d : ℕ | ∀ y ∈ S, d ∣ y} :=
    fun _ hy ↦ Nat.setGcd_dvd_of_mem hy
  have hsup_mem : sSup {d : ℕ | ∀ y ∈ S, d ∣ y} ∈ {d : ℕ | ∀ y ∈ S, d ∣ y} :=
    Nat.sSup_mem hne hbdd
  have hpos : 0 < Nat.setGcd S :=
    Nat.pos_of_dvd_of_pos (Nat.setGcd_dvd_of_mem hxS) (Nat.pos_of_ne_zero hx0)
  refine le_antisymm (le_csSup hbdd hmem) ?_
  exact Nat.le_of_dvd hpos (Nat.dvd_setGcd_iff.mpr hsup_mem)

/-- `Nat.setGcd S` satisfies `IsSetGcd S`. -/
theorem isSetGcd_setGcd (S : Set ℕ) :
    IsSetGcd S (Nat.setGcd S) :=
  ⟨fun _ hx ↦ Nat.setGcd_dvd_of_mem hx, fun _ hc ↦ Nat.dvd_setGcd_iff.mpr hc⟩

/-- Any witness of `IsSetGcd S d` equals `Nat.setGcd S`. -/
theorem setGcd_eq_of_isSetGcd {S : Set ℕ} {d : ℕ} (h : IsSetGcd S d) :
    Nat.setGcd S = d :=
  Nat.dvd_antisymm (h.2 _ fun _ hx ↦ Nat.setGcd_dvd_of_mem hx) (Nat.dvd_setGcd_iff.mpr h.1)

/-- Every element of `S` is divisible by `Nat.setGcd S`. -/
theorem setGcd_dvd {S : Set ℕ} {x : ℕ} (hx : x ∈ S) : Nat.setGcd S ∣ x :=
  Nat.setGcd_dvd_of_mem hx

/-- Every common divisor of `S` divides `Nat.setGcd S`. -/
theorem dvd_setGcd {S : Set ℕ} {c : ℕ} (hc : ∀ x ∈ S, c ∣ x) : c ∣ Nat.setGcd S :=
  Nat.dvd_setGcd_iff.mpr hc

/-- If `S` contains a nonzero element, then `Nat.setGcd S` is strictly positive. -/
theorem setGcd_pos_of_exists_ne_zero {S : Set ℕ} (hS : ∃ x ∈ S, x ≠ 0) :
    0 < Nat.setGcd S := by
  obtain ⟨x, hxS, hx0⟩ := hS
  exact Nat.pos_of_dvd_of_pos (Nat.setGcd_dvd_of_mem hxS) (Nat.pos_of_ne_zero hx0)

/-- Local-to-global identification of `Nat.setGcd S`: if $d > 0$ and for every prime $p$,
$p^{v_p(d)}$ divides every element of $S$ while some element of $S$ has $p$-adic valuation at most
$v_p(d)$ (and is nonzero), then $\gcd(S) = d$. -/
theorem setGcd_eq_of_padicValNat {S : Set ℕ} {d : ℕ} (hd : 0 < d)
    (hS : ∃ x ∈ S, x ≠ 0)
    (hle : ∀ p, p.Prime → ∀ x ∈ S, p ^ padicValNat p d ∣ x)
    (hge : ∀ p, p.Prime → ∃ x ∈ S, x ≠ 0 ∧ padicValNat p x ≤ padicValNat p d) :
    Nat.setGcd S = d := by
  have hgpos : 0 < Nat.setGcd S := setGcd_pos_of_exists_ne_zero hS
  refine Nat.eq_of_factorization_eq hgpos.ne' hd.ne' fun p ↦ ?_
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hxS, hx0, hpx⟩ := hge p hp
      have hdx : (Nat.setGcd S).factorization p ≤ x.factorization p :=
        (Nat.factorization_le_iff_dvd hgpos.ne' hx0).mpr (Nat.setGcd_dvd_of_mem hxS) p
      rw [Nat.factorization_def x hp, ← padicValNat_def] at hdx
      rw [Nat.factorization_def d hp, ← padicValNat_def]
      exact hdx.trans hpx
    · have hpow : p ^ padicValNat p d ∣ Nat.setGcd S :=
        Nat.dvd_setGcd_iff.mpr (hle p hp)
      rw [Nat.factorization_def (Nat.setGcd S) hp, Nat.factorization_def d hp,
        ← padicValNat_def]
      exact (multiplicity_dvd_iff_le hgpos.ne').mp hpow
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Universal least-common-multiple predicate on `Set ℕ`: `m` is a common multiple of `S` and
divides every common multiple of `S`. -/
def IsSetLcm (S : Set ℕ) (m : ℕ) : Prop :=
  (∀ x ∈ S, x ∣ m) ∧ ∀ k, (∀ x ∈ S, x ∣ k) → m ∣ k

/-- Characterization of `PaperLib.Nat.IsSetLcm`. -/
theorem isSetLcm_iff (S : Set ℕ) (m : ℕ) :
    IsSetLcm S m ↔ (∀ x ∈ S, x ∣ m) ∧ ∀ k, (∀ x ∈ S, x ∣ k) → m ∣ k :=
  Iff.rfl

/-- Uniqueness of the set-level least common multiple. -/
theorem IsSetLcm.eq_of_isSetLcm {S : Set ℕ} {m₁ m₂ : ℕ}
    (h₁ : IsSetLcm S m₁) (h₂ : IsSetLcm S m₂) : m₁ = m₂ :=
  Nat.dvd_antisymm (h₁.2 m₂ h₂.1) (h₂.2 m₁ h₁.1)

/-- The least common multiple of a set `S : Set ℕ`, defined as the least positive common multiple
of `S` (and defaulting to `0` when no positive common multiple exists). -/
noncomputable def setLcm (S : Set ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ x ∈ S, x ∣ m}

/-- Definitional formula for `PaperLib.Nat.setLcm`. -/
theorem setLcm_def (S : Set ℕ) :
    setLcm S = sInf {m : ℕ | 0 < m ∧ ∀ x ∈ S, x ∣ m} := by
  rfl

/-- Whenever `S` admits a positive common multiple, `PaperLib.Nat.setLcm S` is strictly positive. -/
theorem setLcm_pos_of_exists_pos_dvd {S : Set ℕ} (hS : ∃ M > 0, ∀ x ∈ S, x ∣ M) :
    0 < setLcm S := by
  rw [setLcm_def]
  exact (Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ ∀ x ∈ S, x ∣ m}) hS).1

/-- Whenever `S` admits a positive common multiple, `PaperLib.Nat.setLcm S` satisfies `IsSetLcm S`.
-/
theorem isSetLcm_setLcm {S : Set ℕ} (hS : ∃ M > 0, ∀ x ∈ S, x ∣ M) :
    IsSetLcm S (setLcm S) := by
  have hmem : 0 < setLcm S ∧ ∀ x ∈ S, x ∣ setLcm S := by
    rw [setLcm_def]
    exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ ∀ x ∈ S, x ∣ m}) hS
  refine ⟨hmem.2, fun k hk ↦ ?_⟩
  by_cases hk0 : k = 0
  · rw [hk0]
    exact dvd_zero _
  · set m := setLcm S
    set g := Nat.gcd m k
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hmem.1
    have hg_dvd : ∀ x ∈ S, x ∣ g := fun x hx ↦ Nat.dvd_gcd (hmem.2 x hx) (hk x hx)
    have hle : m ≤ g :=
      Nat.sInf_le (s := {n : ℕ | 0 < n ∧ ∀ x ∈ S, x ∣ n}) ⟨hg_pos, hg_dvd⟩
    have hge : g ≤ m := Nat.le_of_dvd hmem.1 (Nat.gcd_dvd_left m k)
    have hmg : m = g := le_antisymm hle hge
    rw [hmg]
    exact Nat.gcd_dvd_right m k

/-- Any positive witness of `IsSetLcm S m` equals `PaperLib.Nat.setLcm S`. -/
theorem setLcm_eq_of_isSetLcm {S : Set ℕ} {m : ℕ} (hm : 0 < m) (h : IsSetLcm S m) :
    setLcm S = m :=
  (isSetLcm_setLcm ⟨m, hm, h.1⟩).eq_of_isSetLcm h

/-- Every element of `S` divides `PaperLib.Nat.setLcm S`, provided `S` admits a positive common
multiple. -/
theorem dvd_setLcm {S : Set ℕ} {x : ℕ} (hS : ∃ M > 0, ∀ y ∈ S, y ∣ M) (hx : x ∈ S) :
    x ∣ setLcm S :=
  (isSetLcm_setLcm hS).1 x hx

/-- `PaperLib.Nat.setLcm S` divides every common multiple of `S`, provided `S` admits a positive
common multiple. -/
theorem setLcm_dvd {S : Set ℕ} {k : ℕ} (hS : ∃ M > 0, ∀ x ∈ S, x ∣ M)
    (hk : ∀ x ∈ S, x ∣ k) : setLcm S ∣ k :=
  (isSetLcm_setLcm hS).2 k hk

/-- Subset monotonicity of `PaperLib.Nat.setLcm`: if $S \subseteq T$ and $T$ has a positive common
multiple, then $\mathrm{lcm}(S) \mid \mathrm{lcm}(T)$. -/
theorem setLcm_dvd_of_subset {S T : Set ℕ} (hST : S ⊆ T)
    (hT : ∃ M > 0, ∀ x ∈ T, x ∣ M) : setLcm S ∣ setLcm T := by
  have hS : ∃ M > 0, ∀ x ∈ S, x ∣ M := by
    obtain ⟨M, hM, hMdvd⟩ := hT
    exact ⟨M, hM, fun x hx ↦ hMdvd x (hST hx)⟩
  exact setLcm_dvd hS fun x hx ↦ dvd_setLcm hT (hST hx)

/-- Upper bound on $v_p(\mathrm{lcm}(S))$: if $v_p(x) \le e$ for every $x \in S$ and $S$ admits a
positive common multiple, then $v_p(\mathrm{lcm}(S)) \le e$. -/
theorem padicValNat_setLcm_le {S : Set ℕ} {p e : ℕ} [hp : Fact p.Prime]
    (hS : ∃ M > 0, ∀ x ∈ S, x ∣ M) (h : ∀ x ∈ S, padicValNat p x ≤ e) :
    padicValNat p (setLcm S) ≤ e := by
  obtain ⟨M, hM, hMdvd⟩ := hS
  let k : ℕ := ordCompl[p] M * p ^ e
  have hcomp_ne : (ordCompl[p] M) ≠ 0 := (Nat.ordCompl_pos p hM.ne').ne'
  have hpow_ne : p ^ e ≠ 0 := pow_ne_zero e hp.out.ne_zero
  have hk0 : k ≠ 0 := mul_ne_zero hcomp_ne hpow_ne
  have hk_dvd : ∀ x ∈ S, x ∣ k := by
    intro x hx
    have hx0 : x ≠ 0 := fun hx0 ↦ by
      have h0M : 0 ∣ M := hx0 ▸ hMdvd x hx
      exact hM.ne' (zero_dvd_iff.mp h0M)
    rw [← Nat.factorization_le_iff_dvd hx0 hk0]
    intro q
    change x.factorization q ≤ (ordCompl[p] M * p ^ e).factorization q
    rw [Nat.factorization_mul hcomp_ne hpow_ne, add_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [Nat.factorization_pow_self hp.out, Nat.factorization_def x hp.out, ← padicValNat_def]
      exact (h x hx).trans (Nat.le_add_left _ _)
    · rw [Nat.factorization_ordCompl, Finsupp.erase_ne hqp]
      have hxM : x.factorization q ≤ M.factorization q :=
        (Nat.factorization_le_iff_dvd hx0 hM.ne').mpr (hMdvd x hx) q
      exact hxM.trans (Nat.le_add_right _ _)
  have hlk : setLcm S ∣ k := setLcm_dvd ⟨M, hM, hMdvd⟩ hk_dvd
  have hlpos : 0 < setLcm S := setLcm_pos_of_exists_pos_dvd ⟨M, hM, hMdvd⟩
  have hfac : (setLcm S).factorization p ≤ (ordCompl[p] M * p ^ e).factorization p :=
    (Nat.factorization_le_iff_dvd hlpos.ne' hk0).mpr hlk p
  rw [Nat.factorization_mul hcomp_ne hpow_ne, add_apply, Nat.factorization_ordCompl,
    Finsupp.erase_same, zero_add, Nat.factorization_pow_self hp.out,
    Nat.factorization_def _ hp.out, ← padicValNat_def] at hfac
  exact hfac

/-- Lower bound on $v_p(\mathrm{lcm}(S))$: for every $x \in S$, $v_p(x) \le v_p(\mathrm{lcm}(S))$.
-/
theorem le_padicValNat_setLcm {S : Set ℕ} {p x : ℕ} [hp : Fact p.Prime]
    (hS : ∃ M > 0, ∀ y ∈ S, y ∣ M) (hx : x ∈ S) :
    padicValNat p x ≤ padicValNat p (setLcm S) := by
  have hlpos : 0 < setLcm S := setLcm_pos_of_exists_pos_dvd hS
  have hdvd : x ∣ setLcm S := dvd_setLcm hS hx
  have hx0 : x ≠ 0 := fun h0 ↦ hlpos.ne' (zero_dvd_iff.mp (h0 ▸ hdvd))
  have hfac := (Nat.factorization_le_iff_dvd hx0 hlpos.ne').mpr hdvd p
  simpa only [Nat.factorization_def _ hp.out, ← padicValNat_def] using hfac

/-- Local-to-global identification of `PaperLib.Nat.setLcm S`: if $m > 0$ is a common multiple of
$S$ and for every prime $p$ there exists $x \in S$ with $v_p(m) \le v_p(x)$, then
$\mathrm{lcm}(S) = m$. -/
theorem setLcm_eq_of_padicValNat {S : Set ℕ} {m : ℕ} (hm : 0 < m)
    (hle : ∀ x ∈ S, x ∣ m)
    (hge : ∀ p, p.Prime → ∃ x ∈ S, padicValNat p m ≤ padicValNat p x) :
    setLcm S = m := by
  have hS : ∃ M > 0, ∀ x ∈ S, x ∣ M := ⟨m, hm, hle⟩
  have hlpos : 0 < setLcm S := setLcm_pos_of_exists_pos_dvd hS
  refine Nat.eq_of_factorization_eq hlpos.ne' hm.ne' fun p ↦ ?_
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    refine le_antisymm ?_ ?_
    · exact (Nat.factorization_le_iff_dvd hlpos.ne' hm.ne').mpr (setLcm_dvd hS hle) p
    · obtain ⟨x, hxS, hpx⟩ := hge p hp
      have hxl : padicValNat p x ≤ padicValNat p (setLcm S) := le_padicValNat_setLcm hS hxS
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, ← padicValNat_def,
        ← padicValNat_def]
      exact hpx.trans hxl
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### Non-vacuity and non-tautology witnesses -/

private theorem isSetGcd_pair_twelve_eighteen : IsSetGcd ({12, 18} : Set ℕ) 6 := by
  rw [isSetGcd_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> decide
  · intro c hc
    have h12 : c ∣ 12 := hc 12 (by simp)
    have h18 : c ∣ 18 := hc 18 (by simp)
    have hgcd : c ∣ Nat.gcd 12 18 := Nat.dvd_gcd h12 h18
    simpa [show Nat.gcd 12 18 = 6 by decide] using hgcd

private theorem not_isSetGcd_pair_twelve_eighteen_three : ¬ IsSetGcd ({12, 18} : Set ℕ) 3 := by
  intro h
  have h63 : (6 : ℕ) = 3 := isSetGcd_pair_twelve_eighteen.eq_of_isSetGcd h
  omega

private theorem isSetLcm_pair_twelve_eighteen : IsSetLcm ({12, 18} : Set ℕ) 36 := by
  rw [isSetLcm_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> decide
  · intro k hk
    have h12 : 12 ∣ k := hk 12 (by simp)
    have h18 : 18 ∣ k := hk 18 (by simp)
    have hlcm : Nat.lcm 12 18 ∣ k := Nat.lcm_dvd h12 h18
    simpa [show Nat.lcm 12 18 = 36 by decide] using hlcm

private theorem not_isSetLcm_pair_twelve_eighteen_seventy_two :
    ¬ IsSetLcm ({12, 18} : Set ℕ) 72 := by
  intro h
  have h36 : (36 : ℕ) = 72 := isSetLcm_pair_twelve_eighteen.eq_of_isSetLcm h
  omega

end PaperLib.Nat
