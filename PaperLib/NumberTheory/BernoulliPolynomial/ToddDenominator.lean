module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Binomial
public import PaperLib.Algebra.Group.ToddDenominator
public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.RingTheory.Binomial

/-!
# Generalized Binomials, von Staudt–Clausen Divisibility, and Multivariable Todd Denominators

This module extends `PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli` and Mathlib's
von Staudt–Clausen theorem with generalized integer binomials (`Ring.choose`), multi-index monomial
combinatorics in `Bernoulli`, exact prime-divisibility and squarefreeness of Bernoulli
denominators, and universal divisibility, stabilization, and exact evaluations of the multivariable
Todd denominators $d_{N, n}$.

## Main declarations

- `Ring.succ_mul_choose_succ`, `Ring.choose_neg_eq`, `Ring.choose_natCast_eq_zero_of_lt`,
  `Ring.choose_eq_prod_fin_div_factorial`, `Int.cast_ringChoose_eq_prod_div_factorial`,
  `Int.ringChoose_neg_three_two`, `Int.ringChoose_two_three`: algebraic and rational product
  identities for generalized binomial coefficients built on Mathlib's `Ring.choose` and
  `TauCeti.Ring.choose_intCast`.
- `Bernoulli.multiIndexOnes`, `Bernoulli.multiIndexDegree`, `Bernoulli.multiIndexPow`,
  `Bernoulli.apply_le_multiIndexDegree`, `Bernoulli.map_multiIndexPow`,
  `Bernoulli.multiIndexPow_nontrivial_witness`: multi-index all-ones vector, total degree, and
  coordinate monomials over commutative monoids, with `@[simp]` compatibility for
  `Bernoulli.multiIndexFactorial`, `Bernoulli.multiIndexBernoulli`, and
  `Bernoulli.multiIndexToddCoeff`.
- `Bernoulli.prime_dvd_den_bernoulli_two_mul_iff`, `Bernoulli.squarefree_den_bernoulli_two_mul`,
  `Bernoulli.den_bernoulli_two_mul_eq_prod_primes`, `Bernoulli.two_dvd_den_bernoulli_two_mul`,
  `Bernoulli.bernoulli_two_mul_ne_zero`, `Bernoulli.not_two_dvd_bernoulli_num`,
  `Bernoulli.not_two_dvd_multiIndexToddCoeff_num`: von Staudt–Clausen prime-divisibility
  characterization, squarefreeness of `(bernoulli (2 * k)).den`, and oddness of nonzero Bernoulli
  and multivariable Todd numerators.
- `Bernoulli.multiIndexToddDenom_dvd_of_le`, `Bernoulli.multiIndexToddDenom_dvd_toddDenominator`,
  `Bernoulli.multiIndexToddDenom_eq_toddDenominator`, `Bernoulli.multiIndexToddDenom_self`,
  `Bernoulli.pow_two_mul_multiIndexToddDenom_dvd_iff`,
  `Bernoulli.pow_two_mul_multiIndexToddDenom_dvd`,
  `Bernoulli.pow_two_mul_multiIndexToddDenom_dvd_of_lt_or_eq`,
  `Bernoulli.multiIndexToddDenom_dvd_iff_forall_den_eq_one`,
  `Bernoulli.multiIndexToddDenom_dvd_iff_forall_exists_intCast`: universal Todd-denominator
  divisibility $d_{N, n} \mid T_N$, stabilization $d_{N, n} = T_N$ ($N \le n$), sharp
  $2^k d_{N - k, n - k} \mid d_{N, n}$ characterization, exact low-dimensional evaluations
  (`Bernoulli.multiIndexToddDenom_two_two`, `Bernoulli.multiIndexToddDenom_four_four`,
  `Bernoulli.multiIndexToddDenom_six_six`, `Bernoulli.multiIndexToddDenom_eight_eight`,
  `Bernoulli.multiIndexToddDenom_ten_ten`, `Bernoulli.multiIndexToddDenom_twelve_three`,
  `Bernoulli.multiIndexToddDenom_twelve_three_factored`,
  `Bernoulli.multiIndexToddDenom_three_one`), and sharpness/non-vacuity witnesses
  (`Bernoulli.not_two_mul_multiIndexToddDenom_two_zero_dvd_three_one`,
  `Bernoulli.not_multiIndexToddDenom_two_two_dvd_six`, `Bernoulli.one_lt_multiIndexToddDenom`).
-/

@[expose] public section

namespace Ring

open Polynomial

section RingBinomial

variable {R : Type*} [Ring R] [BinomialRing R]

/-- Step-up recursion in the lower index for `Ring.choose`:
$(k + 1) \binom{r}{k + 1} = (r - k) \binom{r}{k}$. -/
theorem succ_mul_choose_succ (r : R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * choose r (k + 1) = (r - (k : R)) * choose r k := by
  have hdiv : HasUniqueDiv R := BinomialRing.toHasUniqueDiv (R := R)
  apply nsmul_right_injective k.factorial_ne_zero
  dsimp only
  rw [← nsmul_eq_mul (k + 1) _, smul_smul, show k.factorial * (k + 1) = (k + 1).factorial by
      rw [Nat.factorial_succ, mul_comm],
    ← descPochhammer_eq_factorial_smul_choose, descPochhammer_succ_right, smeval_mul, smeval_sub,
    smeval_X, smeval_natCast, pow_one, pow_zero, nsmul_one, descPochhammer_eq_factorial_smul_choose]
  have hcomm_r : ∀ j : ℕ, Commute ((descPochhammer ℤ j).smeval r) r := by
    intro j
    induction j with
    | zero => simp [Commute.one_left]
    | succ j ih =>
      rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast, pow_one,
        pow_zero, nsmul_one]
      exact ih.mul_left ((Commute.refl r).sub_left (Nat.cast_commute j r))
  have hcomm : Commute ((descPochhammer ℤ k).smeval r) (r - (k : R)) :=
    (hcomm_r k).sub_right (Nat.cast_commute k _).symm
  rw [descPochhammer_eq_factorial_smul_choose] at hcomm
  rw [← smul_mul_assoc, hcomm.eq, mul_smul_comm, ← smul_mul_assoc]

/-- Negation identity for `Ring.choose` over any binomial ring:
$\binom{-r}{k} = (-1)^k \binom{r + k - 1}{k}$. -/
theorem choose_neg_eq (r : R) (k : ℕ) :
    choose (-r) k = (-1 : R) ^ k * choose (r + (k : R) - 1) k := by
  rw [choose_neg r k, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

/-- Vanishing of `Ring.choose (n : R) k` when $n < k$ in $\mathbb{N}$. -/
theorem choose_natCast_eq_zero_of_lt {n k : ℕ} (h : n < k) : choose (n : R) k = 0 := by
  rw [choose_natCast, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

end RingBinomial

private lemma smeval_descPochhammer_eq_prod_fin {K : Type*} [Field K] (r : K) (k : ℕ) :
    (descPochhammer ℤ k).smeval r = ∏ i : Fin k, (r - (i : K)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, Fin.prod_univ_castSucc, smeval_sub, smeval_X,
      smeval_natCast, pow_one, pow_zero, nsmul_one]
    simp

/-- Rational falling-factorial product formula for `Ring.choose` over any characteristic-zero
field: $\binom{r}{k} = \frac{1}{k!} \prod_{i=0}^{k-1} (r - i)$. -/
theorem choose_eq_prod_fin_div_factorial {K : Type*} [Field K] [CharZero K] (r : K) (k : ℕ) :
    choose r k = (∏ i : Fin k, (r - (i : K))) / (k.factorial : K) := by
  rw [choose_eq_smul, smeval_descPochhammer_eq_prod_fin, smul_eq_mul, div_eq_inv_mul]

end Ring

namespace Int

/-- Casting `Ring.choose m k : ℤ` to $\mathbb{Q}$ agrees with the falling-factorial product
$\frac{1}{k!} \prod_{i=0}^{k-1} (m - i)$. -/
theorem cast_ringChoose_eq_prod_div_factorial (m : ℤ) (k : ℕ) :
    ((Ring.choose m k : ℤ) : ℚ) =
      (∏ i : Fin k, ((m - (i : ℤ) : ℤ) : ℚ)) / (k.factorial : ℚ) := by
  rw [← TauCeti.Ring.choose_intCast, Ring.choose_eq_prod_fin_div_factorial]
  push_cast
  rfl

/-- Concrete negative-argument evaluation witness: $\binom{-3}{2} = 6$. -/
theorem ringChoose_neg_three_two : Ring.choose (-3 : ℤ) 2 = 6 := by
  have h := TauCeti.Ring.choose_neg_natCast_sub_one (R := ℤ) 2 2
  norm_num at h
  exact h

/-- Concrete vanishing witness: $\binom{2}{3} = 0$. -/
theorem ringChoose_two_three : Ring.choose (2 : ℤ) 3 = 0 :=
  Ring.choose_natCast_eq_zero_of_lt (n := 2) (k := 3) (by decide)

end Int

namespace Bernoulli

section MultiIndexHelpers

/-- The all-ones multi-index $\mathbf{1}_n = (1, \dots, 1)$ on $\mathrm{Fin}\,n$. -/
def multiIndexOnes (n : ℕ) : Fin n → ℕ := fun _ ↦ 1

/-- Definitional unfolding of `Bernoulli.multiIndexOnes`. -/
theorem multiIndexOnes_def (n : ℕ) : multiIndexOnes n = fun _ ↦ 1 := rfl

/-- Coordinatewise evaluation of `Bernoulli.multiIndexOnes`. -/
@[simp, grind =] theorem multiIndexOnes_apply (n : ℕ) (i : Fin n) : multiIndexOnes n i = 1 := rfl

/-- Over `Fin 0`, `Bernoulli.multiIndexOnes 0` equals `0`. -/
@[simp] theorem multiIndexOnes_zero : multiIndexOnes 0 = 0 := Subsingleton.elim _ _

/-- Total degree $|\mathbf{m}| = \sum_i m_i$ of a multi-index $m$ on $\mathrm{Fin}\,n$. -/
def multiIndexDegree {n : ℕ} (m : Fin n → ℕ) : ℕ := ∑ i, m i

/-- Definitional unfolding of `Bernoulli.multiIndexDegree`. -/
theorem multiIndexDegree_def {n : ℕ} (m : Fin n → ℕ) : multiIndexDegree m = ∑ i, m i := rfl

/-- The zero multi-index has total degree $0$. -/
@[simp, grind =] theorem multiIndexDegree_zero (n : ℕ) :
    multiIndexDegree (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexDegree]

/-- The all-ones multi-index $\mathbf{1}_n$ has total degree $n$. -/
@[simp, grind =] theorem multiIndexDegree_ones (n : ℕ) :
    multiIndexDegree (multiIndexOnes n) = n := by
  simp [multiIndexDegree, multiIndexOnes]

/-- Additivity of `Bernoulli.multiIndexDegree`:
$|\mathbf{m} + \mathbf{r}| = |\mathbf{m}| + |\mathbf{r}|$. -/
@[simp, grind =] theorem multiIndexDegree_add {n : ℕ} (m r : Fin n → ℕ) :
    multiIndexDegree (m + r) = multiIndexDegree m + multiIndexDegree r := by
  simp [multiIndexDegree, Finset.sum_add_distrib]

/-- Total degree of a single-coordinate multi-index. -/
@[simp, grind =] theorem multiIndexDegree_single {n : ℕ} (i : Fin n) (k : ℕ) :
    multiIndexDegree (Pi.single i k : Fin n → ℕ) = k := by
  simp [multiIndexDegree]

/-- Total degree of `Fin.cons a m` is $a + |\mathbf{m}|$. -/
@[simp, grind =] theorem multiIndexDegree_cons {n : ℕ} (a : ℕ) (m : Fin n → ℕ) :
    multiIndexDegree (Fin.cons a m) = a + multiIndexDegree m := by
  simp [multiIndexDegree]

/-- Total degree of `Fin.append m r` is $|\mathbf{m}| + |\mathbf{r}|$. -/
@[simp, grind =] theorem multiIndexDegree_append {k l : ℕ} (m : Fin k → ℕ) (r : Fin l → ℕ) :
    multiIndexDegree (Fin.append m r) = multiIndexDegree m + multiIndexDegree r := by
  simp [multiIndexDegree, Fin.sum_univ_add]

/-- Each coordinate $m_i$ of a multi-index is bounded by its total degree $|\mathbf{m}|$. -/
theorem apply_le_multiIndexDegree {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    m i ≤ multiIndexDegree m :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- A multi-index has total degree $0$ if and only if it is the zero multi-index. -/
@[simp, grind =] theorem multiIndexDegree_eq_zero_iff {n : ℕ} {m : Fin n → ℕ} :
    multiIndexDegree m = 0 ↔ m = 0 := by
  simp [multiIndexDegree, funext_iff]

/-- Multi-index monomial $\mathbf{x}^{\mathbf{m}} = \prod_i x_i^{m_i}$ in any commutative monoid. -/
def multiIndexPow {R : Type*} [CommMonoid R] {n : ℕ} (x : Fin n → R) (m : Fin n → ℕ) : R :=
  ∏ i, x i ^ m i

/-- Definitional unfolding of `Bernoulli.multiIndexPow`. -/
theorem multiIndexPow_def {R : Type*} [CommMonoid R] {n : ℕ} (x : Fin n → R) (m : Fin n → ℕ) :
    multiIndexPow x m = ∏ i, x i ^ m i := rfl

/-- Raising to the zero multi-index yields $1$. -/
@[simp, grind =] theorem multiIndexPow_zero {R : Type*} [CommMonoid R] {n : ℕ}
    (x : Fin n → R) : multiIndexPow x 0 = 1 := by
  simp [multiIndexPow]

/-- Raising the constant-$1$ vector to any multi-index yields $1$. -/
@[simp, grind =] theorem multiIndexPow_one_left {R : Type*} [CommMonoid R] {n : ℕ}
    (m : Fin n → ℕ) : multiIndexPow (1 : Fin n → R) m = 1 := by
  simp [multiIndexPow]

/-- Raising to `Bernoulli.multiIndexOnes` yields the coordinate product $\prod_i x_i$. -/
@[simp, grind =] theorem multiIndexPow_ones {R : Type*} [CommMonoid R] {n : ℕ}
    (x : Fin n → R) : multiIndexPow x (multiIndexOnes n) = ∏ i, x i := by
  simp [multiIndexPow, multiIndexOnes]

/-- Exponent addition law for `Bernoulli.multiIndexPow`:
$\mathbf{x}^{\mathbf{m} + \mathbf{r}} = \mathbf{x}^{\mathbf{m}} \mathbf{x}^{\mathbf{r}}$. -/
@[simp, grind =] theorem multiIndexPow_add {R : Type*} [CommMonoid R] {n : ℕ}
    (x : Fin n → R) (m r : Fin n → ℕ) :
    multiIndexPow x (m + r) = multiIndexPow x m * multiIndexPow x r := by
  simp [multiIndexPow, pow_add, Finset.prod_mul_distrib]

/-- Coordinatewise multiplication law for `Bernoulli.multiIndexPow`:
$(\mathbf{x}\mathbf{y})^{\mathbf{m}} = \mathbf{x}^{\mathbf{m}} \mathbf{y}^{\mathbf{m}}$. -/
@[simp, grind =] theorem multiIndexPow_mul {R : Type*} [CommMonoid R] {n : ℕ}
    (x y : Fin n → R) (m : Fin n → ℕ) :
    multiIndexPow (x * y) m = multiIndexPow x m * multiIndexPow y m := by
  simp [multiIndexPow, mul_pow, Finset.prod_mul_distrib]

/-- Evaluating `Bernoulli.multiIndexPow` on a single-coordinate multi-index yields $x_i^k$. -/
@[simp, grind =] theorem multiIndexPow_single {R : Type*} [CommMonoid R] {n : ℕ}
    (x : Fin n → R) (i : Fin n) (k : ℕ) :
    multiIndexPow x (Pi.single i k) = x i ^ k := by
  rw [multiIndexPow_def, Finset.prod_eq_single i
    (fun j _ hj ↦ by simp [hj]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- Cons formula for `Bernoulli.multiIndexPow`. -/
@[simp, grind =] theorem multiIndexPow_cons {R : Type*} [CommMonoid R] {n : ℕ} (a : R)
    (x : Fin n → R) (k : ℕ) (m : Fin n → ℕ) :
    multiIndexPow (Fin.cons a x) (Fin.cons k m) = a ^ k * multiIndexPow x m := by
  simp [multiIndexPow, Fin.prod_univ_succ]

/-- Append formula for `Bernoulli.multiIndexPow`. -/
@[simp, grind =] theorem multiIndexPow_append {R : Type*} [CommMonoid R] {k l : ℕ}
    (x : Fin k → R) (y : Fin l → R) (m : Fin k → ℕ) (r : Fin l → ℕ) :
    multiIndexPow (Fin.append x y) (Fin.append m r) =
      multiIndexPow x m * multiIndexPow y r := by
  simp [multiIndexPow, Fin.prod_univ_add]

/-- Homomorphism naturality of `Bernoulli.multiIndexPow`. -/
theorem map_multiIndexPow {R S F : Type*} [CommMonoid R] [CommMonoid S] [FunLike F R S]
    [MonoidHomClass F R S] (f : F) {n : ℕ} (x : Fin n → R) (m : Fin n → ℕ) :
    f (multiIndexPow x m) = multiIndexPow (f ∘ x) m := by
  simp [multiIndexPow, map_prod, map_pow]

/-- Non-vacuity witness: in any commutative monoid, $(x, y)^{(2, 3)}$ distinguishes nonzero
products from $1$. -/
theorem multiIndexPow_nontrivial_witness {R : Type*} [CommMonoid R] {x y : R}
    (hxy : x ^ 2 * y ^ 3 ≠ 1) : multiIndexPow ![x, y] ![2, 3] ≠ 1 := by
  simpa [multiIndexPow, Fin.prod_univ_two] using hxy

/-- The all-ones multi-index factorial $\mathbf{1}_n!$ equals $1$. -/
@[simp, grind =] theorem multiIndexFactorial_ones (n : ℕ) :
    multiIndexFactorial (multiIndexOnes n) = 1 := by
  rw [multiIndexFactorial_def]
  simp

/-- The all-ones multi-index Bernoulli number $B_{\mathbf{1}_n}$ equals $(-1/2)^n$. -/
@[simp, grind =] theorem multiIndexBernoulli_ones (n : ℕ) :
    multiIndexBernoulli (multiIndexOnes n) = (-1 / 2 : ℚ) ^ n := by
  rw [multiIndexBernoulli_def]
  simp [neg_div, one_div]

/-- The all-ones multivariable Todd coefficient $\mathrm{td}(\mathbf{1}_n)$ equals $(-1/2)^n$. -/
@[simp, grind =] theorem multiIndexToddCoeff_ones (n : ℕ) :
    multiIndexToddCoeff (multiIndexOnes n) = (-1 / 2 : ℚ) ^ n := by
  rw [multiIndexToddCoeff_eq_div, multiIndexBernoulli_ones, multiIndexFactorial_ones]
  simp

/-- Cons decomposition of `Bernoulli.multiIndexToddCoeff`. -/
@[simp, grind =] theorem multiIndexToddCoeff_cons {n : ℕ} (a : ℕ) (r : Fin n → ℕ) :
    multiIndexToddCoeff (Fin.cons a r) =
      (bernoulli a / (a.factorial : ℚ)) * multiIndexToddCoeff r := by
  rw [multiIndexToddCoeff_def, multiIndexToddCoeff_def, Fin.prod_univ_succ]
  rfl

/-- Append decomposition of `Bernoulli.multiIndexToddCoeff`. -/
@[simp, grind =] theorem multiIndexToddCoeff_append {k l : ℕ} (r : Fin k → ℕ) (s : Fin l → ℕ) :
    multiIndexToddCoeff (Fin.append r s) = multiIndexToddCoeff r * multiIndexToddCoeff s := by
  rw [multiIndexToddCoeff_def, multiIndexToddCoeff_def, multiIndexToddCoeff_def, Fin.prod_univ_add]
  simp

end MultiIndexHelpers

section VonStaudtClausen

/-- Von Staudt–Clausen prime-divisibility equivalence: for every prime $p$ and every $k \ge 1$,
$p \mid \mathrm{den}(B_{2k}) \iff (p - 1) \mid 2k$. -/
theorem prime_dvd_den_bernoulli_two_mul_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ∣ (bernoulli (2 * k)).den ↔ p - 1 ∣ 2 * k := by
  refine ⟨fun hp_dvd ↦ ?_, fun hpk ↦ ?_⟩
  · by_contra hnot
    obtain ⟨z, hz⟩ := vonStaudt_clausen k
    let S := (Finset.range (2 * k + 2)).filter fun q ↦ q.Prime ∧ q - 1 ∣ 2 * k
    have hB : bernoulli (2 * k) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / q :=
      eq_sub_of_add_eq hz.symm
    have hden : (bernoulli (2 * k)).den ∣ ∏ q ∈ S, ((1 : ℚ) / q).den := by
      rw [hB, Rat.intCast_sub_den]
      exact Finset.Rat.den_sum_dvd_prod_den S fun q ↦ (1 : ℚ) / q
    have hp_prod : p ∣ ∏ q ∈ S, q := by
      refine (hp_dvd.trans hden).trans ?_
      refine dvd_of_eq (Finset.prod_congr rfl fun q hq ↦ ?_)
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2.1
      rw [one_div, Rat.inv_natCast_den_of_pos hqP.pos]
    obtain ⟨q, hqS, hqp⟩ := hp.prime.exists_mem_finset_dvd hp_prod
    obtain ⟨_, hqP, hqdvd⟩ := Finset.mem_filter.mp hqS
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).mp hqp] at hnot
    exact hnot hqdvd
  · have hfp : Fact p.Prime := ⟨hp⟩
    exact dvd_den_bernoulli hk hpk

/-- The denominator of every even Bernoulli number $B_{2k}$ is squarefree. -/
theorem squarefree_den_bernoulli_two_mul (k : ℕ) : Squarefree (bernoulli (2 * k)).den := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hsq ↦ ?_
    have hp_dvd : p ∣ (bernoulli (2 * k)).den := dvd_trans (dvd_mul_left p p) hsq
    have hpk : p - 1 ∣ 2 * k := (prime_dvd_den_bernoulli_two_mul_iff hp hk).mp hp_dvd
    have hfp : Fact p.Prime := ⟨hp⟩
    exact not_sq_dvd_den_bernoulli hk hpk (by rwa [sq])

/-- Exact von Staudt–Clausen denominator formula for $k \ge 1$:
$\mathrm{den}(B_{2k}) = \prod_{p \text{ prime},\, (p - 1) \mid 2k} p$. -/
theorem den_bernoulli_two_mul_eq_prod_primes {k : ℕ} (hk : 1 ≤ k) :
    (bernoulli (2 * k)).den =
      ∏ p ∈ (Finset.range (2 * k + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * k), p := by
  rw [← Nat.prod_primeFactors_of_squarefree (squarefree_den_bernoulli_two_mul k)]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, Rat.den_nz, not_false_eq_true, and_true,
    Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun ⟨_, hp, hpk⟩ ↦ ?_⟩
  · have hpk : p - 1 ∣ 2 * k := (prime_dvd_den_bernoulli_two_mul_iff hp hk).mp hd
    have hle : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hpk
    exact ⟨by omega, hp, hpk⟩
  · exact ⟨hp, (prime_dvd_den_bernoulli_two_mul_iff hp hk).mpr hpk⟩

/-- For every $k \ge 1$, $2 \mid \mathrm{den}(B_{2k})$. -/
theorem two_dvd_den_bernoulli_two_mul {k : ℕ} (hk : 1 ≤ k) : 2 ∣ (bernoulli (2 * k)).den :=
  (prime_dvd_den_bernoulli_two_mul_iff Nat.prime_two hk).mpr (one_dvd _)

/-- Every even-index Bernoulli number $B_{2k}$ is nonzero. -/
theorem bernoulli_two_mul_ne_zero (k : ℕ) : bernoulli (2 * k) ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · intro h0
    have h2 := two_dvd_den_bernoulli_two_mul hk
    rw [h0, Rat.den_zero] at h2
    omega

/-- The numerator of every nonzero Bernoulli number is odd. -/
theorem not_two_dvd_bernoulli_num {m : ℕ} (hm : bernoulli m ≠ 0) :
    ¬ (2 : ℤ) ∣ (bernoulli m).num := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [← two_mul] at hm ⊢
      have h2den := two_dvd_den_bernoulli_two_mul hk
      change ¬ ((2 : ℕ) : ℤ) ∣ (bernoulli (2 * k)).num
      rw [Int.natCast_dvd]
      exact fun h2num ↦ Nat.not_coprime_of_dvd_of_dvd one_lt_two h2num h2den
        (bernoulli (2 * k)).reduced
  · rcases Nat.eq_or_lt_of_le hodd.pos with rfl | hgt
    · norm_num
    · exact False.elim (hm (bernoulli_eq_zero_of_odd hodd hgt))

/-- The numerator of every nonzero multivariable Todd coefficient $\mathrm{td}(\mathbf{r})$ is
odd. -/
theorem not_two_dvd_multiIndexToddCoeff_num {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : multiIndexToddCoeff r ≠ 0) : ¬ (2 : ℤ) ∣ (multiIndexToddCoeff r).num := by
  have hB : ∀ i : ι, bernoulli (r i) ≠ 0 := by
    intro i hi
    apply hr
    rw [multiIndexToddCoeff_eq_div, multiIndexBernoulli_def,
      Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_div]
  let A : ℤ := ∏ i, (bernoulli (r i)).num
  let D : ℕ := (∏ i, (bernoulli (r i)).den) * multiIndexFactorial r
  have hDpos : 0 < D :=
    mul_pos (Finset.prod_pos fun i _ ↦ (bernoulli (r i)).den_pos) (multiIndexFactorial_pos r)
  have hq : multiIndexToddCoeff r = Rat.divInt A D := by
    rw [multiIndexToddCoeff_eq_div, multiIndexBernoulli_def, Rat.divInt_eq_div]
    have hnum_prod : ∏ i, bernoulli (r i) =
        ((∏ i, (bernoulli (r i)).num : ℤ) : ℚ) / ((∏ i, (bernoulli (r i)).den : ℕ) : ℚ) := by
      simp only [Int.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (Rat.num_div_den (bernoulli (r i))).symm
    rw [hnum_prod, div_div, ← Nat.cast_mul]
    simp [A, D]
  have hdvdA : (multiIndexToddCoeff r).num ∣ A := by
    rw [hq]
    exact Rat.num_dvd A (Int.natCast_ne_zero.mpr hDpos.ne')
  intro h2
  have h2A : (2 : ℤ) ∣ ∏ i, (bernoulli (r i)).num := h2.trans hdvdA
  obtain ⟨i, _, hi⟩ := Int.prime_two.exists_mem_finset_dvd h2A
  exact not_two_dvd_bernoulli_num (hB i) hi

end VonStaudtClausen

section ToddDenomDivisibility

private def padConst {m n : ℕ} (h : m ≤ n) (c : ℕ) (r : Fin m → ℕ) : Fin n → ℕ :=
  (Fin.append r fun _ : Fin (n - m) ↦ c) ∘ finCongr (Nat.add_sub_of_le h).symm

private lemma sum_padConst {m n : ℕ} (h : m ≤ n) (c : ℕ) (r : Fin m → ℕ) :
    ∑ j : Fin n, padConst h c r j = (∑ i : Fin m, r i) + (n - m) * c := by
  have heq : ∑ j : Fin n, padConst h c r j =
      ∑ j : Fin (m + (n - m)), Fin.append r (fun _ : Fin (n - m) ↦ c) j :=
    Fintype.sum_equiv (finCongr (Nat.add_sub_of_le h).symm) _ _ fun _ ↦ rfl
  rw [heq, Fin.sum_univ_add]
  simp

private lemma multiIndexToddCoeff_padConst {m n : ℕ} (h : m ≤ n) (c : ℕ) (r : Fin m → ℕ) :
    multiIndexToddCoeff (padConst h c r) =
      multiIndexToddCoeff r * (bernoulli c / (c.factorial : ℚ)) ^ (n - m) := by
  have heq : multiIndexToddCoeff (padConst h c r) =
      multiIndexToddCoeff (Fin.append r fun _ : Fin (n - m) ↦ c) := by
    rw [multiIndexToddCoeff_def, multiIndexToddCoeff_def]
    exact Fintype.prod_equiv (finCongr (Nat.add_sub_of_le h).symm) _ _ fun _ ↦ rfl
  rw [heq, multiIndexToddCoeff_append]
  congr 1
  rw [multiIndexToddCoeff_def]
  simp [div_pow]

private lemma padicValRat_prod {ι : Type*} (s : Finset ι) {p : ℕ} [Fact p.Prime]
    (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hprod : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul (hf a (Finset.mem_insert_self a s)) hprod,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma multiplicity_den_le_neg_padicValRat {p : ℕ} (hp : p.Prime) {q : ℚ} :
    (multiplicity p q.den : ℤ) ≤ max (-padicValRat p q) 0 := by
  rcases Rat.num_or_den_zero_padicVal q hp with hnum | hden
  · rw [padicValRat_def, hnum, Nat.cast_zero, zero_sub, neg_neg]
    exact le_max_left _ _
  · rw [hden, Nat.cast_zero]
    exact le_max_right _ _

private lemma pow_dvd_den_of_le_neg_padicValRat {p t : ℕ} (hp : p.Prime) {q : ℚ}
    (ht : (t : ℤ) ≤ -padicValRat p q) : p ^ t ∣ q.den := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · have hmult_nz : multiplicity p q.den ≠ 0 := by
      intro h0
      have hnonneg : (0 : ℤ) ≤ padicValRat p q := by
        rw [padicValRat_def, h0, Nat.cast_zero, sub_zero]
        exact Int.natCast_nonneg _
      omega
    have hnum0 : padicValInt p q.num = 0 :=
      (Rat.num_or_den_zero_padicVal q hp).resolve_right hmult_nz
    have hle : t ≤ multiplicity p q.den := by
      rw [padicValRat_def, hnum0, Nat.cast_zero, zero_sub, neg_neg] at ht
      exact Int.ofNat_le.mp ht
    exact (let hfp : Fact p.Prime := ⟨hp⟩; (multiplicity_dvd_iff_le q.den_nz).mpr hle)

private lemma padicValRat_neg_one_div_two {p : ℕ} (hp : p.Prime) :
    padicValRat p (-1 / 2 : ℚ) = if p = 2 then -1 else 0 := by
  have hfp : Fact p.Prime := ⟨hp⟩
  rw [show (-1 / 2 : ℚ) = -(2 : ℚ)⁻¹ by norm_num, padicValRat.neg, padicValRat.inv,
    show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
  split_ifs with hp2
  · subst hp2; simp
  · have hnd : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    simp [multiplicity_eq_zero_of_not_dvd hnd]

private lemma neg_padicValRat_bernoulli_div_factorial_le {p m : ℕ} (hp : p.Prime)
    (hm : bernoulli m ≠ 0) :
    -padicValRat p (bernoulli m / (m.factorial : ℚ)) ≤ ((m / (p - 1) : ℕ) : ℤ) := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [padicValRat.div hm hm_ne, padicValRat.of_nat]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne m 1 with rfl | hm1
  · have hnd1 : ¬ p ∣ 1 := Nat.not_dvd_of_pos_of_lt Nat.one_pos hp.one_lt
    rw [bernoulli_one, Nat.factorial_one, multiplicity_eq_zero_of_not_dvd hnd1, Nat.cast_zero,
      sub_zero, show (-2⁻¹ : ℚ) = -1 / 2 by norm_num, padicValRat_neg_one_div_two hp]
    split_ifs with hp2
    · subst hp2; norm_num
    · positivity
  · obtain ⟨k, rfl⟩ | hodd := Nat.even_or_odd m
    · rw [← two_mul] at hm hm0 hm1 ⊢
      have hk : 1 ≤ k := by omega
      have hfac : (p - 1) * multiplicity p (2 * k).factorial = 2 * k - (p.digits (2 * k)).sum :=
        hp.sub_one_mul_multiplicity_factorial
      have hsum_pos : 0 < (p.digits (2 * k)).sum := by
        have hne : p.digits (2 * k) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
        exact List.sum_pos_iff_exists_pos_nat.mpr
          ⟨_, List.getLast_mem hne, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hm0)⟩
      by_cases hpk : p - 1 ∣ 2 * k
      · have hdig : p - 1 ≤ (p.digits (2 * k)).sum := by
          by_cases hp2 : p = 2
          · subst hp2; omega
          · have hgt2 : 2 < p := by have := hp.two_le; omega
            have hmod : p % (p - 1) = 1 := by
              have h1 : (p - 1 + 1) % (p - 1) = 1 % (p - 1) := Nat.add_mod_left (p - 1) 1
              rw [Nat.sub_add_cancel (by omega)] at h1
              exact h1.trans (Nat.mod_eq_of_lt (by omega))
            have hcongr : (2 * k) % (p - 1) = (p.digits (2 * k)).sum % (p - 1) :=
              Nat.modEq_digits_sum (p - 1) p hmod (2 * k)
            have hdvd_sum : p - 1 ∣ (p.digits (2 * k)).sum :=
              Nat.dvd_iff_mod_eq_zero.mpr (hcongr.symm.trans (Nat.mod_eq_zero_of_dvd hpk))
            exact Nat.le_of_dvd hsum_pos hdvd_sum
        have hmul_le : (1 + multiplicity p (2 * k).factorial) * (p - 1) ≤ 2 * k := by
          rw [mul_comm, mul_add, mul_one, hfac]
          have hle := Nat.digit_sum_le p (2 * k)
          omega
        have hdiv : 1 + multiplicity p (2 * k).factorial ≤ 2 * k / (p - 1) :=
          (Nat.le_div_iff_mul_le (by have := hp.two_le; omega)).mpr hmul_le
        rw [padicValRat_bernoulli hk hpk]
        omega
      · have hnd_den : ¬ p ∣ (bernoulli (2 * k)).den :=
          mt (prime_dvd_den_bernoulli_two_mul_iff hp hk).mp hpk
        have hval_nonneg : 0 ≤ padicValRat p (bernoulli (2 * k)) := by
          rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hnd_den, Nat.cast_zero, sub_zero]
          exact Int.natCast_nonneg _
        have hdiv : multiplicity p (2 * k).factorial ≤ 2 * k / (p - 1) :=
          (Nat.le_div_iff_mul_le (by have := hp.two_le; omega)).mpr (by rw [mul_comm, hfac]; omega)
        omega
    · exact False.elim (hm (bernoulli_eq_zero_of_odd hodd (by omega)))

private lemma todd_coeff_pow_two_mul_dvd {N n k : ℕ} (hkN : k ≤ N) (hkn : k ≤ n)
    {r : Fin (n - k) → ℕ} (hr_sum : ∑ i, r i = N - k) (hr_ne : multiIndexToddCoeff r ≠ 0) :
    2 ^ k * (multiIndexToddCoeff r).den ∣ multiIndexToddDenom N n := by
  let r' := padConst (Nat.sub_le n k) 1 r
  have hr'_sum : ∑ j, r' j = N := by
    rw [sum_padConst, hr_sum, Nat.sub_sub_self hkn, mul_one, Nat.sub_add_cancel hkN]
  have hr'_coeff : multiIndexToddCoeff r' = multiIndexToddCoeff r * (-1 / 2 : ℚ) ^ k := by
    rw [multiIndexToddCoeff_padConst, Nat.sub_sub_self hkn, bernoulli_one, Nat.factorial_one,
      Nat.cast_one, div_one, show (-2⁻¹ : ℚ) = -1 / 2 by norm_num]
  let q := multiIndexToddCoeff r
  have hodd : ¬ (2 : ℤ) ∣ q.num := not_two_dvd_multiIndexToddCoeff_num hr_ne
  have hcop : Nat.Coprime ((-1 : ℤ) ^ k * q.num).natAbs (q.den * 2 ^ k) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    refine q.reduced.mul_right (Nat.Coprime.pow_right k ?_)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
      hodd ((Int.natCast_dvd (m := 2) (n := q.num)).mpr h2)).symm
  have hden_eq : (multiIndexToddCoeff r').den = 2 ^ k * q.den := by
    rw [hr'_coeff]
    have hfrac : q * (-1 / 2 : ℚ) ^ k =
        (((-1 : ℤ) ^ k * q.num : ℤ) : ℚ) / (((q.den * 2 ^ k : ℕ) : ℤ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q]
      rw [show (-1 / 2 : ℚ) = ((-1 : ℤ) : ℚ) / (2 : ℚ) by norm_num, div_pow]
      push_cast
      ring
    rw [hfrac, mul_comm (2 ^ k) q.den, ← Int.natCast_inj]
    exact Rat.den_div_eq_of_coprime (by positivity) hcop
  exact hden_eq ▸ den_multiIndexToddCoeff_dvd_multiIndexToddDenom hr'_sum

private lemma pow_two_dvd_todd_of_even_tail {N n m t : ℕ} (hm : 1 ≤ m)
    (hsum : 2 * m + t = N) (hlen : t + 1 ≤ n) :
    2 ^ (2 + t) ∣ multiIndexToddDenom N n := by
  have hfp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let r0 : Fin (t + 1) → ℕ := Fin.cons (2 * m) (fun _ : Fin t ↦ 1)
  let r : Fin n → ℕ := padConst hlen 0 r0
  have hr_sum : ∑ i, r i = N := by
    rw [sum_padConst, mul_zero, add_zero]
    simp [r0, hsum]
  have hBM_ne : bernoulli (2 * m) ≠ 0 := bernoulli_two_mul_ne_zero m
  have hMfac_ne : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcoeff : multiIndexToddCoeff r =
      (bernoulli (2 * m) / ((2 * m).factorial : ℚ)) * (-1 / 2 : ℚ) ^ t := by
    rw [multiIndexToddCoeff_padConst, bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_pow, mul_one]
    change multiIndexToddCoeff (Fin.cons (2 * m) (fun _ : Fin t ↦ 1)) = _
    rw [multiIndexToddCoeff_cons]
    congr 1
    rw [multiIndexToddCoeff_def]
    simp [bernoulli_one, neg_div, one_div]
  have hval : ((2 + t : ℕ) : ℤ) ≤ -padicValRat 2 (multiIndexToddCoeff r) := by
    rw [hcoeff, padicValRat.mul (div_ne_zero hBM_ne hMfac_ne) (pow_ne_zero _ (by norm_num)),
      padicValRat.div hBM_ne hMfac_ne, padicValRat_bernoulli hm (one_dvd _), padicValRat.of_nat,
      padicValRat.pow, padicValRat_neg_one_div_two Nat.prime_two]
    have h2dvdM : 2 ∣ (2 * m).factorial := Nat.dvd_factorial (by decide) (by omega)
    have h1le : 1 ≤ multiplicity 2 (2 * m).factorial :=
      one_le_multiplicity_of_dvd (Nat.factorial_ne_zero _) h2dvdM
    simp only [↓reduceIte]
    omega
  exact (pow_dvd_den_of_le_neg_padicValRat Nat.prime_two hval).trans
    (den_multiIndexToddCoeff_dvd_multiIndexToddDenom hr_sum)

private lemma pow_two_dvd_multiIndexToddDenom_diag {N n : ℕ} (hn : 2 ≤ n) (hNn : n ≤ N) :
    2 ^ n ∣ multiIndexToddDenom N n := by
  by_cases hN_eq : N = n
  · subst hN_eq
    have hval : (multiIndexToddCoeff (multiIndexOnes N)).den = 2 ^ N := by
      rw [multiIndexToddCoeff_ones, show (-1 / 2 : ℚ) ^ N = (((-1 : ℤ) ^ N : ℤ) : ℚ) /
        (((2 ^ N : ℕ) : ℤ) : ℚ) by rw [div_pow]; push_cast; ring, ← Int.natCast_inj]
      exact Rat.den_div_eq_of_coprime (by positivity) (by simp)
    exact hval ▸ den_multiIndexToddCoeff_dvd_multiIndexToddDenom (multiIndexDegree_ones N)
  · rcases Nat.even_or_odd (N - (n - 1)) with ⟨m, hm⟩ | hodd
    · have hm1 : 1 ≤ m := by omega
      have hsum : 2 * m + (n - 1) = N := by omega
      have hlen : (n - 1) + 1 ≤ n := by omega
      have hd := pow_two_dvd_todd_of_even_tail (N := N) (n := n) (m := m) (t := n - 1)
        hm1 hsum hlen
      exact (Nat.pow_dvd_pow 2 (by omega : n ≤ 2 + (n - 1))).trans hd
    · rcases hodd with ⟨k, hk⟩
      have hm1 : 1 ≤ k + 1 := by omega
      have hsum : 2 * (k + 1) + (n - 2) = N := by omega
      have hlen : (n - 2) + 1 ≤ n := by omega
      have hd := pow_two_dvd_todd_of_even_tail (N := N) (n := n) (m := k + 1) (t := n - 2)
        hm1 hsum hlen
      rwa [show 2 + (n - 2) = n by omega] at hd

/-- Dimension monotonicity for universal multivariable Todd denominators: if $m \le n$, then
$d_{N, m} \mid d_{N, n}$. -/
theorem multiIndexToddDenom_dvd_of_le {N m n : ℕ} (h : m ≤ n) :
    multiIndexToddDenom N m ∣ multiIndexToddDenom N n := by
  rw [multiIndexToddDenom_def, Finset.lcm_dvd_iff]
  intro r hr
  rw [Finset.Nat.mem_antidiagonalTuple] at hr
  have hsum : ∑ i, padConst h 0 r i = N := by rw [sum_padConst, hr, mul_zero, add_zero]
  have hcoeff : multiIndexToddCoeff (padConst h 0 r) = multiIndexToddCoeff r := by
    rw [multiIndexToddCoeff_padConst, bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_pow, mul_one]
  exact hcoeff ▸ den_multiIndexToddCoeff_dvd_multiIndexToddDenom hsum

private lemma pow_two_dvd_multiIndexToddDenom {N n k : ℕ} (hkN : k ≤ N) (hkn : k ≤ n)
    (hvalid : ¬ (n = 1 ∧ k = 1 ∧ Odd N ∧ 3 ≤ N)) :
    2 ^ k ∣ multiIndexToddDenom N n := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  by_cases hn1 : n = 1
  · subst hn1
    have hk1 : k = 1 := by omega
    subst hk1
    rcases Nat.even_or_odd N with ⟨m, hm⟩ | hodd
    · have hm1 : 1 ≤ m := by omega
      have hN_eq : N = 2 * m := by omega
      have hB_ne : bernoulli N ≠ 0 := hN_eq ▸ bernoulli_two_mul_ne_zero m
      have hfac_ne : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      let r : Fin 1 → ℕ := fun _ ↦ N
      have hr_sum : ∑ i, r i = N := by simp [r]
      have hcoeff : multiIndexToddCoeff r = bernoulli N / (N.factorial : ℚ) := by
        rw [multiIndexToddCoeff_def, Fin.prod_univ_one]
      have hfp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hval : (1 : ℤ) ≤ -padicValRat 2 (multiIndexToddCoeff r) := by
        rw [hcoeff, padicValRat.div hB_ne hfac_ne, hN_eq,
          padicValRat_bernoulli hm1 (one_dvd _), padicValRat.of_nat]
        omega
      simpa using (pow_dvd_den_of_le_neg_padicValRat Nat.prime_two hval).trans
        (den_multiIndexToddCoeff_dvd_multiIndexToddDenom hr_sum)
    · have hNlt3 : ¬ 3 ≤ N := fun h3 ↦ hvalid ⟨rfl, rfl, hodd, h3⟩
      rcases hodd with ⟨m, hm⟩
      have hN1 : N = 1 := by omega
      subst hN1
      simp
  · by_cases hN1 : N = 1
    · subst hN1
      have hk1 : k = 1 := by omega
      subst hk1
      simpa using multiIndexToddDenom_two_one_aux (n := n) (by omega)
    · let m := min N n
      have hm2 : 2 ≤ m := by omega
      have hdvd_diag := pow_two_dvd_multiIndexToddDenom_diag hm2 (Nat.min_le_left N n)
      exact ((Nat.pow_dvd_pow 2 (by omega : k ≤ m)).trans hdvd_diag).trans
        (multiIndexToddDenom_dvd_of_le (Nat.min_le_right N n))
where
  multiIndexToddDenom_two_one_aux {n : ℕ} (hn : 1 ≤ n) :
      multiIndexToddDenom 1 1 ∣ multiIndexToddDenom 1 n :=
    multiIndexToddDenom_dvd_of_le hn

/-- Universal upper bound: for all $N, n \in \mathbb{N}$, the multivariable Todd denominator
$d_{N, n}$ divides $T_N = \prod_{p \le N + 1} p^{\lfloor N/(p-1) \rfloor}$. -/
theorem multiIndexToddDenom_dvd_toddDenominator (N n : ℕ) :
    multiIndexToddDenom N n ∣ Nat.toddDenominator N := by
  rw [← Nat.factorization_prime_le_iff_dvd (multiIndexToddDenom_pos N n).ne'
    (Nat.toddDenominator_ne_zero N)]
  intro p hp
  have hfp : Fact p.Prime := ⟨hp⟩
  rw [multiIndexToddDenom_def, Finset.factorization_lcm
    (fun r _ ↦ (multiIndexToddCoeff r).den_nz), Finset.sup_le_iff]
  intro r hr
  rw [Finset.Nat.mem_antidiagonalTuple] at hr
  by_cases hr0 : multiIndexToddCoeff r = 0
  · simp [hr0]
  · have hB : ∀ i : Fin n, bernoulli (r i) ≠ 0 := fun i hi ↦ hr0 (by
      rw [multiIndexToddCoeff_eq_div, multiIndexBernoulli_def,
        Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_div])
    have hcoeff_val : -padicValRat p (multiIndexToddCoeff r) ≤ ((N / (p - 1) : ℕ) : ℤ) := by
      rw [multiIndexToddCoeff_def, padicValRat_prod Finset.univ _
        (fun i _ ↦ div_ne_zero (hB i) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
        ← Finset.sum_neg_distrib]
      have hterm : ∀ i : Fin n,
          -padicValRat p (bernoulli (r i) / ((r i).factorial : ℚ)) ≤
            ((r i / (p - 1) : ℕ) : ℤ) :=
        fun i ↦ neg_padicValRat_bernoulli_div_factorial_le hp (hB i)
      have hsum_le : ∑ i : Fin n, -padicValRat p (bernoulli (r i) / ((r i).factorial : ℚ)) ≤
          ((∑ i : Fin n, r i / (p - 1) : ℕ) : ℤ) := by
        simpa [Int.cast_sum] using Finset.sum_le_sum fun i _ ↦ hterm i
      have hnat_le : ∑ i : Fin n, r i / (p - 1) ≤ N / (p - 1) := by
        refine (Nat.le_div_iff_mul_le (by have := hp.two_le; omega)).mpr ?_
        rw [Finset.sum_mul, ← hr]
        exact Finset.sum_le_sum fun i _ ↦ by
          simpa [mul_comm] using Nat.mul_div_le (r i) (p - 1)
      exact hsum_le.trans (Int.ofNat_le.mpr hnat_le)
    have hfac_le : ((multiIndexToddCoeff r).den).factorization p ≤ N / (p - 1) := by
      rw [Nat.factorization_def _ hp]
      have hle := multiplicity_den_le_neg_padicValRat hp (q := multiIndexToddCoeff r)
      have hle' : (multiplicity p (multiIndexToddCoeff r).den : ℤ) ≤ ((N / (p - 1) : ℕ) : ℤ) :=
        hle.trans (max_le hcoeff_val (Int.natCast_nonneg _))
      exact Int.ofNat_le.mp hle'
    by_cases hp_le : p ≤ N + 1
    · have hmem : p ∈ (Finset.range (N + 2)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
      have hdvd_T : p ^ (N / (p - 1)) ∣ Nat.toddDenominator N := by
        rw [Nat.toddDenominator_def]
        exact Finset.dvd_prod_of_mem (fun q ↦ q ^ (N / (q - 1))) hmem
      have hT_le : N / (p - 1) ≤ (Nat.toddDenominator N).factorization p :=
        (hp.pow_dvd_iff_le_factorization (Nat.toddDenominator_ne_zero N)).mp hdvd_T
      exact hfac_le.trans hT_le
    · have hdiv0 : N / (p - 1) = 0 := Nat.div_eq_of_lt (by omega)
      omega

/-- Dimension stabilization: whenever $N \le n$, the universal multivariable Todd denominator
$d_{N, n}$ equals the universal Todd denominator $T_N$. -/
theorem multiIndexToddDenom_eq_toddDenominator {N n : ℕ} (hNn : N ≤ n) :
    multiIndexToddDenom N n = Nat.toddDenominator N := by
  refine Nat.dvd_antisymm (multiIndexToddDenom_dvd_toddDenominator N n) ?_
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.toddDenominator_ne_zero N)
    (multiIndexToddDenom_pos N n).ne']
  intro p hp
  have hfp : Fact p.Prime := ⟨hp⟩
  by_cases hp_le : p ≤ N + 1
  · have hT_fac : (Nat.toddDenominator N).factorization p = N / (p - 1) := by
      rw [Nat.toddDenominator_def, Nat.factorization_prod_apply (fun q hq ↦
        pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero)]
      have hmem : p ∈ (Finset.range (N + 2)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
      rw [Finset.sum_eq_single p]
      · simp [hp]
      · intro q hq hqp
        have hqP : q.Prime := (Finset.mem_filter.mp hq).2
        simp [hqP.factorization, Ne.symm hqp]
      · intro hnot; exact absurd hmem hnot
    let q := N / (p - 1)
    let rem := N % (p - 1)
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have hqrem : q + rem ≤ n := by
      have hdiv_mod : (p - 1) * q + rem = N := Nat.div_add_mod N (p - 1)
      have hle_mul : q ≤ (p - 1) * q := Nat.le_mul_of_pos_left q hp1
      omega
    let idx0 : Fin (q + rem) → ℕ := Fin.append (fun _ : Fin q ↦ p - 1) (fun _ : Fin rem ↦ 1)
    let idx : Fin n → ℕ := padConst hqrem 0 idx0
    have hidx_sum : ∑ i, idx i = N := by
      rw [sum_padConst, mul_zero, add_zero]
      simp [idx0, Fin.sum_univ_add, q, rem, Nat.div_add_mod' N (p - 1)]
    have hB_p1 : bernoulli (p - 1) ≠ 0 := by
      by_cases hp2 : p = 2
      · subst hp2; norm_num
      · obtain ⟨m, hm⟩ := Nat.Prime.odd_of_ne_two hp hp2
        have hp1_eq : p - 1 = 2 * m := by omega
        exact hp1_eq ▸ bernoulli_two_mul_ne_zero m
    have hcoeff : multiIndexToddCoeff idx =
        (bernoulli (p - 1) / ((p - 1).factorial : ℚ)) ^ q * (-1 / 2 : ℚ) ^ rem := by
      rw [multiIndexToddCoeff_padConst, bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_pow, mul_one]
      change multiIndexToddCoeff (Fin.append (fun _ : Fin q ↦ p - 1) (fun _ : Fin rem ↦ 1)) = _
      rw [multiIndexToddCoeff_append, multiIndexToddCoeff_def, multiIndexToddCoeff_def]
      simp [Finset.prod_const, bernoulli_one, neg_div, one_div, div_pow]
    have hval_p1 : padicValRat p (bernoulli (p - 1) / ((p - 1).factorial : ℚ)) = -1 := by
      rw [padicValRat.div hB_p1 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
        padicValRat.of_nat]
      have hnd_fac : ¬ p ∣ (p - 1).factorial :=
        mt (Nat.Prime.dvd_factorial hp).mp (by omega)
      rw [multiplicity_eq_zero_of_not_dvd hnd_fac, Nat.cast_zero, sub_zero]
      by_cases hp2 : p = 2
      · subst hp2
        simpa [bernoulli_one, neg_div, one_div] using padicValRat_neg_one_div_two Nat.prime_two
      · have hm_ex : ∃ m, 1 ≤ m ∧ p - 1 = 2 * m := by
          obtain ⟨m, hm⟩ := Nat.Prime.odd_of_ne_two hp hp2
          exact ⟨m, by have := hp.two_le; omega, by omega⟩
        rcases hm_ex with ⟨m, hm1, hm_eq⟩
        rw [hm_eq, padicValRat_bernoulli hm1 (hm_eq ▸ dvd_rfl)]
    have hval_rem : rem * padicValRat p (-1 / 2 : ℚ) = 0 := by
      rw [padicValRat_neg_one_div_two hp]
      split_ifs with hp2
      · subst hp2
        have hrem0 : rem = 0 := Nat.mod_one N
        simp [hrem0]
      · simp
    have hidx_val : (q : ℤ) ≤ -padicValRat p (multiIndexToddCoeff idx) := by
      rw [hcoeff, padicValRat.mul
        (pow_ne_zero _ (div_ne_zero hB_p1 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
        (pow_ne_zero _ (by norm_num)), padicValRat.pow, padicValRat.pow, hval_p1, hval_rem]
      omega
    have hdvd_d : p ^ q ∣ multiIndexToddDenom N n :=
      (pow_dvd_den_of_le_neg_padicValRat hp hidx_val).trans
        (den_multiIndexToddCoeff_dvd_multiIndexToddDenom hidx_sum)
    rw [hT_fac]
    exact (hp.pow_dvd_iff_le_factorization (multiIndexToddDenom_pos N n).ne').mp hdvd_d
  · have hnd_T : ¬ p ∣ Nat.toddDenominator N := fun hd ↦ by
      have := Nat.le_add_one_of_prime_dvd_toddDenominator hp hd
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnd_T]
    exact Nat.zero_le _

/-- Diagonal stabilization: $d_{n, n} = T_n$ for every $n \in \mathbb{N}$. -/
theorem multiIndexToddDenom_self (n : ℕ) : multiIndexToddDenom n n = Nat.toddDenominator n :=
  multiIndexToddDenom_eq_toddDenominator le_rfl

/-- Sharp $2^k$ divisibility characterization for $k \le N$ and $k \le n$:
$2^k d_{N - k, n - k} \mid d_{N, n}$ holds unless $n = 1$, $k = 1$, and $N \ge 3$ is odd. -/
theorem pow_two_mul_multiIndexToddDenom_dvd_iff {N n k : ℕ} (hkN : k ≤ N) (hkn : k ≤ n) :
    2 ^ k * multiIndexToddDenom (N - k) (n - k) ∣ multiIndexToddDenom N n ↔
      ¬ (n = 1 ∧ k = 1 ∧ Odd N ∧ 3 ≤ N) := by
  refine ⟨fun hdvd ⟨hn1, hk1, hodd, hN3⟩ ↦ ?_, fun hvalid ↦ ?_⟩
  · subst hn1; subst hk1
    have h2 : 2 ∣ multiIndexToddDenom N 1 :=
      dvd_trans ⟨multiIndexToddDenom (N - 1) 0, by simp⟩ hdvd
    have h1 : multiIndexToddDenom N 1 = 1 := by
      rw [multiIndexToddDenom_def]
      refine Nat.dvd_antisymm (Finset.lcm_dvd fun r hr ↦ ?_) (one_dvd _)
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_one] at hr
      have hrN : r = fun _ ↦ N := funext fun i ↦ by fin_cases i; exact hr
      rw [hrN, multiIndexToddCoeff_def, Fin.prod_univ_one,
        bernoulli_eq_zero_of_odd hodd (by omega), zero_div, Rat.den_zero]
    omega
  · have hposL : 2 ^ k * multiIndexToddDenom (N - k) (n - k) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by decide)) (multiIndexToddDenom_pos _ _).ne'
    rw [← Nat.factorization_prime_le_iff_dvd hposL (multiIndexToddDenom_pos N n).ne']
    intro p hp
    have h2k : 2 ^ k ∣ multiIndexToddDenom N n := pow_two_dvd_multiIndexToddDenom hkN hkn hvalid
    have h2k_fac : (2 ^ k).factorization p ≤ (multiIndexToddDenom N n).factorization p :=
      (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide))
        (multiIndexToddDenom_pos N n).ne').mpr h2k p
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (multiIndexToddDenom_pos _ _).ne',
      FunLike.coe_add, Pi.add_apply]
    set e := (multiIndexToddDenom (N - k) (n - k)).factorization p
    rcases Nat.eq_zero_or_pos e with he0 | he_pos
    · rw [he0, add_zero]
      exact h2k_fac
    · have hex : ∃ r ∈ Finset.Nat.antidiagonalTuple (n - k) (N - k),
          e ≤ ((multiIndexToddCoeff r).den).factorization p := by
        by_contra hnone
        push Not at hnone
        have heq : e = (Finset.Nat.antidiagonalTuple (n - k) (N - k)).sup
            fun r ↦ ((multiIndexToddCoeff r).den).factorization p := by
          rw [← Finset.factorization_lcm (fun r _ ↦ (multiIndexToddCoeff r).den_nz) p,
            ← multiIndexToddDenom_def]
        have hsup_le : (Finset.Nat.antidiagonalTuple (n - k) (N - k)).sup
            (fun r ↦ ((multiIndexToddCoeff r).den).factorization p) ≤ e - 1 :=
          Finset.sup_le fun r hr ↦ Nat.le_sub_one_of_lt (hnone r hr)
        omega
      obtain ⟨r, hr, hre⟩ := hex
      have hr_ne : multiIndexToddCoeff r ≠ 0 := by
        intro h0
        simp [h0] at hre
        omega
      have hr_sum : ∑ i, r i = N - k := Finset.Nat.mem_antidiagonalTuple.mp hr
      have hdvd_mul := todd_coeff_pow_two_mul_dvd hkN hkn hr_sum hr_ne
      have hmul_fac := (Nat.factorization_le_iff_dvd
        (mul_ne_zero (pow_ne_zero _ (by decide)) (multiIndexToddCoeff r).den_nz)
        (multiIndexToddDenom_pos N n).ne').mpr hdvd_mul p
      rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (multiIndexToddCoeff r).den_nz,
        FunLike.coe_add, Pi.add_apply] at hmul_fac
      omega

/-- Whenever $(n, k, N)$ avoids the odd $n = k = 1$, $N \ge 3$ exception,
$2^k d_{N - k, n - k} \mid d_{N, n}$. -/
theorem pow_two_mul_multiIndexToddDenom_dvd {N n k : ℕ} (hkN : k ≤ N) (hkn : k ≤ n)
    (hvalid : ¬ (n = 1 ∧ k = 1 ∧ Odd N ∧ 3 ≤ N)) :
    2 ^ k * multiIndexToddDenom (N - k) (n - k) ∣ multiIndexToddDenom N n :=
  (pow_two_mul_multiIndexToddDenom_dvd_iff hkN hkn).mpr hvalid

/-- Whenever $2 \le n$, $N$ is even, $k = 0$, or $N = 1$, we have
$2^k d_{N - k, n - k} \mid d_{N, n}$. -/
theorem pow_two_mul_multiIndexToddDenom_dvd_of_lt_or_eq {N n k : ℕ} (hkN : k ≤ N) (hkn : k ≤ n)
    (hn : 2 ≤ n ∨ Even N ∨ k = 0 ∨ N = 1) :
    2 ^ k * multiIndexToddDenom (N - k) (n - k) ∣ multiIndexToddDenom N n := by
  refine pow_two_mul_multiIndexToddDenom_dvd hkN hkn fun ⟨hn1, hk1, hodd, hN3⟩ ↦ ?_
  rcases hn with h2 | heven | hk0 | h1
  · omega
  · exact (Nat.not_even_iff_odd.mpr hodd) heven
  · omega
  · omega

/-- Counterexample evaluation: $d_{3, 1} = 1$ (since $B_3 = 0$). -/
@[simp] theorem multiIndexToddDenom_three_one : multiIndexToddDenom 3 1 = 1 := by
  rw [multiIndexToddDenom_def]
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun r hr ↦ ?_) (one_dvd _)
  rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_one] at hr
  have hr3 : r = fun _ ↦ 3 := funext fun i ↦ by fin_cases i; exact hr
  rw [hr3, multiIndexToddCoeff_def, Fin.prod_univ_one,
    bernoulli_eq_zero_of_odd (by decide) (by omega), zero_div, Rat.den_zero]

/-- Sharpness witness for `Bernoulli.pow_two_mul_multiIndexToddDenom_dvd_iff`:
at $(N, n, k) = (3, 1, 1)$, $2^1 d_{2, 0} \nmid d_{3, 1}$. -/
theorem not_two_mul_multiIndexToddDenom_two_zero_dvd_three_one :
    ¬ 2 ^ 1 * multiIndexToddDenom (3 - 1) (1 - 1) ∣ multiIndexToddDenom 3 1 := by
  intro h
  exact (pow_two_mul_multiIndexToddDenom_dvd_iff (by omega) (by omega)).mp h
    ⟨rfl, rfl, by decide, by omega⟩

/-- Concrete evaluation $d_{2, 2} = 12$ ($d_2$ in Zagier's notation). -/
@[simp] theorem multiIndexToddDenom_two_two : multiIndexToddDenom 2 2 = 12 := by
  rw [multiIndexToddDenom_self]; decide

/-- Concrete evaluation $d_{4, 4} = 720$ ($d_4$ in Zagier's notation). -/
@[simp] theorem multiIndexToddDenom_four_four : multiIndexToddDenom 4 4 = 720 := by
  rw [multiIndexToddDenom_self]; decide

/-- Concrete evaluation $d_{6, 6} = 60480$ ($d_6$ in Zagier's notation). -/
@[simp] theorem multiIndexToddDenom_six_six : multiIndexToddDenom 6 6 = 60480 := by
  rw [multiIndexToddDenom_self]; decide

/-- Concrete evaluation $d_{8, 8} = 3628800$ ($d_8$ in Zagier's notation). -/
@[simp] theorem multiIndexToddDenom_eight_eight : multiIndexToddDenom 8 8 = 3628800 := by
  rw [multiIndexToddDenom_self]; decide

/-- Concrete evaluation $d_{10, 10} = 479001600$ ($d_{10}$ in Zagier's notation). -/
@[simp] theorem multiIndexToddDenom_ten_ten : multiIndexToddDenom 10 10 = 479001600 := by
  rw [multiIndexToddDenom_self]; decide

private lemma bernoulli_factorial_padic_lower {p m t : ℕ} (hp : p.Prime) (hk : 1 ≤ m)
    (hpk : p - 1 ∣ 2 * m) (hpow : p ^ (t - 1) ∣ (2 * m).factorial) :
    (t : ℤ) ≤ -padicValRat p (bernoulli (2 * m) / ((2 * m).factorial : ℚ)) := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have hB : bernoulli (2 * m) ≠ 0 := bernoulli_two_mul_ne_zero m
  have hfac : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [padicValRat.div hB hfac, padicValRat_bernoulli hk hpk, padicValRat.of_nat]
  have hmult : t - 1 ≤ multiplicity p (2 * m).factorial :=
    (multiplicity_dvd_iff_le (Nat.factorial_ne_zero _)).mp hpow
  omega

/-- Concrete three-dimensional weight-$12$ Todd denominator evaluation:
$d_{12, 3} = 2615348736000$. -/
@[simp] theorem multiIndexToddDenom_twelve_three : multiIndexToddDenom 12 3 = 2615348736000 := by
  have hT12 : Nat.toddDenominator 12 = 2615348736000 := by
    rw [Nat.toddDenominator_def]
    have hfilt : (Finset.range 14).filter Nat.Prime = {2, 3, 5, 7, 11, 13} := by decide
    rw [hfilt]
    norm_num
  refine Nat.dvd_antisymm ((multiIndexToddDenom_dvd_toddDenominator 12 3).trans (dvd_of_eq hT12)) ?_
  have hdvd_coeff12 : ∀ {p t : ℕ}, p.Prime → p - 1 ∣ 12 →
      p ^ (t - 1) ∣ (12).factorial → p ^ t ∣ multiIndexToddDenom 12 3 := by
    intro p t hp hpk hpow
    have hcoeff : multiIndexToddCoeff ![12, 0, 0] =
        bernoulli (2 * 6) / ((2 * 6).factorial : ℚ) := by
      rw [multiIndexToddCoeff_def, Fin.prod_univ_three]
      simp [bernoulli_zero]
    have hval := bernoulli_factorial_padic_lower hp (m := 6) (t := t) (by decide) hpk hpow
    rw [← hcoeff] at hval
    exact (pow_dvd_den_of_le_neg_padicValRat hp hval).trans
      (den_multiIndexToddCoeff_dvd_multiIndexToddDenom (by decide : ∑ i, ![12, 0, 0] i = 12))
  have hfac12 : (12).factorial = 479001600 := by
    simp only [Nat.factorial_succ, Nat.factorial_zero]
  have hfac8 : (8).factorial = 40320 := by
    simp only [Nat.factorial_succ, Nat.factorial_zero]
  have hfac4 : (4).factorial = 24 := by
    simp only [Nat.factorial_succ, Nat.factorial_zero]
  have h2 : 2 ^ 12 ∣ multiIndexToddDenom 12 3 := by
    have hfp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcoeff : multiIndexToddCoeff ![8, 4, 0] =
        (bernoulli (2 * 4) / ((2 * 4).factorial : ℚ)) *
          (bernoulli (2 * 2) / ((2 * 2).factorial : ℚ)) := by
      rw [multiIndexToddCoeff_def, Fin.prod_univ_three]
      simp [bernoulli_zero]
    have h8_ne : bernoulli (2 * 4) / ((2 * 4).factorial : ℚ) ≠ 0 :=
      div_ne_zero (bernoulli_two_mul_ne_zero 4) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have h4_ne : bernoulli (2 * 2) / ((2 * 2).factorial : ℚ) ≠ 0 :=
      div_ne_zero (bernoulli_two_mul_ne_zero 2) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hv8 := bernoulli_factorial_padic_lower Nat.prime_two (m := 4) (t := 8)
      (by decide) (by norm_num) (by rw [show 2 * 4 = 8 by norm_num, hfac8]; norm_num)
    have hv4 := bernoulli_factorial_padic_lower Nat.prime_two (m := 2) (t := 4)
      (by decide) (by norm_num) (by rw [show 2 * 2 = 4 by norm_num, hfac4]; norm_num)
    have hval : (12 : ℤ) ≤ -padicValRat 2 (multiIndexToddCoeff ![8, 4, 0]) := by
      rw [hcoeff, padicValRat.mul h8_ne h4_ne, neg_add]
      simpa using add_le_add hv8 hv4
    exact (pow_dvd_den_of_le_neg_padicValRat Nat.prime_two hval).trans
      (den_multiIndexToddCoeff_dvd_multiIndexToddDenom (by decide : ∑ i, ![8, 4, 0] i = 12))
  have h3 : 3 ^ 6 ∣ multiIndexToddDenom 12 3 :=
    hdvd_coeff12 Nat.prime_three (by norm_num) (by rw [hfac12]; norm_num)
  have h5 : 5 ^ 3 ∣ multiIndexToddDenom 12 3 :=
    hdvd_coeff12 Nat.prime_five (by norm_num) (by rw [hfac12]; norm_num)
  have h7 : 7 ^ 2 ∣ multiIndexToddDenom 12 3 :=
    hdvd_coeff12 (by decide) (by norm_num) (by rw [hfac12]; norm_num)
  have h13 : 13 ^ 1 ∣ multiIndexToddDenom 12 3 :=
    hdvd_coeff12 (by decide) (by norm_num) (by rw [Nat.sub_self, pow_zero]; exact one_dvd _)
  have h11 : 11 ^ 1 ∣ multiIndexToddDenom 12 3 := by
    have hp11 : Nat.Prime 11 := by decide
    have hfp11 : Fact (Nat.Prime 11) := ⟨hp11⟩
    have hcoeff : multiIndexToddCoeff ![10, 2, 0] =
        (bernoulli (2 * 5) / ((2 * 5).factorial : ℚ)) * (1 / 12 : ℚ) := by
      rw [multiIndexToddCoeff_def, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        show (2 : ℕ) * 5 = 10 by norm_num, bernoulli_two]
      norm_num [Nat.factorial]
    have h10_ne : bernoulli (2 * 5) / ((2 * 5).factorial : ℚ) ≠ 0 :=
      div_ne_zero (bernoulli_two_mul_ne_zero 5) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hv10 := bernoulli_factorial_padic_lower (p := 11) (m := 5) (t := 1)
      hp11 (by decide) (by norm_num) (by rw [Nat.sub_self, pow_zero]; exact one_dvd _)
    have hv12 : padicValRat 11 (1 / 12 : ℚ) = 0 := by
      rw [one_div, padicValRat.inv, show (12 : ℚ) = ((12 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 11 ∣ 12)]
      simp
    have hval : (1 : ℤ) ≤ -padicValRat 11 (multiIndexToddCoeff ![10, 2, 0]) := by
      rw [hcoeff, padicValRat.mul h10_ne (by norm_num), hv12, add_zero]
      exact hv10
    exact (pow_dvd_den_of_le_neg_padicValRat hp11 hval).trans
      (den_multiIndexToddCoeff_dvd_multiIndexToddDenom (by decide : ∑ i, ![10, 2, 0] i = 12))
  have h23 : 2 ^ 12 * 3 ^ 6 ∣ multiIndexToddDenom 12 3 :=
    (Nat.Coprime.pow 12 6 (by norm_num)).mul_dvd_of_dvd_of_dvd h2 h3
  have h235 : 2 ^ 12 * 3 ^ 6 * 5 ^ 3 ∣ multiIndexToddDenom 12 3 :=
    (((Nat.Coprime.pow 12 3 (by norm_num)).mul_left
      (Nat.Coprime.pow 6 3 (by norm_num)))).mul_dvd_of_dvd_of_dvd h23 h5
  have h2357 : 2 ^ 12 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 ∣ multiIndexToddDenom 12 3 :=
    ((((Nat.Coprime.pow 12 2 (by norm_num)).mul_left
      (Nat.Coprime.pow 6 2 (by norm_num))).mul_left
      (Nat.Coprime.pow 3 2 (by norm_num)))).mul_dvd_of_dvd_of_dvd h235 h7
  have h235711 : 2 ^ 12 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 ^ 1 ∣ multiIndexToddDenom 12 3 :=
    (((((Nat.Coprime.pow 12 1 (by norm_num)).mul_left
      (Nat.Coprime.pow 6 1 (by norm_num))).mul_left
      (Nat.Coprime.pow 3 1 (by norm_num))).mul_left
      (Nat.Coprime.pow 2 1 (by norm_num)))).mul_dvd_of_dvd_of_dvd h2357 h11
  have hall : 2 ^ 12 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 1 ∣ multiIndexToddDenom 12 3 :=
    ((((((Nat.Coprime.pow 12 1 (by norm_num)).mul_left
      (Nat.Coprime.pow 6 1 (by norm_num))).mul_left
      (Nat.Coprime.pow 3 1 (by norm_num))).mul_left
      (Nat.Coprime.pow 2 1 (by norm_num))).mul_left
      (Nat.Coprime.pow 1 1 (by norm_num)))).mul_dvd_of_dvd_of_dvd h235711 h13
  simpa using hall

/-- Factored form of $d_{12, 3}$:
$d_{12, 3} = 2^{12} \cdot 3^6 \cdot 5^3 \cdot 7^2 \cdot 11 \cdot 13$. -/
theorem multiIndexToddDenom_twelve_three_factored :
    multiIndexToddDenom 12 3 = 2 ^ 12 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 * 11 * 13 := by
  rw [multiIndexToddDenom_twelve_three]
  norm_num

/-- Universal integrality characterization via rational denominators: $d_{N, n} \mid d$ if and
only if $d \cdot \mathrm{td}(\mathbf{r})$ has denominator $1$ for every weight-$N$ multi-index
$\mathbf{r} \colon \mathrm{Fin}\,n \to \mathbb{N}$. -/
theorem multiIndexToddDenom_dvd_iff_forall_den_eq_one (d N n : ℕ) :
    multiIndexToddDenom N n ∣ d ↔
      ∀ r : Fin n → ℕ, ∑ i, r i = N → ((d : ℚ) * multiIndexToddCoeff r).den = 1 := by
  have hsingle : ∀ q : ℚ, ((d : ℚ) * q).den = 1 ↔ q.den ∣ d := fun q ↦ by
    have hfrac : (d : ℚ) * q = (((d : ℤ) * q.num : ℤ) : ℚ) / (((q.den : ℕ) : ℤ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast; ring
    have hden_ne : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
    rw [hfrac, Rat.den_div_intCast_eq_one_iff ((d : ℤ) * q.num) (q.den : ℤ) hden_ne,
      Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
    exact ⟨fun hdvd ↦ q.reduced.symm.dvd_of_dvd_mul_right hdvd,
      fun hdvd ↦ dvd_mul_of_dvd_left hdvd _⟩
  rw [multiIndexToddDenom_def, Finset.lcm_dvd_iff]
  simp only [Finset.Nat.mem_antidiagonalTuple, hsingle]

/-- Universal integrality characterization via integer witnesses: $d_{N, n} \mid d$ if and only if
$d \cdot \mathrm{td}(\mathbf{r}) \in \mathbb{Z}$ for every weight-$N$ multi-index
$\mathbf{r} \colon \mathrm{Fin}\,n \to \mathbb{N}$. -/
theorem multiIndexToddDenom_dvd_iff_forall_exists_intCast (d N n : ℕ) :
    multiIndexToddDenom N n ∣ d ↔
      ∀ r : Fin n → ℕ, ∑ i, r i = N → ∃ z : ℤ, (z : ℚ) = (d : ℚ) * multiIndexToddCoeff r := by
  rw [multiIndexToddDenom_dvd_iff_forall_den_eq_one]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · exact ⟨((d : ℚ) * multiIndexToddCoeff r).num, Rat.intCast_num_of_den_eq_one (h r hr)⟩
  · obtain ⟨z, hz⟩ := h r hr
    rw [← hz, Rat.den_intCast]

/-- Sharpness witness: $6$ fails to clear all weight-$2$ Todd denominators in dimension $2$,
since $d_{2, 2} = 12 \nmid 6$. -/
theorem not_multiIndexToddDenom_two_two_dvd_six : ¬ multiIndexToddDenom 2 2 ∣ 6 := by
  rw [multiIndexToddDenom_two_two]
  decide

/-- Non-vacuity witness: whenever $1 \le n$, $1 \le N$, and $(n, N)$ avoids odd $N \ge 3$ in
dimension $1$, $d_{N, n} > 1$. -/
theorem one_lt_multiIndexToddDenom {N n : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hvalid : ¬ (n = 1 ∧ Odd N ∧ 3 ≤ N)) : 1 < multiIndexToddDenom N n := by
  have h2 := pow_two_dvd_multiIndexToddDenom (N := N) (n := n) (k := 1) hN hn
    (fun ⟨h1, _, h3, h4⟩ ↦ hvalid ⟨h1, h3, h4⟩)
  have hge := Nat.le_of_dvd (multiIndexToddDenom_pos N n) h2
  omega

end ToddDenomDivisibility

end Bernoulli

