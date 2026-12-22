/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Strongly Multiplicative Arithmetic Functions, the Radical, and Geometric Mean Identities

This module develops strongly multiplicative arithmetic functions on `ArithmeticFunction R`, the
squarefree kernel (`PaperLib.ArithmeticFunction.radical`) as an arithmetic function, geometric
means of initial segments of real-valued arithmetic functions, and Legendre-style logarithmic
prime-power and prime summation identities under standard Lean axioms.

## Main definitions

* `PaperLib.ArithmeticFunction.IsStronglyMultiplicative`: predicate for a multiplicative
  arithmetic function satisfying `f (p ^ k) = f p` for every prime `p` and every `k ≠ 0`.
* `PaperLib.ArithmeticFunction.radical`: the squarefree kernel as an `ArithmeticFunction ℕ`.
* `PaperLib.ArithmeticFunction.geomMean`: geometric mean
  `(∏ k ∈ Finset.Icc 1 n, f k) ^ ((n : ℝ)⁻¹)` of the first `n` values of `f`.

## Main results

* `PaperLib.ArithmeticFunction.isStronglyMultiplicative_iff_eq_prodPrimeFactors`: global
  characterization via `prodPrimeFactors`, together with `apply_eq_prod_primeFactors`,
  `apply_eq_apply_radical`, and `eq_iff_eq_on_primes`.
* Closure under `pmul`, `ppow`, `pdiv`, `natCast`, and `intCast`, with `1`, `ζ`, and `radical` as
  examples and `ArithmeticFunction.id` and `μ` as non-examples.
* `PaperLib.ArithmeticFunction.IsMultiplicative.sum_Icc_log_eq_sum_prime_pow`: Legendre-style
  logarithmic prime-power summation identity for positive multiplicative functions.
* `PaperLib.ArithmeticFunction.IsStronglyMultiplicative.sum_Icc_log_eq_sum_primesLE` and
  `PaperLib.ArithmeticFunction.IsStronglyMultiplicative.mul_log_geomMean_eq_sum_primesLE`:
  vanishing of higher prime-power terms for positive strongly multiplicative functions, specialized
  to `ω` and `radical`.

## References

* T. M. Apostol, *Introduction to Analytic Number Theory* (1976), Undergraduate Texts in
  Mathematics, Springer-Verlag, New York, Chapter 2, doi:10.1007/978-1-4757-5579-4.
* P. J. McCarthy, *Introduction to Arithmetical Functions* (1986), Universitext, Springer,
  New York, doi:10.1007/978-1-4613-8620-9.
* W. Schwarz and J. Spilker, *Arithmetical Functions* (1994), London Mathematical Society
  Lecture Note Series 184, Cambridge University Press, doi:10.1017/CBO9781107359963.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory* (1995), Cambridge
  Studies in Advanced Mathematics 46, Cambridge University Press, Cambridge, Chapter I.2--I.3,
  ISBN 0-521-41261-7.
* Mehdi Hassani, Mohammadreza Esfandiari, *On the geometric mean of the values of positive
  multiplicative arithmetical functions*, arXiv:2210.04605 (2022) (source licensed under CC BY
  4.0).

## Tags

arithmetic function, strongly multiplicative, radical, squarefree kernel, geometric mean,
Legendre identity
-/

public section

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.omega

namespace PaperLib.ArithmeticFunction

/-! ### Strongly multiplicative arithmetic functions -/

section Defs

variable {R : Type*} [MonoidWithZero R]

/-- An arithmetic function `f` valued in a monoid with zero `R` is strongly multiplicative if it
is multiplicative and satisfies `f (p ^ k) = f p` for every prime `p` and every nonzero
exponent `k : ℕ`. -/
def IsStronglyMultiplicative (f : ArithmeticFunction R) : Prop :=
  f.IsMultiplicative ∧ ∀ {p k : ℕ}, p.Prime → k ≠ 0 → f (p ^ k) = f p

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.IsStronglyMultiplicative`. -/
theorem isStronglyMultiplicative_def (f : ArithmeticFunction R) :
    IsStronglyMultiplicative f =
      (f.IsMultiplicative ∧ ∀ {p k : ℕ}, p.Prime → k ≠ 0 → f (p ^ k) = f p) := by
  rfl

/-- Characterization of `PaperLib.ArithmeticFunction.IsStronglyMultiplicative`. -/
@[grind =]
theorem isStronglyMultiplicative_iff {f : ArithmeticFunction R} :
    IsStronglyMultiplicative f ↔
      f.IsMultiplicative ∧ ∀ {p k : ℕ}, p.Prime → k ≠ 0 → f (p ^ k) = f p := by
  rfl

/-- Every strongly multiplicative arithmetic function is multiplicative. -/
theorem IsStronglyMultiplicative.isMultiplicative {f : ArithmeticFunction R}
    (hf : IsStronglyMultiplicative f) : f.IsMultiplicative :=
  hf.1

/-- A strongly multiplicative arithmetic function maps `1` to `1`. -/
theorem IsStronglyMultiplicative.map_one {f : ArithmeticFunction R}
    (hf : IsStronglyMultiplicative f) : f 1 = 1 :=
  hf.1.map_one

/-- A strongly multiplicative arithmetic function preserves products of coprime natural numbers. -/
theorem IsStronglyMultiplicative.map_mul_of_coprime {f : ArithmeticFunction R}
    (hf : IsStronglyMultiplicative f) {m n : ℕ} (h : m.Coprime n) :
    f (m * n) = f m * f n :=
  hf.1.map_mul_of_coprime h

/-- A strongly multiplicative arithmetic function is constant on positive powers of each prime. -/
theorem IsStronglyMultiplicative.map_prime_pow {f : ArithmeticFunction R}
    (hf : IsStronglyMultiplicative f) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    f (p ^ k) = f p :=
  hf.2 hp hk

end Defs

/-! ### Characterizations, closure properties, and examples -/

section Characterizations

variable {R : Type*} [CommMonoidWithZero R]

/-- A strongly multiplicative arithmetic function evaluated at any nonzero `n` equals the product
of its values on the distinct prime factors of `n`. -/
theorem IsStronglyMultiplicative.apply_eq_prod_primeFactors {f : ArithmeticFunction R}
    (hf : IsStronglyMultiplicative f) {n : ℕ} (hn : n ≠ 0) :
    f n = ∏ p ∈ n.primeFactors, f p := by
  rw [hf.isMultiplicative.multiplicative_factorization f hn, Finsupp.prod,
    Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  exact hf.map_prime_pow (Nat.prime_of_mem_primeFactors hp)
    (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))

/-- Every strongly multiplicative arithmetic function agrees globally with `prodPrimeFactors f`. -/
theorem IsStronglyMultiplicative.eq_prodPrimeFactors {f : ArithmeticFunction R}
    (hf : IsStronglyMultiplicative f) : f = prodPrimeFactors f := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [hf.apply_eq_prod_primeFactors hn, prodPrimeFactors_apply hn]

/-- For any function `g : ℕ → R` into a commutative monoid with zero, `prodPrimeFactors g` is
strongly multiplicative. -/
theorem isStronglyMultiplicative_prodPrimeFactors (g : ℕ → R) :
    IsStronglyMultiplicative (prodPrimeFactors g) := by
  refine ⟨IsMultiplicative.prodPrimeFactors g, fun {p k} hp hk ↦ ?_⟩
  rw [prodPrimeFactors_apply (pow_ne_zero k hp.ne_zero), prodPrimeFactors_apply hp.ne_zero,
    Nat.primeFactors_pow p hk]

/-- An arithmetic function into a commutative monoid with zero is strongly multiplicative if and
only if it equals `prodPrimeFactors f`. -/
theorem isStronglyMultiplicative_iff_eq_prodPrimeFactors {f : ArithmeticFunction R} :
    IsStronglyMultiplicative f ↔ f = prodPrimeFactors f :=
  ⟨fun hf ↦ hf.eq_prodPrimeFactors, fun h ↦ h ▸ isStronglyMultiplicative_prodPrimeFactors f⟩

/-- A strongly multiplicative arithmetic function depends on a nonzero `n` only through its
squarefree radical `UniqueFactorizationMonoid.radical n`. -/
theorem IsStronglyMultiplicative.apply_eq_apply_radical {f : ArithmeticFunction R}
    (hf : IsStronglyMultiplicative f) {n : ℕ} (hn : n ≠ 0) :
    f n = f (UniqueFactorizationMonoid.radical n) := by
  rw [hf.apply_eq_prod_primeFactors hn,
    hf.apply_eq_prod_primeFactors (Nat.radical_pos n).ne', Nat.primeFactors_radical]

/-- Two strongly multiplicative arithmetic functions into a commutative monoid with zero are equal
if and only if they agree on all primes. -/
theorem IsStronglyMultiplicative.eq_iff_eq_on_primes {f g : ArithmeticFunction R}
    (hf : IsStronglyMultiplicative f) (hg : IsStronglyMultiplicative g) :
    f = g ↔ ∀ p : ℕ, p.Prime → f p = g p := by
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ext fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [hf.apply_eq_prod_primeFactors hn, hg.apply_eq_prod_primeFactors hn]
    exact Finset.prod_congr rfl fun p hp ↦ h p (Nat.prime_of_mem_primeFactors hp)

/-- Strong multiplicativity is preserved under pointwise multiplication `pmul` over a commutative
monoid with zero. -/
theorem IsStronglyMultiplicative.pmul {f g : ArithmeticFunction R}
    (hf : IsStronglyMultiplicative f) (hg : IsStronglyMultiplicative g) :
    IsStronglyMultiplicative (f.pmul g) := by
  refine ⟨⟨by simp [hf.map_one, hg.map_one], fun {m n} hcop ↦ ?_⟩, fun {p k} hp hk ↦ ?_⟩
  · simp only [pmul_apply, hf.map_mul_of_coprime hcop, hg.map_mul_of_coprime hcop,
      mul_mul_mul_comm]
  · simp only [pmul_apply, hf.map_prime_pow hp hk, hg.map_prime_pow hp hk]

end Characterizations

section ClosureAndExamples

/-- The Dirichlet identity `1` is strongly multiplicative over any monoid with zero. -/
theorem isStronglyMultiplicative_one {R : Type*} [MonoidWithZero R] :
    IsStronglyMultiplicative (1 : ArithmeticFunction R) := by
  refine ⟨isMultiplicative_one, fun {p k} hp hk ↦ ?_⟩
  rw [one_apply_ne (Nat.one_lt_pow hk hp.one_lt).ne', one_apply_ne hp.ne_one]

/-- The zeta arithmetic function `ζ` (`ζ 0 = 0`, `ζ n = 1` for `n ≠ 0`) is strongly
multiplicative. -/
theorem isStronglyMultiplicative_zeta : IsStronglyMultiplicative ζ := by
  refine ⟨isMultiplicative_zeta, fun {p k} hp _ ↦ ?_⟩
  simp [hp.ne_zero]

/-- Strong multiplicativity is preserved under canonical casts from `ArithmeticFunction ℕ` into
`ArithmeticFunction R` for any semiring `R`. -/
theorem IsStronglyMultiplicative.natCast {R : Type*} [Semiring R] {f : ArithmeticFunction ℕ}
    (hf : IsStronglyMultiplicative f) : IsStronglyMultiplicative (f : ArithmeticFunction R) :=
  ⟨hf.isMultiplicative.natCast, fun {p k} hp hk ↦ by simp [hf.map_prime_pow hp hk]⟩

/-- Strong multiplicativity is preserved under canonical casts from `ArithmeticFunction ℤ` into
`ArithmeticFunction R` for any ring `R`. -/
theorem IsStronglyMultiplicative.intCast {R : Type*} [Ring R] {f : ArithmeticFunction ℤ}
    (hf : IsStronglyMultiplicative f) : IsStronglyMultiplicative (f : ArithmeticFunction R) :=
  ⟨hf.isMultiplicative.intCast, fun {p k} hp hk ↦ by simp [hf.map_prime_pow hp hk]⟩

/-- Strong multiplicativity is preserved under pointwise natural powers `ppow` over a commutative
semiring. -/
theorem IsStronglyMultiplicative.ppow {R : Type*} [CommSemiring R] {f : ArithmeticFunction R}
    (hf : IsStronglyMultiplicative f) (k : ℕ) : IsStronglyMultiplicative (f.ppow k) := by
  induction k with
  | zero => simpa only [ppow_zero] using isStronglyMultiplicative_zeta.natCast
  | succ k ih => rw [ppow_succ']; exact hf.pmul ih

/-- Strong multiplicativity is preserved under pointwise division `pdiv` over a commutative group
with zero. -/
theorem IsStronglyMultiplicative.pdiv {R : Type*} [CommGroupWithZero R]
    {f g : ArithmeticFunction R} (hf : IsStronglyMultiplicative f)
    (hg : IsStronglyMultiplicative g) : IsStronglyMultiplicative (f.pdiv g) :=
  ⟨hf.isMultiplicative.pdiv hg.isMultiplicative, fun {p k} hp hk ↦ by
    simp only [pdiv_apply, hf.map_prime_pow hp hk, hg.map_prime_pow hp hk]⟩

/-- The identity arithmetic function `ArithmeticFunction.id` is not strongly multiplicative
because `id (2 ^ 2) = 4 ≠ 2 = id 2`. -/
theorem not_isStronglyMultiplicative_id : ¬ IsStronglyMultiplicative ArithmeticFunction.id := by
  intro h
  have h4 := h.map_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
  simp at h4

/-- Over any nontrivial ring `R`, the cast Möbius function `(μ : ArithmeticFunction R)` is not
strongly multiplicative because `μ (2 ^ 2) = 0 ≠ -1 = μ 2`. -/
theorem not_isStronglyMultiplicative_coe_moebius {R : Type*} [Ring R] [Nontrivial R] :
    ¬ IsStronglyMultiplicative ((μ : ArithmeticFunction ℤ) : ArithmeticFunction R) := by
  intro h
  have h4 := h.map_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
  have hμ4 : μ (2 ^ 2) = 0 := by
    simpa using moebius_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
  simp only [intCoe_apply, hμ4, moebius_apply_prime Nat.prime_two, Int.cast_zero, Int.cast_neg,
    Int.cast_one] at h4
  exact one_ne_zero (neg_eq_zero.mp h4.symm)

/-- The integer-valued Möbius function `μ : ArithmeticFunction ℤ` is not strongly
multiplicative. -/
theorem not_isStronglyMultiplicative_moebius :
    ¬ IsStronglyMultiplicative (μ : ArithmeticFunction ℤ) := by
  simpa only [intCoe_int] using not_isStronglyMultiplicative_coe_moebius (R := ℤ)

end ClosureAndExamples

/-! ### Squarefree kernel (`PaperLib.ArithmeticFunction.radical`) -/

section Radical

/-- The squarefree kernel (radical) as an `ArithmeticFunction ℕ`: `radical 0 = 0`, and for
`n ≠ 0`, `radical n = ∏ p ∈ n.primeFactors, p = UniqueFactorizationMonoid.radical n`. -/
def radical : ArithmeticFunction ℕ :=
  prodPrimeFactors fun n ↦ n

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.radical`. -/
theorem radical_def : radical = prodPrimeFactors fun n ↦ n := by
  rfl

/-- For every nonzero natural number `n`, `PaperLib.ArithmeticFunction.radical n` agrees with
`UniqueFactorizationMonoid.radical n`. -/
@[simp, grind =]
theorem radical_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    radical n = UniqueFactorizationMonoid.radical n := by
  rw [radical_def, prodPrimeFactors_apply hn, Nat.radical_eq_prod_primeFactors]

/-- For every nonzero natural number `n`, `radical n` is the product of the distinct prime
factors of `n`. -/
theorem radical_apply_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    radical n = ∏ p ∈ n.primeFactors, p := by
  rw [radical_def, prodPrimeFactors_apply hn]

/-- The squarefree kernel maps `1` to `1`. -/
theorem radical_one : radical 1 = 1 := by
  rw [radical_apply_eq_prod_primeFactors one_ne_zero]
  simp

/-- The squarefree kernel is strictly positive on every nonzero natural number. -/
theorem radical_pos {n : ℕ} (hn : n ≠ 0) : 0 < radical n := by
  rw [radical_apply_of_ne_zero hn]
  exact Nat.radical_pos n

/-- The squarefree kernel is nonzero on every nonzero natural number. -/
theorem radical_ne_zero {n : ℕ} (hn : n ≠ 0) : radical n ≠ 0 :=
  (radical_pos hn).ne'

/-- The squarefree kernel is strongly multiplicative. -/
theorem isStronglyMultiplicative_radical : IsStronglyMultiplicative radical :=
  isStronglyMultiplicative_prodPrimeFactors fun n ↦ n

/-- The squarefree kernel is multiplicative. -/
theorem isMultiplicative_radical : IsMultiplicative radical :=
  isStronglyMultiplicative_radical.isMultiplicative

/-- The squarefree kernel fixes every prime number. -/
theorem radical_apply_prime {p : ℕ} (hp : p.Prime) : radical p = p := by
  rw [radical_apply_eq_prod_primeFactors hp.ne_zero, hp.primeFactors, Finset.prod_singleton]

/-- On every positive prime power `p ^ k`, the squarefree kernel evaluates to `p`. -/
theorem radical_apply_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : radical (p ^ k) = p := by
  rw [isStronglyMultiplicative_radical.map_prime_pow hp hk, radical_apply_prime hp]

/-- For every `n : ℕ`, `radical n ∣ n`. -/
theorem radical_dvd_self (n : ℕ) : radical n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [radical_apply_eq_prod_primeFactors hn]
    exact Nat.prod_primeFactors_dvd n

/-- For every `n : ℕ`, `radical n ≤ n`. -/
theorem radical_le_self (n : ℕ) : radical n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [radical_apply_of_ne_zero hn]
    exact Nat.radical_le_self_iff.mpr hn

end Radical

/-! ### Geometric means and logarithmic prime-power identities -/

section GeomMeanAndLogSums

/-- The geometric mean of the first `n` values of a real-valued arithmetic function:
`(∏ k ∈ Finset.Icc 1 n, f k) ^ ((n : ℝ)⁻¹)`. -/
noncomputable def geomMean (f : ArithmeticFunction ℝ) (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.Icc 1 n, f k) ^ ((n : ℝ)⁻¹)

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.geomMean`. -/
theorem geomMean_def (f : ArithmeticFunction ℝ) (n : ℕ) :
    geomMean f n = (∏ k ∈ Finset.Icc 1 n, f k) ^ ((n : ℝ)⁻¹) := by
  rfl

/-- At `n = 0`, the empty geometric mean evaluates to `1`. -/
@[simp, grind =]
theorem geomMean_zero (f : ArithmeticFunction ℝ) : geomMean f 0 = 1 := by
  simp [geomMean_def]

/-- At `n = 1`, the geometric mean equals `f 1`. -/
@[simp, grind =]
theorem geomMean_one (f : ArithmeticFunction ℝ) : geomMean f 1 = f 1 := by
  simp [geomMean_def]

/-- If `f k ≥ 0` on `1 ≤ k ≤ n`, then `geomMean f n ≥ 0`. -/
theorem geomMean_nonneg {f : ArithmeticFunction ℝ} {n : ℕ}
    (hf : ∀ k ∈ Finset.Icc 1 n, 0 ≤ f k) : 0 ≤ geomMean f n :=
  Real.rpow_nonneg (Finset.prod_nonneg hf) _

/-- Monotonicity of `geomMean` for functions nonnegative on `1 ≤ k ≤ n`. -/
@[gcongr only]
theorem geomMean_le_geomMean {f g : ArithmeticFunction ℝ} {n : ℕ}
    (hf : ∀ k ∈ Finset.Icc 1 n, 0 ≤ f k) (hfg : ∀ k ∈ Finset.Icc 1 n, f k ≤ g k) :
    geomMean f n ≤ geomMean g n := by
  rw [geomMean_def, geomMean_def]
  gcongr with k hk
  · exact Finset.prod_nonneg hf
  · exact hf
  · exact hfg k hk

/-- If `f k > 0` for all `k ≠ 0`, then `geomMean f n > 0` for every `n : ℕ`. -/
theorem geomMean_pos {f : ArithmeticFunction ℝ} (hf : ∀ k, k ≠ 0 → 0 < f k) (n : ℕ) :
    0 < geomMean f n := by
  rw [geomMean_def]
  refine Real.rpow_pos_of_pos (Finset.prod_pos fun k hk ↦ ?_) _
  exact hf k (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)

/-- For a positive arithmetic function `f` and `n ≠ 0`, `n * log (geomMean f n)` equals
`∑ k ∈ Icc 1 n, log (f k)`. -/
theorem mul_log_geomMean_eq_sum_log {f : ArithmeticFunction ℝ} (hf : ∀ k, k ≠ 0 → 0 < f k)
    {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * Real.log (geomMean f n) = ∑ k ∈ Finset.Icc 1 n, Real.log (f k) := by
  have hprod : 0 < ∏ k ∈ Finset.Icc 1 n, f k :=
    Finset.prod_pos fun k hk ↦ hf k (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)
  rw [geomMean_def, Real.log_rpow hprod, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
  exact Real.log_prod fun k hk ↦ (hf k (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)).ne'

private lemma card_filter_dvd_Icc (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Finset.Icc 1 n).filter (d ∣ ·)).card = n / d := by
  have hbij : (Finset.Icc 1 n).filter (d ∣ ·) = (Finset.Icc 1 (n / d)).image (d * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, m, rfl⟩
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by simp [hm0] at hk1
      have hmd : m ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hkn)
      exact ⟨m, ⟨hm1, hmd⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hmd⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd.ne' (Nat.one_le_iff_ne_zero.mp hm1))
      · exact (Nat.mul_le_mul_left d hmd).trans (Nat.mul_div_le n d)
  rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Icc,
    Nat.add_sub_cancel]

private lemma primeFactors_eq_filter_primesLE {k n : ℕ} (hk0 : k ≠ 0) (hkn : k ≤ n) :
    k.primeFactors = (Nat.primesLE n).filter (· ∣ k) := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_primesLE]
  exact ⟨fun ⟨hpp, hpk, _⟩ ↦ ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hpk).trans hkn, hpp⟩,
    hpk⟩, fun ⟨⟨_, hpp⟩, hpk⟩ ↦ ⟨hpp, hpk, hk0⟩⟩

private lemma log_apply_prime_pow_eq_sum {f : ArithmeticFunction ℝ} (hf1 : f 1 = 1)
    (hpos : ∀ k, k ≠ 0 → 0 < f k) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Real.log (f (p ^ e)) =
      ∑ a ∈ Finset.Icc 1 e, Real.log (f (p ^ a) / f (p ^ (a - 1))) := by
  induction e with
  | zero => simp [hf1]
  | succ e ih =>
    have hinsert : Finset.Icc 1 (e + 1) = insert (e + 1) (Finset.Icc 1 e) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : e + 1 ∉ Finset.Icc 1 e := by simp
    rw [hinsert, Finset.sum_insert hnotmem, ← ih, Nat.add_sub_cancel,
      Real.log_div (hpos _ (pow_ne_zero _ hp.ne_zero)).ne'
        (hpos _ (pow_ne_zero _ hp.ne_zero)).ne']
    ring

private lemma log_apply_eq_sum_primesLE {f : ArithmeticFunction ℝ} (hmult : f.IsMultiplicative)
    (hpos : ∀ k, k ≠ 0 → 0 < f k) {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    Real.log (f k) =
      ∑ p ∈ Nat.primesLE n,
        ∑ a ∈ Finset.Icc 1 (Nat.log p n),
          if p ^ a ∣ k then Real.log (f (p ^ a) / f (p ^ (a - 1))) else 0 := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk1
  have hfac : Real.log (f k) = ∑ p ∈ k.primeFactors, Real.log (f (p ^ k.factorization p)) := by
    rw [hmult.multiplicative_factorization f hk0, Finsupp.prod, Nat.support_factorization]
    exact Real.log_prod fun p hp ↦
      (hpos _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'
  have hsub : k.primeFactors ⊆ Nat.primesLE n :=
    (primeFactors_eq_filter_primesLE hk0 hkn).symm ▸ Finset.filter_subset _ _
  rw [hfac, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
    rw [log_apply_prime_pow_eq_sum hmult.map_one hpos hpp (k.factorization p)]
    have hlog : k.factorization p ≤ Nat.log p n := by
      refine Nat.le_log_of_pow_le hpp.one_lt ?_
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.ordProj_dvd k p)).trans hkn
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, hpp.pow_dvd_iff_le_factorization hk0]
    omega
  · intro p _ hpnot
    have hzero : k.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpnot
    simp [hzero, hmult.map_one]

/-- Legendre-style logarithmic summation identity for any positive multiplicative arithmetic
function `f : ArithmeticFunction ℝ`:
`∑ k ∈ Icc 1 n, log (f k)` decomposes into the linear prime contribution
`∑ p ∈ primesLE n, (n / p) * log (f p)` plus the higher prime-power correction terms
`∑ p ∈ primesLE n, ∑ a ∈ Icc 2 (Nat.log p n), (n / p ^ a) * log (f (p ^ a) / f (p ^ (a - 1)))`.
-/
theorem IsMultiplicative.sum_Icc_log_eq_sum_prime_pow {f : ArithmeticFunction ℝ}
    (hmult : f.IsMultiplicative) (hpos : ∀ k, k ≠ 0 → 0 < f k) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (f k) =
      (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (f p)) +
      ∑ p ∈ Nat.primesLE n, ∑ a ∈ Finset.Icc 2 (Nat.log p n),
        ((n / p ^ a : ℕ) : ℝ) * Real.log (f (p ^ a) / f (p ^ (a - 1))) := by
  calc
    -- Step 1: Expand each `log (f k)` over prime powers `p ^ a ∣ k` with `p ≤ n`.
    ∑ k ∈ Finset.Icc 1 n, Real.log (f k)
        = ∑ k ∈ Finset.Icc 1 n, ∑ p ∈ Nat.primesLE n, ∑ a ∈ Finset.Icc 1 (Nat.log p n),
            if p ^ a ∣ k then Real.log (f (p ^ a) / f (p ^ (a - 1))) else 0 :=
          Finset.sum_congr rfl fun k hk ↦ log_apply_eq_sum_primesLE hmult hpos hk
    -- Step 2: Swap summation order and count multiples of `p ^ a` in `Icc 1 n`.
    _ = ∑ p ∈ Nat.primesLE n, ∑ k ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 (Nat.log p n),
            if p ^ a ∣ k then Real.log (f (p ^ a) / f (p ^ (a - 1))) else 0 :=
          Finset.sum_comm
    _ = ∑ p ∈ Nat.primesLE n, ∑ a ∈ Finset.Icc 1 (Nat.log p n), ∑ k ∈ Finset.Icc 1 n,
            if p ^ a ∣ k then Real.log (f (p ^ a) / f (p ^ (a - 1))) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p ∈ Nat.primesLE n, ∑ a ∈ Finset.Icc 1 (Nat.log p n),
            ((n / p ^ a : ℕ) : ℝ) * Real.log (f (p ^ a) / f (p ^ (a - 1))) := by
          refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            card_filter_dvd_Icc n (pow_pos hpp.pos a)]
    -- Step 3: Split off `a = 1` from the `a ≥ 2` higher prime-power tail.
    _ = ∑ p ∈ Nat.primesLE n,
            (((n / p : ℕ) : ℝ) * Real.log (f p) +
              ∑ a ∈ Finset.Icc 2 (Nat.log p n),
                ((n / p ^ a : ℕ) : ℝ) * Real.log (f (p ^ a) / f (p ^ (a - 1)))) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
          have hple : p ≤ n := Nat.le_of_mem_primesLE hp
          have hlog1 : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hple)
          have hinsert : Finset.Icc 1 (Nat.log p n) = insert 1 (Finset.Icc 2 (Nat.log p n)) := by
            ext a
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnotmem : 1 ∉ Finset.Icc 2 (Nat.log p n) := by simp
          rw [hinsert, Finset.sum_insert hnotmem]
          simp [hmult.map_one]
    _ = (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (f p)) +
          ∑ p ∈ Nat.primesLE n, ∑ a ∈ Finset.Icc 2 (Nat.log p n),
            ((n / p ^ a : ℕ) : ℝ) * Real.log (f (p ^ a) / f (p ^ (a - 1))) :=
          Finset.sum_add_distrib

/-- For any positive strongly multiplicative arithmetic function `f : ArithmeticFunction ℝ`,
the higher prime-power correction terms vanish identically and
`∑ k ∈ Icc 1 n, log (f k) = ∑ p ∈ primesLE n, (n / p) * log (f p)`. -/
theorem IsStronglyMultiplicative.sum_Icc_log_eq_sum_primesLE {f : ArithmeticFunction ℝ}
    (hsm : IsStronglyMultiplicative f) (hpos : ∀ k, k ≠ 0 → 0 < f k) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (f k) =
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (f p) := by
  rw [IsMultiplicative.sum_Icc_log_eq_sum_prime_pow hsm.isMultiplicative hpos n]
  suffices hzero : ∑ p ∈ Nat.primesLE n, ∑ a ∈ Finset.Icc 2 (Nat.log p n),
      ((n / p ^ a : ℕ) : ℝ) * Real.log (f (p ^ a) / f (p ^ (a - 1))) = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun a ha ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
  have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
  rw [hsm.map_prime_pow hpp (by omega), hsm.map_prime_pow hpp (by omega),
    div_self (hpos p hpp.ne_zero).ne', Real.log_one, mul_zero]

/-- For any positive strongly multiplicative arithmetic function `f : ArithmeticFunction ℝ` and
nonzero `n : ℕ`, `n * log (geomMean f n) = ∑ p ∈ primesLE n, (n / p) * log (f p)`. -/
theorem IsStronglyMultiplicative.mul_log_geomMean_eq_sum_primesLE {f : ArithmeticFunction ℝ}
    (hsm : IsStronglyMultiplicative f) (hpos : ∀ k, k ≠ 0 → 0 < f k) {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * Real.log (geomMean f n) =
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (f p) := by
  rw [mul_log_geomMean_eq_sum_log hpos hn, hsm.sum_Icc_log_eq_sum_primesLE hpos n]

/-- The sum of the distinct-prime-factor count `ω k` over `1 ≤ k ≤ n` equals
`∑ p ∈ primesLE n, n / p`. -/
theorem sum_Icc_cardDistinctFactors_eq_sum_primesLE_div (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ω k = ∑ p ∈ Nat.primesLE n, n / p := by
  calc
    ∑ k ∈ Finset.Icc 1 n, ω k
        = ∑ k ∈ Finset.Icc 1 n, ∑ p ∈ Nat.primesLE n, if p ∣ k then 1 else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
          rw [cardDistinctFactors_eq_card_primeFactors,
            primeFactors_eq_filter_primesLE hk0 (Finset.mem_Icc.mp hk).2, Finset.sum_boole,
            Nat.cast_id, Finset.card_filter]
    _ = ∑ p ∈ Nat.primesLE n, ∑ k ∈ Finset.Icc 1 n, if p ∣ k then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ Nat.primesLE n, n / p := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id,
            card_filter_dvd_Icc n (Nat.prime_of_mem_primesLE hp).pos]

private lemma radical_natCast_pos (k : ℕ) (hk : k ≠ 0) :
    0 < (radical : ArithmeticFunction ℝ) k := by
  rw [natCoe_apply, Nat.cast_pos]
  exact radical_pos hk

/-- The sum of `log (radical k)` over `1 ≤ k ≤ n` equals
`∑ p ∈ primesLE n, (n / p) * log p`. -/
theorem sum_Icc_log_radical_eq_sum_primesLE_div_mul_log (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (radical k : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hsm : IsStronglyMultiplicative (radical : ArithmeticFunction ℝ) :=
    isStronglyMultiplicative_radical.natCast
  have h := hsm.sum_Icc_log_eq_sum_primesLE radical_natCast_pos n
  simpa only [natCoe_apply] using h.trans <| Finset.sum_congr rfl fun p hp ↦ by
    rw [natCoe_apply, radical_apply_prime (Nat.prime_of_mem_primesLE hp)]

/-- For every nonzero `n : ℕ`, `n * log (geomMean (radical : ArithmeticFunction ℝ) n)` equals
`∑ p ∈ primesLE n, (n / p) * log p`. -/
theorem mul_log_geomMean_radical_eq_sum_primesLE {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * Real.log (geomMean (radical : ArithmeticFunction ℝ) n) =
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  rw [mul_log_geomMean_eq_sum_log radical_natCast_pos hn]
  simpa only [natCoe_apply] using sum_Icc_log_radical_eq_sum_primesLE_div_mul_log n

end GeomMeanAndLogSums

end PaperLib.ArithmeticFunction
