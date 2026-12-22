/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Vanishing Constant Terms of Laurent Polynomial Powers (Duistermaat--van der Kallen)

This module develops sign-support invariance for powers of univariate Laurent polynomials,
characteristic-`p` constant-term Frobenius behavior, an elementary algebraic proof of the
one-variable Duistermaat--van der Kallen theorem over fields of characteristic zero, and explicit
witnesses demonstrating non-vacuity and sharpness:

1. **Support-Sign Persistence and Extremal Power Coefficients**:
   Over any commutative semiring `R`, if every exponent in `g.coeff.support` is strictly positive
   (respectively, strictly negative), then `(g ^ n).coeff 0 = 0` for all `n ≥ 1`
   (`LaurentPolynomial.coeff_zero_pow_eq_zero_of_forall_pos`,
   `LaurentPolynomial.coeff_zero_pow_eq_zero_of_forall_neg`). Over a commutative ring without zero
   divisors, positivity, negativity, and single-sidedness of the support are preserved and
   reflected by taking any power `B ≥ 1` (`LaurentPolynomial.forall_pos_of_pow`,
   `LaurentPolynomial.forall_neg_of_pow`, `LaurentPolynomial.forall_pos_or_forall_neg_of_pow`).
2. **Prime-Power Constant Term in Characteristic `p`**:
   Over a commutative ring of prime characteristic `p`, `(g ^ p).coeff 0 = (g.coeff 0) ^ p`
   (`LaurentPolynomial.coeff_zero_pow_prime_of_charP`).
3. **One-Variable Duistermaat--van der Kallen Theorem**:
   Over any field `K` of characteristic zero, if `(g ^ n).coeff 0 = 0` for every integer `n ≥ 1`,
   then either all exponents in `g.coeff.support` are strictly positive or all are strictly
   negative (`LaurentPolynomial.forall_pos_or_forall_neg_of_forall_coeff_zero_pow`). The proof is
   purely algebraic via a recursive Hensel factorization in `K⟦t⟧[T]`, logarithmic-derivative
   vanishing of the constant-in-`T` factor over `K[T;T⁻¹]⟦t⟧`, and Vieta subset-product resultant
   specialization into algebraic closures of `K⸨t⸩` and `K`.
4. **Witnesses and Characteristic Sharpness**:
   Concrete witnesses over `ℚ`, `ℂ`, and `ZMod 2` establish non-vacuity of the positive and
   negative cases (`LaurentPolynomial.forall_coeff_zero_pow_rat_pos`,
   `LaurentPolynomial.forall_coeff_zero_pow_complex_neg`), mixed-sign failure over `ℚ`
   (`LaurentPolynomial.coeff_zero_pow_two_T_add_T_neg_rat`), and sharpness of `[CharZero K]`
   at `T + T⁻¹` over `ZMod 2` (`LaurentPolynomial.forall_coeff_zero_pow_zmod2_T_add_T_neg`,
   `LaurentPolynomial.one_mem_support_zmod2_T_add_T_neg`,
   `LaurentPolynomial.neg_one_mem_support_zmod2_T_add_T_neg`).

## Main declarations

* `LaurentPolynomial.coeff_zero_pow_eq_zero_of_forall_pos`,
  `LaurentPolynomial.coeff_zero_pow_eq_zero_of_forall_neg`: constant terms of positive powers vanish
  when all support exponents share a strict sign.
* `LaurentPolynomial.forall_pos_of_pow`, `LaurentPolynomial.forall_neg_of_pow`,
  `LaurentPolynomial.forall_pos_or_forall_neg_of_pow`: support-sign equivalences for `g ^ B`
  (`B ≥ 1`) over commutative rings without zero divisors.
* `LaurentPolynomial.coeff_zero_pow_prime_of_charP`: `(g ^ p).coeff 0 = (g.coeff 0) ^ p` in prime
  characteristic `p`.
* `LaurentPolynomial.forall_pos_or_forall_neg_of_forall_coeff_zero_pow`: the one-variable
  Duistermaat--van der Kallen theorem over `[Field K] [CharZero K]`.
* `LaurentPolynomial.forall_coeff_zero_pow_rat_pos`,
  `LaurentPolynomial.forall_coeff_zero_pow_complex_neg`,
  `LaurentPolynomial.coeff_zero_pow_two_T_add_T_neg_rat`,
  `LaurentPolynomial.forall_coeff_zero_pow_zmod2_T_add_T_neg`,
  `LaurentPolynomial.one_mem_support_zmod2_T_add_T_neg`,
  `LaurentPolynomial.neg_one_mem_support_zmod2_T_add_T_neg`: concrete non-vacuity and sharpness
  witnesses.

## References

* Michael Wilson, *A face-isolation proof of the two-variable Gaussian Moments Conjecture*,
  arXiv:2607.23887 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LaurentPolynomial

section SupportSign

section CommSemiring

variable {R : Type*} [CommSemiring R]

private lemma forall_pos_support_mul {p q : R[T;T⁻¹]}
    (hp : ∀ i ∈ p.coeff.support, 0 < i) (hq : ∀ j ∈ q.coeff.support, 0 < j) :
    ∀ k ∈ (p * q).coeff.support, 0 < k := by
  intro k hk
  rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hk) with
    ⟨i, hi, j, hj, rfl⟩
  exact add_pos (hp i hi) (hq j hj)

private lemma forall_pos_support_pow {g : R[T;T⁻¹]}
    (hg : ∀ i ∈ g.coeff.support, 0 < i) :
    ∀ n : ℕ, 1 ≤ n → ∀ i ∈ (g ^ n).coeff.support, 0 < i
  | 0, hn => by omega
  | 1, _ => by simpa using hg
  | n + 2, _ => by
    rw [pow_succ]
    exact forall_pos_support_mul (forall_pos_support_pow hg (n + 1) (by omega)) hg

private lemma forall_neg_iff_invert_forall_pos (g : R[T;T⁻¹]) :
    (∀ i ∈ g.coeff.support, i < 0) ↔ ∀ i ∈ (invert g).coeff.support, 0 < i := by
  constructor
  · intro h i hi
    have hi' : -i ∈ g.coeff.support := by
      simpa only [Finsupp.mem_support_iff, invert_apply] using hi
    have hneg := h (-i) hi'
    omega
  · intro h i hi
    have hi' : -i ∈ (invert g).coeff.support := by
      simpa only [Finsupp.mem_support_iff, invert_apply, neg_neg] using hi
    have hpos := h (-i) hi'
    omega

/-- If every exponent in the support of `g : R[T;T⁻¹]` is strictly positive, then the constant
term of `g ^ n` vanishes for every `n ≥ 1`. -/
theorem coeff_zero_pow_eq_zero_of_forall_pos {g : R[T;T⁻¹]}
    (hg : ∀ i ∈ g.coeff.support, 0 < i) {n : ℕ} (hn : 1 ≤ n) :
    (g ^ n).coeff 0 = 0 := by
  by_contra hne
  exact lt_irrefl (0 : ℤ) (forall_pos_support_pow hg n hn 0 (Finsupp.mem_support_iff.mpr hne))

/-- If every exponent in the support of `g : R[T;T⁻¹]` is strictly negative, then the constant
term of `g ^ n` vanishes for every `n ≥ 1`. -/
theorem coeff_zero_pow_eq_zero_of_forall_neg {g : R[T;T⁻¹]}
    (hg : ∀ i ∈ g.coeff.support, i < 0) {n : ℕ} (hn : 1 ≤ n) :
    (g ^ n).coeff 0 = 0 := by
  have h0 := coeff_zero_pow_eq_zero_of_forall_pos ((forall_neg_iff_invert_forall_pos g).mp hg) hn
  rwa [← map_pow, invert_apply, neg_zero] at h0

end CommSemiring

section NoZeroDivisors

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

omit [NoZeroDivisors R] in
private lemma coeff_mul_add_of_bddBelow {p q : R[T;T⁻¹]} {a b : ℤ}
    (hp : ∀ i ∈ p.coeff.support, a ≤ i) (hq : ∀ j ∈ q.coeff.support, b ≤ j) :
    (∀ k ∈ (p * q).coeff.support, a + b ≤ k) ∧
      (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hk) with
      ⟨i, hi, j, hj, rfl⟩
    exact add_le_add (hp i hi) (hq j hj)
  · refine AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun i j hi hj hij ↦ ?_
    have hi' := hp i hi
    have hj' := hq j hj
    exact ⟨by omega, by omega⟩

omit [NoZeroDivisors R] in
private lemma coeff_pow_min'_and_le {g : R[T;T⁻¹]} (hne : g.coeff.support.Nonempty) :
    ∀ k : ℕ, (∀ i ∈ (g ^ k).coeff.support, (k : ℤ) * g.coeff.support.min' hne ≤ i) ∧
      (g ^ k).coeff ((k : ℤ) * g.coeff.support.min' hne) =
        (g.coeff (g.coeff.support.min' hne)) ^ k
  | 0 => by
    refine ⟨fun i hi ↦ ?_, by simp⟩
    have hi0 : i = 0 := by
      simpa only [pow_zero, ← single_zero_one_eq_one, AddMonoidAlgebra.coeff_single,
        Finset.mem_singleton] using
        Finsupp.support_single_subset (a := (0 : ℤ)) (b := (1 : R)) hi
    simp [hi0]
  | k + 1 => by
    obtain ⟨ihle, ihc⟩ := coeff_pow_min'_and_le hne k
    obtain ⟨hle, hc⟩ := coeff_mul_add_of_bddBelow (b := g.coeff.support.min' hne) ihle
      fun j hj ↦ g.coeff.support.min'_le j hj
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ⟨hle, by rw [hc, ihc, pow_succ]⟩

/-- Over a commutative ring without zero divisors, `g ^ B` (`B ≥ 1`) has strictly positive
support if and only if `g` does. -/
theorem forall_pos_of_pow {g : R[T;T⁻¹]} {B : ℕ} (hB : 1 ≤ B) :
    (∀ i ∈ (g ^ B).coeff.support, 0 < i) ↔ ∀ i ∈ g.coeff.support, 0 < i := by
  refine ⟨fun hpow ↦ ?_, fun hg ↦ forall_pos_support_pow hg B hB⟩
  by_cases hne : g.coeff.support.Nonempty
  · set m := g.coeff.support.min' hne
    have hcm : g.coeff m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
    have hpow_ne : (g ^ B).coeff ((B : ℤ) * m) ≠ 0 := by
      rw [(coeff_pow_min'_and_le hne B).2]
      exact pow_ne_zero B hcm
    have hpos_Bm : 0 < (B : ℤ) * m := hpow _ (Finsupp.mem_support_iff.mpr hpow_ne)
    have hm_pos : 0 < m := pos_of_mul_pos_right hpos_Bm (by omega : (0 : ℤ) ≤ B)
    intro i hi
    exact lt_of_lt_of_le hm_pos (Finset.min'_le _ i hi)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    intro i hi
    rw [hne] at hi
    exact absurd hi (Finset.notMem_empty i)

/-- Over a commutative ring without zero divisors, `g ^ B` (`B ≥ 1`) has strictly negative
support if and only if `g` does. -/
theorem forall_neg_of_pow {g : R[T;T⁻¹]} {B : ℕ} (hB : 1 ≤ B) :
    (∀ i ∈ (g ^ B).coeff.support, i < 0) ↔ ∀ i ∈ g.coeff.support, i < 0 := by
  rw [forall_neg_iff_invert_forall_pos, map_pow, forall_neg_iff_invert_forall_pos]
  exact forall_pos_of_pow hB

/-- Over a commutative ring without zero divisors, `g ^ B` (`B ≥ 1`) has single-sided nonzero
support if and only if `g` does. -/
theorem forall_pos_or_forall_neg_of_pow {g : R[T;T⁻¹]} {B : ℕ} (hB : 1 ≤ B) :
    ((∀ i ∈ (g ^ B).coeff.support, 0 < i) ∨ (∀ i ∈ (g ^ B).coeff.support, i < 0)) ↔
      (∀ i ∈ g.coeff.support, 0 < i) ∨ (∀ i ∈ g.coeff.support, i < 0) :=
  or_congr (forall_pos_of_pow hB) (forall_neg_of_pow hB)

end NoZeroDivisors

end SupportSign

section CharP

/-- Over a commutative ring of prime characteristic `p`, the constant term of `g ^ p` equals
`(g.coeff 0) ^ p`. -/
theorem coeff_zero_pow_prime_of_charP {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (g : R[T;T⁻¹]) : (g ^ p).coeff 0 = (g.coeff 0) ^ p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hadd : ∀ x y : R[T;T⁻¹], (x + y) ^ p = x ^ p + y ^ p := fun x y ↦ by
    have h0 : (p : R[T;T⁻¹]) = 0 := by
      rw [← map_natCast (C : R →+* R[T;T⁻¹]) p, CharP.cast_eq_zero, map_zero]
    rw [add_pow_prime_eq' hp, h0, zero_mul, add_zero]
  induction g using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    rw [hadd, AddMonoidAlgebra.coeff_add, add_apply, hx, hy,
      AddMonoidAlgebra.coeff_add, add_apply, add_pow_char]
  | C_mul_T n a =>
    rw [mul_pow, ← map_pow, T_pow]
    by_cases hn : n = 0
    · subst hn
      rw [mul_zero, T_zero, mul_one, mul_one, C_apply, C_apply, ite_eq_left rfl, ite_eq_left rfl]
    · have hpn : (p : ℤ) * n ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) hn
      have h0 : ((C a * T n : R[T;T⁻¹]).coeff 0) = 0 := by
        rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right (Ne.symm hn)]
      rw [h0, zero_pow hp.ne_zero, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, ite_eq_right hpn.symm]

end CharP

/-! ### Private Hensel Factorization and Logarithmic-Derivative Machinery -/

section HenselPrivate

open Polynomial

private noncomputable def henselStep {K : Type*} [CommRing K] (f : K[X]) (a : ℕ) :
    ℕ → K[X] × K[X] :=
  Nat.lt_wfRel.wf.fix fun k rec ↦
    match k with
    | 0 => (X ^ a, 1)
    | k + 1 =>
      let err := (if k = 0 then -f else 0) -
        ∑ i : Fin k,
          (rec (i.val + 1) (Nat.add_lt_add_right i.isLt 1)).1 *
            (rec (k - i.val) (Nat.lt_succ_of_le (Nat.sub_le k i.val))).2
      (err %ₘ X ^ a, err /ₘ X ^ a)

private noncomputable def henselA {K : Type*} [CommRing K] (f : K[X]) (a k : ℕ) : K[X] :=
  (henselStep f a k).1

private noncomputable def henselB {K : Type*} [CommRing K] (f : K[X]) (a k : ℕ) : K[X] :=
  (henselStep f a k).2

private lemma henselA_zero {K : Type*} [CommRing K] (f : K[X]) (a : ℕ) :
    henselA f a 0 = X ^ a := by
  simp [henselA, henselStep, WellFounded.fix_eq]

private lemma henselB_zero {K : Type*} [CommRing K] (f : K[X]) (a : ℕ) :
    henselB f a 0 = 1 := by
  simp [henselB, henselStep, WellFounded.fix_eq]

private noncomputable def henselErr {K : Type*} [CommRing K] (f : K[X]) (a k : ℕ) : K[X] :=
  (if k = 0 then -f else 0) -
    ∑ i ∈ Finset.Ico 1 (k + 1), henselA f a i * henselB f a (k + 1 - i)

private lemma henselErr_eq_fin_sum {K : Type*} [CommRing K] (f : K[X]) (a k : ℕ) :
    henselErr f a k = (if k = 0 then -f else 0) -
      ∑ i : Fin k, henselA f a (i.val + 1) * henselB f a (k - i.val) := by
  rw [henselErr, Finset.sum_Ico_eq_sum_range,
    ← Finset.sum_range fun i : ℕ ↦ henselA f a (i + 1) * henselB f a (k - i)]
  simp only [Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm 1 i, Nat.add_sub_add_right]

private lemma henselA_succ {K : Type*} [CommRing K] (f : K[X]) (a k : ℕ) :
    henselA f a (k + 1) = henselErr f a k %ₘ X ^ a := by
  rw [henselA, henselStep, WellFounded.fix_eq]
  dsimp only
  rw [henselErr_eq_fin_sum]
  rfl

private lemma henselB_succ {K : Type*} [CommRing K] (f : K[X]) (a k : ℕ) :
    henselB f a (k + 1) = henselErr f a k /ₘ X ^ a := by
  rw [henselB, henselStep, WellFounded.fix_eq]
  dsimp only
  rw [henselErr_eq_fin_sum]
  rfl

private lemma henselA_natDegree_lt {K : Type*} [Field K] (f : K[X]) {a : ℕ} (ha : 1 ≤ a) :
    ∀ {k : ℕ}, 1 ≤ k → (henselA f a k).natDegree < a
  | 0, hk => by omega
  | k + 1, _ => by
    rw [henselA_succ]
    have hne : (X ^ a : K[X]) ≠ 1 := by
      intro h
      have hd := congrArg Polynomial.natDegree h
      simp only [natDegree_X_pow, natDegree_one] at hd
      omega
    simpa using natDegree_modByMonic_lt (henselErr f a k) (monic_X_pow a) hne

private lemma sum_henselA_mul_henselB {K : Type*} [CommRing K] (f : K[X]) (a : ℕ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), henselA f a i * henselB f a (k - i) =
      if k = 0 then X ^ a else if k = 1 then -f else 0
  | 0 => by simp [henselA_zero, henselB_zero]
  | k + 1 => by
    rw [Finset.sum_range_succ, Nat.sub_self, henselB_zero, mul_one, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k), Nat.sub_zero, henselA_zero, henselA_succ,
      henselB_succ]
    have herr : (∑ i ∈ Finset.Ico 1 (k + 1), henselA f a i * henselB f a (k + 1 - i)) =
        (if k = 0 then -f else 0) - henselErr f a k := by
      rw [henselErr, sub_sub_cancel]
    have hsum : X ^ a * (henselErr f a k /ₘ X ^ a) +
        (∑ i ∈ Finset.Ico 1 (k + 1), henselA f a i * henselB f a (k + 1 - i)) +
        henselErr f a k %ₘ X ^ a = (if k = 0 then -f else 0) := by
      rw [herr]
      have hmod := modByMonic_add_div (henselErr f a k) (X ^ a : K[X])
      calc
        X ^ a * (henselErr f a k /ₘ X ^ a) + ((if k = 0 then -f else 0) - henselErr f a k) +
            henselErr f a k %ₘ X ^ a
          = (if k = 0 then -f else 0) - henselErr f a k +
              (henselErr f a k %ₘ X ^ a + X ^ a * (henselErr f a k /ₘ X ^ a)) := by ring
        _ = if k = 0 then -f else 0 := by rw [hmod]; ring
    rw [hsum]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]

private lemma henselB_one_coeff_b {K : Type*} [Field K] {f : K[X]} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hdeg : f.natDegree = a + b) :
    (henselB f a 1).natDegree = b ∧ (henselB f a 1).coeff b = -f.leadingCoeff := by
  have h1 : henselB f a 1 = (-f) /ₘ X ^ a := by rw [henselB_succ, henselErr]; simp
  rw [h1]
  have hdeg_neg : (-f).natDegree = a + b := by simpa using hdeg
  have hnd : ((-f) /ₘ X ^ a).natDegree = b := by
    rw [natDegree_divByMonic (-f) (monic_X_pow a), hdeg_neg, natDegree_X_pow]
    omega
  refine ⟨hnd, ?_⟩
  have hcoeff := congrArg (fun p : K[X] ↦ p.coeff (a + b)) (modByMonic_add_div (-f) (X ^ a : K[X]))
  have hrem_deg : ((-f) %ₘ X ^ a).natDegree < a := by
    have hne : (X ^ a : K[X]) ≠ 1 := by
      intro h
      have hd := congrArg Polynomial.natDegree h
      simp only [natDegree_X_pow, natDegree_one] at hd
      omega
    simpa using natDegree_modByMonic_lt (-f) (monic_X_pow a) hne
  have hrem_c : ((-f) %ₘ X ^ a).coeff (a + b) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_add, hrem_c, zero_add, add_comm a b, coeff_X_pow_mul, coeff_neg,
    ← add_comm a b, ← hdeg] at hcoeff
  exact hcoeff

private lemma henselB_degree_lt {K : Type*} [Field K] {f : K[X]} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hdeg : f.natDegree = a + b) :
    ∀ k : ℕ, 2 ≤ k → (henselB f a k).degree < (b : WithBot ℕ) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | k
    · omega
    · have herr_deg : (henselErr f a k).degree < ((a + b : ℕ) : WithBot ℕ) := by
        rw [henselErr, ite_eq_right (by omega), zero_sub, degree_neg]
        refine (degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (a + b))).mpr ?_
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hik : i < k + 1 := (Finset.mem_Ico.mp hi).2
        have hA_deg : (henselA f a i).degree < (a : WithBot ℕ) := by
          by_cases hA0 : henselA f a i = 0
          · rw [hA0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe a
          · rw [degree_eq_natDegree hA0]
            exact WithBot.coe_lt_coe.mpr (henselA_natDegree_lt f ha hi1)
        by_cases hB0 : henselB f a (k + 1 - i) = 0
        · rw [hB0, mul_zero, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe (a + b)
        · have hB_deg : (henselB f a (k + 1 - i)).degree ≤ (b : WithBot ℕ) := by
            rcases Nat.lt_trichotomy (k + 1 - i) 1 with hlt | heq | hgt
            · omega
            · rw [heq]
              exact degree_le_of_natDegree_le (henselB_one_coeff_b ha hb hdeg).1.le
            · exact (ih (k + 1 - i) (by omega) (by omega)).le
          calc
            (henselA f a i * henselB f a (k + 1 - i)).degree ≤
                (henselA f a i).degree + (henselB f a (k + 1 - i)).degree := degree_mul_le _ _
            _ < (a : WithBot ℕ) + (b : WithBot ℕ) :=
                WithBot.add_lt_add_of_lt_of_le (mt degree_eq_bot.mp hB0) hA_deg hB_deg
            _ = ((a + b : ℕ) : WithBot ℕ) := by norm_cast
      rw [henselB_succ]
      by_cases hdiv0 : henselErr f a k /ₘ X ^ a = 0
      · rw [hdiv0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe b
      · have herr0 : henselErr f a k ≠ 0 := fun h0 ↦ hdiv0 (by rw [h0, zero_divByMonic])
        rw [degree_eq_natDegree hdiv0, natDegree_divByMonic _ (monic_X_pow a), natDegree_X_pow]
        have herr_nd : (henselErr f a k).natDegree < a + b := by
          rw [degree_eq_natDegree herr0] at herr_deg
          exact WithBot.coe_lt_coe.mp herr_deg
        have hsub : (henselErr f a k).natDegree - a < b := by omega
        exact_mod_cast hsub

private lemma henselB_natDegree_le {K : Type*} [Field K] {f : K[X]} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hdeg : f.natDegree = a + b) (k : ℕ) :
    (henselB f a k).natDegree ≤ b := by
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have : k = 0 := by omega
    subst this
    simp [henselB_zero]
  · subst hk1
    exact (henselB_one_coeff_b ha hb hdeg).1.le
  · exact natDegree_le_of_degree_le (henselB_degree_lt ha hb hdeg k hk2).le

private noncomputable def laurentPSConstTerm {K : Type*} [CommRing K] :
    PowerSeries (K[T;T⁻¹]) →+ PowerSeries K where
  toFun F := PowerSeries.mk fun k ↦ (PowerSeries.coeff k F).coeff 0
  map_zero' := by apply PowerSeries.ext; intro k; simp
  map_add' F G := by apply PowerSeries.ext; intro k; simp

private lemma laurentPSConstTerm_apply {K : Type*} [CommRing K]
    (F : PowerSeries (K[T;T⁻¹])) (k : ℕ) :
    PowerSeries.coeff k (laurentPSConstTerm F) = (PowerSeries.coeff k F).coeff 0 := by
  simp [laurentPSConstTerm]

private lemma laurentPSConstTerm_one {K : Type*} [CommRing K] :
    laurentPSConstTerm (1 : PowerSeries (K[T;T⁻¹])) = 1 := by
  apply PowerSeries.ext
  intro k
  rw [laurentPSConstTerm_apply, PowerSeries.coeff_one, PowerSeries.coeff_one]
  split_ifs <;> simp

private lemma laurentPSConstTerm_derivative {K : Type*} [CommRing K]
    (F : PowerSeries (K[T;T⁻¹])) :
    laurentPSConstTerm (PowerSeries.derivative F) =
      PowerSeries.derivative (laurentPSConstTerm F) := by
  apply PowerSeries.ext
  intro k
  rw [laurentPSConstTerm_apply, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    laurentPSConstTerm_apply, mul_comm ((PowerSeries.coeff (k + 1)) F), ← Nat.cast_add_one k,
    AddMonoidAlgebra.coeff_natCast_mul, Nat.cast_add_one, mul_comm]

private lemma laurentPSConstTerm_eq_zero_of_forall_neg {K : Type*} [CommRing K]
    {F : PowerSeries (K[T;T⁻¹])}
    (hF : ∀ k : ℕ, ∀ i ∈ (PowerSeries.coeff k F).coeff.support, i < 0) :
    laurentPSConstTerm F = 0 := by
  apply PowerSeries.ext
  intro k
  rw [laurentPSConstTerm_apply, map_zero (PowerSeries.coeff k)]
  by_contra hne
  exact lt_irrefl (0 : ℤ) (hF k 0 (Finsupp.mem_support_iff.mpr hne))

private lemma laurent_coeff_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[T;T⁻¹]) (d : ℤ) :
    (∑ p ∈ s, f p).coeff d = ∑ p ∈ s, (f p).coeff d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma laurentPSConstTerm_mul_of_nonneg {K : Type*} [CommRing K]
    {F G : PowerSeries (K[T;T⁻¹])}
    (hF : ∀ k : ℕ, ∀ i ∈ (PowerSeries.coeff k F).coeff.support, 0 ≤ i)
    (hG : ∀ k : ℕ, ∀ j ∈ (PowerSeries.coeff k G).coeff.support, 0 ≤ j) :
    laurentPSConstTerm (F * G) = laurentPSConstTerm F * laurentPSConstTerm G := by
  apply PowerSeries.ext
  intro k
  rw [laurentPSConstTerm_apply, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    laurent_coeff_finset_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [laurentPSConstTerm_apply, laurentPSConstTerm_apply]
  simpa only [zero_add] using
    AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd (f := PowerSeries.coeff ij.1 F)
      (g := PowerSeries.coeff ij.2 G) (a0 := 0) (b0 := 0) fun i j hi hj h0 ↦
        ⟨by have := hF ij.1 i hi; have := hG ij.2 j hj; omega,
         by have := hF ij.1 i hi; have := hG ij.2 j hj; omega⟩

private lemma laurentPS_coeff_sum_support_subset {K : Type*} [CommRing K] {ι : Type*}
    (s : Finset ι) (f : ι → K[T;T⁻¹]) :
    (∑ p ∈ s, f p).coeff.support ⊆ s.biUnion fun p ↦ (f p).coeff.support := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finset.biUnion_insert]
    exact Finsupp.support_add.trans (Finset.union_subset_union Finset.Subset.rfl ih)

private lemma laurentPS_mul_forall_neg_left {K : Type*} [CommRing K]
    {F G : PowerSeries (K[T;T⁻¹])}
    (hF : ∀ k : ℕ, ∀ i ∈ (PowerSeries.coeff k F).coeff.support, i < 0)
    (hG : ∀ k : ℕ, ∀ j ∈ (PowerSeries.coeff k G).coeff.support, j ≤ 0) :
    ∀ k : ℕ, ∀ i ∈ (PowerSeries.coeff k (F * G)).coeff.support, i < 0 := by
  intro k i hi
  rw [PowerSeries.coeff_mul] at hi
  rcases Finset.mem_biUnion.mp (laurentPS_coeff_sum_support_subset _ _ hi) with ⟨p, _, hp⟩
  rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hp) with
    ⟨a, ha, b, hb, rfl⟩
  exact add_lt_add_of_lt_of_le (hF p.1 a ha) (hG p.2 b hb)

private lemma laurentPS_invOfUnit_support_prop {K : Type*} [CommRing K] (P : ℤ → Prop)
    (hP0 : P 0) (hPadd : ∀ x y : ℤ, P x → P y → P (x + y)) {F : PowerSeries (K[T;T⁻¹])}
    (hF : ∀ k : ℕ, ∀ i ∈ (PowerSeries.coeff k F).coeff.support, P i) :
    ∀ k : ℕ, ∀ i ∈ (PowerSeries.coeff k (F.invOfUnit 1)).coeff.support, P i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi
    rw [PowerSeries.coeff_invOfUnit] at hi
    rcases k with _ | k
    · simp only [↓reduceIte, Units.val_one, inv_one, ← single_zero_one_eq_one,
        AddMonoidAlgebra.coeff_single] at hi
      have hi0 : i = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hi)
      exact hi0 ▸ hP0
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Units.val_one,
        inv_one, neg_mul, one_mul, AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] at hi
      rcases Finset.mem_biUnion.mp (laurentPS_coeff_sum_support_subset _ _ hi) with
        ⟨x, _, hxi⟩
      split_ifs at hxi with hlt
      · rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hxi) with
          ⟨a, ha, b, hb, rfl⟩
        exact hPadd a b (hF x.1 a ha) (ih x.2 hlt b hb)
      · simp at hxi

private lemma toLaurent_support_nonneg {K : Type*} [CommRing K] (p : K[X]) :
    ∀ i ∈ p.toLaurent.coeff.support, 0 ≤ i := by
  intro i hi
  rw [support_coeff_toLaurent, Finset.mem_map] at hi
  rcases hi with ⟨m, _, rfl⟩
  exact Int.natCast_nonneg m

private lemma henselB_eval_zero_eq_zero {K : Type*} [Field K] [CharZero K]
    {g : K[T;T⁻¹]} (hg : ∀ n : ℕ, 1 ≤ n → (g ^ n).coeff 0 = 0)
    {f : K[X]} {a : ℕ} (ha : 1 ≤ a) (hf : f.toLaurent = T (a : ℤ) * g) :
    ∀ k : ℕ, 1 ≤ k → (henselB f a k).eval 0 = 0 := by
  let A_ps : PowerSeries (K[T;T⁻¹]) := PowerSeries.mk fun k ↦ (henselA f a k).toLaurent * T (-a : ℤ)
  let B_ps : PowerSeries (K[T;T⁻¹]) := PowerSeries.mk fun k ↦ (henselB f a k).toLaurent
  let G_inv : PowerSeries (K[T;T⁻¹]) := PowerSeries.mk fun k ↦ g ^ k
  have hAB : A_ps * B_ps = 1 - PowerSeries.C g * PowerSeries.X := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [A_ps, B_ps, PowerSeries.coeff_mk]
    have hmul : ∑ i ∈ Finset.range (k + 1),
        (henselA f a i).toLaurent * T (-a : ℤ) * (henselB f a (k - i)).toLaurent =
        T (-a : ℤ) *
          (∑ i ∈ Finset.range (k + 1), henselA f a i * henselB f a (k - i)).toLaurent := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      ring
    rw [hmul, sum_henselA_mul_henselB, map_sub]
    rcases k with _ | _ | k
    · simp only [↓reduceIte, toLaurent_X_pow]
      rw [← T_add, neg_add_cancel, T_zero]
      simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, map_neg, hf]
      rw [mul_neg, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
      simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.reduceEqDiff,
        map_zero, mul_zero, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      simp
  have hGinv : (1 - PowerSeries.C g * PowerSeries.X) * G_inv = 1 := by
    apply PowerSeries.ext
    intro k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    rcases k with _ | k
    · simp [G_inv]
    · rw [mul_assoc]
      simp [G_inv, pow_succ']
  have hA0 : PowerSeries.constantCoeff A_ps = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [A_ps, PowerSeries.coeff_mk, henselA_zero, toLaurent_X_pow]
    rw [← T_add, add_neg_cancel, T_zero]
  have hB0 : PowerSeries.constantCoeff B_ps = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [B_ps, henselB_zero]
  have hlog :
      PowerSeries.derivative A_ps * A_ps.invOfUnit 1 +
        PowerSeries.derivative B_ps * B_ps.invOfUnit 1 =
      -(PowerSeries.C g * G_inv) := by
    have hderiv := congrArg PowerSeries.derivative hAB
    rw [PowerSeries.derivative.leibniz, map_sub, PowerSeries.derivative_one, zero_sub,
      PowerSeries.derivative.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one] at hderiv
    have hmul := congrArg (· * (A_ps.invOfUnit 1 * B_ps.invOfUnit 1)) hderiv
    have hinvAB : A_ps.invOfUnit 1 * B_ps.invOfUnit 1 = G_inv := by
      calc
        A_ps.invOfUnit 1 * B_ps.invOfUnit 1 =
            (A_ps.invOfUnit 1 * B_ps.invOfUnit 1) *
              ((1 - PowerSeries.C g * PowerSeries.X) * G_inv) := by
          rw [hGinv, mul_one]
        _ = ((A_ps * A_ps.invOfUnit 1) * (B_ps * B_ps.invOfUnit 1)) * G_inv := by
          rw [← hAB]; ring
        _ = G_inv := by
          rw [PowerSeries.mul_invOfUnit _ 1 hA0, PowerSeries.mul_invOfUnit _ 1 hB0]
          ring
    have h1 : A_ps * A_ps.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit _ 1 hA0
    have h2 : B_ps * B_ps.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit _ 1 hB0
    calc
      PowerSeries.derivative A_ps * A_ps.invOfUnit 1 +
          PowerSeries.derivative B_ps * B_ps.invOfUnit 1 =
          PowerSeries.derivative A_ps * A_ps.invOfUnit 1 * (B_ps * B_ps.invOfUnit 1) +
            PowerSeries.derivative B_ps * B_ps.invOfUnit 1 * (A_ps * A_ps.invOfUnit 1) := by
        rw [h1, h2, mul_one, mul_one]
      _ = (A_ps * PowerSeries.derivative B_ps + B_ps * PowerSeries.derivative A_ps) *
          (A_ps.invOfUnit 1 * B_ps.invOfUnit 1) := by ring
      _ = (-PowerSeries.C g) * (A_ps.invOfUnit 1 * B_ps.invOfUnit 1) := hmul
      _ = -(PowerSeries.C g * G_inv) := by rw [hinvAB, neg_mul]
  have hAneg : ∀ k : ℕ, 1 ≤ k → ∀ i ∈ (PowerSeries.coeff k A_ps).coeff.support, i < 0 := by
    intro k hk i hi
    simp only [A_ps, PowerSeries.coeff_mk] at hi
    have hshift : i + a ∈ (henselA f a k).toLaurent.coeff.support := by
      simpa only [Finsupp.mem_support_iff, coeff_mul_T, sub_neg_eq_add] using hi
    rw [support_coeff_toLaurent, Finset.mem_map] at hshift
    rcases hshift with ⟨m, hm, hm_eq⟩
    have hm_lt : m < a := by
      have hne : henselA f a k ≠ 0 := fun h0 ↦ by simp [h0] at hm
      exact lt_of_le_of_lt (le_natDegree_of_mem_supp _ hm) (henselA_natDegree_lt f ha hk)
    have hmeq : (m : ℤ) = i + a := hm_eq
    omega
  have hAnonpos : ∀ k : ℕ, ∀ i ∈ (PowerSeries.coeff k A_ps).coeff.support, i ≤ 0 := by
    intro k i hi
    rcases k with _ | k
    · simp only [A_ps, PowerSeries.coeff_mk, henselA_zero, toLaurent_X_pow] at hi
      rw [← T_add, add_neg_cancel, T_zero] at hi
      have hi0 : i = 0 := Finset.mem_singleton.mp (by simpa [coeff_one] using hi)
      omega
    · exact (hAneg (k + 1) (by omega) i hi).le
  have hA_d_neg :
      ∀ k : ℕ, ∀ i ∈ (PowerSeries.coeff k (PowerSeries.derivative A_ps)).coeff.support, i < 0 := by
    intro k i hi
    rw [PowerSeries.coeff_derivative] at hi
    have hi' : i ∈ (PowerSeries.coeff (k + 1) A_ps).coeff.support := by
      by_contra h0
      rw [Finsupp.mem_support_iff] at hi
      apply hi
      rw [mul_comm, ← Nat.cast_add_one k, AddMonoidAlgebra.coeff_natCast_mul]
      simp [Finsupp.notMem_support_iff.mp h0]
    exact hAneg (k + 1) (by omega) i hi'
  have hAinv_nonpos := laurentPS_invOfUnit_support_prop (· ≤ 0) le_rfl
    (fun _ _ hx hy ↦ add_nonpos hx hy) hAnonpos
  have hCT_A : laurentPSConstTerm (PowerSeries.derivative A_ps * A_ps.invOfUnit 1) = 0 :=
    laurentPSConstTerm_eq_zero_of_forall_neg (laurentPS_mul_forall_neg_left hA_d_neg hAinv_nonpos)
  have hB_nonneg : ∀ k : ℕ, ∀ i ∈ (PowerSeries.coeff k B_ps).coeff.support, 0 ≤ i := by
    intro k i hi
    simp only [B_ps, PowerSeries.coeff_mk] at hi
    exact toLaurent_support_nonneg _ i hi
  have hBd_nonneg :
      ∀ k : ℕ, ∀ i ∈ (PowerSeries.coeff k (PowerSeries.derivative B_ps)).coeff.support, 0 ≤ i := by
    intro k i hi
    rw [PowerSeries.coeff_derivative] at hi
    have hi' : i ∈ (PowerSeries.coeff (k + 1) B_ps).coeff.support := by
      by_contra h0
      rw [Finsupp.mem_support_iff] at hi
      apply hi
      rw [mul_comm, ← Nat.cast_add_one k, AddMonoidAlgebra.coeff_natCast_mul]
      simp [Finsupp.notMem_support_iff.mp h0]
    exact hB_nonneg (k + 1) i hi'
  have hBinv_nonneg := laurentPS_invOfUnit_support_prop (0 ≤ ·) le_rfl
    (fun _ _ hx hy ↦ add_nonneg hx hy) hB_nonneg
  have hCT_rhs : laurentPSConstTerm (-(PowerSeries.C g * G_inv)) = 0 := by
    apply PowerSeries.ext
    intro k
    rw [laurentPSConstTerm_apply, map_neg, AddMonoidAlgebra.coeff_neg, neg_apply,
      PowerSeries.coeff_C_mul]
    simp [G_inv, ← pow_succ', hg (k + 1) (by omega)]
  have hCT_log := congrArg laurentPSConstTerm hlog
  rw [map_add, hCT_A, zero_add, hCT_rhs,
    laurentPSConstTerm_mul_of_nonneg hBd_nonneg hBinv_nonneg,
    laurentPSConstTerm_derivative] at hCT_log
  have hCT_prod : laurentPSConstTerm B_ps * laurentPSConstTerm (B_ps.invOfUnit 1) = 1 := by
    rw [← laurentPSConstTerm_mul_of_nonneg hB_nonneg hBinv_nonneg,
      PowerSeries.mul_invOfUnit _ 1 hB0, laurentPSConstTerm_one]
  have hderiv_b0 : PowerSeries.derivative (laurentPSConstTerm B_ps) = 0 := by
    calc
      PowerSeries.derivative (laurentPSConstTerm B_ps) =
          PowerSeries.derivative (laurentPSConstTerm B_ps) *
            (laurentPSConstTerm (B_ps.invOfUnit 1) * laurentPSConstTerm B_ps) := by
        rw [mul_comm (laurentPSConstTerm (B_ps.invOfUnit 1)), hCT_prod, mul_one]
      _ = (PowerSeries.derivative (laurentPSConstTerm B_ps) *
            laurentPSConstTerm (B_ps.invOfUnit 1)) * laurentPSConstTerm B_ps := by ring
      _ = 0 := by rw [hCT_log, zero_mul]
  intro k hk
  rcases k with _ | k
  · omega
  · have hc := congrArg (PowerSeries.coeff k) hderiv_b0
    rw [PowerSeries.coeff_derivative, map_zero, mul_eq_zero, ← Nat.cast_add_one k,
      Nat.cast_eq_zero] at hc
    have hck : PowerSeries.coeff (k + 1) (laurentPSConstTerm B_ps) = 0 :=
      hc.resolve_right (Nat.succ_ne_zero k)
    rw [laurentPSConstTerm_apply] at hck
    dsimp only [B_ps] at hck
    rw [PowerSeries.coeff_mk, coeff_toLaurent, show (0 : ℤ) = Nat.castEmbedding (0 : ℕ) from rfl,
      Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective] at hck
    change (henselB f a (k + 1)).coeff 0 = 0 at hck
    rwa [← coeff_zero_eq_eval_zero]

end HenselPrivate

/-! ### Private Symmetric Subset-Product Resultants and Splitting Bridges -/

section SubsetProdPrivate

open Polynomial

private noncomputable def subsetProdSymPoly (n b : ℕ) :
    (MvPolynomial (Fin n) ℤ)[X] :=
  ∏ J ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
    (Polynomial.X - Polynomial.C (∏ i ∈ J, -MvPolynomial.X i))

private lemma subsetProdSymPoly_natDegree_le (n b : ℕ) :
    (subsetProdSymPoly n b).natDegree ≤ n.choose b := by
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, le_rfl]

private lemma subsetProdSymPoly_coeff_isSymmetric (n b k : ℕ) :
    ((subsetProdSymPoly n b).coeff k).IsSymmetric := by
  intro σ
  have hmap :
      (subsetProdSymPoly n b).map (MvPolynomial.rename σ).toRingHom = subsetProdSymPoly n b := by
    rw [subsetProdSymPoly, Polynomial.map_prod]
    refine Finset.prod_bij (fun J _ ↦ J.map σ.toEmbedding)
      (fun J hJ ↦ by
        rcases Finset.mem_powersetCard.mp hJ with ⟨_, hcard⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hcard]⟩)
      (fun J₁ _ J₂ _ h ↦ Finset.map_injective σ.toEmbedding h)
      (fun J hJ ↦ by
        rcases Finset.mem_powersetCard.mp hJ with ⟨_, hcard⟩
        refine ⟨J.map σ.symm.toEmbedding,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hcard]⟩, ?_⟩
        ext x
        simp)
      (fun J _ ↦ by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod, map_neg,
          MvPolynomial.rename_X, Finset.prod_map, Equiv.coe_toEmbedding])
  have hc := congrArg (fun p : (MvPolynomial (Fin n) ℤ)[X] ↦ p.coeff k) hmap
  simpa only [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hc

private noncomputable def subsetProdEsymm (n b k : ℕ) : MvPolynomial (Fin n) ℤ :=
  (MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)).symm
    ⟨(subsetProdSymPoly n b).coeff k, subsetProdSymPoly_coeff_isSymmetric n b k⟩

private lemma aeval_esymm_subsetProdEsymm (n b k : ℕ) :
    MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℤ (i.val + 1))
        (subsetProdEsymm n b k) = (subsetProdSymPoly n b).coeff k := by
  have h := (MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)).apply_symm_apply
    ⟨(subsetProdSymPoly n b).coeff k, subsetProdSymPoly_coeff_isSymmetric n b k⟩
  have hval := congrArg Subtype.val h
  simpa only [subsetProdEsymm, MvPolynomial.esymmAlgEquiv_apply,
    MvPolynomial.esymmAlgHom_apply] using hval

private noncomputable def subsetProdResultant {R : Type*} [CommRing R]
    (n b : ℕ) (P : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (n.choose b + 1),
    Polynomial.C (MvPolynomial.eval₂Hom (Int.castRingHom R)
      (fun i : Fin n ↦ (-1) ^ (i.val + 1) * P.coeff (n - (i.val + 1)))
      (subsetProdEsymm n b k)) * Polynomial.X ^ k

private lemma subsetProdResultant_map {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (n b : ℕ) (P : R[X]) :
    (subsetProdResultant n b P).map ψ = subsetProdResultant n b (P.map ψ) := by
  simp only [subsetProdResultant, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
  rw [RingHom.ext_int (ψ.comp (Int.castRingHom R)) (Int.castRingHom S)]
  congr 1
  ext i
  simp [coeff_map]

private lemma multiset_exists_subset_map_of_le {α β : Type*} (r : α → β) :
    ∀ (m : Multiset β) {s : Finset α}, m ≤ s.val.map r →
      ∃ t ⊆ s, t.val.map r = m := by
  classical
  intro m
  induction m using Multiset.induction with
  | empty =>
    intro s _
    exact ⟨∅, Finset.empty_subset s, by simp⟩
  | cons a m ih =>
    intro s hle
    have ha : a ∈ s.val.map r := Multiset.mem_of_le hle (Multiset.mem_cons_self a m)
    rcases Multiset.mem_map.mp ha with ⟨x, hx, rfl⟩
    have hs : s.val = x ::ₘ (s.erase x).val := by
      rw [Finset.erase_val, Multiset.cons_erase hx]
    have hle' : m ≤ (s.erase x).val.map r := by
      rw [hs, Multiset.map_cons] at hle
      exact (Multiset.cons_le_cons_iff (r x)).mp hle
    rcases ih hle' with ⟨t, hts, htm⟩
    have hxt : x ∉ t := fun hmem ↦ (Finset.mem_erase.mp (hts hmem)).1 rfl
    refine ⟨insert x t, Finset.insert_subset_iff.mpr ⟨hx, hts.trans (Finset.erase_subset x s)⟩, ?_⟩
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem hxt, Multiset.map_cons, htm]

private lemma exists_fin_roots_map {L : Type*} [Field L] {P : L[X]} {n : ℕ}
    (hsplit : P.Splits) (hdeg : P.natDegree = n) :
    ∃ r : Fin n → L, (Finset.univ : Finset (Fin n)).val.map r = P.roots := by
  have hcard : P.roots.card = n := by rw [← hdeg]; exact splits_iff_card_roots.mp hsplit
  let l := P.roots.toList
  have hlen : l.length = n := by simpa [l] using hcard
  refine ⟨fun i ↦ l[i.val]'(by rw [hlen]; exact i.isLt), ?_⟩
  have hlist : List.ofFn (fun i : Fin n ↦ l[i.val]'(by rw [hlen]; exact i.isLt)) = l := by
    refine List.ext_get (by simp [hlen]) fun i _ _ ↦ by simp
  have hfin : (Finset.univ : Finset (Fin n)).val = Multiset.ofList (List.finRange n) := rfl
  rw [hfin, Multiset.map_coe, ← List.ofFn_eq_map, hlist]
  exact Multiset.coe_toList P.roots

private lemma subsetProdResultant_eq_prod_of_splits {L : Type*} [Field L] {n b : ℕ}
    {P : L[X]} (hmonic : P.Monic) (hdeg : P.natDegree = n) (hsplit : P.Splits)
    {r : Fin n → L} (hr : (Finset.univ : Finset (Fin n)).val.map r = P.roots) :
    subsetProdResultant n b P =
      ∏ J ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
        (Polynomial.X - Polynomial.C (∏ i ∈ J, -r i)) := by
  have hcoeff_esymm : ∀ i : Fin n,
      (-1) ^ (i.val + 1) * P.coeff (n - (i.val + 1)) =
        MvPolynomial.aeval r (MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) := by
    intro i
    have hi_le : n - (i.val + 1) ≤ P.natDegree := by omega
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hsplit hi_le
    rw [hmonic.leadingCoeff, one_mul, hdeg, Nat.sub_sub_self i.isLt] at hvieta
    rw [hvieta, MvPolynomial.aeval_esymm_eq_multiset_esymm, hr]
    calc
      (-1) ^ (i.val + 1) * ((-1) ^ (i.val + 1) * P.roots.esymm (i.val + 1)) =
          ((-1) * (-1)) ^ (i.val + 1) * P.roots.esymm (i.val + 1) := by rw [mul_pow]; ring
      _ = P.roots.esymm (i.val + 1) := by norm_num
  have hfun : (fun i : Fin n ↦ (-1) ^ (i.val + 1) * P.coeff (n - (i.val + 1))) =
      fun i : Fin n ↦ MvPolynomial.aeval r (MvPolynomial.esymm (Fin n) ℤ (i.val + 1)) :=
    funext hcoeff_esymm
  have heval_eq : ∀ k : ℕ,
      MvPolynomial.eval₂Hom (Int.castRingHom L)
        (fun i : Fin n ↦ (-1) ^ (i.val + 1) * P.coeff (n - (i.val + 1))) (subsetProdEsymm n b k) =
      MvPolynomial.eval₂Hom (Int.castRingHom L) r ((subsetProdSymPoly n b).coeff k) := by
    intro k
    rw [hfun]
    have hcomp :
        MvPolynomial.eval₂Hom (Int.castRingHom L)
          (fun i : Fin n ↦ MvPolynomial.aeval r (MvPolynomial.esymm (Fin n) ℤ (i.val + 1)))
          (subsetProdEsymm n b k) =
        MvPolynomial.aeval r
          (MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℤ (i.val + 1))
            (subsetProdEsymm n b k)) := by
      rw [MvPolynomial.coe_eval₂Hom, ← RingHom.ext_int (algebraMap ℤ L) (Int.castRingHom L),
        ← MvPolynomial.aeval_def, ← AlgHom.comp_apply (MvPolynomial.aeval r),
        MvPolynomial.comp_aeval]
    rw [hcomp, aeval_esymm_subsetProdEsymm, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom,
      RingHom.ext_int (algebraMap ℤ L) (Int.castRingHom L)]
  have hrhs_eq :
      ∏ J ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
        (Polynomial.X - Polynomial.C (∏ i ∈ J, -r i)) =
      (subsetProdSymPoly n b).map (MvPolynomial.eval₂Hom (Int.castRingHom L) r) := by
    rw [subsetProdSymPoly, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun J _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp only [MvPolynomial.coe_eval₂Hom, map_prod, map_neg, MvPolynomial.eval₂_X]
  rw [hrhs_eq]
  have hdeg_map :
      ((subsetProdSymPoly n b).map (MvPolynomial.eval₂Hom (Int.castRingHom L) r)).natDegree ≤
        n.choose b :=
    natDegree_map_le.trans (subsetProdSymPoly_natDegree_le n b)
  rw [as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le hdeg_map)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_map, heval_eq k]

private lemma subsetProdResultant_eval_zero_of_dvd {L : Type*} [Field L] {n b : ℕ}
    {P B : L[X]} (hP_monic : P.Monic) (hP_deg : P.natDegree = n) (hP_split : P.Splits)
    (hB_monic : B.Monic) (hB_deg : B.natDegree = b) (hdvd : B ∣ P) :
    (subsetProdResultant n b P).eval (B.eval 0) = 0 := by
  obtain ⟨r, hr⟩ := exists_fin_roots_map hP_split hP_deg
  rw [subsetProdResultant_eq_prod_of_splits hP_monic hP_deg hP_split hr]
  have hB_split : B.Splits := hP_split.of_dvd hP_monic.ne_zero hdvd
  have hB_roots_le : B.roots ≤ (Finset.univ : Finset (Fin n)).val.map r := by
    rw [hr]
    exact roots.le_of_dvd hP_monic.ne_zero hdvd
  obtain ⟨J, _, hJ⟩ := multiset_exists_subset_map_of_le r B.roots hB_roots_le
  have hJ_card : J.card = b := by
    have hc := congrArg Multiset.card hJ
    rw [Multiset.card_map, Finset.card_val, hB_split.natDegree_eq_card_roots.symm, hB_deg] at hc
    exact hc
  have hJ_mem : J ∈ (Finset.univ : Finset (Fin n)).powersetCard b :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ_card⟩
  have hB_eq : B = ∏ i ∈ J, (Polynomial.X - Polynomial.C (r i)) := by
    rw [hB_split.eq_prod_roots_of_monic hB_monic, ← hJ, Multiset.map_map]
    rfl
  have hBeval : B.eval 0 = ∏ i ∈ J, -r i := by
    rw [hB_eq, eval_prod]
    refine Finset.prod_congr rfl fun i _ ↦ by simp
  rw [eval_prod]
  refine Finset.prod_eq_zero hJ_mem ?_
  simp only [eval_sub, eval_X, eval_C, hBeval, sub_self]

private lemma subsetProdResultant_eval_zero_ne_zero {L : Type*} [Field L] {n b : ℕ}
    {P : L[X]} (hP_monic : P.Monic) (hP_deg : P.natDegree = n)
    (hP_split : P.Splits) (hP0 : P.eval 0 ≠ 0) :
    (subsetProdResultant n b P).eval 0 ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_fin_roots_map hP_split hP_deg
  rw [subsetProdResultant_eq_prod_of_splits hP_monic hP_deg hP_split hr, eval_prod]
  intro hprod0
  rw [Finset.prod_eq_zero_iff] at hprod0
  rcases hprod0 with ⟨J, _, hJ0⟩
  simp only [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hJ0
  rw [Finset.prod_eq_zero_iff] at hJ0
  rcases hJ0 with ⟨i, _, hi0⟩
  have hri : r i = 0 := neg_eq_zero.mp hi0
  have hP_eq : P = ∏ j : Fin n, (Polynomial.X - Polynomial.C (r j)) := by
    rw [hP_split.eq_prod_roots_of_monic hP_monic, ← hr, Multiset.map_map]
    rfl
  have hP0' : P.eval 0 = 0 := by
    rw [hP_eq, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hri])
  exact hP0 hP0'

end SubsetProdPrivate

/-! ### One-Variable Duistermaat--van der Kallen Theorem -/

section DuistermaatVanDerKallen

open Polynomial

private lemma eval₂_single_neg_one_injective {K : Type*} [Field K] :
    Function.Injective (Polynomial.eval₂RingHom (HahnSeries.C : K →+* LaurentSeries K)
      (HahnSeries.single (-1 : ℤ) (1 : K))) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have hpow : ∀ j : ℕ, (HahnSeries.single (-1 : ℤ) (1 : K)) ^ j =
      HahnSeries.single (-(j : ℤ)) 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
      exact congrArg (fun x : ℤ ↦ HahnSeries.single x (1 : K)) (by omega)
  have hterm : ∀ j ∈ Finset.range (p.natDegree + 1),
      (HahnSeries.C (p.coeff j) * (HahnSeries.single (-1 : ℤ) (1 : K)) ^ j).coeff
        (-(p.natDegree : ℤ)) =
        if j = p.natDegree then p.leadingCoeff else 0 := by
    intro j hj
    have hj_le : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    change (HahnSeries.single (0 : ℤ) (p.coeff j) *
        (HahnSeries.single (-1 : ℤ) (1 : K)) ^ j).coeff (-(p.natDegree : ℤ)) =
      if j = p.natDegree then p.leadingCoeff else 0
    rw [hpow j, HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single]
    split_ifs with h1 h2 h2
    · rw [h2, leadingCoeff]
    · omega
    · omega
    · rfl
  have hcoeff_sum :
      (∑ j ∈ Finset.range (p.natDegree + 1),
        HahnSeries.C (p.coeff j) * (HahnSeries.single (-1 : ℤ) (1 : K)) ^ j).coeff
        (-(p.natDegree : ℤ)) =
      ∑ j ∈ Finset.range (p.natDegree + 1),
        (HahnSeries.C (p.coeff j) * (HahnSeries.single (-1 : ℤ) (1 : K)) ^ j).coeff
        (-(p.natDegree : ℤ)) := by
    induction (Finset.range (p.natDegree + 1)) using Finset.induction with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have heq_sum :
      (p.eval₂ (HahnSeries.C : K →+* LaurentSeries K) (HahnSeries.single (-1 : ℤ) 1)).coeff
        (-(p.natDegree : ℤ)) = p.leadingCoeff := by
    rw [eval₂_eq_sum_range, hcoeff_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  have hp0' := congrArg (fun x : LaurentSeries K ↦ x.coeff (-(p.natDegree : ℤ))) hp
  rw [coe_eval₂RingHom, heq_sum, HahnSeries.coeff_zero] at hp0'
  exact leadingCoeff_ne_zero.mpr hp0 hp0'

/-- **One-variable Duistermaat--van der Kallen theorem**: over a field of characteristic zero, if
the constant term of `g ^ n` vanishes for every `n ≥ 1`, then either every exponent in
`g.coeff.support` is strictly positive or every exponent in `g.coeff.support` is strictly
negative. -/
theorem forall_pos_or_forall_neg_of_forall_coeff_zero_pow {K : Type*} [Field K] [CharZero K]
    {g : K[T;T⁻¹]} (hg : ∀ n : ℕ, 1 ≤ n → (g ^ n).coeff 0 = 0) :
    (∀ i ∈ g.coeff.support, 0 < i) ∨ (∀ i ∈ g.coeff.support, i < 0) := by
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hnot_pos, hnot_neg⟩
  push Not at hnot_pos hnot_neg
  rcases hnot_pos with ⟨i₁, hi₁, hi₁_le⟩
  rcases hnot_neg with ⟨i₂, hi₂, hi₂_ge⟩
  have hne : g.coeff.support.Nonempty := ⟨i₁, hi₁⟩
  have hg0 : g.coeff 0 = 0 := by simpa using hg 1 le_rfl
  have h0_notMem : (0 : ℤ) ∉ g.coeff.support := Finsupp.notMem_support_iff.mpr hg0
  set s_min := g.coeff.support.min' hne
  set s_max := g.coeff.support.max' hne
  have hs_min_lt : s_min < 0 := by
    have hle : s_min ≤ i₁ := Finset.min'_le _ i₁ hi₁
    have hne0 : s_min ≠ 0 := fun h ↦ h0_notMem (h ▸ Finset.min'_mem _ hne)
    omega
  have hs_max_gt : 0 < s_max := by
    have hge : i₂ ≤ s_max := Finset.le_max' _ i₂ hi₂
    have hne0 : s_max ≠ 0 := fun h ↦ h0_notMem (h ▸ Finset.max'_mem _ hne)
    omega
  set a : ℕ := (-s_min).natAbs
  set b : ℕ := s_max.natAbs
  have ha_eq : (a : ℤ) = -s_min := Int.natAbs_of_nonneg (by omega)
  have hb_eq : (b : ℤ) = s_max := Int.natAbs_of_nonneg (by omega)
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  set n : ℕ := a + b
  let f : K[X] := trunc (T (a : ℤ) * g)
  have hf_toLaurent : f.toLaurent = T (a : ℤ) * g := by
    have hneg : ∀ k : ℤ, k < 0 → (T (a : ℤ) * g).coeff k = 0 := by
      intro k hk
      rw [T_mul, coeff_mul_T]
      refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
      have hmin := Finset.min'_le _ (k - a) hmem
      omega
    obtain ⟨q, hq⟩ := TauCeti.exists_toLaurent_eq_iff.mpr hneg
    have hfq : f = q := by dsimp [f]; rw [← hq, trunc_toLaurent]
    rw [hfq, hq]
  have hf_coeff : ∀ m : ℕ, f.coeff m = g.coeff ((m : ℤ) - a) := by
    intro m
    have hc := congrArg (fun p : K[T;T⁻¹] ↦ p.coeff (m : ℤ)) hf_toLaurent
    rw [coeff_toLaurent, ← Nat.castEmbedding_apply (R := ℤ) m,
      Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective, T_mul, coeff_mul_T] at hc
    exact hc
  have hf_zero : f.coeff 0 ≠ 0 := by
    rw [hf_coeff 0, Nat.cast_zero, zero_sub, ha_eq, neg_neg]
    exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
  have hf_n : f.coeff n ≠ 0 := by
    rw [hf_coeff n]
    have hsub : (n : ℤ) - a = s_max := by omega
    rw [hsub]
    exact Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne)
  have hf_gt : ∀ m : ℕ, n < m → f.coeff m = 0 := by
    intro m hm
    rw [hf_coeff m]
    refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
    have hmax := Finset.le_max' _ ((m : ℤ) - a) hmem
    omega
  have hf_deg : f.natDegree = n := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hf_n)
    rw [natDegree_le_iff_coeff_eq_zero]
    exact hf_gt
  have hf_lc : f.leadingCoeff ≠ 0 := by
    rw [leadingCoeff, hf_deg]
    exact hf_n
  -- Step 1: Assemble `A_ps, B_ps : (PowerSeries K)[X]`
  let A_ps : Polynomial (PowerSeries K) :=
    ∑ j ∈ Finset.range (a + 1),
      Polynomial.C (PowerSeries.mk fun k ↦ (henselA f a k).coeff j) * Polynomial.X ^ j
  let B_ps : Polynomial (PowerSeries K) :=
    ∑ j ∈ Finset.range (b + 1),
      Polynomial.C (PowerSeries.mk fun k ↦ (henselB f a k).coeff j) * Polynomial.X ^ j
  have hA_ps_coeff : ∀ k j : ℕ, PowerSeries.coeff k (A_ps.coeff j) = (henselA f a k).coeff j := by
    intro k j
    dsimp only [A_ps]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hj
    · simp
    · rw [Finset.mem_range] at hj
      by_cases hk : k = 0
      · subst hk
        rw [henselA_zero, coeff_X_pow, ite_eq_right (by omega), map_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (henselA_natDegree_lt f ha (by omega))
          (by omega)), map_zero]
  have hB_ps_coeff : ∀ k j : ℕ, PowerSeries.coeff k (B_ps.coeff j) = (henselB f a k).coeff j := by
    intro k j
    dsimp only [B_ps]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hj
    · simp
    · rw [Finset.mem_range] at hj
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (henselB_natDegree_le ha hb hf_deg k)
        (by omega)), map_zero]
  have hAB_ps :
      A_ps * B_ps = Polynomial.X ^ a - Polynomial.C PowerSeries.X * f.map PowerSeries.C := by
    ext m k
    rw [coeff_mul, map_sum]
    have hcoeff_prod :
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
          PowerSeries.coeff k (A_ps.coeff ij.1 * B_ps.coeff ij.2) =
        ∑ r ∈ Finset.range (k + 1), (henselA f a r * henselB f a (k - r)).coeff m := by
      simp_rw [PowerSeries.coeff_mul, hA_ps_coeff, hB_ps_coeff]
      rw [Finset.sum_comm]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [coeff_mul]
    rw [hcoeff_prod, ← finsetSum_coeff, sum_henselA_mul_henselB]
    rcases k with _ | _ | k
    · simp [coeff_X_pow]
    · simp [coeff_X_pow, PowerSeries.coeff_X]
      split_ifs <;> simp
    · simp [coeff_X_pow, PowerSeries.coeff_X]
      split_ifs <;> simp
  -- Step 2: Construct `F_u ∈ K[X][X]` and map into `AlgebraicClosure (LaurentSeries K)`
  let F_u : (K[X])[X] :=
    Polynomial.C (Polynomial.C (-f.leadingCoeff⁻¹)) *
      (Polynomial.C Polynomial.X * Polynomial.X ^ a - f.map Polynomial.C)
  have hFu_coeff_gt : ∀ m : ℕ, n < m → F_u.coeff m = 0 := by
    intro m hm
    have hm1 : a < m := by omega
    have hxa0 : (Polynomial.C (Polynomial.X : K[X]) * Polynomial.X ^ a).coeff m = 0 := by
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    dsimp only [F_u]
    rw [Polynomial.coeff_C_mul, coeff_sub, hxa0, zero_sub, coeff_map, hf_gt m hm, map_zero,
      neg_zero, mul_zero]
  have hFu_coeff_n : F_u.coeff n = 1 := by
    have hna : n ≠ a := by omega
    have hxa : (Polynomial.C (Polynomial.X : K[X]) * Polynomial.X ^ a).coeff n = 0 := by
      rw [coeff_C_mul_X_pow, ite_eq_right hna]
    dsimp only [F_u]
    rw [Polynomial.coeff_C_mul, coeff_sub, hxa, zero_sub, coeff_map, ← hf_deg, ← leadingCoeff,
      mul_neg, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hf_lc, map_neg, map_one, neg_neg]
  have hFu_deg : F_u.natDegree = n := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hFu_coeff_n]; exact one_ne_zero))
    rw [natDegree_le_iff_coeff_eq_zero]
    exact hFu_coeff_gt
  have hFu_monic : F_u.Monic := by
    rw [Monic.def, leadingCoeff, hFu_deg, hFu_coeff_n]
  let L₁ := AlgebraicClosure (LaurentSeries K)
  let ι_ps : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
  let ι_L₁ : LaurentSeries K →+* L₁ := algebraMap (LaurentSeries K) L₁
  let ψ_ps : PowerSeries K →+* L₁ := ι_L₁.comp ι_ps
  let u_L : LaurentSeries K := HahnSeries.single (-1 : ℤ) (1 : K)
  let φ₁_base : K[X] →+* LaurentSeries K := Polynomial.eval₂RingHom HahnSeries.C u_L
  let φ₁ : K[X] →+* L₁ := ι_L₁.comp φ₁_base
  have hφ₁_C : ∀ c : K, φ₁ (Polynomial.C c) = ψ_ps (PowerSeries.C c) := by
    intro c
    simp [φ₁, φ₁_base, ψ_ps, ι_ps, HahnSeries.ofPowerSeries_C]
  have hφ₁_f : (f.map Polynomial.C).map φ₁ = (f.map PowerSeries.C).map ψ_ps := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext hφ₁_C
  let A_L₁ : L₁[X] := A_ps.map ψ_ps
  let B_L₁ : L₁[X] := B_ps.map ψ_ps
  let B_monic : L₁[X] := Polynomial.C (ι_L₁ (HahnSeries.C (-f.leadingCoeff⁻¹) * u_L)) * B_L₁
  have hFu_map₁ : F_u.map φ₁ = B_monic * A_L₁ := by
    have hu_t : u_L * HahnSeries.single (1 : ℤ) (1 : K) = 1 := by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl
    have hAB_L₁ : A_L₁ * B_L₁ =
        Polynomial.X ^ a - Polynomial.C (ι_L₁ (HahnSeries.single (1 : ℤ) 1)) *
          (f.map Polynomial.C).map φ₁ := by
      have h := congrArg (Polynomial.map ψ_ps) hAB_ps
      simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, hφ₁_f, ψ_ps, RingHom.comp_apply, ι_ps,
        HahnSeries.ofPowerSeries_X] using h
    calc
      F_u.map φ₁ = Polynomial.C (φ₁ (Polynomial.C (-f.leadingCoeff⁻¹))) *
          (Polynomial.C (φ₁ Polynomial.X) * Polynomial.X ^ a - (f.map Polynomial.C).map φ₁) := by
        simp [F_u, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
          Polynomial.map_pow]
      _ = Polynomial.C (ι_L₁ (HahnSeries.C (-f.leadingCoeff⁻¹))) *
          (Polynomial.C (ι_L₁ u_L) * Polynomial.X ^ a - (f.map Polynomial.C).map φ₁) := by
        simp [φ₁, φ₁_base]
      _ = Polynomial.C (ι_L₁ (HahnSeries.C (-f.leadingCoeff⁻¹) * u_L)) *
          (Polynomial.X ^ a - Polynomial.C (ι_L₁ (HahnSeries.single (1 : ℤ) 1)) *
            (f.map Polynomial.C).map φ₁) := by
        rw [mul_sub, mul_sub]
        congr 1
        · rw [← mul_assoc, ← map_mul Polynomial.C, ← map_mul ι_L₁]
        · rw [map_mul ι_L₁, map_mul Polynomial.C, mul_assoc,
            ← mul_assoc (Polynomial.C (ι_L₁ u_L)), ← map_mul Polynomial.C, ← map_mul ι_L₁,
            hu_t, map_one, map_one, one_mul]
      _ = B_monic * A_L₁ := by
        dsimp only [B_monic]
        rw [← hAB_L₁]
        ring
  have hB_b_ps : B_ps.coeff b = PowerSeries.C (-f.leadingCoeff) * PowerSeries.X := by
    apply PowerSeries.ext
    intro k
    rw [hB_ps_coeff k b, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases k with _ | _ | k
    · rw [henselB_zero, Polynomial.coeff_one, ite_eq_right (by omega), ite_eq_right (by omega),
        mul_zero]
    · simp [(henselB_one_coeff_b ha hb hf_deg).2]
    · have hlt := henselB_degree_lt ha hb hf_deg (k + 2) (by omega)
      have hcb : (henselB f a (k + 2)).coeff b = 0 := by
        by_cases hz : henselB f a (k + 2) = 0
        · simp [hz]
        · rw [degree_eq_natDegree hz] at hlt
          exact coeff_eq_zero_of_natDegree_lt (WithBot.coe_lt_coe.mp hlt)
      simp [hcb]
  have hB_b : B_monic.coeff b = 1 := by
    dsimp only [B_monic, B_L₁]
    rw [Polynomial.coeff_C_mul, coeff_map, hB_b_ps, map_mul ψ_ps]
    dsimp only [ψ_ps, ι_ps]
    rw [RingHom.comp_apply, RingHom.comp_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X, ← map_mul ι_L₁, ← map_mul ι_L₁]
    have hid : HahnSeries.C (-f.leadingCoeff⁻¹) * u_L *
        (HahnSeries.C (-f.leadingCoeff) * HahnSeries.single (1 : ℤ) 1) = 1 := by
      calc
        HahnSeries.C (-f.leadingCoeff⁻¹) * u_L *
            (HahnSeries.C (-f.leadingCoeff) * HahnSeries.single (1 : ℤ) 1) =
            HahnSeries.C ((-f.leadingCoeff⁻¹) * (-f.leadingCoeff)) *
              (u_L * HahnSeries.single (1 : ℤ) 1) := by
          rw [map_mul HahnSeries.C]; ring
        _ = 1 := by
          rw [neg_mul_neg, inv_mul_cancel₀ hf_lc, map_one, HahnSeries.single_mul_single,
            neg_add_cancel, mul_one, one_mul]
          rfl
    rw [hid, map_one]
  have hB_monic_deg : B_monic.natDegree = b := by
    have hB_gt : ∀ m : ℕ, b < m → B_monic.coeff m = 0 := by
      intro m hm
      dsimp only [B_monic, B_L₁, B_ps]
      rw [Polynomial.coeff_C_mul, coeff_map, finsetSum_coeff]
      rw [Finset.sum_eq_zero fun j hj ↦ ?_]
      · rw [map_zero, mul_zero]
      · have hj' : j < b + 1 := Finset.mem_range.mp hj
        rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hB_b]; exact one_ne_zero))
    rw [natDegree_le_iff_coeff_eq_zero]
    exact hB_gt
  have hB_monic_monic : B_monic.Monic := by
    rw [Monic.def, leadingCoeff, hB_monic_deg, hB_b]
  have hB_eval0 : B_monic.eval 0 = φ₁ (Polynomial.C (-f.leadingCoeff⁻¹) * Polynomial.X) := by
    have hB0_ps : B_ps.coeff 0 = 1 := by
      apply PowerSeries.ext
      intro k
      rw [hB_ps_coeff k 0, PowerSeries.coeff_one]
      rcases k with _ | k
      · simp [henselB_zero]
      · rw [ite_eq_right (Nat.succ_ne_zero k), coeff_zero_eq_eval_zero]
        exact henselB_eval_zero_eq_zero hg ha hf_toLaurent (k + 1) (by omega)
    rw [← coeff_zero_eq_eval_zero]
    dsimp only [B_monic, B_L₁]
    rw [Polynomial.coeff_C_mul, coeff_map, hB0_ps, map_one, mul_one]
    simp [φ₁, φ₁_base]
  have hQ_eval₁ : (subsetProdResultant n b F_u).eval
      (Polynomial.C (-f.leadingCoeff⁻¹) * Polynomial.X) = 0 := by
    have hres0 := subsetProdResultant_eval_zero_of_dvd (hFu_monic.map φ₁)
      (Polynomial.Monic.natDegree_map hFu_monic φ₁ ▸ hFu_deg) (IsAlgClosed.splits _)
      hB_monic_monic hB_monic_deg ⟨A_L₁, hFu_map₁⟩
    rw [← subsetProdResultant_map, hB_eval0, eval_map, eval₂_hom] at hres0
    exact ((RingHom.injective ι_L₁).comp eval₂_single_neg_one_injective).eq_iff.mp
      (hres0.trans (map_zero φ₁).symm)
  -- Step 3: Specialize `u ↦ 0` into `AlgebraicClosure K`
  let L₀ := AlgebraicClosure K
  let φ₀ : K[X] →+* L₀ := (algebraMap K L₀).comp (Polynomial.evalRingHom 0)
  have hQ_eval₀ : (subsetProdResultant n b (F_u.map φ₀)).eval 0 = 0 := by
    have h := congrArg φ₀ hQ_eval₁
    have harg : φ₀ (Polynomial.C (-f.leadingCoeff⁻¹) * Polynomial.X) = 0 := by
      simp [φ₀]
    rw [map_zero, ← eval₂_hom, ← eval_map, subsetProdResultant_map, harg] at h
    exact h
  have hF₀_eval0 : (F_u.map φ₀).eval 0 ≠ 0 := by
    have hF₀_eq : F_u.map φ₀ =
        Polynomial.C (algebraMap K L₀ f.leadingCoeff⁻¹) * f.map (algebraMap K L₀) := by
      simp only [F_u, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_pow, Polynomial.map_map]
      have h0 : φ₀ Polynomial.X = 0 := by simp [φ₀]
      have hC : φ₀ (Polynomial.C (-f.leadingCoeff⁻¹)) = algebraMap K L₀ (-f.leadingCoeff⁻¹) := by
        simp [φ₀]
      have hcomp : φ₀.comp Polynomial.C = algebraMap K L₀ := by
        ext c
        simp [φ₀]
      rw [h0, hC, hcomp, map_zero, zero_mul, zero_sub, map_neg (algebraMap K L₀),
        map_neg Polynomial.C, mul_neg, neg_mul, neg_neg]
    rw [hF₀_eq, eval_mul, eval_C,
      show (f.map (algebraMap K L₀)).eval 0 = algebraMap K L₀ (f.eval 0) from by
        simpa only [map_zero] using eval_map_apply (f := algebraMap K L₀) (p := f) 0,
      ← map_mul, ← map_zero (algebraMap K L₀), (RingHom.injective (algebraMap K L₀)).ne_iff]
    exact mul_ne_zero (inv_ne_zero hf_lc) (by simpa [coeff_zero_eq_eval_zero] using hf_zero)
  exact subsetProdResultant_eval_zero_ne_zero (hFu_monic.map φ₀)
    (Polynomial.Monic.natDegree_map hFu_monic φ₀ ▸ hFu_deg) (IsAlgClosed.splits _)
    hF₀_eval0 hQ_eval₀

end DuistermaatVanDerKallen

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma support_add_subset_laurent {R : Type*} [CommRing R] (p q : R[T;T⁻¹]) :
    (p + q).coeff.support ⊆ p.coeff.support ∪ q.coeff.support := by
  classical
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.support_add.trans Finset.Subset.rfl

private lemma coeff_T {R : Type*} [CommRing R] (m d : ℤ) :
    (T m : R[T;T⁻¹]).coeff d = if d = m then 1 else 0 := by
  rw [← one_mul (T m), ← map_one (C : R →+* R[T;T⁻¹]), ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Positive witness over `ℚ`: every power `(T 1 + 2 * T 2 : ℚ[T;T⁻¹]) ^ n` (`n ≥ 1`) has
vanishing constant term. -/
theorem forall_coeff_zero_pow_rat_pos :
    ∀ n : ℕ, 1 ≤ n → ((T 1 + 2 * T 2 : ℚ[T;T⁻¹]) ^ n).coeff 0 = 0 := by
  intro n hn
  refine coeff_zero_pow_eq_zero_of_forall_pos (fun i hi ↦ ?_) hn
  have h1 : (T 1 : ℚ[T;T⁻¹]) = C 1 * T 1 := by
    rw [map_one (C : ℚ →+* ℚ[T;T⁻¹]), one_mul]
  have h2 : (2 : ℚ[T;T⁻¹]) * T 2 = C 2 * T 2 := by rw [show (2 : ℚ[T;T⁻¹]) = C 2 from rfl]
  have hsub : (T 1 + 2 * T 2 : ℚ[T;T⁻¹]).coeff.support ⊆
      (C (1 : ℚ) * T 1).coeff.support ∪ (C (2 : ℚ) * T 2).coeff.support := by
    conv_lhs => rw [h1, h2]
    exact support_add_subset_laurent (R := ℚ) _ _
  rcases Finset.mem_union.mp (hsub hi) with h1' | h2'
  · have := Finset.mem_singleton.mp (support_C_mul_T (1 : ℚ) 1 h1')
    omega
  · have := Finset.mem_singleton.mp (support_C_mul_T (2 : ℚ) 2 h2')
    omega

/-- Negative-support witness over `ℂ`: every power `(T (-1) - 3 * T (-2) : ℂ[T;T⁻¹]) ^ n`
(`n ≥ 1`) has vanishing constant term. -/
theorem forall_coeff_zero_pow_complex_neg :
    ∀ n : ℕ, 1 ≤ n → ((T (-1) - 3 * T (-2) : ℂ[T;T⁻¹]) ^ n).coeff 0 = 0 := by
  intro n hn
  refine coeff_zero_pow_eq_zero_of_forall_neg (fun i hi ↦ ?_) hn
  have h1 : (T (-1) : ℂ[T;T⁻¹]) = C 1 * T (-1) := by
    rw [map_one (C : ℂ →+* ℂ[T;T⁻¹]), one_mul]
  have h2 : -(3 : ℂ[T;T⁻¹]) * T (-2) = C (-3) * T (-2) := by
    rw [show (3 : ℂ[T;T⁻¹]) = C 3 from rfl, ← map_neg (C : ℂ →+* ℂ[T;T⁻¹])]
  have hsub : (T (-1) - 3 * T (-2) : ℂ[T;T⁻¹]).coeff.support ⊆
      (C (1 : ℂ) * T (-1)).coeff.support ∪ (C (-3 : ℂ) * T (-2)).coeff.support := by
    conv_lhs => rw [sub_eq_add_neg, ← neg_mul, h1, h2]
    exact support_add_subset_laurent (R := ℂ) _ _
  rcases Finset.mem_union.mp (hsub hi) with h1' | h2'
  · have := Finset.mem_singleton.mp (support_C_mul_T (1 : ℂ) (-1) h1')
    omega
  · have := Finset.mem_singleton.mp (support_C_mul_T (-3 : ℂ) (-2) h2')
    omega

/-- Mixed-sign failure over `ℚ`: `((T 1 + T (-1) : ℚ[T;T⁻¹]) ^ 2).coeff 0 = 2`. -/
theorem coeff_zero_pow_two_T_add_T_neg_rat :
    ((T 1 + T (-1) : ℚ[T;T⁻¹]) ^ 2).coeff 0 = 2 := by
  have hexp : (T 1 + T (-1) : ℚ[T;T⁻¹]) ^ 2 = T 2 + 2 + T (-2) := by
    rw [sq, add_mul, mul_add, mul_add, ← T_add, ← T_add, ← T_add, ← T_add]
    norm_num
    ring
  rw [hexp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply,
    add_apply, coeff_T, coeff_T,
    show (2 : ℚ[T;T⁻¹]).coeff 0 = 2 from by
      rw [show (2 : ℚ[T;T⁻¹]) = C 2 from rfl, C_apply, ite_eq_left rfl]]
  norm_num

private lemma parity_support_T_add_T_neg_pow {R : Type*} [CommRing R] :
    ∀ k : ℕ, ∀ i ∈ ((T 1 + T (-1) : R[T;T⁻¹]) ^ k).coeff.support, Even i ↔ Even k
  | 0 => by
    intro i hi
    rw [Finsupp.mem_support_iff, pow_zero, coeff_one] at hi
    have hi0 : i = 0 := by
      by_contra h0
      exact hi (ite_eq_right h0)
    simp [hi0]
  | k + 1 => by
    intro i hi
    rw [pow_succ] at hi
    rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hi) with
      ⟨a, ha, b, hb, rfl⟩
    have ha_even : Even a ↔ Even k := parity_support_T_add_T_neg_pow k a ha
    have hb_sub : (T 1 + T (-1) : R[T;T⁻¹]).coeff.support ⊆
        (C (1 : R) * T 1).coeff.support ∪ (C (1 : R) * T (-1)).coeff.support := by
      have h1 : (T 1 : R[T;T⁻¹]) = C 1 * T 1 := by
        rw [map_one (C : R →+* R[T;T⁻¹]), one_mul]
      have h2 : (T (-1) : R[T;T⁻¹]) = C 1 * T (-1) := by
        rw [map_one (C : R →+* R[T;T⁻¹]), one_mul]
      conv_lhs => rw [h1, h2]
      exact support_add_subset_laurent (R := R) _ _
    have hb_odd : ¬ Even b := by
      rcases Finset.mem_union.mp (hb_sub hb) with h1 | hm1
      · rw [Finset.mem_singleton.mp (support_C_mul_T (1 : R) 1 h1)]
        decide
      · rw [Finset.mem_singleton.mp (support_C_mul_T (1 : R) (-1) hm1)]
        decide
    rw [Int.even_add, Nat.even_add_one]
    tauto

/-- Characteristic-`2` counterexample demonstrating sharpness of `[CharZero K]`: for every `n ≥ 1`,
`((T 1 + T (-1) : (ZMod 2)[T;T⁻¹]) ^ n).coeff 0 = 0`. -/
theorem forall_coeff_zero_pow_zmod2_T_add_T_neg :
    ∀ n : ℕ, 1 ≤ n → ((T 1 + T (-1) : (ZMod 2)[T;T⁻¹]) ^ n).coeff 0 = 0 := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases heven : Even n
    · obtain ⟨m, rfl⟩ := heven
      have hm1 : 1 ≤ m := by omega
      have hm_lt : m < m + m := by omega
      have heq : (T 1 + T (-1) : (ZMod 2)[T;T⁻¹]) ^ (m + m) =
          ((T 1 + T (-1) : (ZMod 2)[T;T⁻¹]) ^ m) ^ 2 := by
        rw [← pow_mul, mul_two]
      rw [heq, coeff_zero_pow_prime_of_charP Nat.prime_two, ih m hm_lt hm1]
      norm_num
    · by_contra hne
      have h0_mem : (0 : ℤ) ∈ ((T 1 + T (-1) : (ZMod 2)[T;T⁻¹]) ^ n).coeff.support :=
        Finsupp.mem_support_iff.mpr hne
      have he0 : Even (0 : ℤ) ↔ Even n := parity_support_T_add_T_neg_pow n 0 h0_mem
      exact heven (he0.mp Even.zero)

/-- Exponent `1` lies in the support of `T 1 + T (-1) : (ZMod 2)[T;T⁻¹]`. -/
theorem one_mem_support_zmod2_T_add_T_neg :
    (1 : ℤ) ∈ (T 1 + T (-1) : (ZMod 2)[T;T⁻¹]).coeff.support := by
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, add_apply, coeff_T, coeff_T]
  decide

/-- Exponent `-1` lies in the support of `T 1 + T (-1) : (ZMod 2)[T;T⁻¹]`. -/
theorem neg_one_mem_support_zmod2_T_add_T_neg :
    (-1 : ℤ) ∈ (T 1 + T (-1) : (ZMod 2)[T;T⁻¹]).coeff.support := by
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, add_apply, coeff_T, coeff_T]
  decide

end Witnesses

end LaurentPolynomial
