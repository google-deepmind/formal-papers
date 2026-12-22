module

public import PaperLib.NumberTheory.Cyclotomic.QCongruence.Basic

import PaperLib.RingTheory.HabiroRing.Cyclotomic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Cyclotomic Root Sums and Straub's $q$-Wolstenholme--Ljunggren Supercongruence

This module develops the cyclotomic root-sum machinery and proves the modulo-$\Phi_n(X)$
$q$-Lucas congruence, Straub's modulo-$\Phi_n(X)^3$ $q$-Wolstenholme--Ljunggren supercongruence,
central specializations, Andrews' $q$-Babbage congruence, and the classical modulo-$p^3$
Ljunggren--Wolstenholme theorem with sharpness witnesses:

1. **Cyclotomic root power sums (`PaperLib.IsPrimitiveRoot`)**: comparing Taylor coefficients in
   $\prod_{r = 1}^{n - 1} ((1 - \zeta^r) + T) = \sum_{j = 0}^{n - 1} (1 + T)^j$ yields exact
   closed forms for $\sum_{r = 1}^{n - 1} (1 - \zeta^r)^{-1}$,
   $\sum_{r = 1}^{n - 1} (1 - \zeta^r)^{-2}$, and $\sum_{r = 1}^{n - 1} \zeta^r (1 - \zeta^r)^{-2}$,
   lifting via minimal-polynomial divisibility in $\mathbb{Z}[X]$ to a rational congruence modulo
   $\Phi_n(X)$ (`PaperLib.RatFunc.qModEq_sum_X_pow_div_one_sub_X_pow_sq`).
2. **$q$-Lucas and Straub's $q$-Wolstenholme--Ljunggren supercongruence (`PaperLib.QAnalogue`)**:
   induction on $a$ via $q$-Chu--Vandermonde (`PaperLib.QAnalogue.qBinom_add`) establishes
   $\binom{a n}{b n}_X \equiv \binom{a}{b} \pmod{\Phi_n(X)}$ and lifts it to
   $\binom{a n}{b n}_X \equiv \binom{a}{b}_{X^{n^2}} - (a - b) b \binom{a}{b}
   \frac{n^2 - 1}{24} (X^n - 1)^2 \pmod{\Phi_n(X)^3}$, together with central specializations at
   $(a, b) = (2, 1)$ and Andrews' $q$-Babbage congruence
   $\binom{2p - 1}{p - 1}_X \equiv X^{p(p - 1)/2} \pmod{[p]_X^2}$ for odd primes $p$.
3. **Classical $q = 1$ specializations and sharpness (`PaperLib.Nat`, `PaperLib.QAnalogue`)**:
   specializing at $X = 1$ via `PaperLib.RatFunc.qModEq_eval_one_rat` recovers
   Ljunggren--Wolstenholme's modulo-$p^3$ congruence for primes $p \ge 5$ and Babbage's modulo-$p^2$
   congruence for odd primes $p$, together with sharpness witnesses at $p = 3$ and $\Phi_2(X)^4$.

## Main declarations

- `PaperLib.IsPrimitiveRoot.prod_C_one_sub_pow_add_X`,
  `PaperLib.IsPrimitiveRoot.sum_inv_one_sub_pow`,
  `PaperLib.IsPrimitiveRoot.sum_inv_one_sub_pow_sq`,
  `PaperLib.IsPrimitiveRoot.sum_pow_div_one_sub_pow_sq`
- `PaperLib.RatFunc.qModEq_sum_X_pow_div_one_sub_X_pow_sq`
- `PaperLib.QAnalogue.cyclotomic_dvd_polyQBinom_mul_sub_choose`,
  `PaperLib.QAnalogue.qModEq_polyQBinom_mul_cyclotomic`,
  `PaperLib.QAnalogue.qModEq_polyQBinom_mul_cyclotomic_cube`,
  `PaperLib.QAnalogue.qModEq_central_polyQBinom_cyclotomic_cube`,
  `PaperLib.QAnalogue.qModEq_central_polyQBinom_cyclotomic_sq`,
  `PaperLib.QAnalogue.cyclotomic_sq_dvd_central_polyQBinom_sub`,
  `PaperLib.QAnalogue.polyQInt_sq_dvd_polyQBinom_two_mul_sub_one`,
  `PaperLib.QAnalogue.qModEq_polyQBinom_two_mul_sub_one_polyQInt_sq`
- `PaperLib.Nat.prime_cube_dvd_choose_mul_sub_choose`,
  `PaperLib.Nat.prime_sq_dvd_choose_two_mul_sub_one`,
  `PaperLib.Nat.not_three_cube_dvd_choose_six_three_sub_two`
- `PaperLib.QAnalogue.not_cyclotomic_two_pow_four_dvd_polyQBinom_six_two`,
  `PaperLib.QAnalogue.not_qModEq_polyQBinom_six_two_cyclotomic_two_pow_four`

## References

* Ji-Cai Liu, *On the divisibility of $q$-trinomial coefficients*, arXiv:2106.13613 (2021)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.IsPrimitiveRoot

section CyclotomicRootSums
open scoped _root_.Polynomial
open _root_.IsPrimitiveRoot

private noncomputable def monicShiftProd {ι R : Type*} [CommRing R] (s : Finset ι)
    (b : ι → R) : R[X] :=
  ∏ r ∈ s, (1 + Polynomial.C (b r) * Polynomial.X)

private lemma coeff_monicShiftProd_zero {ι R : Type*} [CommRing R] (s : Finset ι)
    (b : ι → R) : (monicShiftProd s b).coeff 0 = 1 := by
  rw [monicShiftProd, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  simp

private lemma coeff_monicShiftProd_one {ι R : Type*} [CommRing R] (s : Finset ι)
    (b : ι → R) : (monicShiftProd s b).coeff 1 = ∑ r ∈ s, b r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monicShiftProd, Polynomial.coeff_one]
  | insert x s hx ih =>
    have hmul : monicShiftProd (insert x s) b =
        monicShiftProd s b + Polynomial.C (b x) * (Polynomial.X * monicShiftProd s b) := by
      rw [monicShiftProd, Finset.prod_insert hx, ← monicShiftProd]
      ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul,
      ih, coeff_monicShiftProd_zero, mul_one, Finset.sum_insert hx, add_comm]

private lemma two_mul_coeff_monicShiftProd_two {ι R : Type*} [CommRing R] (s : Finset ι)
    (b : ι → R) :
    2 * (monicShiftProd s b).coeff 2 = (∑ r ∈ s, b r) ^ 2 - ∑ r ∈ s, (b r) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monicShiftProd, Polynomial.coeff_one]
  | insert x s hx ih =>
    have hmul : monicShiftProd (insert x s) b =
        monicShiftProd s b + Polynomial.C (b x) * (Polynomial.X * monicShiftProd s b) := by
      rw [monicShiftProd, Finset.prod_insert hx, ← monicShiftProd]
      ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_X_mul,
      coeff_monicShiftProd_one, mul_add, ih, Finset.sum_insert hx, Finset.sum_insert hx]
    ring

private lemma two_mul_sum_range_cast (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, (j : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma two_mul_choose_two_cast (n : ℕ) :
    2 * (Nat.choose n 2 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [mul_add, ih]
    ring

private lemma six_mul_sum_range_choose_two_cast (n : ℕ) :
    6 * ∑ j ∈ Finset.range n, (Nat.choose j 2 : ℂ) =
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih,
      show (6 : ℂ) * (Nat.choose n 2 : ℂ) = 3 * (2 * (Nat.choose n 2 : ℂ)) by ring,
      two_mul_choose_two_cast]
    push_cast
    ring

/-- Polynomial shift identity for a primitive $n$-th root of unity $\zeta \in \mathbb{C}$
($n > 0$): $\prod_{r = 1}^{n - 1} ((1 - \zeta^r) + X) = \sum_{j = 0}^{n - 1} (1 + X)^j$. -/
theorem prod_C_one_sub_pow_add_X {n : ℕ} {ζ : ℂ} (hζ : _root_.IsPrimitiveRoot ζ n)
    (hn : 0 < n) :
    ∏ r ∈ Finset.Icc 1 (n - 1), (Polynomial.C (1 - ζ ^ r) + Polynomial.X) =
      ∑ j ∈ Finset.range n, (1 + Polynomial.X) ^ j := by
  have hsplit : (Polynomial.X : ℂ[X]) ^ n - 1 =
      ∏ r ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ r)) := by
    simpa [mul_one, Polynomial.C_1] using X_pow_sub_C_eq_prod hζ hn (one_pow n)
  have hprod : ∏ r ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ r)) =
      (Polynomial.X - 1) * ∏ r ∈ Finset.Icc 1 (n - 1), (Polynomial.X - Polynomial.C (ζ ^ r)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Finset.prod_range_succ', pow_zero, Polynomial.C_1, Nat.succ_sub_one, mul_comm]
    congr 1
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k]
  have hgeom : (Polynomial.X : ℂ[X]) ^ n - 1 =
      (Polynomial.X - 1) * ∑ j ∈ Finset.range n, (Polynomial.X : ℂ[X]) ^ j := by
    rw [mul_comm, geom_sum_mul]
  have hcancel : ∏ r ∈ Finset.Icc 1 (n - 1), (Polynomial.X - Polynomial.C (ζ ^ r)) =
      ∑ j ∈ Finset.range n, (Polynomial.X : ℂ[X]) ^ j := by
    refine mul_left_cancel₀ ?_ (hprod.symm.trans (hsplit.symm.trans hgeom))
    simpa [Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℂ)
  have hcomp := congrArg (fun p : ℂ[X] ↦ p.comp (1 + Polynomial.X)) hcancel
  simpa [Polynomial.prod_comp, Polynomial.sum_comp, sub_eq_add_neg, add_assoc, add_comm,
    add_left_comm] using hcomp

private lemma prod_one_sub_pow_eq {n : ℕ} {ζ : ℂ} (hζ : _root_.IsPrimitiveRoot ζ n)
    (hn : 0 < n) :
    ∏ r ∈ Finset.Icc 1 (n - 1), (1 - ζ ^ r) = (n : ℂ) := by
  have hev := congrArg (Polynomial.evalRingHom (0 : ℂ)) (prod_C_one_sub_pow_add_X hζ hn)
  simpa only [map_prod, map_sum, map_add, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, add_zero, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] using hev

private lemma one_sub_pow_ne_zero_of_mem {n : ℕ} {ζ : ℂ} (hζ : _root_.IsPrimitiveRoot ζ n)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 (n - 1)) : 1 - ζ ^ r ≠ 0 := by
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrn : r ≤ n - 1 := (Finset.mem_Icc.mp hr).2
  have hn0 : 0 < n := by omega
  have hne : ζ ^ r ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  exact sub_ne_zero.mpr hne.symm

private lemma prod_C_one_sub_pow_add_X_eq_C_mul {n : ℕ} {ζ : ℂ}
    (hζ : _root_.IsPrimitiveRoot ζ n) (hn : 0 < n) :
    ∏ r ∈ Finset.Icc 1 (n - 1), (Polynomial.C (1 - ζ ^ r) + Polynomial.X) =
      Polynomial.C (n : ℂ) * monicShiftProd (Finset.Icc 1 (n - 1)) (fun r ↦ (1 - ζ ^ r)⁻¹) := by
  rw [monicShiftProd, ← prod_one_sub_pow_eq hζ hn, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hne : 1 - ζ ^ r ≠ 0 := one_sub_pow_ne_zero_of_mem hζ hr
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]

/-- First cyclotomic root reciprocal sum: for any primitive $n$-th root of unity
$\zeta \in \mathbb{C}$ ($n > 0$), $\sum_{r = 1}^{n - 1} (1 - \zeta^r)^{-1} = (n - 1) / 2$. -/
theorem sum_inv_one_sub_pow {n : ℕ} {ζ : ℂ} (hζ : _root_.IsPrimitiveRoot ζ n) (hn : 0 < n) :
    ∑ r ∈ Finset.Icc 1 (n - 1), (1 - ζ ^ r)⁻¹ = ((n : ℂ) - 1) / 2 := by
  have hpoly := (prod_C_one_sub_pow_add_X_eq_C_mul hζ hn).symm.trans
    (prod_C_one_sub_pow_add_X hζ hn)
  have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpoly
  rw [Polynomial.coeff_C_mul, coeff_monicShiftProd_one, Polynomial.finsetSum_coeff] at hc1
  have hsumR : ∑ j ∈ Finset.range n, ((1 + Polynomial.X : ℂ[X]) ^ j).coeff 1 =
      ∑ j ∈ Finset.range n, (j : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_one_add_X_pow, Nat.choose_one_right]
  rw [hsumR] at hc1
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply mul_left_cancel₀ hn0
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  calc 2 * ((n : ℂ) * ∑ r ∈ Finset.Icc 1 (n - 1), (1 - ζ ^ r)⁻¹)
      = 2 * ∑ j ∈ Finset.range n, (j : ℂ) := by rw [hc1]
    _ = (n : ℂ) * ((n : ℂ) - 1) := two_mul_sum_range_cast n
    _ = 2 * ((n : ℂ) * (((n : ℂ) - 1) / 2)) := by ring

/-- Second cyclotomic root reciprocal sum: for any primitive $n$-th root of unity
$\zeta \in \mathbb{C}$ ($n > 0$),
$\sum_{r = 1}^{n - 1} (1 - \zeta^r)^{-2} = -(n - 1)(n - 5) / 12$. -/
theorem sum_inv_one_sub_pow_sq {n : ℕ} {ζ : ℂ} (hζ : _root_.IsPrimitiveRoot ζ n) (hn : 0 < n) :
    ∑ r ∈ Finset.Icc 1 (n - 1), ((1 - ζ ^ r) ^ 2)⁻¹ =
      -(((n : ℂ) - 1) * ((n : ℂ) - 5)) / 12 := by
  have hpoly := (prod_C_one_sub_pow_add_X_eq_C_mul hζ hn).symm.trans
    (prod_C_one_sub_pow_add_X hζ hn)
  have hc2 := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hpoly
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff] at hc2
  have hsumR : ∑ j ∈ Finset.range n, ((1 + Polynomial.X : ℂ[X]) ^ j).coeff 2 =
      ∑ j ∈ Finset.range n, (Nat.choose j 2 : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_one_add_X_pow]
  rw [hsumR] at hc2
  have hmul : 6 * ((n : ℂ) * (monicShiftProd (Finset.Icc 1 (n - 1))
      (fun r ↦ (1 - ζ ^ r)⁻¹)).coeff 2) =
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) := by
    rw [hc2, six_mul_sum_range_choose_two_cast]
  have hsub : (n : ℂ) * (3 * (((∑ r ∈ Finset.Icc 1 (n - 1), (1 - ζ ^ r)⁻¹) ^ 2) -
      ∑ r ∈ Finset.Icc 1 (n - 1), ((1 - ζ ^ r)⁻¹) ^ 2)) =
      (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) := by
    rw [← two_mul_coeff_monicShiftProd_two]
    linear_combination hmul
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcancel : 3 * (((∑ r ∈ Finset.Icc 1 (n - 1), (1 - ζ ^ r)⁻¹) ^ 2) -
      ∑ r ∈ Finset.Icc 1 (n - 1), ((1 - ζ ^ r)⁻¹) ^ 2) =
      ((n : ℂ) - 1) * ((n : ℂ) - 2) := by
    apply mul_left_cancel₀ hn0
    linear_combination hsub
  rw [sum_inv_one_sub_pow hζ hn] at hcancel
  have hsq : ∑ r ∈ Finset.Icc 1 (n - 1), ((1 - ζ ^ r) ^ 2)⁻¹ =
      ∑ r ∈ Finset.Icc 1 (n - 1), ((1 - ζ ^ r)⁻¹) ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ (inv_pow _ 2).symm
  rw [hsq]
  linear_combination -hcancel / 3

/-- Weighted cyclotomic root reciprocal sum: for any primitive $n$-th root of unity
$\zeta \in \mathbb{C}$ ($n > 0$),
$\sum_{r = 1}^{n - 1} \zeta^r / (1 - \zeta^r)^2 = -(n^2 - 1) / 12$. -/
theorem sum_pow_div_one_sub_pow_sq {n : ℕ} {ζ : ℂ} (hζ : _root_.IsPrimitiveRoot ζ n)
    (hn : 0 < n) :
    ∑ r ∈ Finset.Icc 1 (n - 1), ζ ^ r / (1 - ζ ^ r) ^ 2 = -(((n : ℂ) ^ 2 - 1) / 12) := by
  have hterm : ∑ r ∈ Finset.Icc 1 (n - 1), ζ ^ r / (1 - ζ ^ r) ^ 2 =
      ∑ r ∈ Finset.Icc 1 (n - 1), (((1 - ζ ^ r) ^ 2)⁻¹ - (1 - ζ ^ r)⁻¹) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hne : 1 - ζ ^ r ≠ 0 := one_sub_pow_ne_zero_of_mem hζ hr
    field_simp [hne]
    ring
  rw [hterm, Finset.sum_sub_distrib, sum_inv_one_sub_pow_sq hζ hn, sum_inv_one_sub_pow hζ hn]
  ring

end CyclotomicRootSums

end PaperLib.IsPrimitiveRoot

namespace PaperLib.RatFunc

section RootSumLift
open scoped _root_.Polynomial _root_.RatFunc
open _root_.RatFunc

/-- Rational cyclotomic root-sum lift: for every $n > 0$,
$\sum_{r = 1}^{n - 1} X^r / (1 - X^r)^2 \equiv -(n^2 - 1)/12 \pmod{\Phi_n(X)}$ in
$\mathbb{Z}(X)$. -/
theorem qModEq_sum_X_pow_div_one_sub_X_pow_sq {n : ℕ} (hn : 0 < n) :
    QModEq (Polynomial.cyclotomic n ℤ)
      (∑ r ∈ Finset.Icc 1 (n - 1), (X : ℤ⟮X⟯) ^ r / (1 - (X : ℤ⟮X⟯) ^ r) ^ 2)
      (-(((n : ℤ⟮X⟯) ^ 2 - 1) / 12)) := by
  classical
  let s := Finset.Icc 1 (n - 1)
  let D : ℤ[X] := 12 * ∏ r ∈ s, (1 - (Polynomial.X : ℤ[X]) ^ r) ^ 2
  let N : ℤ[X] :=
    12 * (∑ r ∈ s, Polynomial.X ^ r * ∏ t ∈ s.erase r, (1 - (Polynomial.X : ℤ[X]) ^ t) ^ 2) +
      ((n : ℤ[X]) ^ 2 - 1) * ∏ r ∈ s, (1 - (Polynomial.X : ℤ[X]) ^ r) ^ 2
  have hrelFactor : ∀ r ∈ s, IsRelPrime ((1 - (Polynomial.X : ℤ[X]) ^ r) ^ 2)
      (Polynomial.cyclotomic n ℤ) := fun r hr ↦ by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrn : r < n := by have := (Finset.mem_Icc.mp hr).2; omega
    exact (Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hr1
      (Nat.not_dvd_of_pos_of_lt hr1 hrn)).pow_left
  have hrelD : IsRelPrime D (Polynomial.cyclotomic n ℤ) := by
    have h12 : IsRelPrime (12 : ℤ[X]) (Polynomial.cyclotomic n ℤ) := by
      simpa using Polynomial.isRelPrime_C_cyclotomic hn (by decide : (12 : ℤ) ≠ 0)
    exact h12.mul_left (IsRelPrime.prod_left hrelFactor)
  have hfactorNe : ∀ r ∈ s, (1 - (Polynomial.X : ℤ[X]) ^ r) ≠ 0 := fun r hr ↦ by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    intro h0
    have h1 := congrArg (Polynomial.eval (0 : ℤ)) h0
    simp [zero_pow (by omega : r ≠ 0)] at h1
  have hD0 : D ≠ 0 := mul_ne_zero (by norm_num)
    (Finset.prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero 2 (hfactorNe r hr))
  have hDRat0 : algebraMap ℤ[X] ℤ⟮X⟯ D ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  have hEqDiff : (∑ r ∈ s, (X : ℤ⟮X⟯) ^ r / (1 - (X : ℤ⟮X⟯) ^ r) ^ 2) -
      (-(((n : ℤ⟮X⟯) ^ 2 - 1) / 12)) =
      algebraMap ℤ[X] ℤ⟮X⟯ N / algebraMap ℤ[X] ℤ⟮X⟯ D := by
    refine (eq_div_iff hDRat0).mpr ?_
    have hDmap : algebraMap ℤ[X] ℤ⟮X⟯ D =
        12 * ∏ r ∈ s, (1 - (X : ℤ⟮X⟯) ^ r) ^ 2 := by
      simp [D, map_mul, map_ofNat, map_prod, map_pow, map_sub, RatFunc.algebraMap_X]
    have hNmap : algebraMap ℤ[X] ℤ⟮X⟯ N =
        12 * (∑ r ∈ s, (X : ℤ⟮X⟯) ^ r * ∏ t ∈ s.erase r, (1 - (X : ℤ⟮X⟯) ^ t) ^ 2) +
          ((n : ℤ⟮X⟯) ^ 2 - 1) * ∏ r ∈ s, (1 - (X : ℤ⟮X⟯) ^ r) ^ 2 := by
      simp [N, map_add, map_mul, map_ofNat, map_sum, map_prod, map_pow, map_sub,
        RatFunc.algebraMap_X]
    rw [sub_neg_eq_add, add_mul, Finset.sum_mul, hDmap, hNmap]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne : (1 - (X : ℤ⟮X⟯) ^ r) ^ 2 ≠ 0 := by
        have := RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (hfactorNe r hr))
        simpa [map_pow, map_sub, RatFunc.algebraMap_X] using this
      rw [← Finset.mul_prod_erase s (fun t ↦ (1 - (X : ℤ⟮X⟯) ^ t) ^ 2) hr]
      calc (X : ℤ⟮X⟯) ^ r / (1 - (X : ℤ⟮X⟯) ^ r) ^ 2 *
            (12 * ((1 - (X : ℤ⟮X⟯) ^ r) ^ 2 *
              ∏ x ∈ s.erase r, (1 - (X : ℤ⟮X⟯) ^ x) ^ 2))
          = 12 * ((X : ℤ⟮X⟯) ^ r / (1 - (X : ℤ⟮X⟯) ^ r) ^ 2 *
              (1 - (X : ℤ⟮X⟯) ^ r) ^ 2 *
              ∏ x ∈ s.erase r, (1 - (X : ℤ⟮X⟯) ^ x) ^ 2) := by ring
        _ = 12 * ((X : ℤ⟮X⟯) ^ r * ∏ x ∈ s.erase r, (1 - (X : ℤ⟮X⟯) ^ x) ^ 2) := by
            rw [div_mul_cancel₀ _ hne]
    · have h12 : (12 : ℤ⟮X⟯) ≠ 0 := by
        rw [← map_ofNat (algebraMap ℤ[X] ℤ⟮X⟯) 12, ← map_zero (algebraMap ℤ[X] ℤ⟮X⟯)]
        exact (RatFunc.algebraMap_injective ℤ).ne (by simp)
      calc ((n : ℤ⟮X⟯) ^ 2 - 1) / 12 * (12 * ∏ r ∈ s, (1 - (X : ℤ⟮X⟯) ^ r) ^ 2)
          = (((n : ℤ⟮X⟯) ^ 2 - 1) / 12 * 12) * ∏ r ∈ s, (1 - (X : ℤ⟮X⟯) ^ r) ^ 2 := by ring
        _ = ((n : ℤ⟮X⟯) ^ 2 - 1) * ∏ r ∈ s, (1 - (X : ℤ⟮X⟯) ^ r) ^ 2 := by
            rw [div_mul_cancel₀ _ h12]
  have hdvd : Polynomial.cyclotomic n ℤ ∣ N := by
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ : _root_.IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
    have hneC : ∀ r ∈ s, 1 - ζ ^ r ≠ 0 := fun r hr ↦ by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrn : r < n := by have := (Finset.mem_Icc.mp hr).2; omega
      exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) hrn).symm
    have haeval : Polynomial.aeval ζ N = 0 := by
      have hsumC := PaperLib.IsPrimitiveRoot.sum_pow_div_one_sub_pow_sq hζ hn
      have hmulC : 12 * (∏ r ∈ s, (1 - ζ ^ r) ^ 2) *
          (∑ r ∈ s, ζ ^ r / (1 - ζ ^ r) ^ 2 + ((n : ℂ) ^ 2 - 1) / 12) = 0 := by
        rw [hsumC]
        ring
      have hAe : Polynomial.aeval ζ N =
          12 * (∑ r ∈ s, ζ ^ r * ∏ t ∈ s.erase r, (1 - ζ ^ t) ^ 2) +
            ((n : ℂ) ^ 2 - 1) * ∏ r ∈ s, (1 - ζ ^ r) ^ 2 := by
        simp [N, map_ofNat]
      rw [hAe]
      calc 12 * (∑ r ∈ s, ζ ^ r * ∏ t ∈ s.erase r, (1 - ζ ^ t) ^ 2) +
            ((n : ℂ) ^ 2 - 1) * ∏ r ∈ s, (1 - ζ ^ r) ^ 2
          = 12 * (∏ r ∈ s, (1 - ζ ^ r) ^ 2) *
              (∑ r ∈ s, ζ ^ r / (1 - ζ ^ r) ^ 2 + ((n : ℂ) ^ 2 - 1) / 12) := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hr0 : (1 - ζ ^ r) ^ 2 ≠ 0 := pow_ne_zero 2 (hneC r hr)
              rw [← Finset.mul_prod_erase s (fun t ↦ (1 - ζ ^ t) ^ 2) hr]
              calc 12 * (ζ ^ r * ∏ x ∈ s.erase r, (1 - ζ ^ x) ^ 2)
                  = 12 * ((ζ ^ r / (1 - ζ ^ r) ^ 2 * (1 - ζ ^ r) ^ 2) *
                      ∏ x ∈ s.erase r, (1 - ζ ^ x) ^ 2) := by
                      rw [div_mul_cancel₀ _ hr0]
                _ = 12 * ((1 - ζ ^ r) ^ 2 * ∏ x ∈ s.erase r, (1 - ζ ^ x) ^ 2) *
                      (ζ ^ r / (1 - ζ ^ r) ^ 2) := by ring
            · ring
        _ = 0 := hmulC
    rw [Polynomial.cyclotomic_eq_minpoly hζ hn]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) haeval
  exact ⟨N, D, hD0, hEqDiff, hdvd, hrelD⟩

private lemma qModEq_mul_cube_of_isQCongruentZero {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {P : R[X]} {u₁ u₂ v₁ v₂ : R⟮X⟯}
    (hu : QModEq (P ^ 2) u₁ u₂) (hu₀ : IsQCongruentZero P u₂)
    (hv : QModEq (P ^ 2) v₁ v₂) (hv₀ : IsQCongruentZero P v₁) :
    QModEq (P ^ 3) (u₁ * v₁) (u₂ * v₂) := by
  rw [qModEq_def, show u₁ * v₁ - u₂ * v₂ = (u₁ - u₂) * v₁ + u₂ * (v₁ - v₂) by ring]
  have hu₀' : IsQCongruentZero (P ^ 1) u₂ := by simpa using hu₀
  have hv₀' : IsQCongruentZero (P ^ 1) v₁ := by simpa using hv₀
  exact (IsQCongruentZero.mul_pow (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) hu hv₀').add
    (IsQCongruentZero.mul_pow (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) hu₀' hv)

private lemma qModEq_one_div_of_qModEq {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {P A B : R[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hPA : IsRelPrime A P) (hPB : IsRelPrime B P)
    (hAB : QModEq P (algebraMap R[X] R⟮X⟯ B) (algebraMap R[X] R⟮X⟯ A)) :
    QModEq P (1 / algebraMap R[X] R⟮X⟯ A) (1 / algebraMap R[X] R⟮X⟯ B) := by
  rw [← map_one (algebraMap R[X] R⟮X⟯), qModEq_div_iff_dvd hA hB hPA hPB, one_mul, one_mul,
    ← qModEq_algebraMap_iff]
  exact hAB

end RootSumLift

end PaperLib.RatFunc

namespace PaperLib.QAnalogue

section StraubWolstenholme
open scoped _root_.Polynomial _root_.RatFunc
open _root_.QAnalogue

private lemma ratFunc_ofNat_ne_zero {m : ℕ} (hm : m ≠ 0) : (m : ℤ⟮X⟯) ≠ 0 := by
  rw [← map_natCast (algebraMap ℤ[X] ℤ⟮X⟯), ← map_zero (algebraMap ℤ[X] ℤ⟮X⟯)]
  exact (RatFunc.algebraMap_injective ℤ).ne (Nat.cast_ne_zero.mpr hm)

private lemma one_sub_X_pow_poly_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 - (Polynomial.X : ℤ[X]) ^ m) ≠ 0 := by
  intro h0
  have h1 := congrArg (Polynomial.eval (0 : ℤ)) h0
  simp [zero_pow (by omega : m ≠ 0)] at h1

private lemma one_sub_X_pow_ratFunc_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 - (RatFunc.X : ℤ⟮X⟯) ^ m) ≠ 0 := by
  have h0 := RatFunc.algebraMap_ne_zero (one_sub_X_pow_poly_ne_zero hm)
  simpa [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using h0

private lemma isQLocalAt_one_sub_X_pow (P : ℤ[X]) (k : ℕ) :
    RatFunc.IsQLocalAt P (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) := by
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
  exact RatFunc.isQLocalAt_algebraMap _ _

private lemma isQLocalAt_inv_one_sub_X_pow {n j : ℕ} (hn : 0 < n) (hj1 : 1 ≤ j) (hjn : j < n) :
    RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j)) :=
  ⟨1, 1 - Polynomial.X ^ j, one_sub_X_pow_poly_ne_zero hj1, by simp [RatFunc.algebraMap_X],
    Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hj1 (Nat.not_dvd_of_pos_of_lt hj1 hjn)⟩

private lemma isQCongruentZero_cyclotomic_X_pow_sub_one {n : ℕ} (hn : 0 < n) :
    RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) := by
  have hdvd : Polynomial.cyclotomic n ℤ ∣ 1 - (Polynomial.X : ℤ[X]) ^ n :=
    (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl
  rw [← RatFunc.isQCongruentZero_algebraMap_iff] at hdvd
  simpa [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using hdvd

private lemma isQCongruentZero_cyclotomic_sq_X_pow_sub_one_sq {n : ℕ} (hn : 0 < n) :
    RatFunc.IsQCongruentZero ((Polynomial.cyclotomic n ℤ) ^ 2)
      (((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2) := by
  have hdvd : (Polynomial.cyclotomic n ℤ) ^ 2 ∣ ((Polynomial.X : ℤ[X]) ^ n - 1) ^ 2 := by
    refine pow_dvd_pow_of_dvd ?_ 2
    have hd := (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl
    simpa [neg_sub] using hd.neg_right
  rw [← RatFunc.isQCongruentZero_algebraMap_iff] at hdvd
  simpa [map_pow, map_sub, map_one, RatFunc.algebraMap_X] using hdvd

private lemma isQLocalAt_twentyFour (n : ℕ) (hn : 0 < n) (r : ℕ) (hr : 1 ≤ r) :
    RatFunc.IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ r)
      (((n : ℤ⟮X⟯) ^ 2 - 1) / 24) := by
  refine (RatFunc.isQLocalAt_pow_iff hr).mpr ?_
  have hrel24 : IsRelPrime (Polynomial.C (24 : ℤ)) (Polynomial.cyclotomic n ℤ) :=
    Polynomial.isRelPrime_C_cyclotomic hn (by decide)
  refine ⟨(n : ℤ[X]) ^ 2 - 1, Polynomial.C 24, Polynomial.C_ne_zero.mpr (by decide), ?_, hrel24⟩
  simp [map_ofNat]

private lemma cyclotomic_dvd_polyQBinom_of_lt {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    Polynomial.cyclotomic n ℤ ∣ polyQBinom ℤ n j := by
  have hn : 0 < n := by omega
  have h1 : n = (n - 1) + 1 := by omega
  have h2 : j = (j - 1) + 1 := by omega
  have hmul : polyQBinom ℤ n j * polyQInt ℤ j = polyQInt ℤ n * polyQBinom ℤ (n - 1) (j - 1) := by
    rw [polyQBinom_def, polyQInt_def, polyQInt_def, polyQBinom_def]
    conv_lhs => rw [h1, h2]
    rw [qBinom_succ_mul_qInt, ← h1]
  have hdvd : Polynomial.cyclotomic n ℤ ∣ polyQBinom ℤ n j * polyQInt ℤ j := by
    rw [hmul]
    exact dvd_mul_of_dvd_left (cyclotomic_dvd_polyQInt ℤ dvd_rfl (by omega)) _
  have hrel := isRelPrime_polyQInt_cyclotomic hn hj1 (Nat.not_dvd_of_pos_of_lt hj1 hjn)
  exact hrel.symm.dvd_of_dvd_mul_right hdvd

private lemma cyclotomic_dvd_X_pow_mul_sub_one {n m : ℕ} (hn : 0 < n) :
    Polynomial.cyclotomic n ℤ ∣ (Polynomial.X : ℤ[X]) ^ (m * n) - 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hmn : 1 ≤ m * n := Nat.mul_pos (Nat.pos_of_ne_zero hm) hn
    have h := (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hmn).mpr (dvd_mul_left n m)
    simpa [neg_sub] using h.neg_right

private lemma polyQBinom_mul_split {n a B : ℕ} (hn : 0 < n) (hB : 1 ≤ B) :
    polyQBinom ℤ ((a + 1) * n) (B * n) =
      (Polynomial.X : ℤ[X]) ^ (B * n ^ 2) * polyQBinom ℤ (a * n) (B * n) +
        polyQBinom ℤ (a * n) ((B - 1) * n) +
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (Polynomial.X : ℤ[X]) ^ ((n - j) * (B * n - j)) *
            polyQBinom ℤ n j * polyQBinom ℤ (a * n) (B * n - j) := by
  rw [polyQBinom_def, show (a + 1) * n = n + a * n by ring, qBinom_add]
  have hBn : n ≤ B * n := Nat.le_mul_of_pos_left n hB
  rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ B * n + 1))]
  · rw [Finset.sum_range_succ, Nat.sub_self, zero_mul, pow_zero, one_mul, qBinom_self, one_mul,
      show B * n - n = (B - 1) * n by rw [Nat.sub_mul, one_mul]]
    nth_rw 1 [show n = (n - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, qBinom_zero_right, mul_one]
    rw [show n * (B * n) = B * n ^ 2 by ring]
    have hIcc : ∑ j ∈ Finset.range (n - 1),
        (Polynomial.X : ℤ[X]) ^ ((n - (j + 1)) * (B * n - (j + 1))) *
          qBinom (Polynomial.X : ℤ[X]) n (j + 1) *
          qBinom (Polynomial.X : ℤ[X]) (a * n) (B * n - (j + 1)) =
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (Polynomial.X : ℤ[X]) ^ ((n - j) * (B * n - j)) *
            polyQBinom ℤ n j * polyQBinom ℤ (a * n) (B * n - j) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
        Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [polyQBinom_def, add_comm 1 j]
    rw [hIcc]
    simp only [polyQBinom_def]
    ring
  · intro j _ hjnot
    have hnj : n < j := Nat.not_lt.mp (Finset.mem_range.not.mp hjnot)
    rw [qBinom_eq_zero_of_lt _ hnj, mul_zero, zero_mul]

/-- $q$-Lucas congruence modulo $\Phi_n(X)$ in $\mathbb{Z}[X]$: for every $n > 0$ and
$a, b \in \mathbb{N}$, $\Phi_n(X) \mid \binom{a n}{b n}_X - \binom{a}{b}$. -/
theorem cyclotomic_dvd_polyQBinom_mul_sub_choose {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    Polynomial.cyclotomic n ℤ ∣ polyQBinom ℤ (a * n) (b * n) - (Nat.choose a b : ℤ[X]) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      have hpos : 0 < (b + 1) * n := Nat.mul_pos (Nat.succ_pos b) hn
      rw [zero_mul, polyQBinom_def, qBinom_eq_zero_of_lt _ hpos, Nat.choose_zero_succ,
        Nat.cast_zero, sub_zero]
      exact dvd_zero _
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      set B := b + 1
      have hdiff : polyQBinom ℤ ((a + 1) * n) (B * n) - (Nat.choose (a + 1) B : ℤ[X]) =
          ((Polynomial.X : ℤ[X]) ^ ((B * n) * n) - 1) * polyQBinom ℤ (a * n) (B * n) +
            (polyQBinom ℤ (a * n) (B * n) - (Nat.choose a B : ℤ[X])) +
            (polyQBinom ℤ (a * n) (b * n) - (Nat.choose a b : ℤ[X])) +
            ∑ j ∈ Finset.Icc 1 (n - 1),
              (Polynomial.X : ℤ[X]) ^ ((n - j) * (B * n - j)) *
                polyQBinom ℤ n j * polyQBinom ℤ (a * n) (B * n - j) := by
        have hch : (Nat.choose (a + 1) B : ℤ[X]) =
            (Nat.choose a B : ℤ[X]) + (Nat.choose a b : ℤ[X]) := by
          simp only [B, Nat.choose_succ_succ, Nat.cast_add, add_comm]
        rw [polyQBinom_mul_split (n := n) (a := a) (B := B) hn (Nat.succ_pos b), hch,
          show B - 1 = b from rfl, show (B * n) * n = B * n ^ 2 by ring]
        dsimp only [B]
        ring
      rw [hdiff]
      refine dvd_add (dvd_add (dvd_add ?_ (ih B)) (ih b)) ?_
      · exact dvd_mul_of_dvd_left (cyclotomic_dvd_X_pow_mul_sub_one hn) _
      · refine Finset.dvd_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjn : j < n := by have := (Finset.mem_Icc.mp hj).2; omega
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (cyclotomic_dvd_polyQBinom_of_lt hj1 hjn) _) _

/-- Rational $q$-Lucas congruence modulo $\Phi_n(X)$ in $\mathbb{Z}(X)$: for every $n > 0$ and
$a, b \in \mathbb{N}$, $\binom{a n}{b n}_X \equiv \binom{a}{b} \pmod{\Phi_n(X)}$. -/
theorem qModEq_polyQBinom_mul_cyclotomic {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (b * n))) (Nat.choose a b : ℤ⟮X⟯) := by
  have h := cyclotomic_dvd_polyQBinom_mul_sub_choose hn a b
  rw [← RatFunc.qModEq_algebraMap_iff] at h
  simpa using h

private lemma polyQPochhammer_add_eq_prod_Icc (d k : ℕ) :
    polyQPochhammer ℤ (d + k) =
      polyQPochhammer ℤ d * ∏ i ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℤ[X]) ^ (d + i)) := by
  rw [polyQPochhammer_def, qPochhammer_add, ← polyQPochhammer_def, qPochhammer_def]
  congr 1
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Order.succ_eq_add_one,
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_succ', ← pow_add, show d + 1 + i = d + (1 + i) by omega]

private lemma polyQPochhammer_eq_mul_one_sub_mul_prod_Icc {K j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    polyQPochhammer ℤ K =
      polyQPochhammer ℤ (K - j) * (1 - (Polynomial.X : ℤ[X]) ^ K) *
        ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (Polynomial.X : ℤ[X]) ^ (K - i)) := by
  have hadd : polyQPochhammer ℤ K =
      polyQPochhammer ℤ (K - j) *
        ∏ i ∈ Finset.Icc 1 j, (1 - (Polynomial.X : ℤ[X]) ^ (K - j + i)) := by
    conv_lhs => rw [show K = (K - j) + j by omega]
    exact polyQPochhammer_add_eq_prod_Icc (K - j) j
  rw [hadd, mul_assoc]
  congr 1
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Order.succ_eq_add_one,
    Nat.add_sub_cancel, ← Finset.prod_range_reflect]
  have hcon : ∏ i ∈ Finset.range j, (1 - (Polynomial.X : ℤ[X]) ^ (K - j + (1 + (j - 1 - i)))) =
      ∏ i ∈ Finset.range j, (1 - (Polynomial.X : ℤ[X]) ^ (K - i)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i < j := Finset.mem_range.mp hi
    rw [show K - j + (1 + (j - 1 - i)) = K - i by omega]
  rw [hcon]
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Finset.prod_range_succ', Nat.sub_zero, Nat.succ_sub_one, mul_comm]
  congr 1
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Order.succ_eq_add_one,
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [add_comm 1 i]

private lemma polyQBinom_mul_polyQPochhammer_mul {m k : ℕ} (hkm : k ≤ m) :
    polyQBinom ℤ m k * polyQPochhammer ℤ k * polyQPochhammer ℤ (m - k) =
      (1 - (Polynomial.X : ℤ[X])) ^ m * polyQFactorial ℤ m := by
  simp only [polyQPochhammer_def, qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    ← polyQFactorial_def]
  calc polyQBinom ℤ m k * ((1 - Polynomial.X) ^ k * polyQFactorial ℤ k) *
        ((1 - Polynomial.X) ^ (m - k) * polyQFactorial ℤ (m - k))
      = ((1 - Polynomial.X) ^ k * (1 - Polynomial.X) ^ (m - k)) *
          (polyQBinom ℤ m k * (polyQFactorial ℤ k * polyQFactorial ℤ (m - k))) := by ring
    _ = (1 - (Polynomial.X : ℤ[X])) ^ m * polyQFactorial ℤ m := by
        rw [← pow_add, Nat.add_sub_of_le hkm, polyQBinom_def, polyQFactorial_def,
          polyQFactorial_def, polyQFactorial_def, qBinom_mul_qFactorial _ hkm]

private lemma polyQBinom_mul_prod_Icc_sub_eq {n a b j : ℕ} (hb1 : 1 ≤ b) (hba : b ≤ a)
    (hj1 : 1 ≤ j) (hjn : j < n) :
    polyQBinom ℤ (a * n) (b * n - j) *
        ∏ i ∈ Finset.Icc 1 j, (1 - (Polynomial.X : ℤ[X]) ^ ((a - b) * n + i)) =
      polyQBinom ℤ (a * n) (b * n) * (1 - (Polynomial.X : ℤ[X]) ^ (b * n)) *
        ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (Polynomial.X : ℤ[X]) ^ (b * n - i)) := by
  have _hn : 0 < n := by omega
  have hjK : j ≤ b * n := le_trans (le_of_lt hjn) (Nat.le_mul_of_pos_left n hb1)
  have hKM : b * n ≤ a * n := Nat.mul_le_mul_right n hba
  have hKjM : b * n - j ≤ a * n := le_trans (Nat.sub_le _ _) hKM
  have hsubEq : a * n - (b * n - j) = (a - b) * n + j := by
    have : (a - b) * n = a * n - b * n := Nat.sub_mul a b n
    omega
  refine (isRegular_polyQPochhammer ℤ (b * n - j)).right ?_
  refine (isRegular_polyQPochhammer ℤ (a * n - b * n)).right ?_
  have hL : (polyQBinom ℤ (a * n) (b * n - j) *
        ∏ i ∈ Finset.Icc 1 j, (1 - (Polynomial.X : ℤ[X]) ^ ((a - b) * n + i))) *
        polyQPochhammer ℤ (b * n - j) * polyQPochhammer ℤ (a * n - b * n) =
      (1 - (Polynomial.X : ℤ[X])) ^ (a * n) * polyQFactorial ℤ (a * n) := by
    have hp1 : polyQPochhammer ℤ (a * n - b * n) *
        ∏ i ∈ Finset.Icc 1 j, (1 - (Polynomial.X : ℤ[X]) ^ ((a - b) * n + i)) =
        polyQPochhammer ℤ (a * n - (b * n - j)) := by
      rw [hsubEq, ← Nat.sub_mul, polyQPochhammer_add_eq_prod_Icc]
    calc _ = polyQBinom ℤ (a * n) (b * n - j) * polyQPochhammer ℤ (b * n - j) *
            (polyQPochhammer ℤ (a * n - b * n) *
              ∏ i ∈ Finset.Icc 1 j, (1 - (Polynomial.X : ℤ[X]) ^ ((a - b) * n + i))) := by ring
      _ = _ := by rw [hp1, polyQBinom_mul_polyQPochhammer_mul hKjM]
  have hR : (polyQBinom ℤ (a * n) (b * n) * (1 - (Polynomial.X : ℤ[X]) ^ (b * n)) *
        ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (Polynomial.X : ℤ[X]) ^ (b * n - i))) *
        polyQPochhammer ℤ (b * n - j) * polyQPochhammer ℤ (a * n - b * n) =
      (1 - (Polynomial.X : ℤ[X])) ^ (a * n) * polyQFactorial ℤ (a * n) := by
    have hp2 : polyQPochhammer ℤ (b * n - j) * (1 - (Polynomial.X : ℤ[X]) ^ (b * n)) *
        ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (Polynomial.X : ℤ[X]) ^ (b * n - i)) =
        polyQPochhammer ℤ (b * n) :=
      (polyQPochhammer_eq_mul_one_sub_mul_prod_Icc hj1 hjK).symm
    calc _ = polyQBinom ℤ (a * n) (b * n) *
            (polyQPochhammer ℤ (b * n - j) * (1 - (Polynomial.X : ℤ[X]) ^ (b * n)) *
              ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (Polynomial.X : ℤ[X]) ^ (b * n - i))) *
            polyQPochhammer ℤ (a * n - b * n) := by ring
      _ = _ := by rw [hp2, polyQBinom_mul_polyQPochhammer_mul hKM]
  exact hL.trans hR.symm

private lemma prod_zpow_eq_zpow_sum_local {ι G : Type*} [CommGroupWithZero G]
    {x : G} (hx : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ (f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

private lemma sum_Icc_one_pred_int (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (k - 1), (i : ℤ) = ((k * (k - 1) / 2 : ℕ) : ℤ) := by
  have h2 : 2 * ∑ i ∈ Finset.Icc 1 (k - 1), (i : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel] at ih ⊢
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add, ih]
        push_cast
        ring
  have hd : k * (k - 1) / 2 * 2 = k * (k - 1) :=
    Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
  have hcast : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    cases k with | zero => simp | succ k => simp
  omega

private lemma qModEq_one_sub_X_pow_sub_local {n i c : ℕ} (hn : 0 < n) (hic : i ≤ c * n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n - i))
      (-(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) := by
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hexp : ((c * n - i : ℕ) : ℤ) = -(i : ℤ) + (c : ℤ) * (n : ℤ) := by omega
  have hred : RatFunc.QModEq (Polynomial.cyclotomic n ℤ) ((RatFunc.X : ℤ⟮X⟯) ^ (c * n - i))
      ((RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ))) := by
    rw [← zpow_natCast, hexp]
    exact RatFunc.qModEq_X_zpow_add_mul_cyclotomic hn (-(i : ℤ)) c
  have hrhs : (1 - (RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ))) =
      -(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i) := by
    have hi : (RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (RatFunc.X : ℤ⟮X⟯) ^ i = 1 := by
      rw [← zpow_natCast (RatFunc.X : ℤ⟮X⟯) i, ← zpow_add₀ hX0, neg_add_cancel, zpow_zero]
    linear_combination -hi
  exact ((RatFunc.qModEq_refl (Polynomial.cyclotomic n ℤ) 1).sub hred).congr rfl hrhs

private lemma qModEq_qInt_X_pow_self {n b : ℕ} (hn : 0 < n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (qInt ((RatFunc.X : ℤ⟮X⟯) ^ n) b) (b : ℤ⟮X⟯) := by
  rw [qInt_def, show (b : ℤ⟮X⟯) = ∑ _ ∈ Finset.range b, (1 : ℤ⟮X⟯) by simp]
  refine RatFunc.QModEq.sum (Finset.range b) fun t _ ↦ ?_
  have hexp : ((t * n : ℕ) : ℤ) = 0 + (t : ℤ) * (n : ℤ) := by push_cast; ring
  have hX := RatFunc.qModEq_X_zpow_add_mul_cyclotomic hn 0 t
  rw [← pow_mul, mul_comm n t, ← zpow_natCast, hexp]
  simpa using hX

private lemma qModEq_one_sub_X_pow_mul_cyclotomic_sq {n b : ℕ} (hn : 0 < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (1 - (RatFunc.X : ℤ⟮X⟯) ^ (b * n)) ((b : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) := by
  have hfac : 1 - (RatFunc.X : ℤ⟮X⟯) ^ (b * n) =
      (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * qInt ((RatFunc.X : ℤ⟮X⟯) ^ n) b := by
    rw [mul_comm b n, pow_mul, one_sub_mul_qInt]
  have hres := (qModEq_qInt_X_pow_self (b := b) hn).mul_of_isQCongruentZero
    (isQCongruentZero_cyclotomic_X_pow_sub_one hn)
  rw [← hfac] at hres
  exact hres.congr rfl (by ring)

private lemma qModEq_prod_Icc_sub_local {n b j : ℕ} (hn : 0 < n) (hb1 : 1 ≤ b) (hjn : j < n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (∏ i ∈ Finset.Icc 1 (j - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (b * n - i)))
      ((-1 : ℤ⟮X⟯) ^ (j - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
        ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) := by
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hterm : ∀ i ∈ Finset.Icc 1 (j - 1),
      RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (b * n - i))
        (-(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) := fun i hi ↦ by
    have hij : i ≤ j - 1 := (Finset.mem_Icc.mp hi).2
    have hjbn : j ≤ b * n := le_trans (le_of_lt hjn) (Nat.le_mul_of_pos_left n hb1)
    exact qModEq_one_sub_X_pow_sub_local hn (by omega)
  have hrearr :
      ∏ i ∈ Finset.Icc 1 (j - 1),
          (-(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) =
        (-1 : ℤ⟮X⟯) ^ (j - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
          ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i) := by
    have hneg : ∀ i : ℕ, -(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i) =
        (-1 : ℤ⟮X⟯) * ((RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) :=
      fun i ↦ by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      ← mul_assoc]
    congr 2
    rw [prod_zpow_eq_zpow_sum_local hX0, Finset.sum_neg_distrib, sum_Icc_one_pred_int]
  exact (RatFunc.QModEq.prod (Finset.Icc 1 (j - 1))
    (fun i _ ↦ isQLocalAt_one_sub_X_pow _ _) hterm).congr rfl hrearr

private lemma qModEq_polyQBinom_sub_cyclotomic_sq' {n a b j : ℕ} (hn : 0 < n) (hb1 : 1 ≤ b)
    (hj1 : 1 ≤ j) (hjn : j < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (b * n - j)))
      ((b : ℤ⟮X⟯) * (Nat.choose a b : ℤ⟮X⟯) * (-1 : ℤ⟮X⟯) ^ (j - 1) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
        (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j)) := by
  rcases lt_or_ge a b with hab | hba
  · have hlt : a * n < b * n - j := by
      have h1 : (a + 1) * n ≤ b * n := Nat.mul_le_mul_right n hab
      rw [Nat.add_mul, one_mul] at h1
      omega
    rw [polyQBinom_def, qBinom_eq_zero_of_lt _ hlt, Nat.choose_eq_zero_of_lt hab]
    simp
  · let Dpoly : ℤ[X] := ∏ i ∈ Finset.Icc 1 j, (1 - (Polynomial.X : ℤ[X]) ^ ((a - b) * n + i))
    let D₀poly : ℤ[X] := ∏ i ∈ Finset.Icc 1 j, (1 - (Polynomial.X : ℤ[X]) ^ i)
    have hDNe : Dpoly ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦
      one_sub_X_pow_poly_ne_zero (by have := (Finset.mem_Icc.mp hi).1; omega)
    have hD₀Ne : D₀poly ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦
      one_sub_X_pow_poly_ne_zero (Finset.mem_Icc.mp hi).1
    have hDrel : IsRelPrime Dpoly (Polynomial.cyclotomic n ℤ) := by
      refine IsRelPrime.prod_left fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
      refine Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn (by omega) fun hdvd ↦ ?_
      have hmod : ((a - b) * n + i) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : i < n)] at hmod
      omega
    have hD₀rel : IsRelPrime D₀poly (Polynomial.cyclotomic n ℤ) := by
      refine IsRelPrime.prod_left fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
      exact Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hi1
        (Nat.not_dvd_of_pos_of_lt hi1 (by omega))
    have hDcong : RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
        (algebraMap ℤ[X] ℤ⟮X⟯ D₀poly) (algebraMap ℤ[X] ℤ⟮X⟯ Dpoly) := by
      simp only [D₀poly, Dpoly, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
      refine RatFunc.QModEq.prod (Finset.Icc 1 j)
        (fun i _ ↦ isQLocalAt_one_sub_X_pow _ i) (fun i _ ↦ (RatFunc.qModEq_refl _ 1).sub ?_)
      have hexp : ((i : ℤ) + ((a - b : ℕ) : ℤ) * (n : ℤ)) = (((a - b) * n + i : ℕ) : ℤ) := by
        push_cast; ring
      have hX := (RatFunc.qModEq_X_zpow_add_mul_cyclotomic hn (i : ℤ) ((a - b : ℕ) : ℤ)).symm
      rw [hexp, zpow_natCast, zpow_natCast] at hX
      exact hX
    have hInvD := RatFunc.qModEq_one_div_of_qModEq hDNe hD₀Ne hDrel hD₀rel hDcong
    have hProdSub := qModEq_prod_Icc_sub_local hn hb1 hjn
    let f₁ : ℤ⟮X⟯ := 1 - (RatFunc.X : ℤ⟮X⟯) ^ (b * n)
    let g₁ : ℤ⟮X⟯ := (b : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)
    let f₂ : ℤ⟮X⟯ :=
      algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (b * n)) *
        (∏ i ∈ Finset.Icc 1 (j - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (b * n - i))) *
        (1 / algebraMap ℤ[X] ℤ⟮X⟯ Dpoly)
    let g₂ : ℤ⟮X⟯ :=
      (Nat.choose a b : ℤ⟮X⟯) *
        ((-1 : ℤ⟮X⟯) ^ (j - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
          ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) *
        (1 / algebraMap ℤ[X] ℤ⟮X⟯ D₀poly)
    have hf₂Loc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) f₂ :=
      ((RatFunc.isQLocalAt_algebraMap _ _).mul
        (RatFunc.IsQLocalAt.prod _ fun i _ ↦ isQLocalAt_one_sub_X_pow _ _)).mul
        ⟨1, Dpoly, hDNe, by simp, hDrel⟩
    have hg₁Zero : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ) g₁ :=
      (isQCongruentZero_cyclotomic_X_pow_sub_one hn).mul_left (RatFunc.isQLocalAt_natCast _ b)
    have hf₂g₂ : RatFunc.QModEq (Polynomial.cyclotomic n ℤ) f₂ g₂ := by
      have hlocB : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
          ((-1 : ℤ⟮X⟯) ^ (j - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
            ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) := by
        have hlocX := RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn
          (-((j * (j - 1) / 2 : ℕ) : ℤ)) 1
        rw [pow_one] at hlocX
        exact (((RatFunc.isQLocalAt_one _).neg.pow _).mul hlocX).mul
          (RatFunc.IsQLocalAt.prod _ fun i _ ↦ isQLocalAt_one_sub_X_pow _ _)
      exact (((qModEq_polyQBinom_mul_cyclotomic hn a b).mul (RatFunc.isQLocalAt_algebraMap _ _)
        hlocB hProdSub).mul ((RatFunc.isQLocalAt_algebraMap _ _).mul
        (RatFunc.IsQLocalAt.prod _ fun i _ ↦ isQLocalAt_one_sub_X_pow _ _))
        ⟨1, D₀poly, hD₀Ne, by simp, hD₀rel⟩ hInvD)
    have hmul := RatFunc.QModEq.mul_sq_of_isQCongruentZero
      (qModEq_one_sub_X_pow_mul_cyclotomic_sq hn) hf₂Loc hg₁Zero hf₂g₂
    have hL : f₁ * f₂ = algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (b * n - j)) := by
      have hpoly := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) (polyQBinom_mul_prod_Icc_sub_eq hb1 hba hj1 hjn)
      simp only [map_mul, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X] at hpoly
      have hDmap : algebraMap ℤ[X] ℤ⟮X⟯ Dpoly =
          ∏ i ∈ Finset.Icc 1 j, (1 - (RatFunc.X : ℤ⟮X⟯) ^ ((a - b) * n + i)) := by
        simp [Dpoly, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
      rw [← hDmap] at hpoly
      have hDRatNe : algebraMap ℤ[X] ℤ⟮X⟯ Dpoly ≠ 0 := RatFunc.algebraMap_ne_zero hDNe
      dsimp only [f₁, f₂]
      calc _ = (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (b * n)) *
              (1 - (RatFunc.X : ℤ⟮X⟯) ^ (b * n)) *
              ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (b * n - i))) /
            algebraMap ℤ[X] ℤ⟮X⟯ Dpoly := by ring
        _ = _ := by rw [← hpoly, mul_div_cancel_right₀ _ hDRatNe]
    have hR : g₁ * g₂ =
        (b : ℤ⟮X⟯) * (Nat.choose a b : ℤ⟮X⟯) * (-1 : ℤ⟮X⟯) ^ (j - 1) *
          (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) := by
      have hD₀split : algebraMap ℤ[X] ℤ⟮X⟯ D₀poly =
          (∏ i ∈ Finset.Icc 1 (j - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) *
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) := by
        have hmem : D₀poly = (∏ i ∈ Finset.Icc 1 (j - 1), (1 - (Polynomial.X : ℤ[X]) ^ i)) *
            (1 - (Polynomial.X : ℤ[X]) ^ j) := by
          dsimp only [D₀poly]
          nth_rw 1 [show j = (j - 1) + 1 by omega]
          rw [Finset.prod_Icc_succ_top (by omega), Nat.sub_add_cancel hj1]
        have hm := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) hmem
        simpa [map_mul, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X] using hm
      have hprodNe : (∏ i ∈ Finset.Icc 1 (j - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi ↦
          one_sub_X_pow_ratFunc_ne_zero (Finset.mem_Icc.mp hi).1
      have hjNe : (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) ≠ 0 := one_sub_X_pow_ratFunc_ne_zero hj1
      dsimp only [g₁, g₂]
      rw [hD₀split]
      field_simp [hprodNe, hjNe]
    exact hmul.congr hL hR

private lemma qModEq_straub_interior_term {n a B j : ℕ} (hn : 0 < n) (hB : 1 ≤ B)
    (hj1 : 1 ≤ j) (hjn : j < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 3)
      ((RatFunc.X : ℤ⟮X⟯) ^ ((n - j) * (B * n - j)) *
        (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ n j) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (B * n - j))))
      (((B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2) *
        ((RatFunc.X : ℤ⟮X⟯) ^ j / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) ^ 2)) := by
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  let u₂ : ℤ⟮X⟯ :=
    (-1 : ℤ⟮X⟯) ^ (j - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
      (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j)
  let v₂ : ℤ⟮X⟯ :=
    (B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) * (-1 : ℤ⟮X⟯) ^ (j - 1) *
      (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
      (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j)
  have h1jInvLoc := isQLocalAt_inv_one_sub_X_pow hn hj1 hjn
  have hlocX1 : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
      ((RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ))) := by
    have h := RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn (-((j * (j - 1) / 2 : ℕ) : ℤ)) 1
    rwa [pow_one] at h
  have hu₀ : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ) u₂ := by
    have hEq : u₂ =
        ((-1 : ℤ⟮X⟯) ^ (j - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
          (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j))) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) := by
      dsimp only [u₂]; ring
    rw [hEq]
    exact (isQCongruentZero_cyclotomic_X_pow_sub_one hn).mul_left
      ((((RatFunc.isQLocalAt_one _).neg.pow _).mul hlocX1).mul h1jInvLoc)
  have hv₁ : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (B * n - j))) := by
    have hv1 : RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
        (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (B * n - j))) v₂ :=
      (qModEq_polyQBinom_sub_cyclotomic_sq' hn hB hj1 hjn).of_dvd (dvd_pow_self _ (by decide))
    have hv₂₀ : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ) v₂ := by
      have hEq : v₂ =
          ((B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) * (-1 : ℤ⟮X⟯) ^ (j - 1) *
            (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
            (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j))) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) := by
        dsimp only [v₂]; ring
      rw [hEq]
      exact (isQCongruentZero_cyclotomic_X_pow_sub_one hn).mul_left
        (((((RatFunc.isQLocalAt_natCast _ B).mul (RatFunc.isQLocalAt_natCast _ _)).mul
          ((RatFunc.isQLocalAt_one _).neg.pow _)).mul hlocX1).mul h1jInvLoc)
    exact RatFunc.qModEq_zero_iff.mp (hv1.trans (RatFunc.qModEq_zero_iff.mpr hv₂₀))
  have hprod2 := RatFunc.qModEq_mul_cube_of_isQCongruentZero
    (qModEq_polyQBinom_cyclotomic_sq hj1 hjn) hu₀
    (qModEq_polyQBinom_sub_cyclotomic_sq' hn hB hj1 hjn) hv₁
  have hprodSimp : u₂ * v₂ =
      (B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) : ℕ) : ℤ)) *
        ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) ^ 2 := by
    have hsign : (-1 : ℤ⟮X⟯) ^ (j - 1) * (-1 : ℤ⟮X⟯) ^ (j - 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hd2 : j * (j - 1) / 2 * 2 = j * (j - 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self j).two_dvd
    have hexp : -((j * (j - 1) / 2 : ℕ) : ℤ) + -((j * (j - 1) / 2 : ℕ) : ℤ) =
        -((j * (j - 1) : ℕ) : ℤ) := by omega
    have hxp : (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) =
        (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hX0, hexp]
    have hsq : (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) ^ 2 = ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2 := by ring
    dsimp only [u₂, v₂]
    rw [div_mul_div_comm, ← pow_two (1 - (RatFunc.X : ℤ⟮X⟯) ^ j)]
    congr 1
    calc ((-1 : ℤ⟮X⟯) ^ (j - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) *
            ((B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) * (-1 : ℤ⟮X⟯) ^ (j - 1) *
              (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
              (1 - (RatFunc.X : ℤ⟮X⟯) ^ n))
        = (B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) *
            ((-1 : ℤ⟮X⟯) ^ (j - 1) * (-1 : ℤ⟮X⟯) ^ (j - 1)) *
            ((RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ)) *
              (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) / 2 : ℕ) : ℤ))) *
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) ^ 2 := by ring
      _ = _ := by rw [hsign, hxp, hsq]; ring
  rw [hprodSimp] at hprod2
  have hlocX2 : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
      ((RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) : ℕ) : ℤ))) := by
    have h := RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn (-((j * (j - 1) : ℕ) : ℤ)) 1
    rwa [pow_one] at h
  have hu₂v₂Zero : RatFunc.IsQCongruentZero ((Polynomial.cyclotomic n ℤ) ^ 2)
      ((B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) : ℕ) : ℤ)) *
        ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) ^ 2) := by
    have hEq : (B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) : ℕ) : ℤ)) *
        ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) ^ 2 =
        ((B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) *
          (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) : ℕ) : ℤ)) *
          (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j)) ^ 2) *
          ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2 := by
      simp only [div_eq_mul_inv, inv_pow, one_mul]
      ring
    rw [hEq]
    refine (isQCongruentZero_cyclotomic_sq_X_pow_sub_one_sq hn).mul_left ?_
    exact (RatFunc.isQLocalAt_pow_iff (by decide : 1 ≤ 2)).mpr
      ((((RatFunc.isQLocalAt_natCast _ B).mul (RatFunc.isQLocalAt_natCast _ _)).mul hlocX2).mul
        (h1jInvLoc.pow 2))
  have hpowMod : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 1)
      ((RatFunc.X : ℤ⟮X⟯) ^ ((n - j) * (B * n - j))) ((RatFunc.X : ℤ⟮X⟯) ^ ((j ^ 2 : ℕ) : ℤ)) := by
    have hjnle : j ≤ n := le_of_lt hjn
    have hBnle : j ≤ B * n := le_trans hjnle (Nat.le_mul_of_pos_left n hB)
    have hexp : (((n - j) * (B * n - j) : ℕ) : ℤ) =
        (j ^ 2 : ℕ) + ((B : ℤ) * (n : ℤ) - ((B + 1 : ℕ) : ℤ) * (j : ℤ)) * (n : ℤ) := by
      have hnz : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := by omega
      have hBnz : ((B * n - j : ℕ) : ℤ) = (B : ℤ) * (n : ℤ) - (j : ℤ) := by omega
      rw [Nat.cast_mul, hnz, hBnz]
      push_cast
      ring
    rw [pow_one, ← zpow_natCast, hexp]
    exact RatFunc.qModEq_X_zpow_add_mul_cyclotomic hn _ _
  have hlocExp : RatFunc.IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3)
      ((RatFunc.X : ℤ⟮X⟯) ^ ((n - j) * (B * n - j))) := by
    have h := RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn (((n - j) * (B * n - j) : ℕ) : ℤ) 3
    rwa [zpow_natCast] at h
  have hStep1 := hprod2.mul_left hlocExp
  have hStep2 := (hpowMod.mul_pow_of_isQCongruentZero (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
    hu₂v₂Zero).congr (mul_comm _ _) (mul_comm _ _)
  have hFinalEq : (RatFunc.X : ℤ⟮X⟯) ^ ((j ^ 2 : ℕ) : ℤ) *
        ((B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) *
          (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) : ℕ) : ℤ)) *
          ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) ^ 2) =
      ((B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2) *
        ((RatFunc.X : ℤ⟮X⟯) ^ j / (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) ^ 2) := by
    have hexp2 : ((j ^ 2 : ℕ) : ℤ) + -((j * (j - 1) : ℕ) : ℤ) = (j : ℤ) := by
      have hjj : j * (j - 1) + j = j ^ 2 := by
        cases j with | zero => simp | succ m => simp; ring
      omega
    have hxmul : (RatFunc.X : ℤ⟮X⟯) ^ ((j ^ 2 : ℕ) : ℤ) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) : ℕ) : ℤ)) = (RatFunc.X : ℤ⟮X⟯) ^ j := by
      rw [← zpow_add₀ hX0, hexp2, zpow_natCast]
    calc _ = ((B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2) *
            (((RatFunc.X : ℤ⟮X⟯) ^ ((j ^ 2 : ℕ) : ℤ) *
              (RatFunc.X : ℤ⟮X⟯) ^ (-((j * (j - 1) : ℕ) : ℤ))) /
              (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) ^ 2) := by ring
      _ = _ := by rw [hxmul]
  exact (hStep1.trans hStep2).congr rfl hFinalEq

private lemma qModEq_straub_interior_sum {n a B : ℕ} (hn : 0 < n) (hB : 1 ≤ B) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 3)
      (∑ j ∈ Finset.Icc 1 (n - 1),
        (RatFunc.X : ℤ⟮X⟯) ^ ((n - j) * (B * n - j)) *
          (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ n j) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (B * n - j))))
      (-(B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) *
        (((n : ℤ⟮X⟯) ^ 2 - 1) / 12) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2) := by
  have hsum1 := RatFunc.QModEq.sum (Finset.Icc 1 (n - 1)) fun j hj ↦
    qModEq_straub_interior_term (a := a) hn hB (Finset.mem_Icc.mp hj).1
      (by have := (Finset.mem_Icc.mp hj).2; omega)
  rw [← Finset.mul_sum] at hsum1
  have huCoef : RatFunc.IsQCongruentZero ((Polynomial.cyclotomic n ℤ) ^ 2)
      ((B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2) :=
    (isQCongruentZero_cyclotomic_sq_X_pow_sub_one_sq hn).mul_left
      ((RatFunc.isQLocalAt_natCast _ B).mul (RatFunc.isQLocalAt_natCast _ _))
  have hsumMod := RatFunc.qModEq_sum_X_pow_div_one_sub_X_pow_sq hn
  rw [← pow_one (Polynomial.cyclotomic n ℤ)] at hsumMod
  have hlift := hsumMod.mul_pow_of_isQCongruentZero (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) huCoef
  refine hsum1.trans (hlift.congr rfl ?_)
  ring

private lemma int_succ_mul_choose_eq (a k : ℕ) :
    ((k : ℤ) + 1) * (Nat.choose a (k + 1) : ℤ) =
      ((a : ℤ) - (k : ℤ)) * (Nat.choose a k : ℤ) := by
  have h1 : ((a + 1 : ℕ) : ℤ) * (Nat.choose a k : ℤ) =
      (Nat.choose (a + 1) (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq a k
  rw [Nat.choose_succ_succ, add_comm (Nat.choose a k) (Nat.choose a (k + 1))] at h1
  push_cast at h1
  linarith

private lemma int_sub_mul_choose_succ (a b : ℕ) :
    ((a + 1 : ℤ) - (b : ℤ)) * (Nat.choose (a + 1) b : ℤ) =
      ((a + 1 : ℤ)) * (Nat.choose a b : ℤ) := by
  cases b with
  | zero => simp
  | succ k =>
    rw [Nat.choose_succ_succ, add_comm (Nat.choose a k)]
    push_cast
    have h := int_succ_mul_choose_eq a k
    linarith

private lemma int_straub_coeff_step (a b : ℕ) (hb : 1 ≤ b) :
    ((a : ℤ) - (b : ℤ)) * (b : ℤ) * (Nat.choose a b : ℤ) +
        ((a : ℤ) - ((b - 1 : ℕ) : ℤ)) * ((b - 1 : ℕ) : ℤ) * (Nat.choose a (b - 1) : ℤ) +
        2 * (b : ℤ) * (Nat.choose a b : ℤ) =
      (((a + 1 : ℕ) : ℤ) - (b : ℤ)) * (b : ℤ) * (Nat.choose (a + 1) b : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [Nat.add_sub_cancel]
  have h1 := int_succ_mul_choose_eq a k
  have h2 := int_sub_mul_choose_succ a (k + 1)
  push_cast at h1 h2 ⊢
  have h1' : (((a : ℤ) - (k : ℤ)) * (Nat.choose a k : ℤ)) * (k : ℤ) =
      (((k : ℤ) + 1) * (Nat.choose a (k + 1) : ℤ)) * (k : ℤ) := by rw [h1]
  have h2' : ((a : ℤ) + 1 - ((k : ℤ) + 1)) * (Nat.choose (a + 1) (k + 1) : ℤ) * ((k : ℤ) + 1) =
      (((a : ℤ) + 1) * (Nat.choose a (k + 1) : ℤ)) * ((k : ℤ) + 1) := by rw [h2]
  linarith

/-- **Straub's $q$-Wolstenholme--Ljunggren supercongruence** modulo $\Phi_n(X)^3$: for every
$n > 0$ and $a, b \in \mathbb{N}$,
$\binom{a n}{b n}_X \equiv \binom{a}{b}_{X^{n^2}} - (a - b) b \binom{a}{b} \frac{n^2 - 1}{24}
(X^n - 1)^2 \pmod{\Phi_n(X)^3}$. -/
theorem qModEq_polyQBinom_mul_cyclotomic_cube {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 3)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (b * n)))
      (algebraMap ℤ[X] ℤ⟮X⟯ (qBinom ((Polynomial.X : ℤ[X]) ^ (n ^ 2)) a b) -
        ((a : ℤ⟮X⟯) - (b : ℤ⟮X⟯)) * (b : ℤ⟮X⟯) * (Nat.choose a b : ℤ⟮X⟯) *
          (((n : ℤ⟮X⟯) ^ 2 - 1) / 24) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      have hpos : 0 < (b + 1) * n := Nat.mul_pos (Nat.succ_pos b) hn
      rw [zero_mul, polyQBinom_def, qBinom_eq_zero_of_lt _ hpos, qBinom_zero_left_succ,
        Nat.choose_zero_succ]
      simp
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      set B := b + 1
      have hmapSplit : algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ ((a + 1) * n) (B * n)) =
          (RatFunc.X : ℤ⟮X⟯) ^ (B * n ^ 2) *
              algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (B * n)) +
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (b * n)) +
            ∑ j ∈ Finset.Icc 1 (n - 1),
              (RatFunc.X : ℤ⟮X⟯) ^ ((n - j) * (B * n - j)) *
                (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ n j) *
                  algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (B * n - j))) := by
        have h := congrArg (algebraMap ℤ[X] ℤ⟮X⟯)
          (polyQBinom_mul_split (n := n) (a := a) (B := B) hn (Nat.succ_pos b))
        simpa [B, map_add, map_mul, map_sum, map_pow, RatFunc.algebraMap_X, mul_assoc] using h
      have hXbnMod : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 1)
          ((RatFunc.X : ℤ⟮X⟯) ^ (B * n ^ 2)) 1 := by
        have hexp : ((B * n ^ 2 : ℕ) : ℤ) = 0 + ((B * n : ℕ) : ℤ) * (n : ℤ) := by
          push_cast; ring
        rw [pow_one, ← zpow_natCast, hexp]
        simpa using RatFunc.qModEq_X_zpow_add_mul_cyclotomic hn 0 (B * n)
      have hXbnLoc : RatFunc.IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3)
          ((RatFunc.X : ℤ⟮X⟯) ^ (B * n ^ 2)) := by
        have h := RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn ((B * n ^ 2 : ℕ) : ℤ) 3
        rwa [zpow_natCast] at h
      let lead₀ : ℤ⟮X⟯ :=
        (RatFunc.X : ℤ⟮X⟯) ^ (B * n ^ 2) *
          algebraMap ℤ[X] ℤ⟮X⟯ (qBinom ((Polynomial.X : ℤ[X]) ^ (n ^ 2)) a B)
      let err₀ : ℤ⟮X⟯ :=
        ((a : ℤ⟮X⟯) - (B : ℤ⟮X⟯)) * (B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) *
          (((n : ℤ⟮X⟯) ^ 2 - 1) / 24) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2
      have herr₀Zero : RatFunc.IsQCongruentZero ((Polynomial.cyclotomic n ℤ) ^ 2) err₀ := by
        dsimp only [err₀]
        refine (isQCongruentZero_cyclotomic_sq_X_pow_sub_one_sq hn).mul_left ?_
        exact (((((RatFunc.isQLocalAt_natCast _ a).sub (RatFunc.isQLocalAt_natCast _ B)).mul
          (RatFunc.isQLocalAt_natCast _ B)).mul (RatFunc.isQLocalAt_natCast _ _)).mul
          (isQLocalAt_twentyFour n hn 2 (by decide)))
      have hXbnErr : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 3)
          ((RatFunc.X : ℤ⟮X⟯) ^ (B * n ^ 2) * err₀) err₀ :=
        (hXbnMod.mul_pow_of_isQCongruentZero (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
          herr₀Zero).congr (mul_comm _ _) (by ring)
      have hJ0 : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 3)
          ((RatFunc.X : ℤ⟮X⟯) ^ (B * n ^ 2) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * n) (B * n)))
          (lead₀ - err₀) := by
        have hmul := ((ih B).mul_left hXbnLoc).congr rfl (mul_sub _ _ _)
        exact hmul.trans ((RatFunc.qModEq_refl _ lead₀).sub hXbnErr)
      have hAll := ((hJ0.add (ih b)).add (qModEq_straub_interior_sum hn (Nat.succ_pos b))).congr
        hmapSplit.symm rfl
      have hMain : lead₀ + algebraMap ℤ[X] ℤ⟮X⟯ (qBinom ((Polynomial.X : ℤ[X]) ^ (n ^ 2)) a b) =
          algebraMap ℤ[X] ℤ⟮X⟯ (qBinom ((Polynomial.X : ℤ[X]) ^ (n ^ 2)) (a + 1) B) := by
        have hq : qBinom ((Polynomial.X : ℤ[X]) ^ (n ^ 2)) (a + 1) B =
            ((Polynomial.X : ℤ[X]) ^ (n ^ 2)) ^ B *
              qBinom ((Polynomial.X : ℤ[X]) ^ (n ^ 2)) a B +
              qBinom ((Polynomial.X : ℤ[X]) ^ (n ^ 2)) a b := by
          simpa [B] using qBinom_succ_succ ((Polynomial.X : ℤ[X]) ^ (n ^ 2)) a b
        have hqm := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) hq
        simpa [lead₀, map_add, map_mul, map_pow, RatFunc.algebraMap_X, ← pow_mul,
          mul_comm (n ^ 2) B] using hqm.symm
      have hErr : err₀ +
            ((a : ℤ⟮X⟯) - (b : ℤ⟮X⟯)) * (b : ℤ⟮X⟯) * (Nat.choose a b : ℤ⟮X⟯) *
              (((n : ℤ⟮X⟯) ^ 2 - 1) / 24) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2 +
            (B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) *
              (((n : ℤ⟮X⟯) ^ 2 - 1) / 12) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2 =
          (((a + 1 : ℕ) : ℤ⟮X⟯) - (B : ℤ⟮X⟯)) * (B : ℤ⟮X⟯) * (Nat.choose (a + 1) B : ℤ⟮X⟯) *
            (((n : ℤ⟮X⟯) ^ 2 - 1) / 24) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2 := by
        have hcZ := congrArg (Int.cast : ℤ → ℤ⟮X⟯) (int_straub_coeff_step a B (Nat.succ_pos b))
        simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
          show B - 1 = b from rfl] at hcZ
        have h12 : (((n : ℤ⟮X⟯) ^ 2 - 1) / 12) = 2 * (((n : ℤ⟮X⟯) ^ 2 - 1) / 24) := by
          have h24 : (12 : ℤ⟮X⟯)⁻¹ = 2 * (24 : ℤ⟮X⟯)⁻¹ := by
            have hn12 : (12 : ℤ⟮X⟯) ≠ 0 := ratFunc_ofNat_ne_zero (by decide)
            have hn24 : (24 : ℤ⟮X⟯) ≠ 0 := ratFunc_ofNat_ne_zero (by decide)
            field_simp [hn12, hn24]
            norm_num
          simp only [div_eq_mul_inv, h24]
          ring
        dsimp only [err₀]
        rw [h12]
        calc _ = (((a : ℤ⟮X⟯) - (B : ℤ⟮X⟯)) * (B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯) +
                ((a : ℤ⟮X⟯) - (b : ℤ⟮X⟯)) * (b : ℤ⟮X⟯) * (Nat.choose a b : ℤ⟮X⟯) +
                2 * (B : ℤ⟮X⟯) * (Nat.choose a B : ℤ⟮X⟯)) *
              (((n : ℤ⟮X⟯) ^ 2 - 1) / 24) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2 := by ring
          _ = _ := by rw [hcZ]
      refine hAll.congr rfl ?_
      rw [← hMain, ← hErr]
      ring

/-- Central specialization of Straub's $q$-Wolstenholme--Ljunggren supercongruence modulo
$\Phi_n(X)^3$: for every $n > 0$,
$\binom{2n}{n}_X \equiv 1 + X^{n^2} - \frac{n^2 - 1}{12} (X^n - 1)^2 \pmod{\Phi_n(X)^3}$. -/
theorem qModEq_central_polyQBinom_cyclotomic_cube {n : ℕ} (hn : 0 < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 3)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n))
      (1 + (RatFunc.X : ℤ⟮X⟯) ^ (n ^ 2) -
        (((n : ℤ⟮X⟯) ^ 2 - 1) / 12) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2) := by
  have h := qModEq_polyQBinom_mul_cyclotomic_cube hn 2 1
  rw [one_mul] at h
  refine h.congr rfl ?_
  have hq : qBinom ((Polynomial.X : ℤ[X]) ^ (n ^ 2)) 2 1 = 1 + (Polynomial.X : ℤ[X]) ^ (n ^ 2) := by
    rw [qBinom_one_right, qInt_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
      pow_one]
  have h12 : (12 : ℤ⟮X⟯)⁻¹ = 2 * (24 : ℤ⟮X⟯)⁻¹ := by
    have hn12 : (12 : ℤ⟮X⟯) ≠ 0 := ratFunc_ofNat_ne_zero (by decide)
    have hn24 : (24 : ℤ⟮X⟯) ≠ 0 := ratFunc_ofNat_ne_zero (by decide)
    field_simp [hn12, hn24]
    norm_num
  rw [hq]
  simp only [map_add, map_one, map_pow, RatFunc.algebraMap_X, Nat.cast_ofNat,
    show Nat.choose 2 1 = 2 by decide, div_eq_mul_inv, h12]
  ring

/-- Central specialization of Straub's supercongruence modulo $\Phi_n(X)^2$ in $\mathbb{Z}(X)$:
for every $n > 0$, $\binom{2n}{n}_X \equiv 2 - n(1 - X^n) \pmod{\Phi_n(X)^2}$. -/
theorem qModEq_central_polyQBinom_cyclotomic_sq {n : ℕ} (hn : 0 < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n))
      (2 - (n : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) := by
  have hcube := (qModEq_central_polyQBinom_cyclotomic_cube hn).of_dvd
    (pow_dvd_pow (Polynomial.cyclotomic n ℤ) (by decide : 2 ≤ 3))
  have herr : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      ((((n : ℤ⟮X⟯) ^ 2 - 1) / 12) * ((RatFunc.X : ℤ⟮X⟯) ^ n - 1) ^ 2) 0 := by
    rw [RatFunc.qModEq_zero_iff]
    refine (isQCongruentZero_cyclotomic_sq_X_pow_sub_one_sq hn).mul_left ?_
    refine (RatFunc.isQLocalAt_pow_iff (by decide : 1 ≤ 2)).mpr ?_
    exact ⟨(n : ℤ[X]) ^ 2 - 1, Polynomial.C 12, Polynomial.C_ne_zero.mpr (by decide),
      by simp [map_ofNat], Polynomial.isRelPrime_C_cyclotomic hn (by decide)⟩
  have h1 : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n)) (1 + (RatFunc.X : ℤ⟮X⟯) ^ (n ^ 2)) :=
    hcube.trans (((RatFunc.qModEq_refl _ _).sub herr).congr rfl (by ring))
  have h2 : 1 + (RatFunc.X : ℤ⟮X⟯) ^ (n ^ 2) =
      2 - (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * qInt ((RatFunc.X : ℤ⟮X⟯) ^ n) n := by
    rw [one_sub_mul_qInt, ← pow_mul, ← pow_two]
    ring
  have h3 : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      ((1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * qInt ((RatFunc.X : ℤ⟮X⟯) ^ n) n)
      ((n : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) :=
    ((qModEq_qInt_X_pow_self hn).mul_of_isQCongruentZero
      (isQCongruentZero_cyclotomic_X_pow_sub_one hn)).congr rfl (mul_comm _ _)
  exact h1.trans (((RatFunc.qModEq_refl _ 2).sub h3).congr h2.symm rfl)

/-- Polynomial central congruence modulo $\Phi_n(X)^2$ in $\mathbb{Z}[X]$: for every $n > 0$,
$\Phi_n(X)^2 \mid \binom{2n}{n}_X - (2 - n(1 - X^n))$. -/
theorem cyclotomic_sq_dvd_central_polyQBinom_sub {n : ℕ} (hn : 0 < n) :
    (Polynomial.cyclotomic n ℤ) ^ 2 ∣
      polyQBinom ℤ (2 * n) n - (2 - (n : ℤ[X]) * (1 - Polynomial.X ^ n)) := by
  have h := qModEq_central_polyQBinom_cyclotomic_sq hn
  rw [← RatFunc.qModEq_algebraMap_iff]
  simpa [map_sub, map_mul, map_pow, map_one, map_natCast, map_ofNat, RatFunc.algebraMap_X] using h

private lemma sq_dvd_one_sub_pow_sub {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    t ^ 2 ∣ (1 - t) ^ k - (1 - (k : R) * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hEq : (1 - t) ^ (k + 1) - (1 - ((k + 1 : ℕ) : R) * t) =
        (1 - t) * ((1 - t) ^ k - (1 - (k : R) * t)) + (k : R) * t ^ 2 := by
      push_cast; ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_left _ _)

/-- **Andrews' $q$-Babbage congruence** in $\mathbb{Z}[X]$: for every odd prime $p$,
$[p]_X^2 \mid \binom{2p - 1}{p - 1}_X - X^{p(p - 1)/2}$. -/
theorem polyQInt_sq_dvd_polyQBinom_two_mul_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (polyQInt ℤ p) ^ 2 ∣
      polyQBinom ℤ (2 * p - 1) (p - 1) - Polynomial.X ^ (p * (p - 1) / 2) := by
  have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set k : ℕ := (p - 1) / 2
  have hpk : 2 * k + 1 = p := by omega
  have hexp : p * (p - 1) / 2 = p * k := by
    rw [show p - 1 = 2 * k by omega, show p * (2 * k) = (p * k) * 2 by ring,
      Nat.mul_div_cancel _ two_pos]
  let t : ℤ[X] := 1 - Polynomial.X ^ p
  have hcyc : Polynomial.cyclotomic p ℤ = polyQInt ℤ p := cyclotomic_prime_eq_polyQInt ℤ hp
  have htdvd : (Polynomial.cyclotomic p ℤ) ^ 2 ∣ t ^ 2 :=
    pow_dvd_pow_of_dvd ((Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hp.pos hp.pos).mpr dvd_rfl) 2
  have hpow : (Polynomial.cyclotomic p ℤ) ^ 2 ∣
      (1 + Polynomial.X ^ p) * Polynomial.X ^ (p * k) - (2 - (p : ℤ[X]) * t) := by
    have h1 := dvd_trans htdvd (sq_dvd_one_sub_pow_sub t k)
    have h1t : 1 - t = Polynomial.X ^ p := by dsimp only [t]; ring
    rw [h1t, ← pow_mul] at h1
    have hmul : (Polynomial.cyclotomic p ℤ) ^ 2 ∣
        (1 + Polynomial.X ^ p) * ((Polynomial.X : ℤ[X]) ^ (p * k) - (1 - (k : ℤ[X]) * t)) :=
      dvd_mul_of_dvd_right h1 _
    have hdiff : (1 + Polynomial.X ^ p) * Polynomial.X ^ (p * k) - (2 - (p : ℤ[X]) * t) =
        (1 + Polynomial.X ^ p) * ((Polynomial.X : ℤ[X]) ^ (p * k) - (1 - (k : ℤ[X]) * t)) +
          (k : ℤ[X]) * t ^ 2 := by
      have hpcast : (p : ℤ[X]) = 2 * (k : ℤ[X]) + 1 := by exact_mod_cast hpk.symm
      have h2t : (1 + Polynomial.X ^ p) = 2 - t := by dsimp only [t]; ring
      rw [h2t, hpcast]
      ring
    rw [hdiff]
    exact dvd_add hmul (dvd_mul_of_dvd_right htdvd _)
  have hpascal : polyQBinom ℤ (2 * p) p =
      (1 + Polynomial.X ^ p) * polyQBinom ℤ (2 * p - 1) (p - 1) := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    rw [polyQBinom_def]
    conv_lhs => rw [show 2 * p = (2 * p - 1) + 1 by omega, show p = (p - 1) + 1 by omega]
    rw [qBinom_succ_succ, Nat.sub_add_cancel hp1, ← polyQBinom_def, ← polyQBinom_def]
    have hsym : polyQBinom ℤ (2 * p - 1) p = polyQBinom ℤ (2 * p - 1) (p - 1) := by
      rw [polyQBinom_def, polyQBinom_def]
      have hs := (qBinom_sub_self (Polynomial.X : ℤ[X]) (n := 2 * p - 1) (k := p) (by omega)).symm
      rwa [show 2 * p - 1 - p = p - 1 by omega] at hs
    rw [hsym]
    ring
  have hcent := cyclotomic_sq_dvd_central_polyQBinom_sub hp.pos
  rw [hpascal] at hcent
  have hsub : (Polynomial.cyclotomic p ℤ) ^ 2 ∣
      (1 + Polynomial.X ^ p) * (polyQBinom ℤ (2 * p - 1) (p - 1) - Polynomial.X ^ (p * k)) := by
    have hEq :
        (1 + Polynomial.X ^ p) * (polyQBinom ℤ (2 * p - 1) (p - 1) - Polynomial.X ^ (p * k)) =
        ((1 + Polynomial.X ^ p) * polyQBinom ℤ (2 * p - 1) (p - 1) - (2 - (p : ℤ[X]) * t)) -
          ((1 + Polynomial.X ^ p) * Polynomial.X ^ (p * k) - (2 - (p : ℤ[X]) * t)) := by
      ring
    rw [hEq]
    exact dvd_sub hcent hpow
  have hrel : IsRelPrime (1 + (Polynomial.X : ℤ[X]) ^ p) ((Polynomial.cyclotomic p ℤ) ^ 2) :=
    (Polynomial.isRelPrime_one_add_X_pow_self_cyclotomic hp.pos).pow_right
  rw [hexp, ← hcyc]
  exact hrel.symm.dvd_of_dvd_mul_left hsub

/-- Rational form of Andrews' $q$-Babbage congruence in $\mathbb{Z}(X)$: for every odd prime $p$,
$\binom{2p - 1}{p - 1}_X \equiv X^{p(p - 1)/2} \pmod{[p]_X^2}$. -/
theorem qModEq_polyQBinom_two_mul_sub_one_polyQInt_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    RatFunc.QModEq ((polyQInt ℤ p) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * p - 1) (p - 1)))
      ((RatFunc.X : ℤ⟮X⟯) ^ (p * (p - 1) / 2)) := by
  have h := polyQInt_sq_dvd_polyQBinom_two_mul_sub_one hp hp2
  rw [← RatFunc.qModEq_algebraMap_iff] at h
  simpa [map_pow, RatFunc.algebraMap_X] using h

/-- Polynomial sharpness witness for Straub's $q$-Wolstenholme--Ljunggren supercongruence at
$(n, a, b) = (2, 3, 1)$: $\Phi_2(X)^4$ does not divide the cleared discrepancy polynomial. -/
theorem not_cyclotomic_two_pow_four_dvd_polyQBinom_six_two :
    ¬ ((Polynomial.cyclotomic 2 ℤ) ^ 4 ∣
      4 * polyQBinom ℤ 6 2 -
        (4 * qBinom ((Polynomial.X : ℤ[X]) ^ 4) 3 1 -
          3 * ((Polynomial.X : ℤ[X]) ^ 2 - 1) ^ 2)) := by
  intro hdvd
  have hev : ((Polynomial.cyclotomic 2 ℤ) ^ 4).eval 4 ∣
      (4 * polyQBinom ℤ 6 2 -
        (4 * qBinom ((Polynomial.X : ℤ[X]) ^ 4) 3 1 -
          3 * ((Polynomial.X : ℤ[X]) ^ 2 - 1) ^ 2)).eval 4 :=
    Polynomial.eval_dvd hdvd
  have h1 : ((Polynomial.cyclotomic 2 ℤ) ^ 4).eval 4 = 625 := by
    rw [Polynomial.eval_pow, Polynomial.cyclotomic_two]
    norm_num
  have h2 : (4 * polyQBinom ℤ 6 2 -
      (4 * qBinom ((Polynomial.X : ℤ[X]) ^ 4) 3 1 -
        3 * ((Polynomial.X : ℤ[X]) ^ 2 - 1) ^ 2)).eval 4 = 109875 := by
    have hqb : qBinom (4 : ℤ) 6 2 = 93093 := by
      simp only [qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ]
      norm_num
    have hq1 : (polyQBinom ℤ 6 2).eval 4 = 93093 := by
      rw [eval_polyQBinom, hqb]
    have hq2 : (qBinom ((Polynomial.X : ℤ[X]) ^ 4) 3 1).eval 4 = 65793 := by
      rw [qBinom_one_right, qInt_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [pow_zero, pow_one, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X]
      norm_num
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, hq1, hq2,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  rw [h1, h2] at hev
  norm_num at hev

/-- Rational sharpness witness for Straub's $q$-Wolstenholme--Ljunggren supercongruence: the
modulo-$\Phi_n(X)^3$ congruence does not hold modulo $\Phi_2(X)^4$ at $(n, a, b) = (2, 3, 1)$. -/
theorem not_qModEq_polyQBinom_six_two_cyclotomic_two_pow_four :
    ¬ RatFunc.QModEq ((Polynomial.cyclotomic 2 ℤ) ^ 4)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ 6 2))
      (algebraMap ℤ[X] ℤ⟮X⟯ (qBinom ((Polynomial.X : ℤ[X]) ^ 4) 3 1) -
        ((3 : ℤ⟮X⟯) - (1 : ℤ⟮X⟯)) * (1 : ℤ⟮X⟯) * (Nat.choose 3 1 : ℤ⟮X⟯) *
          (((2 : ℤ⟮X⟯) ^ 2 - 1) / 24) * ((RatFunc.X : ℤ⟮X⟯) ^ 2 - 1) ^ 2) := by
  intro hmod
  have hmul := hmod.mul_left (RatFunc.isQLocalAt_algebraMap ((Polynomial.cyclotomic 2 ℤ) ^ 4) 4)
  have hRHS : algebraMap ℤ[X] ℤ⟮X⟯ (4 : ℤ[X]) *
      (algebraMap ℤ[X] ℤ⟮X⟯ (qBinom ((Polynomial.X : ℤ[X]) ^ 4) 3 1) -
        ((3 : ℤ⟮X⟯) - (1 : ℤ⟮X⟯)) * (1 : ℤ⟮X⟯) * (Nat.choose 3 1 : ℤ⟮X⟯) *
          (((2 : ℤ⟮X⟯) ^ 2 - 1) / 24) * ((RatFunc.X : ℤ⟮X⟯) ^ 2 - 1) ^ 2) =
      algebraMap ℤ[X] ℤ⟮X⟯ (4 * qBinom ((Polynomial.X : ℤ[X]) ^ 4) 3 1 -
        3 * ((Polynomial.X : ℤ[X]) ^ 2 - 1) ^ 2) := by
    have hcoeff : (4 : ℤ⟮X⟯) * (((3 : ℤ⟮X⟯) - (1 : ℤ⟮X⟯)) * (1 : ℤ⟮X⟯) *
        (Nat.choose 3 1 : ℤ⟮X⟯) * (((2 : ℤ⟮X⟯) ^ 2 - 1) / 24)) = 3 := by
      have h24 : (24 : ℤ⟮X⟯) ≠ 0 := ratFunc_ofNat_ne_zero (by decide)
      rw [show Nat.choose 3 1 = 3 by decide]
      field_simp [h24]
      norm_num
    rw [map_ofNat]
    simp only [map_sub, map_mul, map_ofNat, map_pow, map_one, RatFunc.algebraMap_X]
    rw [mul_sub, show (4 : ℤ⟮X⟯) * ((((3 : ℤ⟮X⟯) - (1 : ℤ⟮X⟯)) * (1 : ℤ⟮X⟯) *
        (Nat.choose 3 1 : ℤ⟮X⟯) * (((2 : ℤ⟮X⟯) ^ 2 - 1) / 24)) *
          ((RatFunc.X : ℤ⟮X⟯) ^ 2 - 1) ^ 2) =
        ((4 : ℤ⟮X⟯) * (((3 : ℤ⟮X⟯) - (1 : ℤ⟮X⟯)) * (1 : ℤ⟮X⟯) * (Nat.choose 3 1 : ℤ⟮X⟯) *
          (((2 : ℤ⟮X⟯) ^ 2 - 1) / 24))) * ((RatFunc.X : ℤ⟮X⟯) ^ 2 - 1) ^ 2 by ring, hcoeff]
  have hLHS : algebraMap ℤ[X] ℤ⟮X⟯ (4 : ℤ[X]) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ 6 2) =
      algebraMap ℤ[X] ℤ⟮X⟯ (4 * polyQBinom ℤ 6 2) := by
    simp [map_mul, map_ofNat]
  rw [hLHS, hRHS, RatFunc.qModEq_algebraMap_iff] at hmul
  exact not_cyclotomic_two_pow_four_dvd_polyQBinom_six_two hmul

end StraubWolstenholme

end PaperLib.QAnalogue

namespace PaperLib.Nat

section ClassicalSpecializations
open scoped _root_.Polynomial _root_.RatFunc
open _root_.Nat

/-- **Ljunggren--Wolstenholme theorem**: for every prime $p \ge 5$ and all $a, b \in \mathbb{N}$,
$p^3 \mid \binom{a p}{b p} - \binom{a}{b}$. -/
theorem prime_cube_dvd_choose_mul_sub_choose {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ℕ) :
    ((p : ℤ) ^ 3) ∣ (choose (a * p) (b * p) : ℤ) - (choose a b : ℤ) := by
  have hq := QAnalogue.qModEq_polyQBinom_mul_cyclotomic_cube hp.pos a b
  let F₁ : ℤ[X] := QAnalogue.polyQBinom ℤ (a * p) (b * p)
  let G₁ : ℤ[X] :=
    24 * QAnalogue.qBinom ((Polynomial.X : ℤ[X]) ^ (p ^ 2)) a b -
      ((a : ℤ[X]) - (b : ℤ[X])) * (b : ℤ[X]) * (choose a b : ℤ[X]) *
        ((p : ℤ[X]) ^ 2 - 1) * ((Polynomial.X : ℤ[X]) ^ p - 1) ^ 2
  have hLHS : algebraMap ℤ[X] ℤ⟮X⟯ (QAnalogue.polyQBinom ℤ (a * p) (b * p)) =
      algebraMap ℤ[X] ℤ⟮X⟯ F₁ / algebraMap ℤ[X] ℤ⟮X⟯ 1 := by
    simp [F₁]
  have hRHS : algebraMap ℤ[X] ℤ⟮X⟯ (QAnalogue.qBinom ((Polynomial.X : ℤ[X]) ^ (p ^ 2)) a b) -
        ((a : ℤ⟮X⟯) - (b : ℤ⟮X⟯)) * (b : ℤ⟮X⟯) * (choose a b : ℤ⟮X⟯) *
          (((p : ℤ⟮X⟯) ^ 2 - 1) / 24) * ((RatFunc.X : ℤ⟮X⟯) ^ p - 1) ^ 2 =
      algebraMap ℤ[X] ℤ⟮X⟯ G₁ / algebraMap ℤ[X] ℤ⟮X⟯ (24 : ℤ[X]) := by
    have h24 : (24 : ℤ⟮X⟯) ≠ 0 := QAnalogue.ratFunc_ofNat_ne_zero (by decide)
    apply (eq_div_iff (by simp)).mpr
    simp only [G₁, map_sub, map_mul, map_ofNat, map_natCast, map_pow, map_one,
      RatFunc.algebraMap_X]
    field_simp [h24]
  rw [hLHS, hRHS] at hq
  have hc24 : ((24 : ℤ[X]).eval 1).natAbs.Coprime (p ^ 3) := by
    rw [Polynomial.eval_ofNat]
    have hnot : ¬ p ∣ 24 := by
      intro hd
      have hd' : p ∣ 2 ^ 3 * 3 := by simpa using hd
      have h23 : p = 2 ∨ p = 3 := by
        rcases (Nat.Prime.dvd_mul hp).mp hd' with h2 | h3
        · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
            |>.resolve_left hp.ne_one)
        · exact Or.inr ((Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp.ne_one)
      omega
    exact ((hp.coprime_iff_not_dvd.mpr hnot).symm).pow_right 3
  have hMP : ((p ^ 3 : ℕ) : ℤ) ∣ ((Polynomial.cyclotomic p ℤ) ^ 3).eval 1 := by
    rw [Polynomial.eval_pow, QAnalogue.cyclotomic_prime_eq_polyQInt ℤ hp,
      QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left, Nat.cast_pow]
  have hrat := RatFunc.qModEq_eval_one_rat hq (by simp) (by simp) (by simp) hc24 hMP
  have hF1 : F₁.eval 1 = (choose (a * p) (b * p) : ℤ) :=
    QAnalogue.polyQBinom_eval_one (a * p) (b * p)
  have hG1 : G₁.eval 1 = 24 * (choose a b : ℤ) := by
    have hq1 : (QAnalogue.qBinom ((Polynomial.X : ℤ[X]) ^ (p ^ 2)) a b).eval 1 =
        (choose a b : ℤ) := by
      have hmap := QAnalogue.map_qBinom (Polynomial.evalRingHom (1 : ℤ))
        ((Polynomial.X : ℤ[X]) ^ (p ^ 2)) a b
      simpa [QAnalogue.qBinom_one_left] using hmap
    simp only [G₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_natCast, hq1, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  rw [hF1, hG1] at hrat
  have hrat' : Rat.QModEq (p ^ 3) ((choose (a * p) (b * p) : ℤ) : ℚ) ((choose a b : ℤ) : ℚ) := by
    simpa [div_one, show ((24 * (choose a b : ℤ) : ℤ) : ℚ) / (((24 : ℤ[X]).eval 1 : ℤ) : ℚ) =
        ((choose a b : ℤ) : ℚ) by push_cast; simp] using hrat
  rw [Rat.qModEq_intCast_iff, Int.modEq_iff_dvd, dvd_sub_comm] at hrat'
  simpa [Nat.cast_pow] using hrat'

/-- **Babbage's congruence**: for every odd prime $p$, $p^2 \mid \binom{2p - 1}{p - 1} - 1$. -/
theorem prime_sq_dvd_choose_two_mul_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p : ℤ) ^ 2) ∣ (choose (2 * p - 1) (p - 1) : ℤ) - 1 := by
  have h := Polynomial.eval_dvd (x := (1 : ℤ))
    (QAnalogue.polyQInt_sq_dvd_polyQBinom_two_mul_sub_one hp hp2)
  simpa [Polynomial.eval_pow, Polynomial.eval_sub, QAnalogue.eval_polyQInt,
    QAnalogue.qInt_one_left, QAnalogue.polyQBinom_eval_one] using h

/-- Sharpness witness for Ljunggren--Wolstenholme's prime threshold $p \ge 5$: at $p = 3$,
$3^3 \nmid \binom{6}{3} - \binom{2}{1}$. -/
theorem not_three_cube_dvd_choose_six_three_sub_two :
    ¬ (((3 : ℤ) ^ 3) ∣ (choose 6 3 : ℤ) - (choose 2 1 : ℤ)) := by
  have h1 : choose 6 3 = 20 := by decide
  have h2 : choose 2 1 = 2 := by decide
  rw [h1, h2]
  norm_num

end ClassicalSpecializations

end PaperLib.Nat
