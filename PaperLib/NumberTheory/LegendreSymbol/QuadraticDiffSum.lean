/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic Polynomial Character Sums over Finite Fields

This module develops explicit evaluations of complete quadratic-character sums for quadratic and
quartic polynomials over finite fields of odd characteristic, together with double
difference-of-squares character sums and square-value level-set counts. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Shifted-square and general quadratic character sums**:
   `FiniteField.sum_quadraticChar_sq_sub` evaluates $\sum_{x \in F} \chi_F(x^2 - c)$ via
   `TauCeti.sum_comp_mul_sq` and `TauCeti.sum_quadraticChar_mul_sub`, with specializations
   `FiniteField.sum_quadraticChar_sq_sub_of_ne_zero`, `FiniteField.sum_quadraticChar_sq_sub_four`,
   `FiniteField.sum_quadraticChar_sq_add`, and `FiniteField.sum_quadraticChar_mul_add_self`.
2. **Bivariate difference-of-squares and quartic sums**:
   `FiniteField.sum_sum_quadraticChar_sq_sub_sq_sub` evaluates the double sum
   $\sum_{a, b \in F} \chi_F((a^2 - b^2)^2 - c)$ via the change of variables
   $(u, v) = (a - b, a + b)$, with specializations
   `FiniteField.sum_sum_quadraticChar_sq_sub_sq_sub_of_ne_zero` and
   `FiniteField.sum_sum_quadraticChar_sq_sub_sq_sub_four`;
   `FiniteField.sum_quadraticChar_pow_four_sub_sq_of_card_mod_four_eq_three` and
   `FiniteField.sum_quadraticChar_pow_four_sub_four_of_card_mod_four_eq_three` evaluate
   $\sum_{x \in F} \chi_F(x^4 - c^2)$ and $\sum_{x \in F} \chi_F(x^4 - 4)$ when
   $|F| \equiv 3 \pmod{4}$ via the involution $x \mapsto c / x$.
3. **Square-value level-set counts**: for nonzero squares $c \in F$,
   `FiniteField.two_mul_card_filter_quadraticChar_sq_sub_eq_one`,
   `FiniteField.two_mul_card_filter_ne_zero_quadraticChar_sq_sub_eq_one`, and
   `FiniteField.two_mul_card_filter_ne_zero_isSquare_sq_sub` determine the exact cardinalities of
   the sets where $x^2 - c$ is a nonzero square or a square.
4. **Concrete witnesses**: evaluations on `ZMod 5` and `ZMod 7`, including a sharpness witness on
   `ZMod 5` showing that $|F| \equiv 3 \pmod{4}$ cannot be omitted in the quartic character sum.

## Main results

* `FiniteField.sum_quadraticChar_sq_sub`,
  `FiniteField.sum_quadraticChar_sq_sub_of_ne_zero`,
  `FiniteField.sum_quadraticChar_sq_sub_four`,
  `FiniteField.sum_quadraticChar_sq_add`,
  `FiniteField.sum_quadraticChar_mul_add_self`:
  complete quadratic-character sums of $x^2 - c$, $x^2 + c$, and $x(x + c)$.
* `FiniteField.sum_sum_quadraticChar_sq_sub_sq_sub`,
  `FiniteField.sum_sum_quadraticChar_sq_sub_sq_sub_of_ne_zero`,
  `FiniteField.sum_sum_quadraticChar_sq_sub_sq_sub_four`:
  bivariate difference-of-squares character sums $\sum_{a, b \in F} \chi_F((a^2 - b^2)^2 - c)$.
* `FiniteField.sum_quadraticChar_pow_four_sub_sq_of_card_mod_four_eq_three`,
  `FiniteField.sum_quadraticChar_pow_four_sub_four_of_card_mod_four_eq_three`:
  quartic character sums $\sum_{x \in F} \chi_F(x^4 - c^2)$ and $\sum_{x \in F} \chi_F(x^4 - 4)$
  when $|F| \equiv 3 \pmod{4}$.
* `FiniteField.two_mul_card_filter_quadraticChar_sq_sub_eq_one`,
  `FiniteField.two_mul_card_filter_ne_zero_quadraticChar_sq_sub_eq_one`,
  `FiniteField.two_mul_card_filter_ne_zero_isSquare_sq_sub`:
  doubled level-set counts for $x^2 - c$ when $c \neq 0$ is a square.
* `FiniteField.sum_quadraticChar_sq_sub_four_zmod_five`,
  `FiniteField.sum_sum_quadraticChar_sq_sub_sq_sub_four_zmod_five`,
  `FiniteField.two_mul_card_filter_ne_zero_isSquare_sq_sub_zmod_five`,
  `FiniteField.sum_quadraticChar_pow_four_sub_four_zmod_five_ne`,
  `FiniteField.sum_quadraticChar_pow_four_sub_four_zmod_seven`,
  `FiniteField.sum_sum_quadraticChar_sq_sub_sq_sub_four_zmod_seven`,
  `FiniteField.two_mul_card_filter_ne_zero_isSquare_sq_sub_zmod_seven`:
  concrete witnesses on `ZMod 5` and `ZMod 7`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, 1997, Chapter 5, §4 (Theorem 5.48),
  ISBN 0-521-39231-4.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics **84**, Chapter 8, doi:10.1007/978-1-4757-2103-4,
  ISBN 0-387-97329-X.
* Jozsef Solymosi, *On the Turán number of the $G_{3\times 3}$ in linear hypergraphs*,
  arXiv:2504.16973 (2025) (source licensed under CC BY 4.0).

## Tags

quadratic character, finite field, Jacobi sum, character sum, polynomial character sum
-/

public section

open scoped Finset

namespace FiniteField

section Helpers

variable {F : Type*} [Field F] [Fintype F]

private lemma ringChar_ne_two_of_card_mod_four_eq_three (hF4 : Fintype.card F % 4 = 3) :
    ringChar F ≠ 2 := by
  intro h2
  have heven : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two h2
  omega

private lemma three_le_card_of_ringChar_ne_two (hF : ringChar F ≠ 2) :
    3 ≤ Fintype.card F := by
  have h1 := Fintype.one_lt_card (α := F)
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  omega

end Helpers

section QuadraticSums

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field $F$ of characteristic $\neq 2$, for any $c \in F$,
$\sum_{x \in F} \chi_F(x^2 - c)$ equals $|F| - 1$ if $c = 0$ and $-1$ if $c \neq 0$. -/
theorem sum_quadraticChar_sq_sub (hF : ringChar F ≠ 2) (c : F) :
    (∑ x : F, quadraticChar F (x ^ 2 - c)) =
      if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have hsq : ∑ x : F, quadraticChar F (x ^ 2 - c) =
      ∑ u : F, (1 + quadraticChar F u) * quadraticChar F (u - c) := by
    simpa only [one_mul, smul_eq_mul] using
      TauCeti.sum_comp_mul_sq hF (one_ne_zero (α := F)) (fun u ↦ quadraticChar F (u - c))
  have hshift : ∑ u : F, quadraticChar F (u - c) = 0 := by
    simpa only [Equiv.subRight_apply] using
      ((Equiv.subRight c).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  have hmul : ∑ u : F, quadraticChar F u * quadraticChar F (u - c) =
      quadraticChar F (-1) * ∑ u : F, quadraticChar F (u * (c - u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← map_mul, ← map_mul]
    congr 1
    ring
  rw [hsq]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib, hshift, zero_add, hmul,
    TauCeti.sum_quadraticChar_mul_sub hF c, ← mul_assoc, ← map_mul, neg_mul, one_mul, neg_neg,
    map_one, one_mul]

/-- Over a finite field $F$ of characteristic $\neq 2$, for any nonzero $c \in F$,
$\sum_{x \in F} \chi_F(x^2 - c) = -1$. -/
theorem sum_quadraticChar_sq_sub_of_ne_zero (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    (∑ x : F, quadraticChar F (x ^ 2 - c)) = -1 := by
  rw [sum_quadraticChar_sq_sub hF c, ite_eq_right hc]

/-- Over a finite field $F$ of characteristic $\neq 2$, $\sum_{x \in F} \chi_F(x^2 - 4) = -1$. -/
theorem sum_quadraticChar_sq_sub_four (hF : ringChar F ≠ 2) :
    (∑ x : F, quadraticChar F (x ^ 2 - 4)) = -1 := by
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]
    exact mul_ne_zero (Ring.two_ne_zero hF) (Ring.two_ne_zero hF)
  exact sum_quadraticChar_sq_sub_of_ne_zero hF h4

/-- Over a finite field $F$ of characteristic $\neq 2$, for any $c \in F$,
$\sum_{x \in F} \chi_F(x^2 + c)$ equals $|F| - 1$ if $c = 0$ and $-1$ if $c \neq 0$. -/
theorem sum_quadraticChar_sq_add (hF : ringChar F ≠ 2) (c : F) :
    (∑ x : F, quadraticChar F (x ^ 2 + c)) =
      if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  simp_rw [← sub_neg_eq_add]
  rw [sum_quadraticChar_sq_sub hF (-c)]
  simp only [neg_eq_zero]

/-- Over a finite field $F$ of characteristic $\neq 2$, for any nonzero $a \in F$ and $b, c \in F$,
$\sum_{x \in F} \chi_F(a x^2 + b x + c)$ equals $\chi_F(a)(|F| - 1)$ when $b^2 - 4 a c = 0$ and
$-\chi_F(a)$ otherwise. -/
private theorem sum_quadraticChar_quadratic (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b c : F) :
    (∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c)) =
      quadraticChar F a *
        if b ^ 2 - 4 * a * c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero (Ring.two_ne_zero hF) ha
  let σ : F ≃ F := (Equiv.mulLeft₀ (2 * a) h2a).trans (Equiv.addRight b)
  have hterm : ∀ x : F,
      quadraticChar F (a * x ^ 2 + b * x + c) =
        quadraticChar F a * quadraticChar F ((σ x) ^ 2 - (b ^ 2 - 4 * a * c)) := fun x ↦ by
    have hpoly : (2 * a) ^ 2 * (a * x ^ 2 + b * x + c) =
        a * ((σ x) ^ 2 - (b ^ 2 - 4 * a * c)) := by
      simp only [σ, Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addRight]
      ring
    have h1 := congrArg (quadraticChar F) hpoly
    rw [map_mul, quadraticChar_sq_one' h2a, one_mul, map_mul] at h1
    exact h1
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Equiv.sum_comp σ (fun y ↦ quadraticChar F (y ^ 2 - (b ^ 2 - 4 * a * c))),
    sum_quadraticChar_sq_sub hF (b ^ 2 - 4 * a * c)]

/-- Over a finite field $F$ of characteristic $\neq 2$, for any $c \in F$,
$\sum_{x \in F} \chi_F(x(x + c))$ equals $|F| - 1$ if $c = 0$ and $-1$ if $c \neq 0$. -/
theorem sum_quadraticChar_mul_add_self (hF : ringChar F ≠ 2) (c : F) :
    (∑ x : F, quadraticChar F (x * (x + c))) =
      if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have hpoly : ∀ x : F, x * (x + c) = 1 * x ^ 2 + c * x + 0 := fun x ↦ by ring
  simp_rw [hpoly]
  rw [sum_quadraticChar_quadratic hF one_ne_zero c 0, map_one, one_mul, mul_zero, sub_zero]
  simp only [sq_eq_zero_iff]

end QuadraticSums

section BivariateAndQuartic

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma sum_sum_quadraticChar_sq_sub_sq_sub_eq_prod (hF : ringChar F ≠ 2) (c : F) :
    (∑ a : F, ∑ b : F, quadraticChar F ((a ^ 2 - b ^ 2) ^ 2 - c)) =
      ∑ u : F, ∑ v : F, quadraticChar F ((u * v) ^ 2 - c) := by
  have h1 : ∀ a : F,
      (∑ b : F, quadraticChar F ((a ^ 2 - b ^ 2) ^ 2 - c)) =
        ∑ v : F, quadraticChar F (((2 * a - v) * v) ^ 2 - c) := fun a ↦
    Fintype.sum_bijective (a + ·) (Equiv.addLeft a).bijective _ _ fun b ↦ by
      congr 2
      ring
  have h2 : ∀ v : F,
      (∑ a : F, quadraticChar F (((2 * a - v) * v) ^ 2 - c)) =
        ∑ u : F, quadraticChar F ((u * v) ^ 2 - c) := fun v ↦
    Fintype.sum_bijective (fun a ↦ 2 * a - v)
      ((Equiv.subRight v).bijective.comp (Equiv.mulLeft₀ (2 : F) (Ring.two_ne_zero hF)).bijective)
      _ _ fun _ ↦ rfl
  calc (∑ a : F, ∑ b : F, quadraticChar F ((a ^ 2 - b ^ 2) ^ 2 - c))
      = ∑ a : F, ∑ v : F, quadraticChar F (((2 * a - v) * v) ^ 2 - c) :=
        Finset.sum_congr rfl fun a _ ↦ h1 a
    _ = ∑ v : F, ∑ a : F, quadraticChar F (((2 * a - v) * v) ^ 2 - c) := Finset.sum_comm
    _ = ∑ v : F, ∑ u : F, quadraticChar F ((u * v) ^ 2 - c) :=
        Finset.sum_congr rfl fun v _ ↦ h2 v
    _ = ∑ u : F, ∑ v : F, quadraticChar F ((u * v) ^ 2 - c) := Finset.sum_comm

/-- Over a finite field $F$ of characteristic $\neq 2$, for any $c \in F$, the double sum
$\sum_{a, b \in F} \chi_F((a^2 - b^2)^2 - c)$ equals
$|F|\,\chi_F(-c) + (|F| - 1)\,\nu(c)$, where $\nu(0) = |F| - 1$ and $\nu(c) = -1$ for $c \neq 0$. -/
theorem sum_sum_quadraticChar_sq_sub_sq_sub (hF : ringChar F ≠ 2) (c : F) :
    (∑ a : F, ∑ b : F, quadraticChar F ((a ^ 2 - b ^ 2) ^ 2 - c)) =
      (Fintype.card F : ℤ) * quadraticChar F (-c) +
        ((Fintype.card F : ℤ) - 1) * if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun u : F ↦ ∑ v : F, quadraticChar F ((u * v) ^ 2 - c)) (Finset.mem_univ (0 : F))
  have hzero : (∑ v : F, quadraticChar F (((0 : F) * v) ^ 2 - c)) =
      (Fintype.card F : ℤ) * quadraticChar F (-c) := by
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnonzero : ∀ u ∈ Finset.univ.erase (0 : F),
      (∑ v : F, quadraticChar F ((u * v) ^ 2 - c)) =
        if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := fun u hu ↦ by
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hcomp : (∑ v : F, quadraticChar F ((u * v) ^ 2 - c)) =
        ∑ w : F, quadraticChar F (w ^ 2 - c) :=
      Fintype.sum_bijective (u * ·) (mulLeft_bijective₀ u hu0) _ _ fun _ ↦ rfl
    rw [hcomp, sum_quadraticChar_sq_sub hF c]
  rw [sum_sum_quadraticChar_sq_sub_sq_sub_eq_prod hF c, ← hsplit, hzero,
    Finset.sum_congr rfl hnonzero, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Over a finite field $F$ of characteristic $\neq 2$, for any nonzero $c \in F$,
$\sum_{a, b \in F} \chi_F((a^2 - b^2)^2 - c) = |F|\,\chi_F(-c) - |F| + 1$. -/
theorem sum_sum_quadraticChar_sq_sub_sq_sub_of_ne_zero (hF : ringChar F ≠ 2) {c : F}
    (hc : c ≠ 0) :
    (∑ a : F, ∑ b : F, quadraticChar F ((a ^ 2 - b ^ 2) ^ 2 - c)) =
      (Fintype.card F : ℤ) * quadraticChar F (-c) - (Fintype.card F : ℤ) + 1 := by
  rw [sum_sum_quadraticChar_sq_sub_sq_sub hF c, ite_eq_right hc]
  ring

/-- Over a finite field $F$ of characteristic $\neq 2$,
$\sum_{a, b \in F} \chi_F((a^2 - b^2)^2 - 4) = |F|\,\chi_F(-1) - |F| + 1$. -/
theorem sum_sum_quadraticChar_sq_sub_sq_sub_four (hF : ringChar F ≠ 2) :
    (∑ a : F, ∑ b : F, quadraticChar F ((a ^ 2 - b ^ 2) ^ 2 - 4)) =
      (Fintype.card F : ℤ) * quadraticChar F (-1) - (Fintype.card F : ℤ) + 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  rw [sum_sum_quadraticChar_sq_sub_sq_sub_of_ne_zero hF h4,
    show (-4 : F) = (-1 : F) * 2 ^ 2 by ring, map_mul, quadraticChar_sq_one' h2, mul_one]

/-- Over a finite field $F$ with $|F| \equiv 3 \pmod{4}$ and any nonzero $c \in F$,
$\sum_{x \in F} \chi_F(x^4 - c^2) = -1$. -/
theorem sum_quadraticChar_pow_four_sub_sq_of_card_mod_four_eq_three
    (hF4 : Fintype.card F % 4 = 3) {c : F} (hc : c ≠ 0) :
    (∑ x : F, quadraticChar F (x ^ 4 - c ^ 2)) = -1 := by
  have hneg1 : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, not_not]
    exact hF4
  let σ : F ≃ F := (Equiv.inv F).trans (Equiv.mulLeft₀ c hc)
  have hinv_sum : (∑ x : F, quadraticChar F (x ^ 4 - c ^ 2)) =
      ∑ x : F, quadraticChar F ((c * x⁻¹) ^ 4 - c ^ 2) :=
    (Equiv.sum_comp σ (fun y ↦ quadraticChar F (y ^ 4 - c ^ 2))).symm
  have hterm : ∀ x : F,
      quadraticChar F ((c * x⁻¹) ^ 4 - c ^ 2) =
        -quadraticChar F (x ^ 4 - c ^ 2) - if x = 0 then 2 else 0 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      have h0 : (c * (0 : F)⁻¹) ^ 4 - c ^ 2 = (-1 : F) * c ^ 2 := by
        simp only [inv_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_sub]
        ring
      rw [h0, show (0 : F) ^ 4 - c ^ 2 = (-1 : F) * c ^ 2 by ring, map_mul, hneg1,
        quadraticChar_sq_one' hc]
      simp
    · have hcx : c / x ^ 2 ≠ 0 := div_ne_zero hc (pow_ne_zero 2 hx)
      have hpoly : (c * x⁻¹) ^ 4 - c ^ 2 = (-1 : F) * (c / x ^ 2) ^ 2 * (x ^ 4 - c ^ 2) := by
        field_simp
        ring
      rw [hpoly, map_mul, map_mul, hneg1, quadraticChar_sq_one' hcx, ite_eq_right hx]
      ring
  have hsum : (∑ x : F, quadraticChar F (x ^ 4 - c ^ 2)) =
      -(∑ x : F, quadraticChar F (x ^ 4 - c ^ 2)) - 2 := by
    calc (∑ x : F, quadraticChar F (x ^ 4 - c ^ 2))
        = ∑ x : F, quadraticChar F ((c * x⁻¹) ^ 4 - c ^ 2) := hinv_sum
      _ = ∑ x : F, (-quadraticChar F (x ^ 4 - c ^ 2) - if x = 0 then 2 else 0) :=
          Finset.sum_congr rfl fun x _ ↦ hterm x
      _ = -(∑ x : F, quadraticChar F (x ^ 4 - c ^ 2)) - 2 := by
          simp [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  omega

/-- Over a finite field $F$ with $|F| \equiv 3 \pmod{4}$,
$\sum_{x \in F} \chi_F(x^4 - 4) = -1$. -/
theorem sum_quadraticChar_pow_four_sub_four_of_card_mod_four_eq_three
    (hF4 : Fintype.card F % 4 = 3) :
    (∑ x : F, quadraticChar F (x ^ 4 - 4)) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_card_mod_four_eq_three hF4)
  simpa only [show (2 : F) ^ 2 = 4 by norm_num] using
    sum_quadraticChar_pow_four_sub_sq_of_card_mod_four_eq_three hF4 h2

end BivariateAndQuartic

section LevelSetCounts

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma card_filter_quadraticChar_sq_sub_eq_zero (hF : ringChar F ≠ 2) {c : F}
    (hc : c ≠ 0) (hs : IsSquare c) :
    #{x : F | quadraticChar F (x ^ 2 - c) = 0} = 2 := by
  rcases hs.exists_sq with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [sq, zero_mul] at hr
    exact hc hr
  have hne : r ≠ -r := by
    intro h
    have h2r : (2 : F) * r = 0 := by linear_combination h
    exact (mul_ne_zero (Ring.two_ne_zero hF) hr0) h2r
  have heq : (Finset.univ.filter fun x : F ↦ quadraticChar F (x ^ 2 - c) = 0) = {r, -r} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, quadraticChar_eq_zero_iff, sub_eq_zero, hr, sq_eq_sq_iff_eq_or_eq_neg]
  rw [heq, Finset.card_pair hne]

/-- Over a finite field $F$ of characteristic $\neq 2$, if $c \in F$ is a nonzero square, then
$2 \cdot |\{x \in F \mid \chi_F(x^2 - c) = 1\}| = |F| - 3$. -/
theorem two_mul_card_filter_quadraticChar_sq_sub_eq_one (hF : ringChar F ≠ 2) {c : F}
    (hc : c ≠ 0) (hs : IsSquare c) :
    2 * #{x : F | quadraticChar F (x ^ 2 - c) = 1} = Fintype.card F - 3 := by
  set S_pos := Finset.univ.filter fun x : F ↦ quadraticChar F (x ^ 2 - c) = 1
  set S_neg := Finset.univ.filter fun x : F ↦ quadraticChar F (x ^ 2 - c) = -1
  set S_zero := Finset.univ.filter fun x : F ↦ quadraticChar F (x ^ 2 - c) = 0
  have hd1 : Disjoint S_pos S_neg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd2 : Disjoint (S_pos ∪ S_neg) S_zero :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
        Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩
  have huniv : S_pos ∪ S_neg ∪ S_zero = Finset.univ := by
    ext x
    simp only [S_pos, S_neg, S_zero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases quadraticChar_isQuadratic F (x ^ 2 - c) with h | h | h <;> simp [h]
  have hpart : S_pos.card + S_neg.card + S_zero.card = Fintype.card F := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, huniv,
      Finset.card_univ]
  have hzero : S_zero.card = 2 := card_filter_quadraticChar_sq_sub_eq_zero hF hc hs
  have hsum_term : ∀ x : F,
      quadraticChar F (x ^ 2 - c) =
        (if quadraticChar F (x ^ 2 - c) = 1 then (1 : ℤ) else 0) -
          (if quadraticChar F (x ^ 2 - c) = -1 then (1 : ℤ) else 0) := fun x ↦ by
    rcases quadraticChar_isQuadratic F (x ^ 2 - c) with h | h | h <;> simp [h]
  have hpos_sum : (∑ x : F, if quadraticChar F (x ^ 2 - c) = 1 then (1 : ℤ) else 0) =
      (S_pos.card : ℤ) := by
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero, S_pos]
  have hneg_sum : (∑ x : F, if quadraticChar F (x ^ 2 - c) = -1 then (1 : ℤ) else 0) =
      (S_neg.card : ℤ) := by
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero, S_neg]
  have hsum : (S_pos.card : ℤ) - (S_neg.card : ℤ) = -1 := by
    calc (S_pos.card : ℤ) - (S_neg.card : ℤ)
        = (∑ x : F, if quadraticChar F (x ^ 2 - c) = 1 then (1 : ℤ) else 0) -
            (∑ x : F, if quadraticChar F (x ^ 2 - c) = -1 then (1 : ℤ) else 0) := by
          rw [hpos_sum, hneg_sum]
      _ = ∑ x : F,
            ((if quadraticChar F (x ^ 2 - c) = 1 then (1 : ℤ) else 0) -
              (if quadraticChar F (x ^ 2 - c) = -1 then (1 : ℤ) else 0)) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = ∑ x : F, quadraticChar F (x ^ 2 - c) :=
          Finset.sum_congr rfl fun x _ ↦ (hsum_term x).symm
      _ = -1 := sum_quadraticChar_sq_sub_of_ne_zero hF hc
  omega

/-- Over a finite field $F$ of characteristic $\neq 2$, if $c \in F$ is a nonzero square, then
$2 \cdot |\{x \in F \mid x \neq 0 \wedge \chi_F(x^2 - c) = 1\}| = |F| - 4 - \chi_F(-c)$. -/
theorem two_mul_card_filter_ne_zero_quadraticChar_sq_sub_eq_one (hF : ringChar F ≠ 2) {c : F}
    (hc : c ≠ 0) (hs : IsSquare c) :
    (2 : ℤ) * #{x : F | x ≠ 0 ∧ quadraticChar F (x ^ 2 - c) = 1} =
      (Fintype.card F : ℤ) - 4 - quadraticChar F (-c) := by
  set S := Finset.univ.filter fun x : F ↦ quadraticChar F (x ^ 2 - c) = 1
  set T := Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ quadraticChar F (x ^ 2 - c) = 1
  have hTS : T = S.erase 0 := by
    ext x
    simp only [T, S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  have hS_nat : 2 * S.card = Fintype.card F - 3 :=
    two_mul_card_filter_quadraticChar_sq_sub_eq_one hF hc hs
  have h3 := three_le_card_of_ringChar_ne_two hF
  have hS : (2 : ℤ) * (S.card : ℤ) = (Fintype.card F : ℤ) - 3 := by omega
  change (2 : ℤ) * (T.card : ℤ) = (Fintype.card F : ℤ) - 4 - quadraticChar F (-c)
  by_cases h0 : (0 : F) ∈ S
  · have hχ : quadraticChar F (-c) = 1 := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_sub] using h0
    have hcard : T.card + 1 = S.card := by
      rw [hTS]
      exact Finset.card_erase_add_one h0
    rw [hχ]
    omega
  · have hχne : quadraticChar F (-c) ≠ 1 := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_sub] using h0
    have hχ : quadraticChar F (-c) = -1 :=
      (quadraticChar_dichotomy (neg_ne_zero.mpr hc)).resolve_left hχne
    have hcard : T.card = S.card := by
      rw [hTS, Finset.erase_eq_of_notMem h0]
    rw [hχ, hcard]
    omega

/-- Over a finite field $F$ of characteristic $\neq 2$, if $c \in F$ is a nonzero square, then
$2 \cdot |\{x \in F \mid x \neq 0 \wedge \mathrm{IsSquare}(x^2 - c)\}| = |F| - \chi_F(-c)$. -/
theorem two_mul_card_filter_ne_zero_isSquare_sq_sub (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0)
    (hs : IsSquare c) :
    (2 : ℤ) * #{x : F | x ≠ 0 ∧ IsSquare (x ^ 2 - c)} =
      (Fintype.card F : ℤ) - quadraticChar F (-c) := by
  set U := Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare (x ^ 2 - c)
  set T := Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ quadraticChar F (x ^ 2 - c) = 1
  set Z := Finset.univ.filter fun x : F ↦ quadraticChar F (x ^ 2 - c) = 0
  have hd : Disjoint T Z :=
    Finset.disjoint_filter.mpr fun _ _ hT hZ ↦ by omega
  have hU : T ∪ Z = U := by
    ext x
    simp only [U, T, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hx0, hχ⟩ | hχ)
      · refine ⟨hx0, ?_⟩
        by_cases hsub : x ^ 2 - c = 0
        · rw [hsub]
          exact IsSquare.zero
        · exact (quadraticChar_one_iff_isSquare hsub).mp hχ
      · have hsub : x ^ 2 - c = 0 := quadraticChar_eq_zero_iff.mp hχ
        have hx0 : x ≠ 0 := by
          intro hx
          rw [hx, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at hsub
          exact hc hsub
        exact ⟨hx0, hsub ▸ IsSquare.zero⟩
    · rintro ⟨hx0, hsq⟩
      by_cases hsub : x ^ 2 - c = 0
      · exact Or.inr (quadraticChar_eq_zero_iff.mpr hsub)
      · exact Or.inl ⟨hx0, (quadraticChar_one_iff_isSquare hsub).mpr hsq⟩
  have hcard : U.card = T.card + Z.card := by
    rw [← hU, Finset.card_union_of_disjoint hd]
  have hZ : Z.card = 2 := card_filter_quadraticChar_sq_sub_eq_zero hF hc hs
  have hT := two_mul_card_filter_ne_zero_quadraticChar_sq_sub_eq_one hF hc hs
  change (2 : ℤ) * (T.card : ℤ) = (Fintype.card F : ℤ) - 4 - quadraticChar F (-c) at hT
  change (2 : ℤ) * (U.card : ℤ) = (Fintype.card F : ℤ) - quadraticChar F (-c)
  omega

end LevelSetCounts

section Witnesses

private lemma ringChar_zmod_ne_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

private lemma quadraticChar_zmod_neg_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    quadraticChar (ZMod p) (-1) = ZMod.χ₄ p := by
  rw [quadraticChar_neg_one (ringChar_zmod_ne_two p hp), ZMod.card]

/-- Concrete witness on `ZMod 5`: $\sum_{x \in \mathbb{F}_5} \chi_{\mathbb{F}_5}(x^2 - 4) = -1$. -/
theorem sum_quadraticChar_sq_sub_four_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∑ x : ZMod 5, quadraticChar (ZMod 5) (x ^ 2 - 4)) = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact sum_quadraticChar_sq_sub_four (ringChar_zmod_ne_two 5 (by decide))

/-- Concrete witness on `ZMod 5`:
$\sum_{a, b \in \mathbb{F}_5} \chi_{\mathbb{F}_5}((a^2 - b^2)^2 - 4) = 1$. -/
theorem sum_sum_quadraticChar_sq_sub_sq_sub_four_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∑ a : ZMod 5, ∑ b : ZMod 5, quadraticChar (ZMod 5) ((a ^ 2 - b ^ 2) ^ 2 - 4)) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have hneg1 : quadraticChar (ZMod 5) (-1) = 1 := by
    rw [quadraticChar_zmod_neg_one 5 (by decide), ZMod.χ₄_nat_eq_if_mod_four]
    decide
  rw [sum_sum_quadraticChar_sq_sub_sq_sub_four (ringChar_zmod_ne_two 5 (by decide)),
    ZMod.card, hneg1]
  norm_num

/-- Concrete level-set count on `ZMod 5`:
$2 \cdot |\{x \in \mathbb{F}_5 \mid x \neq 0 \wedge \mathrm{IsSquare}(x^2 - 1)\}| = 4$. -/
theorem two_mul_card_filter_ne_zero_isSquare_sq_sub_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    (2 : ℤ) * #{x : ZMod 5 | x ≠ 0 ∧ IsSquare (x ^ 2 - 1)} = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have hneg1 : quadraticChar (ZMod 5) (-1) = 1 := by
    rw [quadraticChar_zmod_neg_one 5 (by decide), ZMod.χ₄_nat_eq_if_mod_four]
    decide
  rw [two_mul_card_filter_ne_zero_isSquare_sq_sub (ringChar_zmod_ne_two 5 (by decide))
    one_ne_zero IsSquare.one, ZMod.card, hneg1]
  norm_num

private lemma sum_zmod_five (f : ZMod 5 → ℤ) :
    ∑ x : ZMod 5, f x = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma zmod_five_pow_four_sub_four :
    ((0 : ZMod 5) ^ 4 - 4 = 1) ∧ ((1 : ZMod 5) ^ 4 - 4 = 2) ∧
      ((2 : ZMod 5) ^ 4 - 4 = 2) ∧ ((3 : ZMod 5) ^ 4 - 4 = 2) ∧
      ((4 : ZMod 5) ^ 4 - 4 = 2) := by
  decide

/-- Sharpness witness on `ZMod 5` ($5 \equiv 1 \pmod{4}$):
$\sum_{x \in \mathbb{F}_5} \chi_{\mathbb{F}_5}(x^4 - 4) = -3 \neq -1$, showing that the congruence
hypothesis $|F| \equiv 3 \pmod{4}$ in
`FiniteField.sum_quadraticChar_pow_four_sub_four_of_card_mod_four_eq_three` cannot be dropped. -/
theorem sum_quadraticChar_pow_four_sub_four_zmod_five_ne :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∑ x : ZMod 5, quadraticChar (ZMod 5) (x ^ 4 - 4)) = -3 ∧
      (∑ x : ZMod 5, quadraticChar (ZMod 5) (x ^ 4 - 4)) ≠ -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have h1 : quadraticChar (ZMod 5) (1 : ZMod 5) = 1 := map_one _
  have h2 : quadraticChar (ZMod 5) (2 : ZMod 5) = -1 := by
    rw [quadraticChar_two (ringChar_zmod_ne_two 5 (by decide)), ZMod.card]
    decide
  rcases zmod_five_pow_four_sub_four with ⟨h04, h14, h24, h34, h44⟩
  have hsum : (∑ x : ZMod 5, quadraticChar (ZMod 5) (x ^ 4 - 4)) = -3 := by
    rw [sum_zmod_five, h04, h14, h24, h34, h44, h1, h2]
    norm_num
  exact ⟨hsum, by omega⟩

/-- Concrete witness on `ZMod 7` ($7 \equiv 3 \pmod{4}$):
$\sum_{x \in \mathbb{F}_7} \chi_{\mathbb{F}_7}(x^4 - 4) = -1$. -/
theorem sum_quadraticChar_pow_four_sub_four_zmod_seven :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ x : ZMod 7, quadraticChar (ZMod 7) (x ^ 4 - 4)) = -1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact sum_quadraticChar_pow_four_sub_four_of_card_mod_four_eq_three (by rw [ZMod.card])

/-- Concrete witness on `ZMod 7` ($7 \equiv 3 \pmod{4}$):
$\sum_{a, b \in \mathbb{F}_7} \chi_{\mathbb{F}_7}((a^2 - b^2)^2 - 4) = -13$. -/
theorem sum_sum_quadraticChar_sq_sub_sq_sub_four_zmod_seven :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ a : ZMod 7, ∑ b : ZMod 7, quadraticChar (ZMod 7) ((a ^ 2 - b ^ 2) ^ 2 - 4)) = -13 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  have hneg1 : quadraticChar (ZMod 7) (-1) = -1 := by
    rw [quadraticChar_zmod_neg_one 7 (by decide), ZMod.χ₄_nat_eq_if_mod_four]
    decide
  rw [sum_sum_quadraticChar_sq_sub_sq_sub_four (ringChar_zmod_ne_two 7 (by decide)),
    ZMod.card, hneg1]
  norm_num

/-- Concrete level-set count on `ZMod 7` ($7 \equiv 3 \pmod{4}$):
$2 \cdot |\{x \in \mathbb{F}_7 \mid x \neq 0 \wedge \mathrm{IsSquare}(x^2 - 1)\}| = 8$. -/
theorem two_mul_card_filter_ne_zero_isSquare_sq_sub_zmod_seven :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (2 : ℤ) * #{x : ZMod 7 | x ≠ 0 ∧ IsSquare (x ^ 2 - 1)} = 8 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  have hneg1 : quadraticChar (ZMod 7) (-1) = -1 := by
    rw [quadraticChar_zmod_neg_one 7 (by decide), ZMod.χ₄_nat_eq_if_mod_four]
    decide
  rw [two_mul_card_filter_ne_zero_isSquare_sq_sub (ringChar_zmod_ne_two 7 (by decide))
    one_ne_zero IsSquare.one, ZMod.card, hneg1]
  norm_num

end Witnesses

end FiniteField
