/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.ArithmeticFunction.Menon

/-!
# Tóth's Generalized Menon Identity

This module proves Tóth's generalized Menon identity under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). For every positive integer $n \ge 1$ and every function
$f : \mathbb{N} \to R$ into a commutative ring $R$ (or field of characteristic zero for the
division formulation),
$$\sum_{a \in (\mathbb{Z}/n\mathbb{Z})^\times} f\bigl(\gcd(a - 1, n)\bigr)
  = \sum_{d \mid n} \frac{\varphi(n)}{\varphi(d)}\,(\mu * f)(d)
  = \varphi(n) \sum_{d \mid n} \frac{(\mu * f)(d)}{\varphi(d)}.$$

The proof proceeds in three steps:
1. **Kernel-fiber counting (`PaperLib.ZMod.dvd_val_unit_sub_one_iff`,
   `PaperLib.ZMod.natCard_unitsMap_ker`, `PaperLib.ZMod.card_units_filter_dvd_sub_one`)**:
   For $n \ge 1$ and $d \mid n$, a unit $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ satisfies
   $d \mid \mathrm{val}(a - 1)$ if and only if $a$ lies in the kernel of the surjective reduction
   homomorphism `ZMod.unitsMap hd : (ZMod n)ˣ →* (ZMod d)ˣ`. By the first isomorphism theorem
   `QuotientGroup.quotientKerEquivOfSurjective`, the kernel has cardinality
   $\varphi(n) / \varphi(d)$.
2. **Möbius inversion and double-sum interchange (`PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one`,
   `PaperLib.Nat.sum_comp_gcd_zmod_unit_val_sub_one`,
   `PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one_eq_totient_mul_sum_div`,
   `PaperLib.Nat.sum_Icc_coprime_comp_gcd_sub_one_eq_totient_mul_sum_div`)**:
   Writing $f(m) = \sum_{d \mid m} (\mu * f)(d)$ via
   `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq` at $m = \gcd(\mathrm{val}(a - 1), n) > 0$ and
   exchanging the summation order isolates the fiber count
   $\#\{a \in (\mathbb{Z}/n\mathbb{Z})^\times : d \mid \mathrm{val}(a - 1)\} = \varphi(n) /
   \varphi(d)$. Over a characteristic-zero field, $\varphi(d) \mid \varphi(n)$ yields the
   classical division form $\varphi(n) \sum_{d \mid n} (\mu * f)(d) / \varphi(d)$, together with
   the canonical-representative and coprime-interval formulations.
3. **Arithmetic-function forms and witnesses
   (`PaperLib.ArithmeticFunction.sum_comp_gcd_zmod_unit_sub_one` and variants)**:
   Specializes to `f : ArithmeticFunction R`, recovers classical Menon's identity from
   $f(d) = d$ (`PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one_id`), evaluates concrete examples for
   $f(d) = d^2$ at $n = 1, 6, 12$, and demonstrates sharpness of $0 < n$ at $n = 0$.

## Main results

- `PaperLib.ZMod.dvd_val_unit_sub_one_iff`: for `[NeZero n]`, `hd : d ∣ n`, and `a : (ZMod n)ˣ`,
  `d ∣ ((a : ZMod n) - 1).val ↔ ZMod.unitsMap hd a = 1`.
- `PaperLib.ZMod.natCard_unitsMap_ker`: `Nat.card (ZMod.unitsMap hd).ker * d.totient = n.totient`.
- `PaperLib.ZMod.card_units_filter_dvd_sub_one_mul_totient`,
  `PaperLib.ZMod.card_units_filter_dvd_sub_one`: cardinality of
  `{a : (ZMod n)ˣ | d ∣ ((a : ZMod n) - 1).val}` equals `n.totient / d.totient`.
- `PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one`, `PaperLib.Nat.sum_comp_gcd_zmod_unit_val_sub_one`,
  `PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one_eq_totient_mul_sum_div`,
  `PaperLib.Nat.sum_Icc_coprime_comp_gcd_sub_one_eq_totient_mul_sum_div`: Tóth's generalized Menon
  identity for `f : ℕ → R` in `CommRing` and characteristic-zero `Field` forms.
- `PaperLib.ArithmeticFunction.sum_comp_gcd_zmod_unit_sub_one`,
  `PaperLib.ArithmeticFunction.sum_comp_gcd_zmod_unit_sub_one_eq_totient_mul_sum_div`,
  `PaperLib.ArithmeticFunction.sum_Icc_coprime_comp_gcd_sub_one_eq_totient_mul_sum_div`:
  formulations for `f : ArithmeticFunction R`.
- `PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one_id`,
  `PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one_sq_one`,
  `PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one_sq_six`,
  `PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one_sq_twelve`,
  `PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one_sq_zero_ne`: classical-Menon recovery, quadratic
  evaluations, and boundary sharpness counterexample at $n = 0$.

## References

- L. Tóth, *Proofs, generalizations and analogs of Menon's identity: a survey*, Acta Universitatis
  Sapientiae, Mathematica **15** (2023), no. 1, 142–197, `doi:10.2478/ausm-2023-0009`,
  `arXiv:2110.07271`, Theorem 4.2.
- L. Tóth, *Menon's identity and arithmetical sums representing functions of several variables*,
  Rendiconti del Seminario Matematico Università e Politecnico di Torino **69** (2011), 97–110,
  `arXiv:1103.5861`.
- P. Haukkanen, *Menon's identity with respect to a generalized divisibility relation*,
  Aequationes Mathematicae **70** (2005), no. 3, 240–246, `doi:10.1007/s00010-005-2805-7`.
- P. J. McCarthy, *Introduction to Arithmetical Functions*, Springer, New York, 1986,
  `doi:10.1007/978-1-4613-8620-9`.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, Berlin–Heidelberg, 1976,
  `doi:10.1007/978-3-662-28579-4`.
* Udvas Acharjee, N. Uday Kiran, *Some Generalizations of Totient Function with Elementary
  Symmetric Sums*, arXiv:2511.19502 (2025) (source licensed under CC BY 4.0).

## Tags

Menon's identity, arithmetic functions, Möbius inversion, Euler totient, modular units
-/

public section

open Finset

namespace PaperLib

/-! ### 1. Kernel of `ZMod.unitsMap` and Unit-Shift Divisibility Counts -/

namespace ZMod

section UnitsMapKernel

/-- For `[NeZero n]`, a divisor `hd : d ∣ n`, and a unit `a : (ZMod n)ˣ`, divisibility
`d ∣ ((a : ZMod n) - 1).val` holds if and only if `a` lies in the kernel of `ZMod.unitsMap hd`. -/
theorem dvd_val_unit_sub_one_iff {n d : ℕ} [NeZero n] (hd : d ∣ n) (a : (ZMod n)ˣ) :
    d ∣ ((a : ZMod n) - 1).val ↔ _root_.ZMod.unitsMap hd a = 1 := by
  have hval : (a : ZMod n) - 1 = ((((a : ZMod n) - 1).val : ℕ) : ZMod n) :=
    (_root_.ZMod.natCast_zmod_val _).symm
  rw [Units.ext_iff, Units.val_one, _root_.ZMod.unitsMap_val, ← _root_.ZMod.castHom_apply (h := hd),
    ← sub_eq_zero, ← map_one (_root_.ZMod.castHom hd (ZMod d)), ← map_sub,
    _root_.ZMod.castHom_apply]
  conv_rhs => rw [hval, _root_.ZMod.cast_natCast hd, _root_.ZMod.natCast_eq_zero_iff]

/-- By the first isomorphism theorem applied to `ZMod.unitsMap hd` (`hd : d ∣ n`, `[NeZero n]`),
the kernel order times `d.totient` equals `n.totient`. -/
theorem natCard_unitsMap_ker {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Nat.card (_root_.ZMod.unitsMap hd).ker * d.totient = n.totient := by
  have instNeZero : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
  let e : (ZMod n)ˣ ⧸ (_root_.ZMod.unitsMap hd).ker ≃* (ZMod d)ˣ :=
    QuotientGroup.quotientKerEquivOfSurjective _ (_root_.ZMod.unitsMap_surjective hd)
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (_root_.ZMod.unitsMap hd).ker
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, _root_.ZMod.card_units_eq_totient,
    Nat.card_eq_fintype_card, _root_.ZMod.card_units_eq_totient, mul_comm] at hlag
  exact hlag.symm

/-- For `[NeZero n]` and `hd : d ∣ n`, the number of units `a : (ZMod n)ˣ` with
`d ∣ ((a : ZMod n) - 1).val` satisfies `#{a : (ZMod n)ˣ | d ∣ ((a : ZMod n) - 1).val} *
d.totient = n.totient`. -/
theorem card_units_filter_dvd_sub_one_mul_totient {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    #{a : (ZMod n)ˣ | d ∣ ((a : ZMod n) - 1).val} * d.totient = n.totient := by
  have heq : #{a : (ZMod n)ˣ | d ∣ ((a : ZMod n) - 1).val} =
      Nat.card (_root_.ZMod.unitsMap hd).ker := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext a
    simp [dvd_val_unit_sub_one_iff hd]
  rw [heq]
  exact natCard_unitsMap_ker hd

/-- For `[NeZero n]` and `hd : d ∣ n`, the number of units `a : (ZMod n)ˣ` satisfying
`d ∣ ((a : ZMod n) - 1).val` equals `n.totient / d.totient`. -/
theorem card_units_filter_dvd_sub_one {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    #{a : (ZMod n)ˣ | d ∣ ((a : ZMod n) - 1).val} = n.totient / d.totient := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have htot_pos : 0 < d.totient := Nat.totient_pos.mpr hd_pos
  exact Nat.eq_div_of_mul_eq_left htot_pos.ne' (card_units_filter_dvd_sub_one_mul_totient hd)

end UnitsMapKernel

end ZMod

/-! ### 2. Tóth's Generalized Menon Identity -/

namespace Nat

section GeneralizedMenon

private lemma sum_Icc_coprime_comp {R : Type*} [AddCommMonoid R] {n : ℕ} [NeZero n]
    (f : ℕ → R) :
    ∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), f (Nat.gcd (a - 1) n) =
      ∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have huniv : (Finset.univ : Finset (ZMod 1)ˣ) = {1} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    have hfilt : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
    rw [hfilt, huniv, Finset.sum_singleton, Finset.sum_singleton]
    simp
  · rw [Finset.sum_congr rfl (fun a _ ↦ congrArg f (_root_.Nat.gcd_zmod_unit_sub_one_eq a))]
    symm
    refine Finset.sum_bij (fun (u : (ZMod n)ˣ) _ ↦ (u : ZMod n).val) ?_ ?_ ?_ ?_
    · intro u _
      have hcop : Nat.Coprime (u : ZMod n).val n := _root_.ZMod.val_coe_unit_coprime u
      have hne0 : (u : ZMod n).val ≠ 0 := by
        intro h0
        rw [h0, Nat.coprime_zero_left] at hcop
        exact hn1 hcop
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne0, (_root_.ZMod.val_lt _).le⟩, hcop⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext (_root_.ZMod.val_injective n h)
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haIcc, hcop⟩
      rcases Finset.mem_Icc.mp haIcc with ⟨_, han⟩
      have hne : a ≠ n := by
        rintro rfl
        rw [Nat.coprime_self] at hcop
        exact hn1 hcop
      have halt : a < n := lt_of_le_of_ne han hne
      refine ⟨_root_.ZMod.unitOfCoprime a hcop, Finset.mem_univ _, ?_⟩
      rw [_root_.ZMod.coe_unitOfCoprime, _root_.ZMod.val_natCast_of_lt halt]
    · intro _ _
      rfl

/-- **Tóth's generalized Menon identity (`CommRing` form)**: for every positive integer `n`
(`[NeZero n]`) and every function `f : ℕ → R` into a commutative ring `R`,
`∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) =
  ∑ d ∈ n.divisors, ((n.totient / d.totient : ℕ) : R) *
    ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : R) * f x.2`. -/
theorem sum_comp_gcd_zmod_unit_sub_one {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (f : ℕ → R) :
    ∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) =
      ∑ d ∈ n.divisors, ((n.totient / d.totient : ℕ) : R) *
        ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : R) * f x.2 := by
  let g : ℕ → R := fun d ↦
    ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : R) * f x.2
  have hinv : ∀ m : ℕ, 0 < m → ∑ d ∈ m.divisors, g d = f m :=
    (_root_.ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := R) (f := g) (g := f)).mpr
      fun _ _ ↦ rfl
  have hsum_term : ∀ a : (ZMod n)ˣ,
      f (Nat.gcd ((a : ZMod n) - 1).val n) =
        ∑ d ∈ n.divisors, if d ∣ ((a : ZMod n) - 1).val then g d else 0 := fun a ↦ by
    have hg_pos : 0 < Nat.gcd ((a : ZMod n) - 1).val n :=
      Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
    rw [← hinv _ hg_pos, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    refine ⟨fun ⟨hd_sub, _⟩ ↦ ⟨⟨hd_sub.2, NeZero.ne n⟩, hd_sub.1⟩,
      fun ⟨⟨hdn, _⟩, hda⟩ ↦ ⟨⟨hda, hdn⟩, hg_pos.ne'⟩⟩
  calc
    ∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n)
      = ∑ a : (ZMod n)ˣ, ∑ d ∈ n.divisors,
          if d ∣ ((a : ZMod n) - 1).val then g d else 0 :=
        Finset.sum_congr rfl fun a _ ↦ hsum_term a
    _ = ∑ d ∈ n.divisors, ∑ a : (ZMod n)ˣ,
          if d ∣ ((a : ZMod n) - 1).val then g d else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ n.divisors, ((n.totient / d.totient : ℕ) : R) * g d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          PaperLib.ZMod.card_units_filter_dvd_sub_one (Nat.dvd_of_mem_divisors hd)]

/-- **Tóth's generalized Menon identity (canonical-representative form)**: for every positive
integer `n` (`[NeZero n]`) and `f : ℕ → R` into a commutative ring `R`,
`∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n).val - 1) n)` equals the weighted divisor sum. -/
theorem sum_comp_gcd_zmod_unit_val_sub_one {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (f : ℕ → R) :
    ∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n).val - 1) n) =
      ∑ d ∈ n.divisors, ((n.totient / d.totient : ℕ) : R) *
        ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : R) * f x.2 := by
  rw [← sum_comp_gcd_zmod_unit_sub_one]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [_root_.Nat.gcd_zmod_unit_sub_one_eq]

/-- **Tóth's generalized Menon identity (characteristic-zero field form)**: for `[Field R]`,
`[CharZero R]`, `[NeZero n]`, and `f : ℕ → R`,
`∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) =
  (n.totient : R) * ∑ d ∈ n.divisors,
    (∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : R) * f x.2) /
      (d.totient : R)`. -/
theorem sum_comp_gcd_zmod_unit_sub_one_eq_totient_mul_sum_div {R : Type*} [Field R] [CharZero R]
    {n : ℕ} [NeZero n] (f : ℕ → R) :
    ∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) =
      (n.totient : R) * ∑ d ∈ n.divisors,
        (∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : R) * f x.2) /
          (d.totient : R) := by
  rw [sum_comp_gcd_zmod_unit_sub_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have htot_dvd : d.totient ∣ n.totient := Nat.totient_dvd_of_dvd hdn
  have htot_ne : (d.totient : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  rw [Nat.cast_div htot_dvd htot_ne, div_mul_eq_mul_div, mul_div_assoc']

/-- **Tóth's generalized Menon identity (`Finset.Icc` coprime interval form)**: for `0 < n` and
`f : ℕ → R` into a characteristic-zero field `R`,
`∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), f (Nat.gcd (a - 1) n) =
  (n.totient : R) * ∑ d ∈ n.divisors,
    (∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : R) * f x.2) /
      (d.totient : R)`. -/
theorem sum_Icc_coprime_comp_gcd_sub_one_eq_totient_mul_sum_div {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 0 < n) (f : ℕ → R) :
    ∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), f (Nat.gcd (a - 1) n) =
      (n.totient : R) * ∑ d ∈ n.divisors,
        (∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : R) * f x.2) /
          (d.totient : R) := by
  have instNeZero : NeZero n := ⟨hn.ne'⟩
  rw [sum_Icc_coprime_comp, sum_comp_gcd_zmod_unit_sub_one_eq_totient_mul_sum_div]

end GeneralizedMenon

end Nat

namespace ArithmeticFunction

section GeneralizedMenon

/-- **Tóth's generalized Menon identity (`ArithmeticFunction` `CommRing` form)**: for
`[CommRing R]`, `[NeZero n]`, and `f : ArithmeticFunction R`,
`∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) =
  ∑ d ∈ n.divisors, ((n.totient / d.totient : ℕ) : R) *
    ((ArithmeticFunction.moebius : ArithmeticFunction R) * f) d`. -/
theorem sum_comp_gcd_zmod_unit_sub_one {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (f : ArithmeticFunction R) :
    ∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) =
      ∑ d ∈ n.divisors, ((n.totient / d.totient : ℕ) : R) *
        ((ArithmeticFunction.moebius : ArithmeticFunction R) * f) d := by
  simpa only [_root_.ArithmeticFunction.mul_apply, _root_.ArithmeticFunction.intCoe_apply] using
    PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one (f : ℕ → R)

/-- **Tóth's generalized Menon identity (`ArithmeticFunction` field form)**: for `[Field R]`,
`[CharZero R]`, `[NeZero n]`, and `f : ArithmeticFunction R`,
`∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) =
  (n.totient : R) * ∑ d ∈ n.divisors,
    ((ArithmeticFunction.moebius : ArithmeticFunction R) * f) d / (d.totient : R)`. -/
theorem sum_comp_gcd_zmod_unit_sub_one_eq_totient_mul_sum_div {R : Type*} [Field R] [CharZero R]
    {n : ℕ} [NeZero n] (f : ArithmeticFunction R) :
    ∑ a : (ZMod n)ˣ, f (Nat.gcd ((a : ZMod n) - 1).val n) =
      (n.totient : R) * ∑ d ∈ n.divisors,
        ((ArithmeticFunction.moebius : ArithmeticFunction R) * f) d / (d.totient : R) := by
  simpa only [_root_.ArithmeticFunction.mul_apply, _root_.ArithmeticFunction.intCoe_apply] using
    PaperLib.Nat.sum_comp_gcd_zmod_unit_sub_one_eq_totient_mul_sum_div (f : ℕ → R)

/-- **Tóth's generalized Menon identity (`ArithmeticFunction` `Finset.Icc` coprime form)**: for
`[Field R]`, `[CharZero R]`, `0 < n`, and `f : ArithmeticFunction R`,
`∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), f (Nat.gcd (a - 1) n) =
  (n.totient : R) * ∑ d ∈ n.divisors,
    ((ArithmeticFunction.moebius : ArithmeticFunction R) * f) d / (d.totient : R)`. -/
theorem sum_Icc_coprime_comp_gcd_sub_one_eq_totient_mul_sum_div {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 0 < n) (f : ArithmeticFunction R) :
    ∑ a ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), f (Nat.gcd (a - 1) n) =
      (n.totient : R) * ∑ d ∈ n.divisors,
        ((ArithmeticFunction.moebius : ArithmeticFunction R) * f) d / (d.totient : R) := by
  simpa only [_root_.ArithmeticFunction.mul_apply, _root_.ArithmeticFunction.intCoe_apply] using
    PaperLib.Nat.sum_Icc_coprime_comp_gcd_sub_one_eq_totient_mul_sum_div hn (f : ℕ → R)

end GeneralizedMenon

end ArithmeticFunction

/-! ### 3. Classical Menon Recovery, Quadratic Evaluations, and Boundary Sharpness -/

namespace Nat

section Witnesses

/-- Recovery of classical Menon's identity over `ℚ` from Tóth's generalized Menon identity with
`f d = (d : ℚ)`: since `(μ * id)(d) = φ(d)`, every term `(μ * f)(d) / φ(d)` equals `1`. -/
theorem sum_comp_gcd_zmod_unit_sub_one_id {n : ℕ} [NeZero n] :
    (∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ)) =
      (n.totient : ℚ) * (n.divisors.card : ℚ) := by
  rw [sum_comp_gcd_zmod_unit_sub_one_eq_totient_mul_sum_div (R := ℚ) (fun d ↦ (d : ℚ))]
  congr 1
  have hphi : ∀ d : ℕ, 0 < d →
      (∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) * (x.2 : ℚ)) =
        (d.totient : ℚ) :=
    (_root_.ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℚ)
      (f := fun k ↦ (k.totient : ℚ)) (g := fun k ↦ (k : ℚ))).mp fun k _ ↦ by
      exact_mod_cast _root_.Nat.sum_totient k
  have hsum1 : ∑ d ∈ n.divisors,
      (∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) * (x.2 : ℚ)) /
        (d.totient : ℚ) = ∑ _ ∈ n.divisors, (1 : ℚ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have htot_ne : (d.totient : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
    rw [hphi d hd_pos, div_self htot_ne]
  rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_comp_gcd_sq_eq_pair (n k : ℕ) [NeZero n]
    (h : ∑ a : (ZMod n)ˣ, Nat.gcd ((a : ZMod n) - 1).val n ^ 2 = k) :
    (∑ a : (ZMod n)ˣ, (Nat.gcd ((a : ZMod n) - 1).val n : ℚ) ^ 2) = (k : ℚ) ∧
      (n.totient : ℚ) * ∑ d ∈ n.divisors,
        (∑ x ∈ d.divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.1 : ℚ) * (x.2 : ℚ) ^ 2) / (d.totient : ℚ) =
          (k : ℚ) := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [← sum_comp_gcd_zmod_unit_sub_one_eq_totient_mul_sum_div (R := ℚ) (fun d ↦ (d : ℚ) ^ 2)]
  exact_mod_cast h

/-- Concrete boundary evaluation at `n = 1` with `f d = (d : ℚ) ^ 2`: both sides equal `1`. -/
theorem sum_comp_gcd_zmod_unit_sub_one_sq_one :
    (∑ a : (ZMod 1)ˣ, (Nat.gcd ((a : ZMod 1) - 1).val 1 : ℚ) ^ 2) = 1 ∧
      ((1 : ℕ).totient : ℚ) * ∑ d ∈ (1 : ℕ).divisors,
        (∑ x ∈ d.divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.1 : ℚ) * (x.2 : ℚ) ^ 2) / (d.totient : ℚ) = 1 :=
  sum_comp_gcd_sq_eq_pair 1 1 (by decide)

/-- Concrete nontrivial evaluation at `n = 6` with `f d = (d : ℚ) ^ 2`: both sides equal
`40 = 2 * (1 + 3 + 4 + 12)`. -/
theorem sum_comp_gcd_zmod_unit_sub_one_sq_six :
    (∑ a : (ZMod 6)ˣ, (Nat.gcd ((a : ZMod 6) - 1).val 6 : ℚ) ^ 2) = 40 ∧
      ((6 : ℕ).totient : ℚ) * ∑ d ∈ (6 : ℕ).divisors,
        (∑ x ∈ d.divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.1 : ℚ) * (x.2 : ℚ) ^ 2) / (d.totient : ℚ) = 40 :=
  sum_comp_gcd_sq_eq_pair 6 40 (by decide)

/-- Concrete nontrivial evaluation at `n = 12` with `f d = (d : ℚ) ^ 2`: both sides equal
`200 = 4 * (1 + 3 + 4 + 6 + 12 + 24)`. -/
theorem sum_comp_gcd_zmod_unit_sub_one_sq_twelve :
    (∑ a : (ZMod 12)ˣ, (Nat.gcd ((a : ZMod 12) - 1).val 12 : ℚ) ^ 2) = 200 ∧
      ((12 : ℕ).totient : ℚ) * ∑ d ∈ (12 : ℕ).divisors,
        (∑ x ∈ d.divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.1 : ℚ) * (x.2 : ℚ) ^ 2) / (d.totient : ℚ) = 200 :=
  sum_comp_gcd_sq_eq_pair 12 200 (by decide)

/-- Sharpness counterexample at `n = 0` with `f d = (d : ℚ) ^ 2`: `(ZMod 0)ˣ = ℤˣ = {1, -1}`
gives `finsum` value `0^2 + 2^2 = 4`, whereas the formula with `0.totient = 0` vanishes, showing
`0 < n` cannot be omitted. -/
theorem sum_comp_gcd_zmod_unit_sub_one_sq_zero_ne :
    (∑ᶠ a : (ZMod 0)ˣ, (Nat.gcd ((a : ZMod 0) - 1).val 0 : ℚ) ^ 2) = 4 ∧
      ((0 : ℕ).totient : ℚ) * ∑ d ∈ (0 : ℕ).divisors,
        (∑ x ∈ d.divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.1 : ℚ) * (x.2 : ℚ) ^ 2) / (d.totient : ℚ) = 0 := by
  let instFintype : Fintype (ZMod 0)ˣ := Fintype.ofFinite (ZMod 0)ˣ
  have huniv : (Finset.univ : Finset (ZMod 0)ˣ) = {1, -1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  have hne : (1 : (ZMod 0)ˣ) ≠ -1 := by decide
  refine ⟨?_, by simp⟩
  rw [finsum_eq_sum_of_fintype, huniv, Finset.sum_pair hne]
  have hnat : Nat.gcd ((1 : (ZMod 0)ˣ).val - 1).val 0 ^ 2 +
      Nat.gcd ((-1 : (ZMod 0)ˣ).val - 1).val 0 ^ 2 = 4 := by decide
  exact_mod_cast hnat

end Witnesses

end Nat

end PaperLib
