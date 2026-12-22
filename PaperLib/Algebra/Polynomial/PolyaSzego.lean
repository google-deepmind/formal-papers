/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.RealNonnegative

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Real.Sqrt
import PaperLib.Algebra.Polynomial.Parity

/-!
# Sum-of-Squares and Pólya–Szegő Representations of Non-Negative Real Polynomials

This module establishes two classical representations of non-negative univariate polynomials over
`ℝ`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Sum of two squares on `ℝ`** (`PaperLib.Polynomial.IsSumTwoSq` and
   `PaperLib.Polynomial.isNonnegRealPoly_iff_isSumTwoSq`): a real polynomial `p : ℝ[X]` satisfies
   `0 ≤ p.eval x` for all `x : ℝ` if and only if `p = f ^ 2 + g ^ 2` for some `f g : ℝ[X]`.
2. **Pólya–Szegő representation on `[0, ∞)`** (`PaperLib.Polynomial.IsPolyaSzego`,
   `PaperLib.Polynomial.isNonnegOnNonneg_iff_isPolyaSzego`, and
   `PaperLib.Polynomial.isNonnegOnNonneg_iff_exists_sq_add_X_mul_sq`): a real polynomial `p : ℝ[X]`
   satisfies `0 ≤ p.eval t` for all `t ≥ 0` if and only if
   `p = (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2)` for some `f₁ f₂ g₁ g₂ : ℝ[X]`.

## Main definitions

* `PaperLib.Polynomial.IsSumTwoSq`, `PaperLib.Polynomial.isSumTwoSq_iff`: predicate asserting
  that a polynomial is a sum of two squares in `R[X]`.
* `PaperLib.Polynomial.IsPolyaSzego`, `PaperLib.Polynomial.isPolyaSzego_iff`: Pólya–Szegő
  representation predicate `p = (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2)` on `ℝ[X]`.

## Main results

* `PaperLib.Polynomial.IsSumTwoSq.zero`, `PaperLib.Polynomial.IsSumTwoSq.sq`,
  `PaperLib.Polynomial.IsSumTwoSq.one`, `PaperLib.Polynomial.IsSumTwoSq.mul`,
  `PaperLib.Polynomial.IsSumTwoSq.multisetProd`,
  `PaperLib.Polynomial.IsSumTwoSq.isNonnegRealPoly`,
  `PaperLib.Polynomial.isSumTwoSq_of_isMonicNonnegQuadratic`,
  `PaperLib.Polynomial.isNonnegRealPoly_iff_isSumTwoSq`: algebraic closure of sums of two squares,
  representation of monic non-negative real quadratics, and characterization of pointwise
  non-negative real polynomials on `ℝ`.
* `PaperLib.Polynomial.IsPolyaSzego.isNonnegOnNonneg`,
  `PaperLib.Polynomial.isNonnegOnNonneg_iff_isPolyaSzego`,
  `PaperLib.Polynomial.isNonnegOnNonneg_iff_exists_sq_add_X_mul_sq`: Pólya–Szegő characterization
  of real polynomials non-negative on `[0, ∞)`.
* `PaperLib.Polynomial.isPolyaSzego_X_add_one`, `PaperLib.Polynomial.not_isPolyaSzego_X_sub_one`,
  `PaperLib.Polynomial.not_isSumTwoSq_X`: concrete separating evaluations for `X + 1`, `X - 1`, and
  `X`.

## References

* G. Szegő, *Orthogonal Polynomials*, American Mathematical Society Colloquium Publications,
  Vol. 23, AMS, 1939, `doi:10.1090/coll/023`.
* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, 1995, `doi:10.1007/978-1-4612-0793-1`.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) 36, Springer, 1998, `doi:10.1007/978-3-662-03718-8`.
* V. Powers and B. Reznick, *Polynomials that are positive on an interval*, Transactions of the
  American Mathematical Society 352 (2000), `doi:10.1090/s0002-9947-00-02595-2`.
* M. Marshall, *Positive Polynomials and Sums of Squares*, Mathematical Surveys and Monographs
  146, American Mathematical Society, 2008, `doi:10.1090/surv/146`.
* Benjamin J. Clark, Pietro Paparella, *Polynomials that preserve nonnegative monomial
  matrices*, arXiv:2401.01471 (2024) (source licensed under CC BY 4.0).

## Tags

real polynomial, sum of two squares, Pólya–Szegő theorem, non-negative polynomial, half-line
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section SumTwoSquares

/-- A polynomial `p : R[X]` over a semiring `R` is a sum of two squares
(`PaperLib.Polynomial.IsSumTwoSq`) if there exist `f g : R[X]` such that `p = f ^ 2 + g ^ 2`. -/
@[expose] def IsSumTwoSq {R : Type*} [Semiring R] (p : R[X]) : Prop :=
  ∃ f g : R[X], p = f ^ 2 + g ^ 2

/-- Characterization of `PaperLib.Polynomial.IsSumTwoSq`: `p` is a sum of two squares if and only
if `p = f ^ 2 + g ^ 2` for some `f g : R[X]`. -/
theorem isSumTwoSq_iff {R : Type*} [Semiring R] {p : R[X]} :
    IsSumTwoSq p ↔ ∃ f g : R[X], p = f ^ 2 + g ^ 2 :=
  Iff.rfl

/-- Over any semiring `R`, `0 : R[X]` is a sum of two squares. -/
theorem IsSumTwoSq.zero {R : Type*} [Semiring R] : IsSumTwoSq (0 : R[X]) :=
  ⟨0, 0, by simp⟩

/-- Over any semiring `R`, every square `f ^ 2 : R[X]` is a sum of two squares. -/
theorem IsSumTwoSq.sq {R : Type*} [Semiring R] (f : R[X]) : IsSumTwoSq (f ^ 2) :=
  ⟨f, 0, by simp⟩

/-- Over any semiring `R`, `(1 : R[X])` is a sum of two squares. -/
theorem IsSumTwoSq.one {R : Type*} [Semiring R] : IsSumTwoSq (1 : R[X]) :=
  ⟨1, 0, by simp⟩

/-- Over any commutative ring `R`, the product of two sums of two squares is a sum of two squares
via the Brahmagupta–Fibonacci identity. -/
theorem IsSumTwoSq.mul {R : Type*} [CommRing R] {p q : R[X]}
    (hp : IsSumTwoSq p) (hq : IsSumTwoSq q) : IsSumTwoSq (p * q) := by
  rcases hp with ⟨a, b, rfl⟩
  rcases hq with ⟨c, d, rfl⟩
  refine ⟨a * c - b * d, a * d + b * c, ?_⟩
  ring

/-- Over any commutative ring `R`, the product of a multiset of sums of two squares is a sum of two
squares. -/
theorem IsSumTwoSq.multisetProd {R : Type*} [CommRing R] {S : Multiset R[X]}
    (hS : ∀ q ∈ S, IsSumTwoSq q) : IsSumTwoSq S.prod := by
  induction S using Multiset.induction_on with
  | empty => exact IsSumTwoSq.one
  | cons q S ih =>
    rw [Multiset.prod_cons]
    exact (hS q (Multiset.mem_cons_self q S)).mul
      (ih fun r hr ↦ hS r (Multiset.mem_cons_of_mem hr))

/-- Every sum of two squares in `ℝ[X]` is pointwise non-negative on `ℝ`. -/
theorem IsSumTwoSq.isNonnegRealPoly {p : ℝ[X]} (hp : IsSumTwoSq p) : p.IsNonnegRealPoly := by
  rcases hp with ⟨f, g, rfl⟩
  intro x
  simp only [eval_add, eval_pow]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Every monic non-negative real quadratic is a sum of two squares in `ℝ[X]`. -/
theorem isSumTwoSq_of_isMonicNonnegQuadratic {q : ℝ[X]} (hq : q.IsMonicNonnegQuadratic) :
    IsSumTwoSq q := by
  obtain ⟨r, s, hs, rfl⟩ := isMonicNonnegQuadratic_iff_exists_sq_add_C.mp hq
  refine ⟨X - C r, C (Real.sqrt s), ?_⟩
  rw [← C_pow, Real.sq_sqrt hs]

/-- **Sum-of-Two-Squares Characterization on `ℝ`**: a real polynomial `p : ℝ[X]` is pointwise
non-negative on `ℝ` if and only if `p = f ^ 2 + g ^ 2` for some `f g : ℝ[X]`. -/
theorem isNonnegRealPoly_iff_isSumTwoSq {p : ℝ[X]} :
    p.IsNonnegRealPoly ↔ IsSumTwoSq p := by
  refine ⟨fun hp ↦ ?_, IsSumTwoSq.isNonnegRealPoly⟩
  by_cases hp0 : p = 0
  · subst hp0; exact IsSumTwoSq.zero
  have hlc_pos : 0 < p.leadingCoeff := hp.leadingCoeff_pos hp0
  set c : ℝ := p.leadingCoeff
  let q : ℝ[X] := C c⁻¹ * p
  have hq_mon : q.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc_pos.ne']
  have hq_nonneg : q.IsNonnegRealPoly := fun x ↦ by
    simp only [q, eval_mul, eval_C]
    exact mul_nonneg (inv_nonneg.mpr hlc_pos.le) (hp x)
  obtain ⟨Q, hQ_mem, hQ_prod⟩ := exists_multiset_monic_nonneg_quadratic hq_mon hq_nonneg
  have hq_sum : IsSumTwoSq q := by
    rw [← hQ_prod]
    exact IsSumTwoSq.multisetProd fun u hu ↦ isSumTwoSq_of_isMonicNonnegQuadratic (hQ_mem u hu)
  rcases hq_sum with ⟨f, g, hfg⟩
  have hp_eq : p = (C (Real.sqrt c) * f) ^ 2 + (C (Real.sqrt c) * g) ^ 2 := by
    have h1 : C c * q = p := by
      simp only [q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc_pos.ne', map_one, one_mul]
    have hc_sq : (C (Real.sqrt c) : ℝ[X]) ^ 2 = C c := by
      rw [← C_pow, Real.sq_sqrt hlc_pos.le]
    calc
      p = C c * q := h1.symm
      _ = (C (Real.sqrt c)) ^ 2 * (f ^ 2 + g ^ 2) := by rw [hfg, hc_sq]
      _ = (C (Real.sqrt c) * f) ^ 2 + (C (Real.sqrt c) * g) ^ 2 := by ring
  exact ⟨C (Real.sqrt c) * f, C (Real.sqrt c) * g, hp_eq⟩

end SumTwoSquares

section PolyaSzego

/-- A real polynomial `p : ℝ[X]` admits a Pólya–Szegő representation
(`PaperLib.Polynomial.IsPolyaSzego`) if there exist `f₁ f₂ g₁ g₂ : ℝ[X]` such that
`p = (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2)`. -/
@[expose] def IsPolyaSzego (p : ℝ[X]) : Prop :=
  ∃ f₁ f₂ g₁ g₂ : ℝ[X], p = (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2)

/-- Characterization of `PaperLib.Polynomial.IsPolyaSzego`: `p` satisfies
`PaperLib.Polynomial.IsPolyaSzego` if and only if
`p = (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2)` for some `f₁ f₂ g₁ g₂ : ℝ[X]`. -/
theorem isPolyaSzego_iff {p : ℝ[X]} :
    IsPolyaSzego p ↔ ∃ f₁ f₂ g₁ g₂ : ℝ[X], p = (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2) :=
  Iff.rfl

/-- Any polynomial admitting a Pólya–Szegő representation is non-negative on `[0, ∞)`. -/
theorem IsPolyaSzego.isNonnegOnNonneg {p : ℝ[X]} (hp : IsPolyaSzego p) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t := by
  rcases hp with ⟨f₁, f₂, g₁, g₂, rfl⟩
  intro t ht
  simp only [eval_add, eval_pow, eval_mul, eval_X]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg ht (add_nonneg (sq_nonneg _) (sq_nonneg _)))

private lemma comp_X_sq_evenPart {R : Type*} [CommSemiring R] (r : R[X]) :
    (r.comp (X ^ 2)).evenPart = r.comp (X ^ 2) :=
  (IsEven.comp_left r (isEven_X_pow_of_even even_two)).evenPart_eq

private lemma X_mul_comp_X_sq_evenPart {R : Type*} [CommSemiring R] (r : R[X]) :
    (X * r.comp (X ^ 2)).evenPart = 0 :=
  ((IsEven.comp_left r (isEven_X_pow_of_even even_two)).X_mul).evenPart_eq_zero

private lemma comp_X_sq_injective {R : Type*} [CommSemiring R] :
    Function.Injective fun r : R[X] ↦ r.comp (X ^ 2) :=
  fun _ _ h ↦ expand_injective (R := R) two_pos (by simpa only [expand_eq_comp_X_pow] using h)

private lemma exists_even_odd_X_sq_split {R : Type*} [CommSemiring R] (A : R[X]) :
    ∃ f g : R[X], A = f.comp (X ^ 2) + X * g.comp (X ^ 2) := by
  obtain ⟨f, hf⟩ := (isEven_evenPart A).exists_eq_comp_X_sq
  obtain ⟨g, hg⟩ := (isOdd_oddPart A).exists_eq_X_mul_comp_X_sq
  refine ⟨f, g, ?_⟩
  rw [← hf, ← hg, evenPart_add_oddPart]

/-- **Pólya–Szegő Theorem**: a real polynomial `p : ℝ[X]` satisfies `0 ≤ p.eval t` for all `t ≥ 0`
if and only if there exist `f₁ f₂ g₁ g₂ : ℝ[X]` such that
`p = (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2)`. -/
theorem isNonnegOnNonneg_iff_isPolyaSzego {p : ℝ[X]} :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t) ↔ IsPolyaSzego p := by
  refine ⟨fun hp ↦ ?_, IsPolyaSzego.isNonnegOnNonneg⟩
  have hq_nonneg : (p.comp (X ^ 2)).IsNonnegRealPoly := fun u ↦ by
    rw [eval_comp, eval_pow, eval_X]
    exact hp (u ^ 2) (sq_nonneg u)
  obtain ⟨A, B, hAB⟩ := isNonnegRealPoly_iff_isSumTwoSq.mp hq_nonneg
  obtain ⟨f₁, g₁, rfl⟩ := exists_even_odd_X_sq_split A
  obtain ⟨f₂, g₂, rfl⟩ := exists_even_odd_X_sq_split B
  let lhs : ℝ[X] := (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2)
  let cross : ℝ[X] := C 2 * (f₁ * g₁ + f₂ * g₂)
  have h_expand :
      (f₁.comp (X ^ 2) + X * g₁.comp (X ^ 2)) ^ 2 +
        (f₂.comp (X ^ 2) + X * g₂.comp (X ^ 2)) ^ 2 =
      lhs.comp (X ^ 2) + X * cross.comp (X ^ 2) := by
    simp only [lhs, cross, add_comp, mul_comp, pow_two, X_comp, C_ofNat, ofNat_comp]
    ring
  rw [h_expand] at hAB
  have hev := congrArg evenPart hAB
  rw [comp_X_sq_evenPart, evenPart_add, comp_X_sq_evenPart, X_mul_comp_X_sq_evenPart,
    add_zero] at hev
  exact ⟨f₁, f₂, g₁, g₂, comp_X_sq_injective hev⟩

/-- Direct existential form of the **Pólya–Szegő Theorem**: `0 ≤ p.eval t` for all `t ≥ 0` if and
only if `∃ f₁ f₂ g₁ g₂ : ℝ[X], p = (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2)`. -/
theorem isNonnegOnNonneg_iff_exists_sq_add_X_mul_sq {p : ℝ[X]} :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t) ↔
      ∃ f₁ f₂ g₁ g₂ : ℝ[X], p = (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2) :=
  isNonnegOnNonneg_iff_isPolyaSzego

end PolyaSzego

section SeparatingExamples

/-- `X + 1 : ℝ[X]` admits a Pólya–Szegő representation
(`(1 ^ 2 + 0 ^ 2) + X * (1 ^ 2 + 0 ^ 2)`). -/
theorem isPolyaSzego_X_add_one : IsPolyaSzego (X + 1 : ℝ[X]) :=
  ⟨1, 0, 1, 0, by ring⟩

/-- `X - 1 : ℝ[X]` does not admit a Pólya–Szegő representation since it is negative at `0`. -/
theorem not_isPolyaSzego_X_sub_one : ¬ IsPolyaSzego (X - 1 : ℝ[X]) := by
  intro h
  have h0 := h.isNonnegOnNonneg 0 le_rfl
  norm_num at h0

/-- `X : ℝ[X]` is non-negative on `[0, ∞)` yet is not a sum of two squares in `ℝ[X]`. -/
theorem not_isSumTwoSq_X : ¬ IsSumTwoSq (X : ℝ[X]) :=
  fun h ↦ not_isNonnegRealPoly_X h.isNonnegRealPoly

example : ∃ p : ℝ[X], IsPolyaSzego p :=
  ⟨X + 1, isPolyaSzego_X_add_one⟩

example : ∃ p : ℝ[X], ¬ IsPolyaSzego p :=
  ⟨X - 1, not_isPolyaSzego_X_sub_one⟩

example : ∃ p : ℝ[X], ¬ IsSumTwoSq p :=
  ⟨X, not_isSumTwoSq_X⟩

example : IsSumTwoSq (((X ^ 2 + 1) * (X ^ 2 + 4) : ℤ[X])) :=
  IsSumTwoSq.mul ⟨X, 1, by ring⟩ ⟨X, 2, by ring⟩

example : IsPolyaSzego (X ^ 3 + X + 1 : ℝ[X]) :=
  ⟨1, 0, X, 1, by ring⟩

end SeparatingExamples

end PaperLib.Polynomial
