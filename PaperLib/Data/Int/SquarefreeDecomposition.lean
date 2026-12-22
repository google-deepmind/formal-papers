/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Data.Rat.SquarefreePart

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Even

/-!
# Signed Squarefree Decompositions and Congruence Invariance

This module develops modular non-vanishing and square-cancellation criteria over `ZMod`, the
canonical square-root factor `PaperLib.Int.squareRootPart` and signed squarefree core
`PaperLib.Int.squarefreeCore` on `ℤ`, existence, uniqueness, and `ℚ`-squarefree-part compatibility
(`PaperLib.Rat.squarefreePart_intCast`) of signed squarefree decompositions
`PaperLib.Int.IsSquarefreeDecomp`, and general congruence invariance theorems (unit-square modulus
invariance, modulo-`8` invariance for odd integers, and modulo-`24` / divisor-of-`24` invariance
for integers coprime to `6`). All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Int.squareRootPart`: canonical square-root factor `s(d) ∈ ℕ` of `d : ℤ`, taking value
  `0` at `d = 0` and the largest positive divisor `s` of `|d|` with `s ^ 2 ∣ |d|` otherwise.
* `PaperLib.Int.squarefreeCore`: signed squarefree core `c(d) = d / s(d) ^ 2 ∈ ℤ`.
* `PaperLib.Int.IsSquarefreeDecomp`: predicate `0 < s ∧ Squarefree c ∧ c * s ^ 2 = d`
  characterizing signed squarefree decompositions `(c, s)` of `d : ℤ`.

## Main results

* `PaperLib.ZMod.not_both_zero_of_gcd_eq_one`, `PaperLib.ZMod.ne_zero_or_ne_zero_of_gcd_eq_one`,
  `PaperLib.ZMod.isSquare_intCast_of_eq_mul_sq`, `PaperLib.ZMod.isSquare_intCast_iff_of_mul_sq_eq`,
  `PaperLib.ZMod.natCast_ne_zero_of_squarefree_of_mul_eq`,
  `PaperLib.ZMod.intCast_ne_zero_of_squarefree_of_mul_eq`: modular non-vanishing and
  square-cancellation rules in `ZMod`.
* `PaperLib.Nat.not_dvd_of_squarefree_of_mul_eq`,
  `PaperLib.Nat.root_eq_of_squarefree_of_mul_sq_eq`,
  `PaperLib.Nat.eq_of_squarefree_of_mul_sq_eq`: prime-divisor non-divisibility and uniqueness of
  natural squarefree decompositions.
* `PaperLib.Int.squarefreeCore_mul_squareRootPart_sq`,
  `PaperLib.Int.isSquarefreeDecomp_squarefreeCore`,
  `PaperLib.Int.existsUnique_isSquarefreeDecomp`, `PaperLib.Rat.squarefreePart_intCast`:
  existence, uniqueness, and bridge to `Rat.squarefreePart`.
* `PaperLib.Int.squarefreeCore_modEq_of_sq_modEq_one`,
  `PaperLib.Int.squarefreeCore_modEq_eight_of_coprime`,
  `PaperLib.Int.squarefreeCore_modEq_twentyFour_of_coprime`,
  `PaperLib.Int.squarefreeCore_modEq_of_dvd_twentyFour`,
  `PaperLib.Int.squarefreeCore_modEq_twelve_of_coprime`,
  `PaperLib.Int.exists_isSquarefreeDecomp_modEq_twentyFour_of_coprime`: general congruence
  invariance of signed squarefree decompositions.

## References

* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*][hardy2008introduction] (2008), 6th ed., Oxford University Press,
  doi:10.1093/oso/9780199219858.001.0001, ISBN 978-0-19-921986-5.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Springer-Verlag, New York,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate Texts
  in Mathematics 138, Springer-Verlag, Berlin, doi:10.1007/978-3-662-02945-9.
* Ghaura Mahabaduge, *Equilateral n-gons in planar integer lattices*, arXiv:2512.07839 (2025)
  (source licensed under CC BY 4.0).

## Tags

squarefree decomposition, squarefree core, quadratic residue, congruence, ZMod
-/

public section

namespace PaperLib

namespace ZMod

/-- Coprime integers `a, b : ℤ` cannot both vanish modulo a prime `p`. -/
theorem not_both_zero_of_gcd_eq_one {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hgcd : _root_.Int.gcd a b = 1) (ha0 : (a : _root_.ZMod p) = 0)
    (hb0 : (b : _root_.ZMod p) = 0) : False := by
  have hdvd_a : (p : ℤ) ∣ a := (_root_.ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
  have hdvd_b : (p : ℤ) ∣ b := (_root_.ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
  have hdvd_gcd : p ∣ _root_.Int.gcd a b := _root_.Int.dvd_gcd hdvd_a hdvd_b
  rw [hgcd] at hdvd_gcd
  exact (Fact.out : p.Prime).not_dvd_one hdvd_gcd

/-- For coprime integers `a, b : ℤ` and any prime `p`, either `(a : ZMod p) ≠ 0` or
`(b : ZMod p) ≠ 0`. -/
theorem ne_zero_or_ne_zero_of_gcd_eq_one {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hgcd : _root_.Int.gcd a b = 1) : (a : _root_.ZMod p) ≠ 0 ∨ (b : _root_.ZMod p) ≠ 0 := by
  by_cases ha : (a : _root_.ZMod p) = 0
  · exact Or.inr fun hb ↦ not_both_zero_of_gcd_eq_one hgcd ha hb
  · exact Or.inl ha

/-- For any modulus `n` and integers `x, y, z : ℤ`, if `x = y * z ^ 2` and `(y : ZMod n)` is a
square, then `(x : ZMod n)` is a square. -/
theorem isSquare_intCast_of_eq_mul_sq {n : ℕ} {x y z : ℤ}
    (h : x = y * z ^ 2) (hy : IsSquare (y : _root_.ZMod n)) : IsSquare (x : _root_.ZMod n) := by
  have hcast : (x : _root_.ZMod n) = (y : _root_.ZMod n) * (z : _root_.ZMod n) ^ 2 := by
    rw [h]; push_cast; rfl
  rw [hcast]
  exact hy.mul (IsSquare.sq (z : _root_.ZMod n))

/-- For a prime `p` and integers `x, y, z : ℤ`, if `(z : ZMod p) ≠ 0` and `x = y * z ^ 2`, then
`(x : ZMod p)` is a square in `ZMod p` if and only if `(y : ZMod p)` is a square in `ZMod p`. -/
theorem isSquare_intCast_iff_of_mul_sq_eq {p : ℕ} [Fact p.Prime] {x y z : ℤ}
    (hz : (z : _root_.ZMod p) ≠ 0) (h : x = y * z ^ 2) :
    IsSquare (x : _root_.ZMod p) ↔ IsSquare (y : _root_.ZMod p) := by
  have hcast : (x : _root_.ZMod p) = (y : _root_.ZMod p) * (z : _root_.ZMod p) ^ 2 := by
    rw [h]; push_cast; rfl
  rw [hcast]
  exact (IsUnit.mk0 _ hz).isSquare_mul_sq_iff

/-- For a prime `p` and integers `x, y, z : ℤ`, if `(z : ZMod p) ≠ 0`, `x = y * z ^ 2`, and
`(x : ZMod p)` is a square, then `(y : ZMod p)` is a square. -/
theorem isSquare_intCast_of_mul_sq_eq {p : ℕ} [Fact p.Prime] {x y z : ℤ}
    (hz : (z : _root_.ZMod p) ≠ 0) (h : x = y * z ^ 2) (hx : IsSquare (x : _root_.ZMod p)) :
    IsSquare (y : _root_.ZMod p) :=
  (isSquare_intCast_iff_of_mul_sq_eq hz h).mp hx

end ZMod

namespace Nat

/-- If `n = p * k` is squarefree and `p` is prime, then `p ∤ k`. -/
theorem not_dvd_of_squarefree_of_mul_eq {n p k : ℕ} (hp : p.Prime)
    (hsq : Squarefree n) (heq : n = p * k) : ¬ p ∣ k := by
  rintro ⟨k', rfl⟩
  exact hp.ne_one (_root_.Nat.isUnit_iff.mp (hsq p ⟨k', by linear_combination heq⟩))

private lemma dvd_of_sq_dvd_mul_sq_of_squarefree {m s k : ℕ} (hm : Squarefree m)
    (hk : k ^ 2 ∣ m * s ^ 2) : k ∣ s := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact dvd_zero k
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hm.ne_zero (pow_ne_zero 2 hs) (zero_dvd_iff.mp (by simpa using hk))
  rw [← _root_.Nat.factorization_le_iff_dvd hk0 hs]
  intro p
  have hle := (_root_.Nat.factorization_le_iff_dvd (pow_ne_zero 2 hk0)
    (mul_ne_zero hm.ne_zero (pow_ne_zero 2 hs))).mpr hk p
  rw [_root_.Nat.factorization_pow,
    _root_.Nat.factorization_mul hm.ne_zero (pow_ne_zero 2 hs),
    _root_.Nat.factorization_pow] at hle
  simp only [add_apply, smul_apply, smul_eq_mul] at hle
  have hm1 : m.factorization p ≤ 1 := hm.natFactorization_le_one p
  omega

/-- If `a₁, a₂ : ℕ` are squarefree and `a₁ * b₁ ^ 2 = a₂ * b₂ ^ 2`, then `b₁ = b₂`. -/
theorem root_eq_of_squarefree_of_mul_sq_eq {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : Squarefree a₁) (ha₂ : Squarefree a₂) (h : a₁ * b₁ ^ 2 = a₂ * b₂ ^ 2) :
    b₁ = b₂ :=
  _root_.Nat.dvd_antisymm
    (dvd_of_sq_dvd_mul_sq_of_squarefree ha₂ ⟨a₁, by linear_combination h.symm⟩)
    (dvd_of_sq_dvd_mul_sq_of_squarefree ha₁ ⟨a₂, by linear_combination h⟩)

/-- If `a₁, a₂ : ℕ` are squarefree, `b₁ ≠ 0`, and `a₁ * b₁ ^ 2 = a₂ * b₂ ^ 2`, then `a₁ = a₂`. -/
theorem eq_of_squarefree_of_mul_sq_eq {a₁ a₂ b₁ b₂ : ℕ} (hb₁ : b₁ ≠ 0)
    (ha₁ : Squarefree a₁) (ha₂ : Squarefree a₂) (h : a₁ * b₁ ^ 2 = a₂ * b₂ ^ 2) :
    a₁ = a₂ := by
  have hb : b₁ = b₂ := root_eq_of_squarefree_of_mul_sq_eq ha₁ ha₂ h
  subst hb
  exact _root_.Nat.mul_right_cancel (_root_.Nat.pos_of_ne_zero (pow_ne_zero 2 hb₁)) h

end Nat

namespace ZMod

/-- If `n = p * k` is squarefree and `p` is prime, then `(k : ZMod p) ≠ 0`. -/
theorem natCast_ne_zero_of_squarefree_of_mul_eq {n p k : ℕ} (hp : p.Prime)
    (hsq : Squarefree n) (heq : n = p * k) : (k : _root_.ZMod p) ≠ 0 :=
  fun h0 ↦ PaperLib.Nat.not_dvd_of_squarefree_of_mul_eq hp hsq heq
    ((_root_.ZMod.natCast_eq_zero_iff k p).mp h0)

/-- If `|d| = p * |x|` with `|d|` squarefree and `p` prime, then `(x : ZMod p) ≠ 0`. -/
theorem intCast_ne_zero_of_squarefree_of_mul_eq {p : ℕ} {d x : ℤ} (hp : p.Prime)
    (hsq : Squarefree d.natAbs) (heq : d.natAbs = p * x.natAbs) : (x : _root_.ZMod p) ≠ 0 :=
  fun h0 ↦ PaperLib.Nat.not_dvd_of_squarefree_of_mul_eq hp hsq heq
    (_root_.Int.natCast_dvd.mp ((_root_.ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h0))

end ZMod

namespace Int

section SignedSquarefreeDecomposition

/-- For `d : ℤ`, `PaperLib.Int.squareRootPart d` returns the largest positive divisor `s : ℕ` of
`|d|` satisfying `s ^ 2 ∣ |d|` when `d ≠ 0`, and `0` when `d = 0`. -/
@[expose] def squareRootPart (d : ℤ) : ℕ :=
  (d.natAbs.divisors.filter fun s : ℕ ↦ s ^ 2 ∣ d.natAbs).sup id

/-- Definitional equality unfolding `PaperLib.Int.squareRootPart`. -/
lemma squareRootPart_def (d : ℤ) :
    squareRootPart d = (d.natAbs.divisors.filter fun s : ℕ ↦ s ^ 2 ∣ d.natAbs).sup id := rfl

/-- For `d : ℤ`, `PaperLib.Int.squarefreeCore d` returns the Euclidean quotient
`d / (squareRootPart d) ^ 2 ∈ ℤ`, equal to `0` at `d = 0` and to the unique signed squarefree core
of `d` when `d ≠ 0`. -/
@[expose] def squarefreeCore (d : ℤ) : ℤ := d / (squareRootPart d : ℤ) ^ 2

/-- Definitional equality unfolding `PaperLib.Int.squarefreeCore`. -/
lemma squarefreeCore_def (d : ℤ) : squarefreeCore d = d / (squareRootPart d : ℤ) ^ 2 := rfl

/-- A pair `(c, s) ∈ ℤ × ℕ` is a signed squarefree decomposition of `d : ℤ` if `0 < s`, `c` is
squarefree in `ℤ`, and `c * s ^ 2 = d`. -/
@[expose] def IsSquarefreeDecomp (d c : ℤ) (s : ℕ) : Prop :=
  0 < s ∧ Squarefree c ∧ c * (s : ℤ) ^ 2 = d

/-- Definitional equality unfolding `PaperLib.Int.IsSquarefreeDecomp`. -/
lemma isSquarefreeDecomp_def (d c : ℤ) (s : ℕ) :
    IsSquarefreeDecomp d c s = (0 < s ∧ Squarefree c ∧ c * (s : ℤ) ^ 2 = d) := rfl

/-- Unfolding characterization of `PaperLib.Int.IsSquarefreeDecomp d c s`. -/
lemma isSquarefreeDecomp_iff {d c : ℤ} {s : ℕ} :
    IsSquarefreeDecomp d c s ↔ 0 < s ∧ Squarefree c ∧ c * (s : ℤ) ^ 2 = d := Iff.rfl

/-- Characterization of `PaperLib.Int.IsSquarefreeDecomp d c s` via `Squarefree c.natAbs`. -/
lemma isSquarefreeDecomp_iff_squarefree_natAbs {d c : ℤ} {s : ℕ} :
    IsSquarefreeDecomp d c s ↔ 0 < s ∧ Squarefree c.natAbs ∧ c * (s : ℤ) ^ 2 = d := by
  rw [isSquarefreeDecomp_iff, _root_.Int.squarefree_natAbs]

/-- In any signed squarefree decomposition `(c, s)` of `d`, the root factor satisfies `0 < s`. -/
lemma IsSquarefreeDecomp.root_pos {d c : ℤ} {s : ℕ} (h : IsSquarefreeDecomp d c s) : 0 < s := h.1

/-- In any signed squarefree decomposition `(c, s)` of `d`, the root factor satisfies `s ≠ 0`. -/
lemma IsSquarefreeDecomp.root_ne_zero {d c : ℤ} {s : ℕ} (h : IsSquarefreeDecomp d c s) : s ≠ 0 :=
  h.1.ne'

/-- In any signed squarefree decomposition `(c, s)` of `d`, the core `c` is squarefree in `ℤ`. -/
lemma IsSquarefreeDecomp.squarefree_core {d c : ℤ} {s : ℕ}
    (h : IsSquarefreeDecomp d c s) : Squarefree c := h.2.1

/-- In any signed squarefree decomposition `(c, s)` of `d`, `c.natAbs` is squarefree in `ℕ`. -/
lemma IsSquarefreeDecomp.squarefree_natAbs {d c : ℤ} {s : ℕ}
    (h : IsSquarefreeDecomp d c s) : Squarefree c.natAbs :=
  _root_.Int.squarefree_natAbs.mpr h.2.1

/-- In any signed squarefree decomposition `(c, s)` of `d`, `c * s ^ 2 = d`. -/
lemma IsSquarefreeDecomp.mul_sq_eq {d c : ℤ} {s : ℕ}
    (h : IsSquarefreeDecomp d c s) : c * (s : ℤ) ^ 2 = d := h.2.2

/-- In any signed squarefree decomposition `(c, s)` of `d`, the core satisfies `c ≠ 0`. -/
lemma IsSquarefreeDecomp.core_ne_zero {d c : ℤ} {s : ℕ}
    (h : IsSquarefreeDecomp d c s) : c ≠ 0 := h.squarefree_core.ne_zero

/-- Any integer `d` admitting a signed squarefree decomposition `(c, s)` is nonzero. -/
lemma IsSquarefreeDecomp.ne_zero {d c : ℤ} {s : ℕ}
    (h : IsSquarefreeDecomp d c s) : d ≠ 0 := by
  rw [← h.mul_sq_eq]
  exact mul_ne_zero h.core_ne_zero (pow_ne_zero 2 (_root_.Nat.cast_ne_zero.mpr h.root_ne_zero))

/-- Negating `d` and `c` preserves `PaperLib.Int.IsSquarefreeDecomp`. -/
lemma IsSquarefreeDecomp.neg {d c : ℤ} {s : ℕ}
    (h : IsSquarefreeDecomp d c s) : IsSquarefreeDecomp (-d) (-c) s :=
  ⟨h.root_pos, h.squarefree_core.neg, by linear_combination -h.mul_sq_eq⟩

/-- `(-c, s)` is a signed squarefree decomposition of `-d` iff `(c, s)` is one of `d`. -/
lemma isSquarefreeDecomp_neg_iff {d c : ℤ} {s : ℕ} :
    IsSquarefreeDecomp (-d) (-c) s ↔ IsSquarefreeDecomp d c s :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsSquarefreeDecomp.neg⟩

-- Positive non-vacuity witness: `-28 = (-7) * 2 ^ 2` is a signed squarefree decomposition.
example : ∃ (d c : ℤ) (s : ℕ), IsSquarefreeDecomp d c s := by
  refine ⟨-28, -7, 2, _root_.Nat.zero_lt_two, ?_, by norm_num⟩
  exact _root_.Int.squarefree_natAbs.mp
    (_root_.Nat.prime_iff.mp (by decide : _root_.Nat.Prime 7)).squarefree

-- Negative sharpness witness: `(4, 4, 1)` is not a signed squarefree decomposition of `4`.
example : ∃ (d c : ℤ) (s : ℕ), ¬ IsSquarefreeDecomp d c s :=
  ⟨4, 4, 1, fun h ↦ absurd (_root_.Nat.isUnit_iff.mp (h.squarefree_natAbs 2 ⟨1, rfl⟩)) (by decide)⟩

/-- The square-root factor of `0 : ℤ` is `0`. -/
@[simp, grind =]
lemma squareRootPart_zero : squareRootPart (0 : ℤ) = 0 := by
  simp only [squareRootPart_def, _root_.Int.natAbs_zero, _root_.Nat.divisors_zero,
    Finset.filter_empty, Finset.sup_empty, _root_.Nat.bot_eq_zero]

/-- The signed squarefree core of `0 : ℤ` is `0`. -/
@[simp, grind =]
lemma squarefreeCore_zero : squarefreeCore (0 : ℤ) = 0 := by
  simp only [squarefreeCore_def, squareRootPart_zero, _root_.Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, _root_.Int.ediv_zero]

/-- Negation invariance of `PaperLib.Int.squareRootPart`:
`squareRootPart (-d) = squareRootPart d`. -/
@[simp, grind =]
lemma squareRootPart_neg (d : ℤ) : squareRootPart (-d) = squareRootPart d := by
  simp only [squareRootPart_def, _root_.Int.natAbs_neg]

/-- If `c : ℤ` is squarefree and `0 < s`, then `squareRootPart (c * s ^ 2) = s`. -/
theorem squareRootPart_mul_sq {c : ℤ} {s : ℕ} (hc : Squarefree c) (hs : 0 < s) :
    squareRootPart (c * (s : ℤ) ^ 2) = s := by
  have hc_abs : Squarefree c.natAbs := _root_.Int.squarefree_natAbs.mpr hc
  have habs : (c * (s : ℤ) ^ 2).natAbs = c.natAbs * s ^ 2 := by
    rw [_root_.Int.natAbs_mul, _root_.Int.natAbs_pow, _root_.Int.natAbs_natCast]
  have hne : c.natAbs * s ^ 2 ≠ 0 := mul_ne_zero hc_abs.ne_zero (pow_ne_zero 2 hs.ne')
  rw [squareRootPart_def, habs]
  apply le_antisymm
  · refine Finset.sup_le fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    exact _root_.Nat.le_of_dvd hs (PaperLib.Nat.dvd_of_sq_dvd_mul_sq_of_squarefree hc_abs hk.2)
  · refine Finset.le_sup (f := id) ?_
    rw [Finset.mem_filter, _root_.Nat.mem_divisors]
    exact ⟨⟨⟨c.natAbs * s, by ring⟩, hne⟩, ⟨c.natAbs, mul_comm _ _⟩⟩

/-- If `c : ℤ` is squarefree and `0 < s`, then `squarefreeCore (c * s ^ 2) = c`. -/
theorem squarefreeCore_mul_sq {c : ℤ} {s : ℕ} (hc : Squarefree c) (hs : 0 < s) :
    squarefreeCore (c * (s : ℤ) ^ 2) = c := by
  have hs2 : ((s : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (_root_.Nat.cast_ne_zero.mpr hs.ne')
  rw [squarefreeCore_def, squareRootPart_mul_sq hc hs]
  exact _root_.Int.mul_ediv_cancel c hs2

/-- The square-root factor of `1 : ℤ` is `1`. -/
@[simp, grind =]
lemma squareRootPart_one : squareRootPart (1 : ℤ) = 1 := by
  simpa only [_root_.Nat.cast_one, one_pow, mul_one] using
    squareRootPart_mul_sq (c := 1) (s := 1) squarefree_one _root_.Nat.zero_lt_one

/-- The signed squarefree core of `1 : ℤ` is `1`. -/
@[simp, grind =]
lemma squarefreeCore_one : squarefreeCore (1 : ℤ) = 1 := by
  simpa only [_root_.Nat.cast_one, one_pow, mul_one] using
    squarefreeCore_mul_sq (c := 1) (s := 1) squarefree_one _root_.Nat.zero_lt_one

/-- In any signed squarefree decomposition `(c, s)` of `d`, `s = squareRootPart d`. -/
theorem IsSquarefreeDecomp.root_eq_squareRootPart {d c : ℤ} {s : ℕ}
    (h : IsSquarefreeDecomp d c s) : s = squareRootPart d := by
  rw [← h.mul_sq_eq, squareRootPart_mul_sq h.squarefree_core h.root_pos]

/-- In any signed squarefree decomposition `(c, s)` of `d`, `c = squarefreeCore d`. -/
theorem IsSquarefreeDecomp.core_eq_squarefreeCore {d c : ℤ} {s : ℕ}
    (h : IsSquarefreeDecomp d c s) : c = squarefreeCore d := by
  rw [← h.mul_sq_eq, squarefreeCore_mul_sq h.squarefree_core h.root_pos]

/-- Any two signed squarefree decompositions of the same integer `d` have equal root factors. -/
theorem IsSquarefreeDecomp.root_eq {d c₁ c₂ : ℤ} {s₁ s₂ : ℕ}
    (h₁ : IsSquarefreeDecomp d c₁ s₁) (h₂ : IsSquarefreeDecomp d c₂ s₂) : s₁ = s₂ :=
  h₁.root_eq_squareRootPart.trans h₂.root_eq_squareRootPart.symm

/-- Any two signed squarefree decompositions of the same integer `d` have equal cores. -/
theorem IsSquarefreeDecomp.core_eq {d c₁ c₂ : ℤ} {s₁ s₂ : ℕ}
    (h₁ : IsSquarefreeDecomp d c₁ s₁) (h₂ : IsSquarefreeDecomp d c₂ s₂) : c₁ = c₂ :=
  h₁.core_eq_squarefreeCore.trans h₂.core_eq_squarefreeCore.symm

/-- For every nonzero integer `d ≠ 0`, `(squarefreeCore d, squareRootPart d)` is a signed
squarefree decomposition of `d`. -/
theorem isSquarefreeDecomp_squarefreeCore {d : ℤ} (hd : d ≠ 0) :
    IsSquarefreeDecomp d (squarefreeCore d) (squareRootPart d) := by
  obtain ⟨b, hb0, hd_eq⟩ := _root_.Rat.exists_intCast_eq_squarefreePart_mul_sq d
  have hc_sq : Squarefree (_root_.Rat.squarefreePart (d : ℚ)) :=
    _root_.Rat.squarefree_squarefreePart (_root_.Int.cast_ne_zero.mpr hd)
  have hb_pos : 0 < b.natAbs := _root_.Int.natAbs_pos.mpr hb0
  have heval : _root_.Rat.squarefreePart (d : ℚ) * (b.natAbs : ℤ) ^ 2 = d := by
    rw [_root_.Int.natAbs_sq, ← hd_eq]
  have hdec : IsSquarefreeDecomp d (_root_.Rat.squarefreePart (d : ℚ)) b.natAbs :=
    ⟨hb_pos, hc_sq, heval⟩
  rwa [← hdec.core_eq_squarefreeCore, ← hdec.root_eq_squareRootPart]

/-- For every integer `d : ℤ`, `squarefreeCore d * (squareRootPart d) ^ 2 = d`. -/
@[simp, grind =]
theorem squarefreeCore_mul_squareRootPart_sq (d : ℤ) :
    squarefreeCore d * (squareRootPart d : ℤ) ^ 2 = d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [squarefreeCore_zero, squareRootPart_zero, _root_.Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  · exact (isSquarefreeDecomp_squarefreeCore hd).mul_sq_eq

/-- For every nonzero integer `d ≠ 0`, `0 < squareRootPart d`. -/
lemma squareRootPart_pos {d : ℤ} (hd : d ≠ 0) : 0 < squareRootPart d :=
  (isSquarefreeDecomp_squarefreeCore hd).root_pos

/-- For every nonzero integer `d ≠ 0`, `squarefreeCore d` is squarefree in `ℤ`. -/
lemma squarefree_squarefreeCore {d : ℤ} (hd : d ≠ 0) : Squarefree (squarefreeCore d) :=
  (isSquarefreeDecomp_squarefreeCore hd).squarefree_core

/-- For every nonzero integer `d ≠ 0`, `(squarefreeCore d).natAbs` is squarefree in `ℕ`. -/
lemma squarefree_natAbs_squarefreeCore {d : ℤ} (hd : d ≠ 0) :
    Squarefree (squarefreeCore d).natAbs :=
  (isSquarefreeDecomp_squarefreeCore hd).squarefree_natAbs

/-- `squareRootPart d = 0` holds if and only if `d = 0`. -/
@[simp, grind =]
lemma squareRootPart_eq_zero_iff {d : ℤ} : squareRootPart d = 0 ↔ d = 0 :=
  ⟨fun h ↦ by by_contra hd; exact (squareRootPart_pos hd).ne' h, fun h ↦ h ▸ squareRootPart_zero⟩

/-- `squarefreeCore d = 0` holds if and only if `d = 0`. -/
@[simp, grind =]
lemma squarefreeCore_eq_zero_iff {d : ℤ} : squarefreeCore d = 0 ↔ d = 0 :=
  ⟨fun h ↦ by by_contra hd; exact (squarefree_squarefreeCore hd).ne_zero h,
    fun h ↦ h ▸ squarefreeCore_zero⟩

/-- Oddness of `PaperLib.Int.squarefreeCore`: `squarefreeCore (-d) = -squarefreeCore d`. -/
@[simp, grind =]
lemma squarefreeCore_neg (d : ℤ) : squarefreeCore (-d) = -squarefreeCore d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [neg_zero, squarefreeCore_zero]
  · exact ((isSquarefreeDecomp_squarefreeCore hd).neg).core_eq_squarefreeCore.symm

/-- Strict positivity equivalence `0 < squarefreeCore d ↔ 0 < d`. -/
@[simp, grind =]
lemma squarefreeCore_pos_iff {d : ℤ} : 0 < squarefreeCore d ↔ 0 < d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [squarefreeCore_zero, lt_self_iff_false]
  · have hs2 : (0 : ℤ) < (squareRootPart d : ℤ) ^ 2 :=
      pow_pos (_root_.Nat.cast_pos.mpr (squareRootPart_pos hd)) 2
    conv_rhs => rw [← squarefreeCore_mul_squareRootPart_sq d]
    exact (mul_pos_iff_of_pos_right hs2).symm

/-- Nonnegativity equivalence `0 ≤ squarefreeCore d ↔ 0 ≤ d`. -/
@[simp, grind =]
lemma squarefreeCore_nonneg_iff {d : ℤ} : 0 ≤ squarefreeCore d ↔ 0 ≤ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [squarefreeCore_zero, le_refl]
  · have hs2 : (0 : ℤ) < (squareRootPart d : ℤ) ^ 2 :=
      pow_pos (_root_.Nat.cast_pos.mpr (squareRootPart_pos hd)) 2
    conv_rhs => rw [← squarefreeCore_mul_squareRootPart_sq d]
    exact (mul_nonneg_iff_of_pos_right hs2).symm

/-- Scaling `d : ℤ` by `t ^ 2` (`t : ℕ`) multiplies `PaperLib.Int.squareRootPart` by `t`. -/
lemma squareRootPart_mul_sq_nat (d : ℤ) (t : ℕ) :
    squareRootPart (d * (t : ℤ) ^ 2) = squareRootPart d * t := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [zero_mul, squareRootPart_zero]
  · rcases eq_or_ne t 0 with rfl | ht
    · simp only [_root_.Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, squareRootPart_zero]
    · have heq : d * (t : ℤ) ^ 2 = squarefreeCore d * ((squareRootPart d * t : ℕ) : ℤ) ^ 2 := by
        push_cast; linear_combination (t : ℤ) ^ 2 * (squarefreeCore_mul_squareRootPart_sq d).symm
      rw [heq]
      exact squareRootPart_mul_sq (squarefree_squarefreeCore hd)
        (_root_.Nat.mul_pos (squareRootPart_pos hd) (_root_.Nat.pos_of_ne_zero ht))

/-- Scaling `d : ℤ` by `t ^ 2` for `t ≠ 0` preserves `PaperLib.Int.squarefreeCore`. -/
lemma squarefreeCore_mul_sq_of_ne_zero (d : ℤ) {t : ℕ} (ht : t ≠ 0) :
    squarefreeCore (d * (t : ℤ) ^ 2) = squarefreeCore d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [zero_mul, squarefreeCore_zero]
  · have heq : d * (t : ℤ) ^ 2 = squarefreeCore d * ((squareRootPart d * t : ℕ) : ℤ) ^ 2 := by
      push_cast; linear_combination (t : ℤ) ^ 2 * (squarefreeCore_mul_squareRootPart_sq d).symm
    rw [heq]
    exact squarefreeCore_mul_sq (squarefree_squarefreeCore hd)
      (_root_.Nat.mul_pos (squareRootPart_pos hd) (_root_.Nat.pos_of_ne_zero ht))

/-- Every squarefree integer `d : ℤ` has `squareRootPart d = 1`. -/
lemma squareRootPart_of_squarefree {d : ℤ} (hd : Squarefree d) : squareRootPart d = 1 := by
  simpa only [_root_.Nat.cast_one, one_pow, mul_one] using
    squareRootPart_mul_sq (c := d) (s := 1) hd _root_.Nat.zero_lt_one

/-- Every squarefree integer `d : ℤ` has `squarefreeCore d = d`. -/
lemma squarefreeCore_of_squarefree {d : ℤ} (hd : Squarefree d) : squarefreeCore d = d := by
  simpa only [_root_.Nat.cast_one, one_pow, mul_one] using
    squarefreeCore_mul_sq (c := d) (s := 1) hd _root_.Nat.zero_lt_one

/-- A nonzero integer `d` has `squareRootPart d = 1` if and only if `d` is squarefree. -/
theorem squareRootPart_eq_one_iff {d : ℤ} (hd : d ≠ 0) :
    squareRootPart d = 1 ↔ Squarefree d := by
  refine ⟨fun h ↦ ?_, squareRootPart_of_squarefree⟩
  have heq := squarefreeCore_mul_squareRootPart_sq d
  rw [h, _root_.Nat.cast_one, one_pow, mul_one] at heq
  exact heq ▸ squarefree_squarefreeCore hd

/-- A nonzero integer `d` has `squarefreeCore d = d` if and only if `d` is squarefree. -/
theorem squarefreeCore_eq_self_iff {d : ℤ} (hd : d ≠ 0) :
    squarefreeCore d = d ↔ Squarefree d :=
  ⟨fun h ↦ h ▸ squarefree_squarefreeCore hd, squarefreeCore_of_squarefree⟩

/-- For `d ≠ 0`, `IsSquarefreeDecomp d c s` holds iff `c = squarefreeCore d` and
`s = squareRootPart d`. -/
theorem isSquarefreeDecomp_iff_eq_squarefreeCore {d c : ℤ} {s : ℕ} (hd : d ≠ 0) :
    IsSquarefreeDecomp d c s ↔ c = squarefreeCore d ∧ s = squareRootPart d :=
  ⟨fun h ↦ ⟨h.core_eq_squarefreeCore, h.root_eq_squareRootPart⟩,
    by rintro ⟨rfl, rfl⟩; exact isSquarefreeDecomp_squarefreeCore hd⟩

/-- `(squarefreeCore d, squareRootPart d)` decomposes `d` into a signed squarefree pair iff
`d ≠ 0`. -/
theorem isSquarefreeDecomp_squarefreeCore_iff {d : ℤ} :
    IsSquarefreeDecomp d (squarefreeCore d) (squareRootPart d) ↔ d ≠ 0 :=
  ⟨IsSquarefreeDecomp.ne_zero, isSquarefreeDecomp_squarefreeCore⟩

/-- An integer `d : ℤ` admits a signed squarefree decomposition if and only if `d ≠ 0`. -/
theorem exists_isSquarefreeDecomp_iff {d : ℤ} :
    (∃ (c : ℤ) (s : ℕ), IsSquarefreeDecomp d c s) ↔ d ≠ 0 :=
  ⟨fun ⟨_, _, h⟩ ↦ h.ne_zero,
    fun hd ↦ ⟨squarefreeCore d, squareRootPart d, isSquarefreeDecomp_squarefreeCore hd⟩⟩

/-- Every nonzero integer `d : ℤ` admits a unique signed squarefree decomposition in `ℤ × ℕ`. -/
theorem existsUnique_isSquarefreeDecomp {d : ℤ} (hd : d ≠ 0) :
    ∃! p : ℤ × ℕ, IsSquarefreeDecomp d p.1 p.2 :=
  ⟨(squarefreeCore d, squareRootPart d), isSquarefreeDecomp_squarefreeCore hd,
    fun ⟨_, _⟩ h ↦ Prod.ext h.core_eq_squarefreeCore h.root_eq_squareRootPart⟩

/-- In any signed squarefree decomposition `(c, s)` of `d`, `s ∣ d.natAbs`. -/
lemma IsSquarefreeDecomp.root_dvd_natAbs {d c : ℤ} {s : ℕ}
    (h : IsSquarefreeDecomp d c s) : s ∣ d.natAbs := by
  refine ⟨c.natAbs * s, ?_⟩
  rw [← h.mul_sq_eq, _root_.Int.natAbs_mul, _root_.Int.natAbs_pow, _root_.Int.natAbs_natCast]
  ring

/-- For every integer `d : ℤ`, `squareRootPart d ∣ d.natAbs`. -/
lemma squareRootPart_dvd_natAbs (d : ℤ) : squareRootPart d ∣ d.natAbs := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [squareRootPart_zero, _root_.Int.natAbs_zero, dvd_refl]
  · exact (isSquarefreeDecomp_squarefreeCore hd).root_dvd_natAbs

/-- For every integer `d : ℤ`, `squarefreeCore d ∣ d`. -/
lemma squarefreeCore_dvd (d : ℤ) : squarefreeCore d ∣ d :=
  ⟨(squareRootPart d : ℤ) ^ 2, (squarefreeCore_mul_squareRootPart_sq d).symm⟩

/-- In any signed squarefree decomposition `(c, s)` of `d`, coprimality of `d.natAbs` with `k`
implies coprimality of `s` with `k`. -/
lemma IsSquarefreeDecomp.coprime_root_of_coprime {d c : ℤ} {s k : ℕ}
    (h : IsSquarefreeDecomp d c s) (hcop : _root_.Nat.Coprime d.natAbs k) :
    _root_.Nat.Coprime s k :=
  hcop.coprime_dvd_left h.root_dvd_natAbs

/-- If `d.natAbs` is coprime to `k`, then `squareRootPart d` is coprime to `k`. -/
lemma coprime_squareRootPart_of_coprime {d : ℤ} {k : ℕ}
    (hcop : _root_.Nat.Coprime d.natAbs k) : _root_.Nat.Coprime (squareRootPart d) k :=
  hcop.coprime_dvd_left (squareRootPart_dvd_natAbs d)

/-- In any signed squarefree decomposition `(c, s)` of `d`, if `s ^ 2 ≡ 1 [ZMOD m]`, then
`c ≡ d [ZMOD m]`. -/
theorem IsSquarefreeDecomp.core_modEq_of_sq_modEq_one {d c : ℤ} {s : ℕ} {m : ℤ}
    (h : IsSquarefreeDecomp d c s) (hs : (s : ℤ) ^ 2 ≡ 1 [ZMOD m]) : c ≡ d [ZMOD m] := by
  have h1 : c * 1 ≡ c * (s : ℤ) ^ 2 [ZMOD m] := hs.symm.mul_left c
  rwa [mul_one, h.mul_sq_eq] at h1

/-- If `(squareRootPart d) ^ 2 ≡ 1 [ZMOD m]`, then `squarefreeCore d ≡ d [ZMOD m]`. -/
theorem squarefreeCore_modEq_of_sq_modEq_one {d m : ℤ}
    (hs : (squareRootPart d : ℤ) ^ 2 ≡ 1 [ZMOD m]) : squarefreeCore d ≡ d [ZMOD m] := by
  have h1 : squarefreeCore d * 1 ≡ squarefreeCore d * (squareRootPart d : ℤ) ^ 2 [ZMOD m] :=
    hs.symm.mul_left (squarefreeCore d)
  rwa [mul_one, squarefreeCore_mul_squareRootPart_sq d] at h1

/-- If `d` is odd (`Nat.Coprime d.natAbs 2`), then `squarefreeCore d ≡ d [ZMOD 8]`. -/
theorem squarefreeCore_modEq_eight_of_coprime {d : ℤ} (hcop : _root_.Nat.Coprime d.natAbs 2) :
    squarefreeCore d ≡ d [ZMOD 8] := by
  have hs : _root_.Nat.Coprime (squareRootPart d) 2 := coprime_squareRootPart_of_coprime hcop
  have h2 : squareRootPart d % 2 ≠ 0 := fun h ↦ by
    have hdvd : 2 ∣ _root_.Nat.gcd (squareRootPart d) 2 :=
      _root_.Nat.dvd_gcd (_root_.Nat.dvd_of_mod_eq_zero h) dvd_rfl
    rw [hs.gcd_eq_one] at hdvd
    exact absurd hdvd (by decide)
  apply squarefreeCore_modEq_of_sq_modEq_one
  rw [_root_.Int.ModEq, sq, _root_.Int.mul_emod]
  have h8 : (squareRootPart d : ℤ) % 8 = 1 ∨ (squareRootPart d : ℤ) % 8 = 3 ∨
      (squareRootPart d : ℤ) % 8 = 5 ∨ (squareRootPart d : ℤ) % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> rw [h] <;> decide

/-- If `d` is coprime to `6` (`Nat.Coprime d.natAbs 6`), then
`squarefreeCore d ≡ d [ZMOD 24]`. -/
theorem squarefreeCore_modEq_twentyFour_of_coprime {d : ℤ} (hcop : _root_.Nat.Coprime d.natAbs 6) :
    squarefreeCore d ≡ d [ZMOD 24] := by
  have hs : _root_.Nat.Coprime (squareRootPart d) 6 := coprime_squareRootPart_of_coprime hcop
  have h2 : squareRootPart d % 2 ≠ 0 := fun h ↦ by
    have hdvd : 2 ∣ _root_.Nat.gcd (squareRootPart d) 6 :=
      _root_.Nat.dvd_gcd (_root_.Nat.dvd_of_mod_eq_zero h) ⟨3, rfl⟩
    rw [hs.gcd_eq_one] at hdvd
    exact absurd hdvd (by decide)
  have h3 : squareRootPart d % 3 ≠ 0 := fun h ↦ by
    have hdvd : 3 ∣ _root_.Nat.gcd (squareRootPart d) 6 :=
      _root_.Nat.dvd_gcd (_root_.Nat.dvd_of_mod_eq_zero h) ⟨2, rfl⟩
    rw [hs.gcd_eq_one] at hdvd
    exact absurd hdvd (by decide)
  apply squarefreeCore_modEq_of_sq_modEq_one
  rw [_root_.Int.ModEq, sq, _root_.Int.mul_emod]
  have h24 : (squareRootPart d : ℤ) % 24 = 1 ∨ (squareRootPart d : ℤ) % 24 = 5 ∨
      (squareRootPart d : ℤ) % 24 = 7 ∨ (squareRootPart d : ℤ) % 24 = 11 ∨
      (squareRootPart d : ℤ) % 24 = 13 ∨ (squareRootPart d : ℤ) % 24 = 17 ∨
      (squareRootPart d : ℤ) % 24 = 19 ∨ (squareRootPart d : ℤ) % 24 = 23 := by omega
  rcases h24 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- If `d` is coprime to `6` and `m ∣ 24`, then `squarefreeCore d ≡ d [ZMOD m]`. -/
theorem squarefreeCore_modEq_of_dvd_twentyFour {d m : ℤ} (hm : m ∣ 24)
    (hcop : _root_.Nat.Coprime d.natAbs 6) : squarefreeCore d ≡ d [ZMOD m] :=
  (squarefreeCore_modEq_twentyFour_of_coprime hcop).of_dvd hm

/-- If `d` is coprime to `6`, then `squarefreeCore d ≡ d [ZMOD 12]`. -/
theorem squarefreeCore_modEq_twelve_of_coprime {d : ℤ} (hcop : _root_.Nat.Coprime d.natAbs 6) :
    squarefreeCore d ≡ d [ZMOD 12] :=
  squarefreeCore_modEq_of_dvd_twentyFour ⟨2, rfl⟩ hcop

/-- Every integer `d` coprime to `6` admits a signed squarefree decomposition `(c, s)` with
`c ≡ d [ZMOD 24]`. -/
theorem exists_isSquarefreeDecomp_modEq_twentyFour_of_coprime {d : ℤ}
    (hcop : _root_.Nat.Coprime d.natAbs 6) :
    ∃ (c : ℤ) (s : ℕ), IsSquarefreeDecomp d c s ∧ c ≡ d [ZMOD 24] := by
  have hd : d ≠ 0 := by
    rintro rfl
    have h6 : _root_.Nat.gcd 0 6 = 1 := hcop.gcd_eq_one
    exact absurd h6 (by decide)
  exact ⟨squarefreeCore d, squareRootPart d, isSquarefreeDecomp_squarefreeCore hd,
    squarefreeCore_modEq_twentyFour_of_coprime hcop⟩

end SignedSquarefreeDecomposition

end Int

namespace Rat

/-- Bridge between `Rat.squarefreePart` and `PaperLib.Int.squarefreeCore`: the rational squarefree
part of any cast integer `(d : ℚ)` equals its computable signed squarefree core
`PaperLib.Int.squarefreeCore d`. -/
theorem squarefreePart_intCast (d : ℤ) :
    (d : ℚ).squarefreePart = PaperLib.Int.squarefreeCore d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [_root_.Int.cast_zero, _root_.Rat.squarefreePart_zero,
      PaperLib.Int.squarefreeCore_zero]
  · refine (_root_.Rat.squarefreePart_eq_iff (PaperLib.Int.squarefree_squarefreeCore hd)).mpr
      ⟨(PaperLib.Int.squareRootPart d : ℚ),
        _root_.Nat.cast_ne_zero.mpr (PaperLib.Int.squareRootPart_pos hd).ne', ?_⟩
    exact_mod_cast (PaperLib.Int.squarefreeCore_mul_squareRootPart_sq d).symm

end Rat

end PaperLib
