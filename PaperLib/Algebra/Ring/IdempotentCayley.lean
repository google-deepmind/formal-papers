/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
public import Mathlib.Algebra.Ring.BooleanRing
public import TauCeti.Algebra.Ring.CayleyChart
public import TauCeti.Algebra.Ring.Idempotent.Units

import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# Central Idempotents, Jacobson--Cline Inverses, and Algebraic Cayley Charts

This module develops Boolean symmetric differences and Peirce arithmetic for central idempotents,
componentwise unit involutions, Jacobson's explicit inverse formula and Cline's quasiregular shift,
smooth numeral invertibility, Hadamard sum-difference automorphisms, and rational normal forms,
functoriality, and star compatibility for the algebraic Cayley chart. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RingEquiv.centralIdempotentsBoolRingEquiv`: Boolean-ring isomorphism
  `AsBoolRing (TauCeti.centralIdempotents R) ≃+* AsBoolRing (TauCeti.centralIdempotents S)` induced
  by a ring isomorphism `f : R ≃+* S`.
* `PaperLib.Units.oneSubMulSwap`: two-sided unit `1 - b * a` with explicit inverse
  `1 + b * ↑u⁻¹ * a` whenever `(u : R) = 1 - a * b`.
* `PaperLib.Prod.sumSubLinearEquiv`: Hadamard sum-difference `R`-linear automorphism
  `(x, y) ↦ (x + y, x - y)` on `M × M` when `2` is invertible in `R`.

## Main results

* `PaperLib.Ring.coe_centralIdempotents_symmDiff`,
  `PaperLib.Ring.exists_nontrivial_centralIdempotent_prod_zmod_two`: symmetric difference coercion
  and nontriviality witness for `TauCeti.centralIdempotents`.
* `PaperLib.Ring.pow_add_one_sub_mul_of_mem_centralIdempotents`,
  `PaperLib.Ring.isUnit_mul_add_one_sub_mul_iff`, `PaperLib.Ring.isUnit_mul_add_one_sub_mul`:
  noncommutative Peirce positive powers and corner unit characterizations.
* `PaperLib.IsIdempotentElem.symmDiff`, `PaperLib.IsIdempotentElem.unitsInvPart_trans`,
  `PaperLib.IsIdempotentElem.unitsInvPart_comp`,
  `PaperLib.IsIdempotentElem.unitsInvPart_eq_self_iff`,
  `PaperLib.IsIdempotentElem.exists_unitsInvPart_zmod_fifteen`: commutative idempotent symmetric
  difference, composition law, fixed-point criterion, and `(ZMod 15)ˣ` witness.
* `PaperLib.Ring.inverse_one_sub_mul_swap`,
  `PaperLib.Ring.inverse_one_sub_mul_swap_int_counterexample`,
  `PaperLib.Ring.circle_inv_mul_swap_left`, `PaperLib.Ring.circle_inv_mul_swap_right`,
  `PaperLib.Ring.isQuasiregular_mul_comm`, `PaperLib.Nat.isUnit_cast_iff_forall_primeFactors`,
  `PaperLib.Prod.sumSubLinearEquiv_sq`: Jacobson's `Ring.inverse` formula and `ℤ`
  counterexample, Cline's quasiregular shift, smooth numeral invertibility, and square of the
  Hadamard transform.
* `PaperLib.Ring.cayleyParam_eq_mul_inverse_one_sub_mul`,
  `PaperLib.Ring.map_cayleyParam`, `PaperLib.Ring.units_conj_cayleyParam`,
  `PaperLib.Ring.units_conj_cayleyCoord`, `PaperLib.Ring.star_cayleyParam_eq_neg_iff`,
  `PaperLib.Ring.exists_star_cayleyParam_skew_matrix_rat`,
  `PaperLib.Ring.exists_star_cayleyParam_not_skew_matrix_rat`: left-inverse rational normal form,
  ring-homomorphism naturality, inner-conjugation equivariance, and star compatibility of
  `TauCeti.cayleyParam` and `TauCeti.cayleyCoord` with `Matrix (Fin 4) (Fin 4) ℚ` witnesses.

## References

* N. Jacobson, *Structure of Rings*, American Mathematical Society Colloquium Publications **37**,
  American Mathematical Society, Providence, RI, 1956, doi:10.1090/coll/037.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer,
  New York, 1999, doi:10.1007/978-1-4612-0525-8.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics
  **131**, Springer, New York, 2001, doi:10.1007/978-1-4419-8616-0.
* G. Shi, J. Chen, T. Li, and M. Zhou, *Jacobson's lemma and Cline's formula for generalized
  inverses in a ring with involution*, Communications in Algebra **48** (2020), no. 9,
  3948--3961, doi:10.1080/00927872.2020.1752226.
* Huanyin Chen, Marjan Sheibani, *Generalized Cline's formula and Jacobson's lemma in a ring*,
  arXiv:2110.00922 (2021) (source licensed under CC BY 4.0).

## Tags

central idempotent, Boolean ring, Peirce decomposition, Jacobson lemma, Cline formula,
quasiregular, Cayley chart, star ring
-/

public section

namespace PaperLib

/-! ### Boolean symmetric difference of central idempotents and noncommutative Peirce arithmetic -/

namespace Ring

open TauCeti

section CentralIdempotentsBooleanAlgebra

variable {R : Type*} [Ring R]

/-- For central idempotents `e, f` in a ring, the relative complement `e * (1 - f)` is a central
idempotent. -/
theorem mul_one_sub_mem_centralIdempotents {e f : R}
    (he : e ∈ centralIdempotents R) (hf : f ∈ centralIdempotents R) :
    e * (1 - f) ∈ centralIdempotents R :=
  mul_mem_centralIdempotents he (one_sub_mem_centralIdempotents hf)

/-- Heyting implication `e ⇨ f` on `TauCeti.centralIdempotents R` coerces to
`1 - (e : R) * (1 - f)`. -/
@[simp, grind =] theorem coe_centralIdempotents_himp (e f : centralIdempotents R) :
    ((e ⇨ f : centralIdempotents R) : R) = 1 - (e : R) * (1 - f) := rfl

/-- Symmetric difference `e ∆ f` on central idempotents coerces to `(e : R) + f - 2 * (e * f)`. -/
@[simp, grind =]
theorem coe_centralIdempotents_symmDiff (e f : centralIdempotents R) :
    ((symmDiff e f : centralIdempotents R) : R) = (e : R) + f - 2 * (e * f) := by
  rw [symmDiff_def, coe_centralIdempotents_sup, coe_centralIdempotents_sdiff,
    coe_centralIdempotents_sdiff]
  have hef := mul_comm_of_mem_centralIdempotents e.property f
  have horth : ((e : R) * (1 - f)) * ((f : R) * (1 - e)) = 0 := by
    calc ((e : R) * (1 - f)) * ((f : R) * (1 - e))
        = (e : R) * ((1 - f) * f) * (1 - e) := by noncomm_ring
      _ = 0 := by
          rw [(isIdempotentElem_of_mem_centralIdempotents f.property).one_sub_mul_self, mul_zero,
              zero_mul]
  rw [horth, sub_zero]
  calc (e : R) * (1 - f) + f * (1 - e)
      = (e : R) - e * f + f - f * e := by noncomm_ring
    _ = (e : R) + f - 2 * (e * f) := by rw [← hef]; noncomm_ring

/-- Over `ZMod 2 × ZMod 2`, `TauCeti.centralIdempotents (ZMod 2 × ZMod 2)` contains `(1, 0)`
strictly between `⊥` and `⊤`. -/
theorem exists_nontrivial_centralIdempotent_prod_zmod_two :
    ∃ e : centralIdempotents (ZMod 2 × ZMod 2), ⊥ < e ∧ e < ⊤ := by
  have he : ((1 : ZMod 2), (0 : ZMod 2)) ∈ centralIdempotents (ZMod 2 × ZMod 2) :=
    mem_centralIdempotents.mpr
      ⟨by ext <;> simp, Subring.mem_center_iff.mpr fun x ↦ by ext <;> simp [mul_comm]⟩
  refine ⟨⟨(1, 0), he⟩, lt_of_le_not_ge bot_le ?_, lt_of_le_not_ge le_top ?_⟩
  · intro h; simpa using congrArg Prod.fst (centralIdempotents_le_iff ⟨(1, 0), he⟩ ⊥ |>.mp h)
  · intro h; simpa using congrArg Prod.snd (centralIdempotents_le_iff ⊤ ⟨(1, 0), he⟩ |>.mp h)

end CentralIdempotentsBooleanAlgebra

section PeirceArithmetic

variable {R : Type*} [Ring R]

/-- **Componentwise positive powers along a central idempotent**: for `e ∈ centralIdempotents R`
and `n ≠ 0`, `(e * x + (1 - e) * y) ^ n = e * x ^ n + (1 - e) * y ^ n`. -/
theorem pow_add_one_sub_mul_of_mem_centralIdempotents {e : R} (he : e ∈ centralIdempotents R)
    (x y : R) {n : ℕ} (hn : n ≠ 0) :
    (e * x + (1 - e) * y) ^ n = e * x ^ n + (1 - e) * y ^ n := by
  induction n with
  | zero => exact (hn rfl).elim
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [pow_succ, ih hk,
        (isIdempotentElem_of_mem_centralIdempotents he).mul_add_one_sub_mul
          (mul_comm_of_mem_centralIdempotents he _) (mul_comm_of_mem_centralIdempotents he _),
        ← pow_succ, ← pow_succ]

/-- At exponent `n = 0`, `e * 1 + (1 - e) * 1 = 1`. -/
theorem mul_one_add_one_sub_mul_one (e : R) : e * 1 + (1 - e) * 1 = 1 := by simp

private lemma mul_eq_of_peirce_eq_one {e a b : R} (he : e ∈ centralIdempotents R)
    (h : e * a + (1 - e) * b = 1) : e * a = e ∧ (1 - e) * b = 1 - e := by
  have he1 := isIdempotentElem_of_mem_centralIdempotents he
  refine ⟨?_, ?_⟩
  · calc e * a = e * (e * a) + e * ((1 - e) * b) := by
          rw [← mul_assoc, ← mul_assoc, he1.eq, he1.mul_one_sub_self, zero_mul, add_zero]
      _ = e := by rw [← mul_add, h, mul_one]
  · calc (1 - e) * b = (1 - e) * (e * a) + (1 - e) * ((1 - e) * b) := by
          rw [← mul_assoc, ← mul_assoc, he1.one_sub_mul_self, he1.one_sub.eq, zero_mul, zero_add]
      _ = 1 - e := by rw [← mul_add, h, mul_one]

/-- **Peirce unit characterization**: for `e ∈ centralIdempotents R`, `e * x + (1 - e) * y` is a
unit of `R` if and only if `e * x` is invertible in `e R` and `(1 - e) * y` is invertible in
`(1 - e) R`. -/
theorem isUnit_mul_add_one_sub_mul_iff {e : R} (he : e ∈ centralIdempotents R) (x y : R) :
    IsUnit (e * x + (1 - e) * y) ↔
      (∃ u, e * x * u = e ∧ e * u * x = e) ∧
      (∃ v, (1 - e) * y * v = 1 - e ∧ (1 - e) * v * y = 1 - e) := by
  have hmul (a b a' b' : R) := (isIdempotentElem_of_mem_centralIdempotents he).mul_add_one_sub_mul
    (mul_comm_of_mem_centralIdempotents he a) (mul_comm_of_mem_centralIdempotents he b) a' b'
  constructor
  · rintro ⟨w, hw⟩
    have hwd : (↑w⁻¹ : R) = e * ↑w⁻¹ + (1 - e) * ↑w⁻¹ := by noncomm_ring
    have hw1 : e * (x * ↑w⁻¹) + (1 - e) * (y * ↑w⁻¹) = 1 := by
      rw [← hmul, ← hwd, ← hw, Units.mul_inv]
    have hw2 : e * (↑w⁻¹ * x) + (1 - e) * (↑w⁻¹ * y) = 1 := by
      rw [← hmul, ← hwd, ← hw, Units.inv_mul]
    obtain ⟨h1a, h1b⟩ := mul_eq_of_peirce_eq_one he hw1
    obtain ⟨h2a, h2b⟩ := mul_eq_of_peirce_eq_one he hw2
    exact ⟨⟨↑w⁻¹, by rwa [← mul_assoc] at h1a, by rwa [← mul_assoc] at h2a⟩,
      ⟨↑w⁻¹, by rwa [← mul_assoc] at h1b, by rwa [← mul_assoc] at h2b⟩⟩
  · rintro ⟨⟨u, hxu, hux⟩, ⟨v, hyv, hvy⟩⟩
    refine ⟨⟨e * x + (1 - e) * y, e * u + (1 - e) * v, ?_, ?_⟩, rfl⟩
    · rw [hmul, ← mul_assoc, hxu, ← mul_assoc, hyv, add_sub_cancel]
    · rw [hmul, ← mul_assoc, hux, ← mul_assoc, hvy, add_sub_cancel]

/-- **Peirce unit gluing**: if `e` is a central idempotent of `R` and `x, y` are units of `R`, then
`e * x + (1 - e) * y` is a unit of `R`. -/
theorem isUnit_mul_add_one_sub_mul {e x y : R} (he : e ∈ centralIdempotents R)
    (hx : IsUnit x) (hy : IsUnit y) : IsUnit (e * x + (1 - e) * y) := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  refine (isUnit_mul_add_one_sub_mul_iff he u v).mpr ⟨⟨↑u⁻¹, ?_, ?_⟩, ⟨↑v⁻¹, ?_, ?_⟩⟩ <;>
    simp [mul_assoc]

end PeirceArithmetic

end Ring

namespace RingEquiv

open TauCeti

section CentralIdempotentsIso

variable {R S : Type*} [Ring R] [Ring S]

/-- Definitional relation between `centralIdempotentsOrderIso` and `centralIdempotentsCongr`. -/
theorem toEquiv_centralIdempotentsOrderIso (f : R ≃+* S) :
    (f.centralIdempotentsOrderIso : centralIdempotents R ≃ centralIdempotents S) =
      f.centralIdempotentsCongr := rfl

/-- **Boolean-ring isomorphism of central idempotents**: every ring isomorphism `f : R ≃+* S`
induces a ring isomorphism between `AsBoolRing (centralIdempotents R)` and
`AsBoolRing (centralIdempotents S)` with addition `symmDiff` and multiplication `(· ⊓ ·)`. -/
@[expose] def centralIdempotentsBoolRingEquiv (f : R ≃+* S) :
    AsBoolRing (centralIdempotents R) ≃+* AsBoolRing (centralIdempotents S) where
  toEquiv := ofBoolRing.trans (f.centralIdempotentsOrderIso.toEquiv.trans toBoolRing)
  map_mul' a b := ofBoolRing.injective <| by
    change ofBoolRing (toBoolRing (f.centralIdempotentsOrderIso (ofBoolRing (a * b)))) =
      ofBoolRing (toBoolRing (f.centralIdempotentsOrderIso (ofBoolRing a)) *
        toBoolRing (f.centralIdempotentsOrderIso (ofBoolRing b)))
    rw [ofBoolRing_toBoolRing, ofBoolRing_mul, ofBoolRing_mul, ofBoolRing_toBoolRing,
      ofBoolRing_toBoolRing, OrderIso.map_inf]
  map_add' a b := ofBoolRing.injective <| by
    change ofBoolRing (toBoolRing (f.centralIdempotentsOrderIso (ofBoolRing (a + b)))) =
      ofBoolRing (toBoolRing (f.centralIdempotentsOrderIso (ofBoolRing a)) +
        toBoolRing (f.centralIdempotentsOrderIso (ofBoolRing b)))
    rw [ofBoolRing_toBoolRing, ofBoolRing_add, ofBoolRing_add, ofBoolRing_toBoolRing,
      ofBoolRing_toBoolRing, map_symmDiff' f.centralIdempotentsOrderIso]

/-- Applying `ofBoolRing` after `PaperLib.RingEquiv.centralIdempotentsBoolRingEquiv f` recovers
`f.centralIdempotentsOrderIso` applied to `ofBoolRing a`. -/
@[simp] theorem ofBoolRing_centralIdempotentsBoolRingEquiv_apply (f : R ≃+* S)
    (a : AsBoolRing (centralIdempotents R)) :
    ofBoolRing (centralIdempotentsBoolRingEquiv f a) =
      f.centralIdempotentsOrderIso (ofBoolRing a) := ofBoolRing_toBoolRing _

/-- The inverse of `centralIdempotentsBoolRingEquiv f` is
`centralIdempotentsBoolRingEquiv f.symm`. -/
@[simp] theorem centralIdempotentsBoolRingEquiv_symm (f : R ≃+* S) :
    (centralIdempotentsBoolRingEquiv f).symm = centralIdempotentsBoolRingEquiv f.symm := by
  ext a; apply ofBoolRing.injective; apply f.centralIdempotentsOrderIso.injective
  rw [← ofBoolRing_centralIdempotentsBoolRingEquiv_apply,
    (centralIdempotentsBoolRingEquiv f).apply_symm_apply,
    ofBoolRing_centralIdempotentsBoolRingEquiv_apply,
    ← _root_.RingEquiv.centralIdempotentsOrderIso_symm, OrderIso.apply_symm_apply]

end CentralIdempotentsIso

end RingEquiv

/-! ### Commutative idempotent symmetric difference and unit automorphisms -/

namespace IsIdempotentElem

section CommRing

variable {R : Type*} [CommRing R]

/-- **Symmetric difference of idempotents**: in a commutative ring `R`, if `e` and `f` are
idempotent, then `e + f - 2 * (e * f)` is idempotent. -/
theorem symmDiff {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    IsIdempotentElem (e + f - 2 * (e * f)) := by
  rw [IsIdempotentElem]; linear_combination (1 + 4 * (f ^ 2 - f)) * he.eq + hf.eq

/-- Explicit equation `(e + f - 2 * (e * f)) * (e + f - 2 * (e * f)) = e + f - 2 * (e * f)` for
idempotents `e, f` in a commutative ring. -/
theorem symmDiff_def {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    (e + f - 2 * (e * f)) * (e + f - 2 * (e * f)) = e + f - 2 * (e * f) := (symmDiff he hf).eq

/-- **Composition law for componentwise unit involutions** (`MulEquiv.trans` form): for idempotents
`e, f` in a commutative ring `R`, `he.unitsInvPart.trans hf.unitsInvPart` equals
`(PaperLib.IsIdempotentElem.symmDiff he hf).unitsInvPart`. -/
@[simp] theorem unitsInvPart_trans {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    he.unitsInvPart.trans hf.unitsInvPart = (symmDiff he hf).unitsInvPart := by
  ext u
  rw [MulEquiv.trans_apply, _root_.IsIdempotentElem.val_unitsInvPart,
    _root_.IsIdempotentElem.val_unitsInvPart]
  have hinv : ((he.unitsInvPart u)⁻¹ : Rˣ) = (e * u + (1 - e) * ↑u⁻¹ : R) := by
    apply (he.unitsInvPart u).mul_right_inj.mp
    rw [Units.mul_inv, _root_.IsIdempotentElem.val_unitsInvPart,
      he.mul_add_one_sub_mul (.all _ _) (.all _ _)]
    simp
  rw [hinv, _root_.IsIdempotentElem.val_unitsInvPart]; ring

/-- **Pointwise homomorphism law** `τ_e(τ_f(u)) = τ_{e △ f}(u)` for componentwise unit involutions
in a commutative ring `R`. -/
@[simp]
theorem unitsInvPart_comp {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (u : Rˣ) :
    he.unitsInvPart (hf.unitsInvPart u) = (symmDiff he hf).unitsInvPart u := by
  have h := MulEquiv.congr_fun (unitsInvPart_trans hf he) u
  have hcomm : f + e - 2 * (f * e) = e + f - 2 * (e * f) := by ring
  exact h.trans (Units.ext <| by simp only [_root_.IsIdempotentElem.val_unitsInvPart, hcomm])

/-- **Fixed-point criterion for `IsIdempotentElem.unitsInvPart`**: a unit `u : Rˣ` of a commutative
ring `R` is fixed by `he.unitsInvPart` if and only if `e * ((u : R) ^ 2 - 1) = 0`. -/
@[simp] theorem unitsInvPart_eq_self_iff {e : R} (he : IsIdempotentElem e) (u : Rˣ) :
    he.unitsInvPart u = u ↔ e * ((u : R) ^ 2 - 1) = 0 := by
  rw [Units.ext_iff, _root_.IsIdempotentElem.val_unitsInvPart]
  exact ⟨fun h ↦ by linear_combination -(u : R) * h + e * u.mul_inv,
    fun h ↦ by linear_combination -↑u⁻¹ * h - e * (u : R) * (u.inv_mul).symm⟩

/-- Concrete `[Nontrivial]` witness in `(ZMod 15)ˣ`: at the nontrivial idempotent `e = 6`,
`he.unitsInvPart` moves `u = 2` (`2 ↦ 8`) while fixing the non-`±1` unit `v = 4`. -/
theorem exists_unitsInvPart_zmod_fifteen :
    ∃ (e : ZMod 15) (he : IsIdempotentElem e) (u v : (ZMod 15)ˣ),
      e ≠ 0 ∧ e ≠ 1 ∧ he.unitsInvPart u ≠ u ∧ he.unitsInvPart v = v ∧ v ≠ 1 ∧ v ≠ -1 := by
  have he6 : IsIdempotentElem (6 : ZMod 15) := by rw [IsIdempotentElem]; decide
  refine ⟨6, he6, Units.mkOfMulEqOne 2 8 (by decide), Units.mkOfMulEqOne 4 4 (by decide),
    by decide, by decide, ?_, ?_, by decide, by decide⟩
  · intro h; have hval := congrArg Units.val h
    rw [_root_.IsIdempotentElem.val_unitsInvPart] at hval; exact absurd hval (by decide)
  · apply Units.ext; rw [_root_.IsIdempotentElem.val_unitsInvPart]; decide

end CommRing

end IsIdempotentElem

/-! ### Jacobson's explicit inverse, Cline's shift, smooth numerals, and Hadamard coordinates -/

namespace Units

section JacobsonSwap

variable {R : Type*} [Ring R]

/-- **Jacobson's explicit swapped unit**: in any unital associative ring `R`, given `u : Rˣ` with
`(u : R) = 1 - a * b`, `1 - b * a` is a two-sided unit with explicit inverse `1 + b * ↑u⁻¹ * a`. -/
@[expose] def oneSubMulSwap (a b : R) (u : Rˣ) (hu : (u : R) = 1 - a * b) : Rˣ where
  val := 1 - b * a
  inv := 1 + b * ↑u⁻¹ * a
  val_inv := by
    have hu1 : a * b * (↑u⁻¹ : R) = ↑u⁻¹ - 1 := by
      rw [show a * b * (↑u⁻¹ : R) = ↑u⁻¹ - (1 - a * b) * ↑u⁻¹ by noncomm_ring, ← hu, u.mul_inv]
    calc (1 - b * a) * (1 + b * ↑u⁻¹ * a)
        = 1 - b * a + b * ↑u⁻¹ * a - b * (a * b * ↑u⁻¹) * a := by noncomm_ring
      _ = 1 := by rw [hu1]; noncomm_ring
  inv_val := by
    have hu2 : (↑u⁻¹ : R) * (a * b) = ↑u⁻¹ - 1 := by
      rw [show (↑u⁻¹ : R) * (a * b) = ↑u⁻¹ - ↑u⁻¹ * (1 - a * b) by noncomm_ring, ← hu, u.inv_mul]
    calc (1 + b * ↑u⁻¹ * a) * (1 - b * a)
        = 1 - b * a + b * ↑u⁻¹ * a - b * (↑u⁻¹ * (a * b)) * a := by noncomm_ring
      _ = 1 := by rw [hu2]; noncomm_ring

/-- Definitional expansion of `PaperLib.Units.oneSubMulSwap`. -/
theorem oneSubMulSwap_def (a b : R) (u : Rˣ) (hu : (u : R) = 1 - a * b) :
    (oneSubMulSwap a b u hu : R) = 1 - b * a ∧
      ((oneSubMulSwap a b u hu)⁻¹ : Rˣ) = (1 + b * ↑u⁻¹ * a : R) := ⟨rfl, rfl⟩

/-- The underlying ring element of `PaperLib.Units.oneSubMulSwap a b u hu` is `1 - b * a`. -/
@[simp, grind =] theorem val_oneSubMulSwap (a b : R) (u : Rˣ) (hu : (u : R) = 1 - a * b) :
    (oneSubMulSwap a b u hu : R) = 1 - b * a := rfl

/-- The underlying inverse of `PaperLib.Units.oneSubMulSwap a b u hu` is
`1 + b * ↑u⁻¹ * a`. -/
@[simp, grind =] theorem val_inv_oneSubMulSwap (a b : R) (u : Rˣ) (hu : (u : R) = 1 - a * b) :
    (((oneSubMulSwap a b u hu)⁻¹ : Rˣ) : R) = 1 + b * ↑u⁻¹ * a := rfl

end JacobsonSwap

end Units

namespace Ring

section JacobsonAndCline

variable {R : Type*} [Ring R]

/-- **Jacobson's explicit `Ring.inverse` formula**: whenever `1 - a * b` is a unit in `R`,
`Ring.inverse (1 - b * a) = 1 + b * Ring.inverse (1 - a * b) * a`. -/
theorem inverse_one_sub_mul_swap {a b : R} (h : IsUnit (1 - a * b)) :
    _root_.Ring.inverse (1 - b * a) = 1 + b * _root_.Ring.inverse (1 - a * b) * a := by
  obtain ⟨u, hu⟩ := h
  let v := Units.oneSubMulSwap a b u hu
  have hv : (v : R) = 1 - b * a := rfl
  rw [← hv, _root_.Ring.inverse_unit, ← hu, _root_.Ring.inverse_unit, Units.val_inv_oneSubMulSwap]

/-- Necessity of the `IsUnit (1 - a * b)` guard in `PaperLib.Ring.inverse_one_sub_mul_swap` at
`a = b = 1` in `ℤ`. -/
theorem inverse_one_sub_mul_swap_int_counterexample :
    _root_.Ring.inverse ((1 : ℤ) - 1 * 1) ≠
      1 + 1 * _root_.Ring.inverse ((1 : ℤ) - 1 * 1) * 1 := by simp

end JacobsonAndCline

section ClineQuasiregular

variable {A : Type*} [NonUnitalRing A]

/-- **Cline's left circle-inverse transfer**: in any non-unital associative ring `A`, if
`y + a * b + a * b * y = 0`, then `w = -(b * a) - b * y * a` satisfies
`w + b * a + b * a * w = 0`. -/
theorem circle_inv_mul_swap_left {a b y : A} (hy : y + a * b + a * b * y = 0) :
    (-(b * a) - b * y * a) + b * a + b * a * (-(b * a) - b * y * a) = 0 := by
  calc (-(b * a) - b * y * a) + b * a + b * a * (-(b * a) - b * y * a)
      = -(b * (y + a * b + a * b * y) * a) := by noncomm_ring
    _ = 0 := by rw [hy, mul_zero, zero_mul, neg_zero]

/-- **Cline's right circle-inverse transfer**: in any non-unital associative ring `A`, if
`a * b + y + y * (a * b) = 0`, then `w = -(b * a) - b * y * a` satisfies
`b * a + w + w * (b * a) = 0`. -/
theorem circle_inv_mul_swap_right {a b y : A} (hy : a * b + y + y * (a * b) = 0) :
    b * a + (-(b * a) - b * y * a) + (-(b * a) - b * y * a) * (b * a) = 0 := by
  calc b * a + (-(b * a) - b * y * a) + (-(b * a) - b * y * a) * (b * a)
      = -(b * (a * b + y + y * (a * b)) * a) := by noncomm_ring
    _ = 0 := by rw [hy, mul_zero, zero_mul, neg_zero]

/-- **Cline's quasiregular shift symmetry**: in any non-unital associative ring `A`, `a * b` is
quasiregular if and only if `b * a` is quasiregular. -/
theorem isQuasiregular_mul_comm (a b : A) :
    IsQuasiregular (a * b) ↔ IsQuasiregular (b * a) := by
  have aux : ∀ x z : A, IsQuasiregular (x * z) → IsQuasiregular (z * x) := fun x z h ↦ by
    obtain ⟨y, hy1, hy2⟩ := isQuasiregular_iff.mp h
    exact isQuasiregular_iff.mpr
      ⟨-(z * x) - z * y * x, circle_inv_mul_swap_left hy1, circle_inv_mul_swap_right hy2⟩
  exact ⟨aux a b, aux b a⟩

end ClineQuasiregular

end Ring

namespace Nat

section SmoothNumerals

variable {S : Type*} [Semiring S]

private lemma isUnit_left_of_mul_commute {c d : S} (hcd : Commute c d) (h : IsUnit (c * d)) :
    IsUnit c := by
  obtain ⟨u, hu⟩ := h
  have h1 : c * (d * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
  have h2 : (↑u⁻¹ * d) * c = 1 := by rw [mul_assoc, ← hcd.eq, ← hu, Units.inv_mul]
  have heq : d * (↑u⁻¹ : S) = ↑u⁻¹ * d := by
    rw [← one_mul (d * ↑u⁻¹), ← h2, mul_assoc, h1, mul_one]
  exact ⟨⟨c, d * ↑u⁻¹, h1, heq ▸ h2⟩, rfl⟩

/-- **Smooth numeral invertibility**: in any unital associative semiring `S` and for any `n ≠ 0`,
`(n : S)` is a unit of `S` if and only if `(p : S)` is a unit for every `p ∈ n.primeFactors`. -/
theorem isUnit_cast_iff_forall_primeFactors {n : ℕ} (hn : n ≠ 0) :
    IsUnit (n : S) ↔ ∀ p ∈ n.primeFactors, IsUnit (p : S) := by
  refine ⟨fun hnU p hp ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := _root_.Nat.dvd_of_mem_primeFactors hp
    rw [_root_.Nat.cast_mul] at hnU
    exact isUnit_left_of_mul_commute (_root_.Nat.cast_commute p (k : S)) hnU
  · induction n using _root_.Nat.strongRecOn with
    | ind n ih =>
      intro hall
      rcases lt_trichotomy n 1 with hlt | rfl | hgt
      · omega
      · simp
      · obtain ⟨p, hp, k, rfl⟩ := _root_.Nat.exists_prime_and_dvd hgt.ne'
        have hk0 : k ≠ 0 := right_ne_zero_of_mul hn
        have hlt_k : k < p * k := lt_mul_of_one_lt_left (_root_.Nat.pos_of_ne_zero hk0) hp.one_lt
        have hp_mem : p ∈ (p * k).primeFactors := hp.mem_primeFactors (dvd_mul_right p k) hn
        have hk_all : ∀ q ∈ k.primeFactors, IsUnit (q : S) := fun q hq ↦
          hall q (_root_.Nat.primeFactors_mono (dvd_mul_left k p) hn hq)
        rw [_root_.Nat.cast_mul]
        exact (hall p hp_mem).mul (ih k hlt_k hk0 hk_all)

end SmoothNumerals

end Nat

namespace Prod

section SumSubLinearEquiv

variable (R M : Type*) [Ring R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- **Hadamard sum-difference `R`-linear automorphism**: over a ring `R` with invertible `2`,
`(x, y) ↦ (x + y, x - y)` on `M × M` is an `R`-linear equivalence with inverse
`(u, v) ↦ (⅟2 • (u + v), ⅟2 • (u - v))`. -/
@[expose] def sumSubLinearEquiv : (M × M) ≃ₗ[R] (M × M) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  map_add' p q := by ext <;> dsimp <;> abel
  map_smul' r p := by ext <;> simp [smul_add, smul_sub]
  invFun q := (⅟(2 : R) • (q.1 + q.2), ⅟(2 : R) • (q.1 - q.2))
  left_inv p := by
    ext <;> dsimp
    · rw [add_add_sub_cancel, ← two_smul R p.1, smul_smul, invOf_mul_self, one_smul]
    · rw [add_sub_sub_cancel, ← two_smul R p.2, smul_smul, invOf_mul_self, one_smul]
  right_inv q := by
    ext <;> dsimp
    · rw [← smul_add, add_add_sub_cancel, ← two_smul R q.1, smul_smul, invOf_mul_self, one_smul]
    · rw [← smul_sub, add_sub_sub_cancel, ← two_smul R q.2, smul_smul, invOf_mul_self, one_smul]

/-- Function-level definitional expansion of `PaperLib.Prod.sumSubLinearEquiv`. -/
theorem sumSubLinearEquiv_def :
    (sumSubLinearEquiv R M : M × M → M × M) = fun p ↦ (p.1 + p.2, p.1 - p.2) := rfl

/-- Forward evaluation `(p.1 + p.2, p.1 - p.2)` of `PaperLib.Prod.sumSubLinearEquiv R M`. -/
@[simp, grind =] theorem sumSubLinearEquiv_apply (p : M × M) :
    sumSubLinearEquiv R M p = (p.1 + p.2, p.1 - p.2) := rfl

/-- Inverse evaluation `(⅟2 • (q.1 + q.2), ⅟2 • (q.1 - q.2))` of
`PaperLib.Prod.sumSubLinearEquiv R M`. -/
@[simp, grind =] theorem sumSubLinearEquiv_symm_apply (q : M × M) :
    (sumSubLinearEquiv R M).symm q = (⅟(2 : R) • (q.1 + q.2), ⅟(2 : R) • (q.1 - q.2)) := rfl

/-- Composing `PaperLib.Prod.sumSubLinearEquiv R M` with itself yields `2 • LinearMap.id`. -/
theorem sumSubLinearEquiv_sq :
    (sumSubLinearEquiv R M).toLinearMap.comp (sumSubLinearEquiv R M).toLinearMap =
      2 • LinearMap.id := by
  apply LinearMap.ext; intro p; ext <;> dsimp [sumSubLinearEquiv]
  · rw [add_add_sub_cancel, two_nsmul]
  · rw [add_sub_sub_cancel, two_nsmul]

end SumSubLinearEquiv

end Prod

/-! ### Rational normal forms, functoriality, and star compatibility of the Cayley chart -/

namespace Ring

open TauCeti

section CayleyRationalAndFunctorial

variable {A B : Type*} [Ring A] [Ring B]

private def unitOfSqEqNegOne {j : A} (hj : j * j = -1) : Aˣ :=
  ⟨j, -j, by rw [mul_neg, hj, neg_neg], by rw [neg_mul, hj, neg_neg]⟩

/-- **Left-inverse rational normal form of `TauCeti.cayleyParam`**: for `j * j = -1` and
`j`-antilinear `η` with `IsUnit (1 + η)`, `cayleyParam j η = j * Ring.inverse (1 - η) * (1 + η)`. -/
theorem cayleyParam_eq_mul_inverse_one_sub_mul {j η : A} (hj : j * j = -1)
    (hη' : η * j = -(j * η)) (hη : IsUnit (1 + η)) :
    cayleyParam j η = j * _root_.Ring.inverse (1 - η) * (1 + η) := by
  have hη_sub : IsUnit (1 - η) := (isUnit_one_add_iff_isUnit_one_sub hj hη').mp hη
  have hinv_inter : _root_.Ring.inverse (1 + η) * j = j * _root_.Ring.inverse (1 - η) := by
    apply hη.mul_left_cancel
    rw [← mul_assoc, _root_.Ring.mul_inverse_cancel _ hη, one_mul, ← mul_assoc,
      one_add_mul_eq_mul_one_sub hη', mul_assoc, _root_.Ring.mul_inverse_cancel _ hη_sub, mul_one]
  rw [cayleyParam_def, hinv_inter]

/-- **Naturality of `TauCeti.cayleyParam`** along any unital ring homomorphism when `1 + η` is
invertible (unlike `TauCeti.map_cayleyParam`, which requires a ring isomorphism). -/
theorem map_cayleyParam {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F)
    {j η : A} (hη : IsUnit (1 + η)) :
    f (cayleyParam j η) = cayleyParam (f j) (f η) := by
  obtain ⟨u, hu⟩ := hη
  have hfu : ((Units.map (f : A →* B) u : Bˣ) : B) = 1 + f η := by
    change f u = 1 + f η; rw [hu, map_add, map_one]
  rw [cayleyParam_def, cayleyParam_def, ← hu, _root_.Ring.inverse_unit, ← hfu,
    _root_.Ring.inverse_unit]
  simp [hu]

private lemma units_conj_ringInverse (u : Aˣ) (x : A) :
    (u : A) * _root_.Ring.inverse x * ↑u⁻¹ = _root_.Ring.inverse ((u : A) * x * ↑u⁻¹) := by
  by_cases hx : IsUnit x
  · obtain ⟨v, rfl⟩ := hx
    let w : Aˣ := u * v * u⁻¹
    have hw : (w : A) = (u : A) * v * ↑u⁻¹ := rfl
    rw [_root_.Ring.inverse_unit, ← hw, _root_.Ring.inverse_unit]; simp [w, mul_assoc]
  · have hux : ¬ IsUnit ((u : A) * x * ↑u⁻¹) := fun h ↦
      hx (by simpa [mul_assoc] using (u⁻¹.isUnit.mul h).mul u.isUnit)
    rw [_root_.Ring.inverse_non_unit _ hx, _root_.Ring.inverse_non_unit _ hux, mul_zero, zero_mul]

/-- **Unconditional inner-conjugation equivariance of `TauCeti.cayleyParam`** for `u : Aˣ`. -/
@[simp, grind =] theorem units_conj_cayleyParam (u : Aˣ) (j η : A) :
    (u : A) * cayleyParam j η * ↑u⁻¹ =
      cayleyParam ((u : A) * j * ↑u⁻¹) ((u : A) * η * ↑u⁻¹) := by
  have hone : 1 + (u : A) * η * ↑u⁻¹ = (u : A) * (1 + η) * ↑u⁻¹ := by
    calc 1 + (u : A) * η * ↑u⁻¹ = (u : A) * ↑u⁻¹ + (u : A) * η * ↑u⁻¹ := by rw [u.mul_inv]
      _ = (u : A) * (1 + η) * ↑u⁻¹ := by noncomm_ring
  rw [cayleyParam_def, cayleyParam_def, hone, ← units_conj_ringInverse]; simp [mul_assoc]

/-- **Unconditional inner-conjugation equivariance of `TauCeti.cayleyCoord`** for `u : Aˣ`. -/
@[simp, grind =] theorem units_conj_cayleyCoord (u : Aˣ) (j J : A) :
    (u : A) * cayleyCoord j J * ↑u⁻¹ =
      cayleyCoord ((u : A) * j * ↑u⁻¹) ((u : A) * J * ↑u⁻¹) := by
  have hsub : (u : A) * j * ↑u⁻¹ - (u : A) * J * ↑u⁻¹ = (u : A) * (j - J) * ↑u⁻¹ := by noncomm_ring
  have hadd : (u : A) * j * ↑u⁻¹ + (u : A) * J * ↑u⁻¹ = (u : A) * (j + J) * ↑u⁻¹ := by noncomm_ring
  rw [cayleyCoord_def, cayleyCoord_def, hsub, hadd, ← units_conj_ringInverse]; simp [mul_assoc]

end CayleyRationalAndFunctorial

section CayleyStar

variable {A : Type*} [Ring A] [StarRing A]

/-- **Star compatibility of the Cayley chart**: in a star-ring `A` with `2` invertible, for
`j * j = -1`, `star j = -j`, and `j`-antilinear `η` with `1 + η` invertible,
`star (cayleyParam j η) = -cayleyParam j η ↔ star η = -η`. -/
theorem star_cayleyParam_eq_neg_iff {j η : A} (h2 : IsUnit (2 : A)) (hj : j * j = -1)
    (hj_star : star j = -j) (hη' : η * j = -(j * η)) (hη : IsUnit (1 + η)) :
    star (cayleyParam j η) = -cayleyParam j η ↔ star η = -η := by
  let uj := unitOfSqEqNegOne hj
  have hη_star : IsUnit (1 + star η) := by simpa [star_add, star_one] using hη.star
  have hη'_star : star η * j = -(j * star η) := by
    have h := congrArg star hη'
    rw [star_mul, star_neg, star_mul, hj_star] at h
    calc star η * j = -(star η * (-j)) := by noncomm_ring
      _ = (-j) * star η := h.symm
      _ = -(j * star η) := by noncomm_ring
  have hstar_phi : star (cayleyParam j η) =
      -(1 + star η) * j * _root_.Ring.inverse (1 + star η) := by
    rw [cayleyParam_def, star_mul, star_mul, hj_star, ← _root_.Ring.inverse_star, star_add,
      star_one]
    noncomm_ring
  constructor
  · intro hskew
    -- Step 1: Clear inverse factors to show `(1 + η)(1 + star η)` commutes with `j`.
    rw [hstar_phi, cayleyParam_def] at hskew
    have h1 : (1 + star η) * j * _root_.Ring.inverse (1 + star η) =
        _root_.Ring.inverse (1 + η) * j * (1 + η) := by
      apply neg_inj.mp; rw [← hskew]; noncomm_ring
    have h2' : (1 + η) * ((1 + star η) * j) = j * ((1 + η) * (1 + star η)) := by
      have ha := congrArg (fun x ↦ (1 + η) * x * (1 + star η)) h1
      have hl : (1 + η) * ((1 + star η) * j * _root_.Ring.inverse (1 + star η)) *
          (1 + star η) = (1 + η) * ((1 + star η) * j) := by
        rw [mul_assoc (1 + η), mul_assoc ((1 + star η) * j),
          _root_.Ring.inverse_mul_cancel _ hη_star, mul_one]
      have hr : (1 + η) * (_root_.Ring.inverse (1 + η) * j * (1 + η)) * (1 + star η) =
          j * ((1 + η) * (1 + star η)) := by
        calc (1 + η) * (_root_.Ring.inverse (1 + η) * j * (1 + η)) * (1 + star η)
            = ((1 + η) * _root_.Ring.inverse (1 + η)) * j * ((1 + η) * (1 + star η)) := by
              noncomm_ring
          _ = j * ((1 + η) * (1 + star η)) := by
              rw [_root_.Ring.mul_inverse_cancel _ hη, one_mul]
      exact hl.symm.trans (ha.trans hr)
    -- Step 2: Expand the commutator via `j`-antilinearity and cancel the unit `2 * j`.
    have hprod_comm : η * star η * j = j * (η * star η) := by
      rw [mul_assoc, hη'_star, mul_neg, ← mul_assoc, hη', neg_mul, neg_neg, mul_assoc]
    have hcomm_diff :
        (1 + η) * ((1 + star η) * j) - j * ((1 + η) * (1 + star η)) =
          -(2 * (j * (η + star η))) := by
      calc (1 + η) * ((1 + star η) * j) - j * ((1 + η) * (1 + star η))
          = (η * j + star η * j) - j * (η + star η) + (η * star η * j - j * (η * star η)) := by
            noncomm_ring
        _ = (-(j * η) + -(j * star η)) - j * (η + star η) + 0 := by
            rw [hη', hη'_star, hprod_comm, sub_self]
        _ = -(2 * (j * (η + star η))) := by noncomm_ring
    have hzero : 2 * (j * (η + star η)) = 0 := by
      have hsub0 := sub_eq_zero.mpr h2'
      rwa [hcomm_diff, neg_eq_zero] at hsub0
    exact eq_neg_of_add_eq_zero_right
      (uj.isUnit.mul_right_eq_zero.mp (h2.mul_right_eq_zero.mp hzero))
  · intro hskew_eta
    have hinter' : (1 - η) * j = j * (1 + η) := by
      rw [sub_mul, one_mul, hη']; noncomm_ring
    rw [hstar_phi, hskew_eta, show 1 + -η = 1 - η from (sub_eq_add_neg 1 η).symm,
      cayleyParam_eq_mul_mul_inverse hj hη',
      show -(1 - η) * j * _root_.Ring.inverse (1 - η) =
        -((1 - η) * j * _root_.Ring.inverse (1 - η)) by noncomm_ring, hinter']

end CayleyStar

section CayleyMatrixRatWitnesses

private def stdComplexMatFourRat : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 1 => -1 | 1, 0 => 1 | 2, 3 => -1 | 3, 2 => 1 | _, _ => 0

private def skewAntilinearMatFourRat : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 2 => 1 / 2 | 1, 3 => -(1 / 2) | 2, 0 => -(1 / 2) | 3, 1 => 1 / 2 | _, _ => 0

private def symmAntilinearMatFourRat : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => 1 / 2 | 1, 1 => -(1 / 2) | 2, 2 => 1 / 2 | 3, 3 => -(1 / 2) | _, _ => 0

private lemma isUnit_one_add_of_sq_eq_smul {M : Matrix (Fin 4) (Fin 4) ℚ} {c d : ℚ}
    (hsq : M * M = c • 1) (hcd : d * (1 - c) = 1) : IsUnit (1 + M) := by
  have h1 : (1 + M) * (1 - M) = 1 - M * M := by noncomm_ring
  have h2 : (1 - M) * (1 + M) = 1 - M * M := by noncomm_ring
  refine ⟨⟨1 + M, d • (1 - M), ?_, ?_⟩, rfl⟩
  · have hc1 : 1 - c • (1 : Matrix (Fin 4) (Fin 4) ℚ) = (1 - c) • 1 := by rw [sub_smul, one_smul]
    rw [mul_smul_comm, h1, hsq, hc1, smul_smul, hcd, one_smul]
  · have hc1 : 1 - c • (1 : Matrix (Fin 4) (Fin 4) ℚ) = (1 - c) • 1 := by rw [sub_smul, one_smul]
    rw [smul_mul_assoc, h2, hsq, hc1, smul_smul, hcd, one_smul]

private lemma isUnit_two_matrix_four_rat : IsUnit (2 : Matrix (Fin 4) (Fin 4) ℚ) := by
  have h2 : (2 : Matrix (Fin 4) (Fin 4) ℚ) = (2 : ℚ) • 1 := by rw [two_smul, one_add_one_eq_two]
  refine ⟨⟨2, (1 / 2 : ℚ) • 1, ?_, ?_⟩, rfl⟩ <;>
    (rw [h2, smul_mul_smul_comm, one_mul]; norm_num)

private lemma stdComplexMatFourRat_props :
    stdComplexMatFourRat * stdComplexMatFourRat = -1 ∧
      star stdComplexMatFourRat = -stdComplexMatFourRat := by
  refine ⟨?_, ?_⟩ <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [stdComplexMatFourRat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_four]

/-- Concrete positive `[Nontrivial]` witness over `ℚ`: in `Matrix (Fin 4) (Fin 4) ℚ` with
transpose involution, there exist `j` (`j * j = -1`, `star j = -j`) and nonzero `j`-antilinear
skew-symmetric `η` with `1 + η` invertible such that `star (cayleyParam j η) = -cayleyParam j η`. -/
theorem exists_star_cayleyParam_skew_matrix_rat :
    ∃ j η : Matrix (Fin 4) (Fin 4) ℚ,
      j * j = -1 ∧ star j = -j ∧ η ≠ 0 ∧ η * j = -(j * η) ∧ IsUnit (1 + η) ∧
        star η = -η ∧ star (cayleyParam j η) = -cayleyParam j η := by
  have hanti : skewAntilinearMatFourRat * stdComplexMatFourRat =
      -(stdComplexMatFourRat * skewAntilinearMatFourRat) := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [stdComplexMatFourRat, skewAntilinearMatFourRat, Matrix.mul_apply, Fin.sum_univ_four]
  have hskew : star skewAntilinearMatFourRat = -skewAntilinearMatFourRat := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [skewAntilinearMatFourRat, Matrix.star_apply]
  have hne : skewAntilinearMatFourRat ≠ 0 := fun h ↦ by
    have h02 := congrArg (fun M ↦ M 0 2) h; norm_num [skewAntilinearMatFourRat] at h02
  have hsq : skewAntilinearMatFourRat * skewAntilinearMatFourRat = (-1 / 4 : ℚ) • 1 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp only [skewAntilinearMatFourRat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.of_apply] <;> norm_num
  have hunit := isUnit_one_add_of_sq_eq_smul hsq (d := 4 / 5) (by norm_num)
  exact ⟨stdComplexMatFourRat, skewAntilinearMatFourRat, stdComplexMatFourRat_props.1,
    stdComplexMatFourRat_props.2, hne, hanti, hunit, hskew,
    (star_cayleyParam_eq_neg_iff isUnit_two_matrix_four_rat stdComplexMatFourRat_props.1
      stdComplexMatFourRat_props.2 hanti hunit).mpr hskew⟩

/-- Concrete negative `[Nontrivial]` witness over `ℚ`: in `Matrix (Fin 4) (Fin 4) ℚ` with
transpose involution, there exist `j` (`j * j = -1`, `star j = -j`) and `j`-antilinear symmetric
`η` with `1 + η` invertible such that `star η ≠ -η` and
`star (cayleyParam j η) ≠ -cayleyParam j η`. -/
theorem exists_star_cayleyParam_not_skew_matrix_rat :
    ∃ j η : Matrix (Fin 4) (Fin 4) ℚ,
      j * j = -1 ∧ star j = -j ∧ η * j = -(j * η) ∧ IsUnit (1 + η) ∧
        star η ≠ -η ∧ star (cayleyParam j η) ≠ -cayleyParam j η := by
  have hanti : symmAntilinearMatFourRat * stdComplexMatFourRat =
      -(stdComplexMatFourRat * symmAntilinearMatFourRat) := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [stdComplexMatFourRat, symmAntilinearMatFourRat, Matrix.mul_apply, Fin.sum_univ_four]
  have hnot_skew : star symmAntilinearMatFourRat ≠ -symmAntilinearMatFourRat := fun h ↦ by
    have h00 : (star symmAntilinearMatFourRat) 0 0 = (-symmAntilinearMatFourRat) 0 0 :=
      congrArg (fun M ↦ M 0 0) h
    simp only [symmAntilinearMatFourRat, Matrix.star_apply, Matrix.neg_apply, Matrix.of_apply,
      star_trivial] at h00
    norm_num at h00
  have hsq : symmAntilinearMatFourRat * symmAntilinearMatFourRat = (1 / 4 : ℚ) • 1 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp only [symmAntilinearMatFourRat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.of_apply] <;> norm_num
  have hunit := isUnit_one_add_of_sq_eq_smul hsq (d := 4 / 3) (by norm_num)
  exact ⟨stdComplexMatFourRat, symmAntilinearMatFourRat, stdComplexMatFourRat_props.1,
    stdComplexMatFourRat_props.2, hanti, hunit, hnot_skew,
    mt (star_cayleyParam_eq_neg_iff isUnit_two_matrix_four_rat stdComplexMatFourRat_props.1
      stdComplexMatFourRat_props.2 hanti hunit).mp hnot_skew⟩

end CayleyMatrixRatWitnesses

end Ring

end PaperLib
