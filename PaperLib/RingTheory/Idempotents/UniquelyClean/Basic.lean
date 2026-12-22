module

public import PaperLib.LinearAlgebra.Matrix.NilClean.Ring
public import PaperLib.RingTheory.Idempotents.UniquelyClean
public import PaperLib.RingTheory.LocalRing.Semilocal.Semipotent
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.RingTheory.PowerSeries.Jacobson
import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Boolean and Uniquely Nil-Clean Rings

This module develops Boolean semirings and rings (`PaperLib.Ring.IsBoolean`) and Diesl's theory
of uniquely nil-clean elements and rings (`PaperLib.Ring.IsUniquelyNilCleanElement`,
`PaperLib.Ring.IsUniquelyNilCleanRing`) over arbitrary associative unital rings, building on
`PaperLib.RingTheory.Idempotents.UniquelyClean` and
`PaperLib.RingTheory.LocalRing.Semilocal.Semipotent` under standard Lean axioms:

* **Boolean rings and clean–semipotent hierarchy**: characteristic-$2$, commutativity, trivial-unit
  (`u = 1`), and reduced (`q = 0`) properties of Boolean rings; uniqueness of clean and nil-clean
  decompositions in Boolean rings; and the ring-class chain
  `PaperLib.Ring.IsNilCleanRing → Ring.IsCleanRing → Ring.IsExchangeRing → IsSemipotentRing`.
* **Peirce shear centrality and Diesl's structure theorem**: centrality characterization of uniquely
  nil-clean idempotents (`PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center`),
  abelianity and strong nil-cleanness of uniquely nil-clean rings, idempotent lifting modulo nil
  two-sided ideals (`PaperLib.Ideal.exists_isIdempotentElem_mk_eq_of_isNil`), Diesl's three-way
  equivalence `PaperLib.Ring.isUniquelyNilCleanRing_tfae_abelian`, and the implication from uniquely
  nil-clean to uniquely clean (`PaperLib.Ring.IsUniquelyNilCleanRing.toIsUniquelyCleanRing`).
* **Concrete separation witnesses**: `ZMod 2`, `ZMod 4`, `(ZMod 2)⟦X⟧`,
  `Matrix (Fin 2) (Fin 2) (ZMod 2)`, and `ℤ`.

## Main definitions

* `PaperLib.Ring.IsBoolean`, `PaperLib.Ring.IsBoolean.toBooleanRing`: Boolean semiring/ring
  predicate and its bundled `BooleanRing` constructor.
* `PaperLib.Ring.IsUniquelyNilCleanElement`, `PaperLib.Ring.IsUniquelyNilCleanRing`: Diesl's
  uniquely nil-clean elements and rings.

## Main results

* `PaperLib.Ring.isBoolean_iff`, `PaperLib.BooleanRing.instIsBoolean`,
  `PaperLib.Ring.instIsBooleanOfSubsingleton`, `PaperLib.Ring.IsBoolean.of_surjective`,
  `PaperLib.RingEquiv.isBoolean_iff`, `PaperLib.RingCon.Quotient.instIsBoolean`,
  `PaperLib.Ideal.Quotient.instIsBoolean`: basic permanence and quotient closure for Boolean
  semirings and rings.
* `PaperLib.Ring.isUniquelyNilCleanElement_def`, `PaperLib.Ring.isUniquelyNilCleanElement_iff`,
  `PaperLib.Ring.isUniquelyNilCleanElement_iff_isNilCleanElement_and_unique`,
  `PaperLib.Ring.IsUniquelyNilCleanElement.isNilCleanElement`,
  `PaperLib.RingEquiv.isUniquelyNilCleanElement_iff`, `PaperLib.Ring.isUniquelyNilCleanRing_iff`,
  `PaperLib.Ring.IsUniquelyNilCleanRing.toIsNilCleanRing`,
  `PaperLib.Ring.instIsUniquelyNilCleanRingOfSubsingleton`,
  `PaperLib.RingEquiv.isUniquelyNilCleanRing_iff`, `PaperLib.Ring.IsNilCleanRing.toIsCleanRing`.
* `PaperLib.Ring.IsBoolean.two_eq_zero`, `PaperLib.Ring.IsBoolean.neg_eq_self`,
  `PaperLib.Ring.IsBoolean.mul_comm`, `PaperLib.Ring.IsBoolean.eq_one_of_isUnit`,
  `PaperLib.Ring.IsBoolean.eq_zero_of_isNilpotent`,
  `PaperLib.Ring.IsBoolean.instIsIdempotentCentral`,
  `PaperLib.Ring.IsBoolean.instIsUniquelyCleanRing`,
  `PaperLib.Ring.IsBoolean.instIsUniquelyNilCleanRing`.
* `PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center`,
  `PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_commute`,
  `PaperLib.Ring.IsUniquelyNilCleanRing.toIsIdempotentCentral`,
  `PaperLib.Ring.IsUniquelyNilCleanRing.toIsStronglyNilCleanRing`,
  `PaperLib.Ideal.exists_isIdempotentElem_mk_eq_of_isNil`,
  `PaperLib.Ring.isUniquelyNilCleanRing_tfae_abelian`,
  `PaperLib.Ring.IsUniquelyNilCleanRing.toIsUniquelyCleanRing`.
* `PaperLib.ZMod.instIsBooleanTwo`, `PaperLib.ZMod.isUniquelyNilCleanRing_and_not_isBoolean_four`,
  `PaperLib.PowerSeries.isUniquelyCleanRing_and_not_isUniquelyNilCleanRing_zmod_two`,
  `PaperLib.Matrix.isSemipotentRing_and_not_isUniquelyCleanRing_two_zmod_two`,
  `PaperLib.Int.not_isSemipotentRing`.

## Implementation notes

Public declarations live in a plain `public section` under `namespace PaperLib`, with `@[expose]`
placed on `PaperLib.Ring.IsUniquelyNilCleanElement` and `PaperLib.Ring.IsBoolean.toBooleanRing`
(kept as an `@[instance_reducible] def` rather than a global `instance` to avoid `CommRing`
diamonds). All results hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). The 1-to-1 mathematical exposition and `\lean{...}` declaration map reside.

## References

* A. J. Diesl, *Nil clean rings*, J. Algebra 383 (2013), 197–211,
  doi:10.1016/j.jalgebra.2013.02.020.
* W. K. Nicholson and Y. Zhou, *Rings in which elements are uniquely the sum of an idempotent and a
  unit*, Glasgow Math. J. 46 (2004), 227–236, doi:10.1017/s0017089504001727.
* N. Jacobson, *Structure of Rings*, American Mathematical Society, Providence, RI, 1956.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, New York, 2001,
  doi:10.1007/978-1-4419-8616-0.
* H. Chen, *Rings Related to Stable Range Conditions*, World Scientific, 2011,
  doi:10.1142/8006.
* Jian Cui, Peter Danchev, Danya Jin, *Rings whose Nil-Clean and Clean Elements are Uniquely
  Nil-Clean*, arXiv:2307.16237 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped PowerSeries

namespace PaperLib

namespace Ring

/-! ### 1. Boolean, Semipotent, Uniquely Clean, and Uniquely Nil-Clean Definitions -/

/-- A semiring `R` is *Boolean* if every element of `R` is idempotent (`x * x = x`). -/
class IsBoolean (R : Type*) [Semiring R] : Prop where
  /-- Every element of a Boolean semiring is idempotent. -/
  isIdempotentElem : ∀ x : R, IsIdempotentElem x

section BooleanSemiringSingle
variable {R : Type*} [Semiring R]
/-- Characterization of `PaperLib.Ring.IsBoolean` by universal idempotency. -/
@[grind =] theorem isBoolean_iff : IsBoolean R ↔ ∀ x : R, IsIdempotentElem x :=
  ⟨fun h ↦ h.isIdempotentElem, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton semiring is Boolean. -/
instance instIsBooleanOfSubsingleton [Subsingleton R] : IsBoolean R :=
  ⟨fun _ ↦ Subsingleton.elim _ _⟩
end BooleanSemiringSingle

section BooleanSemiringHom
variable {R S : Type*} [Semiring R] [Semiring S]
/-- Surjective multiplicative homomorphisms preserve `PaperLib.Ring.IsBoolean`. -/
theorem IsBoolean.of_surjective {F : Type*} [FunLike F R S] [MulHomClass F R S] [IsBoolean R]
    (φ : F) (hφ : Function.Surjective φ) : IsBoolean S where
  isIdempotentElem y := let ⟨x, hx⟩ := hφ y; hx ▸ (IsBoolean.isIdempotentElem x).map φ
end BooleanSemiringHom

end Ring

/-- Every `BooleanRing` satisfies `PaperLib.Ring.IsBoolean`. -/
instance (priority := 100) BooleanRing.instIsBoolean {B : Type*} [BooleanRing B] :
    PaperLib.Ring.IsBoolean B := ⟨_root_.BooleanRing.isIdempotentElem⟩

section BooleanTransfer
variable {R S : Type*} [Semiring R] [Semiring S]
/-- Semiring isomorphisms preserve and reflect `PaperLib.Ring.IsBoolean`. -/
theorem RingEquiv.isBoolean_iff (e : R ≃+* S) :
    PaperLib.Ring.IsBoolean R ↔ PaperLib.Ring.IsBoolean S :=
  ⟨fun _ ↦ PaperLib.Ring.IsBoolean.of_surjective e e.surjective,
   fun _ ↦ PaperLib.Ring.IsBoolean.of_surjective e.symm e.symm.surjective⟩
end BooleanTransfer

/-- Every quotient of a Boolean semiring by a two-sided ring congruence is Boolean. -/
instance RingCon.Quotient.instIsBoolean {R : Type*} [Semiring R] [PaperLib.Ring.IsBoolean R]
    (c : _root_.RingCon R) : PaperLib.Ring.IsBoolean c.Quotient :=
  PaperLib.Ring.IsBoolean.of_surjective (_root_.RingCon.mk' c) (_root_.RingCon.mk'_surjective c)

/-- Every quotient of a Boolean ring by a two-sided ideal is Boolean. -/
instance Ideal.Quotient.instIsBoolean {R : Type*} [_root_.Ring R] [PaperLib.Ring.IsBoolean R]
    (I : _root_.Ideal R) [I.IsTwoSided] : PaperLib.Ring.IsBoolean (R ⧸ I) :=
  PaperLib.Ring.IsBoolean.of_surjective
    (_root_.Ideal.Quotient.mk I) _root_.Ideal.Quotient.mk_surjective

namespace Ring

section SingleRingDefs
variable {R : Type*} [_root_.Ring R]
/-- An element `x` of a ring `R` is *uniquely nil-clean* (Diesl) if there exists a unique
idempotent `e : R` such that `x - e` is nilpotent in `R`. -/
@[expose] def IsUniquelyNilCleanElement (x : R) : Prop :=
  ∃! e : R, _root_.IsIdempotentElem e ∧ IsNilpotent (x - e)

/-- Definitional expansion of `PaperLib.Ring.IsUniquelyNilCleanElement`. -/
theorem isUniquelyNilCleanElement_def (x : R) :
    IsUniquelyNilCleanElement x = (∃! e : R, _root_.IsIdempotentElem e ∧ IsNilpotent (x - e)) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Ring.IsUniquelyNilCleanElement`. -/
@[grind =] theorem isUniquelyNilCleanElement_iff {x : R} :
    IsUniquelyNilCleanElement x ↔ ∃! e : R, _root_.IsIdempotentElem e ∧ IsNilpotent (x - e) :=
  Iff.rfl

/-- Every uniquely nil-clean element is nil-clean. -/
theorem IsUniquelyNilCleanElement.isNilCleanElement {x : R} (hx : IsUniquelyNilCleanElement x) :
    Ring.IsNilCleanElement x := by
  obtain ⟨e, ⟨he, hq⟩, _⟩ := hx
  exact ⟨e, x - e, he, hq, (add_sub_cancel e x).symm⟩

/-- An element `x : R` is uniquely nil-clean if and only if `x` is nil-clean and its decomposition
`x = e + q` into an idempotent `e` and a nilpotent `q` is unique. -/
theorem isUniquelyNilCleanElement_iff_isNilCleanElement_and_unique {x : R} :
    IsUniquelyNilCleanElement x ↔
      Ring.IsNilCleanElement x ∧
        ∀ ⦃e₁ q₁ e₂ q₂ : R⦄, _root_.IsIdempotentElem e₁ → IsNilpotent q₁ → x = e₁ + q₁ →
          _root_.IsIdempotentElem e₂ → IsNilpotent q₂ → x = e₂ + q₂ → e₁ = e₂ ∧ q₁ = q₂ := by
  refine ⟨fun hx ↦ ⟨hx.isNilCleanElement, ?_⟩, ?_⟩
  · obtain ⟨e, _, huniq⟩ := hx
    intro e₁ q₁ e₂ q₂ he₁ hq₁ hx₁ he₂ hq₂ hx₂
    have hsub₁ : q₁ = x - e₁ := eq_sub_of_add_eq' hx₁.symm
    have hsub₂ : q₂ = x - e₂ := eq_sub_of_add_eq' hx₂.symm
    have heq : e₁ = e₂ := (huniq e₁ ⟨he₁, hsub₁ ▸ hq₁⟩).trans (huniq e₂ ⟨he₂, hsub₂ ▸ hq₂⟩).symm
    exact ⟨heq, by rw [hsub₁, hsub₂, heq]⟩
  · rintro ⟨⟨e, q, he, hq, hsum⟩, huniq⟩
    have hsub : q = x - e := eq_sub_of_add_eq' hsum.symm
    refine ⟨e, ⟨he, hsub ▸ hq⟩, fun e' ⟨he', hq'⟩ ↦ ?_⟩
    exact (huniq he' hq' (add_sub_cancel e' x).symm he hq hsum).1

variable (R) in
/-- A ring `R` is *uniquely nil-clean* (Diesl) if every element of `R` is uniquely nil-clean. -/
class IsUniquelyNilCleanRing : Prop where
  /-- Every element of a uniquely nil-clean ring has a unique nil-clean decomposition. -/
  isUniquelyNilCleanElement : ∀ x : R, IsUniquelyNilCleanElement x

/-- Characterization of `PaperLib.Ring.IsUniquelyNilCleanRing`. -/
@[grind =] theorem isUniquelyNilCleanRing_iff :
    IsUniquelyNilCleanRing R ↔ ∀ x : R, IsUniquelyNilCleanElement x :=
  ⟨fun h ↦ h.isUniquelyNilCleanElement, fun h ↦ ⟨h⟩⟩

/-- Every uniquely nil-clean ring is a nil-clean ring. -/
instance (priority := 100) IsUniquelyNilCleanRing.toIsNilCleanRing [IsUniquelyNilCleanRing R] :
    Ring.IsNilCleanRing R :=
  ⟨fun x ↦ (IsUniquelyNilCleanRing.isUniquelyNilCleanElement x).isNilCleanElement⟩

/-- Every subsingleton ring is uniquely nil-clean. -/
instance instIsUniquelyNilCleanRingOfSubsingleton [Subsingleton R] : IsUniquelyNilCleanRing R where
  isUniquelyNilCleanElement x :=
    ⟨0, ⟨_root_.IsIdempotentElem.zero,
        by rw [Subsingleton.elim (x - 0) 0]; exact IsNilpotent.zero⟩,
      fun y _ ↦ Subsingleton.elim y 0⟩
end SingleRingDefs

section RingEquivTransfer
variable {R S : Type*} [_root_.Ring R] [_root_.Ring S]
private lemma isUniquelyNilCleanElement_map (σ : R ≃+* S) {x : R}
    (hx : IsUniquelyNilCleanElement x) : IsUniquelyNilCleanElement (σ x) := by
  obtain ⟨e, ⟨he, hq⟩, huniq⟩ := hx
  refine ⟨σ e, ⟨he.map σ, by rw [← map_sub]; exact hq.map σ.toRingHom⟩, fun f ⟨hf, hqf⟩ ↦ ?_⟩
  have hsub : x - σ.symm f = σ.symm (σ x - f) := by simp [map_sub]
  have hf_eq : σ.symm f = e :=
    huniq (σ.symm f) ⟨hf.map σ.symm, hsub ▸ hqf.map σ.symm.toRingHom⟩
  simpa [hf_eq] using (σ.apply_symm_apply f).symm
end RingEquivTransfer

end Ring

section RingEquivTransferPublic
variable {R S : Type*} [_root_.Ring R] [_root_.Ring S]
/-- Ring isomorphisms preserve and reflect `PaperLib.Ring.IsUniquelyNilCleanElement`. -/
@[grind =] theorem RingEquiv.isUniquelyNilCleanElement_iff (σ : R ≃+* S) {x : R} :
    PaperLib.Ring.IsUniquelyNilCleanElement (σ x) ↔
      PaperLib.Ring.IsUniquelyNilCleanElement x :=
  ⟨fun h ↦ by simpa using PaperLib.Ring.isUniquelyNilCleanElement_map σ.symm h,
   PaperLib.Ring.isUniquelyNilCleanElement_map σ⟩

/-- Ring isomorphisms preserve and reflect `PaperLib.Ring.IsUniquelyNilCleanRing`. -/
theorem RingEquiv.isUniquelyNilCleanRing_iff (σ : R ≃+* S) :
    PaperLib.Ring.IsUniquelyNilCleanRing R ↔ PaperLib.Ring.IsUniquelyNilCleanRing S :=
  ⟨fun h ↦ ⟨fun y ↦ by
      simpa using
        (RingEquiv.isUniquelyNilCleanElement_iff σ (x :=
            σ.symm y)).mpr (h.isUniquelyNilCleanElement (σ.symm y))⟩,
   fun h ↦ ⟨fun x ↦
      (RingEquiv.isUniquelyNilCleanElement_iff σ (x := x)).mp (h.isUniquelyNilCleanElement (σ x))⟩⟩
end RingEquivTransferPublic

namespace Ring

/-! ### 2. Boolean Ring Properties and Clean–Semipotent Hierarchy -/

section BooleanRingProps
variable {R : Type*} [_root_.Ring R]
private lemma eq_zero_of_isIdempotentElem_of_isNilpotent {x : R} (hx : _root_.IsIdempotentElem x)
    (hn : IsNilpotent x) : x = 0 := by
  obtain ⟨k, hk⟩ := hn
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [pow_zero] at hk
    have _ : Subsingleton R := subsingleton_of_zero_eq_one hk.symm
    exact Subsingleton.elim x 0
  · rwa [hx.pow_eq hk_pos.ne'] at hk

variable (R) in
/-- Bundled `BooleanRing` structure constructed from `[Ring R] [PaperLib.Ring.IsBoolean R]` (kept
as a `def` rather than a global `instance` to avoid `CommRing` diamonds). -/
@[expose, instance_reducible]
def IsBoolean.toBooleanRing [IsBoolean R] : _root_.BooleanRing R :=
  { ‹_root_.Ring R› with isIdempotentElem := IsBoolean.isIdempotentElem }

section WithBoolean
variable [IsBoolean R]
/-- In any Boolean ring, `2 = 0`. -/
theorem IsBoolean.two_eq_zero : (2 : R) = 0 := by
  let _ : _root_.BooleanRing R := IsBoolean.toBooleanRing R
  rw [← one_add_one_eq_two]; exact _root_.BooleanRing.add_self (1 : R)

/-- In any Boolean ring, `-x = x` for every element `x`. -/
theorem IsBoolean.neg_eq_self (x : R) : -x = x := by
  let _ : _root_.BooleanRing R := IsBoolean.toBooleanRing R; exact _root_.BooleanRing.neg_eq x

/-- Every Boolean ring is commutative (`x * y = y * x`). -/
theorem IsBoolean.mul_comm (x y : R) : x * y = y * x := by
  let _ : _root_.BooleanRing R := IsBoolean.toBooleanRing R
  exact (_root_.BooleanRing.add_eq_zero' (x * y) (y * x)).mp (_root_.BooleanRing.mul_add_mul x y)

/-- In any Boolean ring, every unit equals `1`. -/
theorem IsBoolean.eq_one_of_isUnit {u : R} (hu : IsUnit u) : u = 1 :=
  (_root_.IsIdempotentElem.iff_eq_one_of_isUnit hu).mp (IsBoolean.isIdempotentElem u)

/-- Every Boolean ring is reduced: every nilpotent element equals `0`. -/
theorem IsBoolean.eq_zero_of_isNilpotent {q : R} (hq : IsNilpotent q) : q = 0 :=
  eq_zero_of_isIdempotentElem_of_isNilpotent (IsBoolean.isIdempotentElem q) hq

/-- Every Boolean ring is abelian (`Ring.IsIdempotentCentral`). -/
instance (priority := 100) IsBoolean.instIsIdempotentCentral : _root_.Ring.IsIdempotentCentral R :=
  ⟨fun {_} _ ↦ Subsemiring.mem_center_iff.mpr fun y ↦ IsBoolean.mul_comm y _⟩

/-- Every Boolean ring is uniquely clean via `x = (1 - x) + 1`. -/
instance (priority := 100) IsBoolean.instIsUniquelyCleanRing :
    _root_.Ring.IsUniquelyCleanRing R where
  isUniquelyCleanElem x := by
    let _ : _root_.BooleanRing R := IsBoolean.toBooleanRing R
    have hsub : x - (1 - x) = 1 := by
      calc x - (1 - x) = (x + x) - 1 := by abel
        _ = -1 := by rw [_root_.BooleanRing.add_self x, zero_sub]
        _ = 1 := _root_.BooleanRing.neg_eq 1
    refine ⟨1 - x, ⟨IsBoolean.isIdempotentElem (1 - x), hsub.symm ▸ isUnit_one⟩,
      fun e ⟨_, hu⟩ ↦ ?_⟩
    have hxe : x - e = 1 := IsBoolean.eq_one_of_isUnit hu
    calc e = -e := (_root_.BooleanRing.neg_eq e).symm
      _ = 1 - x := by rw [← hxe]; abel

/-- Every Boolean ring is uniquely nil-clean via `x = x + 0`. -/
instance (priority := 100) IsBoolean.instIsUniquelyNilCleanRing : IsUniquelyNilCleanRing R where
  isUniquelyNilCleanElement x :=
    ⟨x, ⟨IsBoolean.isIdempotentElem x, by rw [sub_self]; exact IsNilpotent.zero⟩,
      fun e ⟨_, hq⟩ ↦ (sub_eq_zero.mp (IsBoolean.eq_zero_of_isNilpotent hq)).symm⟩
end WithBoolean
end BooleanRingProps

section SemipotentHierarchy
variable {R : Type*} [_root_.Ring R]

/-- Every nil-clean ring is a clean ring (`x = (1 - e) + ((n - 1) + 2 * e)`). -/
instance (priority := 100) IsNilCleanRing.toIsCleanRing [Ring.IsNilCleanRing R] :
    _root_.Ring.IsCleanRing R :=
  ⟨Ring.IsNilCleanRing.exists_isIdempotentElem_isUnit_add⟩

end SemipotentHierarchy
end Ring

/-! ### 3. Peirce Shear Centrality and Diesl's Structure Theorem -/

namespace IsIdempotentElem
section Centrality
variable {R : Type*} [_root_.Ring R]

private lemma isNilpotent_one_sub_mul_mul {e : R} (he : _root_.IsIdempotentElem e) (r : R) :
    IsNilpotent ((1 - e) * r * e) :=
  ⟨2, by
    rw [sq]
    calc ((1 - e) * r * e) * ((1 - e) * r * e)
        = (1 - e) * r * (e * (1 - e)) * r * e := by simp only [mul_assoc]
      _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul, zero_mul]⟩

private lemma isNilpotent_mul_mul_one_sub {e : R} (he : _root_.IsIdempotentElem e) (r : R) :
    IsNilpotent (e * r * (1 - e)) :=
  ⟨2, by
    rw [sq]
    calc (e * r * (1 - e)) * (e * r * (1 - e))
        = e * r * ((1 - e) * e) * r * (1 - e) := by simp only [mul_assoc]
      _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]⟩

/-- An idempotent `e : R` is uniquely nil-clean if and only if `e` belongs to
`Subring.center R`. -/
theorem isUniquelyNilCleanElement_iff_mem_center {e : R} (he : _root_.IsIdempotentElem e) :
    PaperLib.Ring.IsUniquelyNilCleanElement e ↔ e ∈ Subring.center R := by
  refine ⟨fun h ↦ Subring.mem_center_iff.mpr fun r ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e₀, _, huniq⟩ := h
    have he_e₀ : e = e₀ := huniq e ⟨he, by rw [sub_self]; exact IsNilpotent.zero⟩
    have hsub₁ : e - _root_.IsIdempotentElem.rightShear e (-r) = (1 - e) * r * e := by
      rw [_root_.IsIdempotentElem.rightShear_def]; noncomm_ring
    have hr₁ : _root_.IsIdempotentElem.rightShear e (-r) = e :=
      (huniq (_root_.IsIdempotentElem.rightShear e (-r))
        ⟨he.isIdempotentElem_rightShear (-r), hsub₁ ▸ isNilpotent_one_sub_mul_mul he r⟩).trans
        he_e₀.symm
    have hq₁ : (1 - e) * r * e = 0 := by rw [← hsub₁, hr₁, sub_self]
    have hsub₂ : e - _root_.IsIdempotentElem.leftShear e (-r) = e * r * (1 - e) := by
      rw [_root_.IsIdempotentElem.leftShear_def]; noncomm_ring
    have hr₂ : _root_.IsIdempotentElem.leftShear e (-r) = e :=
      (huniq (_root_.IsIdempotentElem.leftShear e (-r))
        ⟨he.isIdempotentElem_leftShear (-r), hsub₂ ▸ isNilpotent_mul_mul_one_sub he r⟩).trans
        he_e₀.symm
    have hq₂ : e * r * (1 - e) = 0 := by rw [← hsub₂, hr₂, sub_self]
    have h1 : r * e - e * r * e = 0 := by simpa only [sub_mul, one_mul] using hq₁
    have h2 : e * r - e * r * e = 0 := by simpa only [mul_sub, mul_one] using hq₂
    exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm
  · refine ⟨e, ⟨he, by rw [sub_self]; exact IsNilpotent.zero⟩, fun f ⟨hf, hb⟩ ↦ ?_⟩
    have hce_f : Commute e f := (Subring.mem_center_iff.mp h f).symm
    have hce_b : Commute e (e - f) := (Subring.mem_center_iff.mp h (e - f)).symm
    have hp₁_idem : _root_.IsIdempotentElem ((1 - e) * f) :=
      he.one_sub.mul_of_commute ((Commute.one_left f).sub_left hce_f) hf
    have hp₁_eq : (1 - e) * f = -((1 - e) * (e - f)) := by
      calc (1 - e) * f = (1 - e) * e - (1 - e) * (e - f) := by noncomm_ring
        _ = -((1 - e) * (e - f)) := by rw [he.one_sub_mul_self, zero_sub]
    have hp₁_nil : IsNilpotent ((1 - e) * f) :=
      hp₁_eq ▸ (((Commute.one_left (e - f)).sub_left hce_b).isNilpotent_mul_left hb).neg
    have hp₁_zero : (1 - e) * f = 0 :=
      PaperLib.Ring.eq_zero_of_isIdempotentElem_of_isNilpotent hp₁_idem hp₁_nil
    have hp₂_idem : _root_.IsIdempotentElem (e * (1 - f)) :=
      he.mul_of_commute ((Commute.one_right e).sub_right hce_f) hf.one_sub
    have hp₂_eq : e * (1 - f) = e * (e - f) := by
      rw [mul_sub, mul_one, mul_sub, he.eq]
    have hp₂_nil : IsNilpotent (e * (1 - f)) := hp₂_eq ▸ hce_b.isNilpotent_mul_left hb
    have hp₂_zero : e * (1 - f) = 0 :=
      PaperLib.Ring.eq_zero_of_isIdempotentElem_of_isNilpotent hp₂_idem hp₂_nil
    have hf_ef : f = e * f := sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hp₁_zero)
    have he_ef : e = e * f := sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hp₂_zero)
    exact hf_ef.trans he_ef.symm

/-- Commutativity spelling of
`PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center`. -/
theorem isUniquelyNilCleanElement_iff_commute {e : R} (he : _root_.IsIdempotentElem e) :
    PaperLib.Ring.IsUniquelyNilCleanElement e ↔ ∀ r : R, Commute e r := by
  rw [isUniquelyNilCleanElement_iff_mem_center he, Subring.mem_center_iff]
  exact ⟨fun h r ↦ (h r).symm, fun h r ↦ (h r).symm⟩

end Centrality
end IsIdempotentElem

/-- **Idempotent lifting modulo a nil two-sided ideal**: for any nil two-sided ideal `I : Ideal R`,
every idempotent in the quotient `R ⧸ I` lifts to an idempotent of `R`. -/
theorem Ideal.exists_isIdempotentElem_mk_eq_of_isNil {R : Type*} [_root_.Ring R]
    (I : _root_.Ideal R) [I.IsTwoSided] (hI : ∀ x ∈ I, IsNilpotent x) {ebar : R ⧸ I}
    (he : _root_.IsIdempotentElem ebar) :
    ∃ e : R, _root_.IsIdempotentElem e ∧ _root_.Ideal.Quotient.mk I e = ebar := by
  obtain ⟨a, rfl⟩ := _root_.Ideal.Quotient.mk_surjective ebar
  have ha : a ^ 2 - a ∈ I := by
    rw [← _root_.Ideal.Quotient.eq_zero_iff_mem, map_sub, sq, map_mul, he.eq, sub_self]
  obtain ⟨e, he_idem, _, he_mod⟩ := Ring.exists_isIdempotentElem_sub_mem_of_isNil I hI ha
  exact ⟨e, he_idem, _root_.Ideal.Quotient.eq.mpr he_mod⟩

namespace Ring
section StructureTheorems
variable {R : Type*} [_root_.Ring R]
/-- Every uniquely nil-clean ring is abelian (`Ring.IsIdempotentCentral`). -/
instance (priority := 100) IsUniquelyNilCleanRing.toIsIdempotentCentral
    [IsUniquelyNilCleanRing R] : _root_.Ring.IsIdempotentCentral R :=
  ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr <| Subring.mem_center_iff.mp <|
    (PaperLib.IsIdempotentElem.isUniquelyNilCleanElement_iff_mem_center he).mp
      (IsUniquelyNilCleanRing.isUniquelyNilCleanElement e)⟩

/-- Every uniquely nil-clean ring is strongly nil-clean. -/
instance (priority := 100) IsUniquelyNilCleanRing.toIsStronglyNilCleanRing
    [IsUniquelyNilCleanRing R] : Ring.IsStronglyNilCleanRing R where
  isStronglyNilCleanElement x := by
    obtain ⟨e, n, he, hn, hx⟩ :=
      (IsUniquelyNilCleanRing.isUniquelyNilCleanElement x).isNilCleanElement
    exact ⟨e, n, he, hn, _root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem he n, hx⟩

private lemma eq_zero_of_isIdempotentElem_of_mem_jacobson {g : R} (hg : _root_.IsIdempotentElem g)
    (hgJ : g ∈ _root_.Ring.jacobson R) : g = 0 := by
  have hu : IsUnit (1 - g) := by
    simpa [sub_eq_add_neg] using
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hgJ (-1)
  exact hu.mul_left_eq_zero.mp hg.mul_one_sub_self

private lemma isUnit_mul_add_one_sub_of_eq_sub_sq_mul [_root_.Ring.IsIdempotentCentral R]
    {a e t x y : R} (he : _root_.IsIdempotentElem e) (het : e = (a - a ^ 2) * t)
    (hxy : x * y = a - a ^ 2) : IsUnit (e * x + (1 - e)) := by
  have _ : IsDedekindFiniteMonoid R := _root_.Ring.IsIdempotentCentral.isDedekindFiniteMonoid R
  have hce : x * e = e * x :=
    (_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem he x).symm.eq
  have hprod : (e * x + (1 - e)) * (e * y * t + (1 - e)) = 1 := by
    have h11 : (e * x) * (e * y * t) = e := by
      calc (e * x) * (e * y * t)
          = e * (x * e) * y * t := by simp only [mul_assoc]
        _ = (e * e) * (x * y) * t := by rw [hce]; simp only [mul_assoc]
        _ = e * ((a - a ^ 2) * t) := by rw [he.eq, hxy, mul_assoc]
        _ = e := by rw [← het, he.eq]
    have h12 : (e * x) * (1 - e) = 0 := by rw [← hce, mul_assoc, he.mul_one_sub_self, mul_zero]
    have h21 : (1 - e) * (e * y * t) = 0 := by
      calc (1 - e) * (e * y * t) = ((1 - e) * e) * (y * t) := by simp only [mul_assoc]
        _ = 0 := by rw [he.one_sub_mul_self, zero_mul]
    calc (e * x + (1 - e)) * (e * y * t + (1 - e))
        = (e * x) * (e * y * t) + (e * x) * (1 - e) +
            ((1 - e) * (e * y * t) + (1 - e) * (1 - e)) := by rw [add_mul, mul_add, mul_add]
      _ = e + (1 - e) := by rw [h11, h12, h21, he.one_sub.eq, add_zero, zero_add]
      _ = 1 := add_sub_cancel e 1
  exact isUnit_iff_exists.mpr ⟨e * y * t + (1 - e), hprod, mul_eq_one_symm hprod⟩

private lemma isBoolean_quotient_iff (I : _root_.Ideal R) [I.IsTwoSided] :
    IsBoolean (R ⧸ I) ↔ ∀ a : R, a - a ^ 2 ∈ I := by
  rw [isBoolean_iff]
  refine ⟨fun h a ↦ ?_, fun h xbar ↦ ?_⟩
  · have ha := (h (_root_.Ideal.Quotient.mk I a)).eq
    rw [← _root_.Ideal.Quotient.eq_zero_iff_mem, map_sub, sq, map_mul, ha, sub_self]
  · obtain ⟨a, rfl⟩ := _root_.Ideal.Quotient.mk_surjective xbar
    rw [_root_.IsIdempotentElem, ← map_mul, ← sq, _root_.Ideal.Quotient.eq]
    simpa only [neg_sub] using I.neg_mem (h a)

private lemma eq_mul_of_idempotent_add_nilpotent_eq [_root_.Ring.IsIdempotentCentral R]
    {e f b c : R} (he : _root_.IsIdempotentElem e) (hf : _root_.IsIdempotentElem f)
    (hb : IsNilpotent b) (hc : IsNilpotent c) (hsum : e + b = f + c) : e = e * f := by
  let p : R := e * (1 - f)
  have hp_idem : _root_.IsIdempotentElem p :=
    he.mul_of_commute
      (_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem he (1 - f)) hf.one_sub
  have hp_e : p * e = p := by
    dsimp only [p]
    rw [mul_assoc,
      ← (_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem he (1 - f)).eq,
      ← mul_assoc, he.eq]
  have hp_eq : p * (1 + b) = p * c := by
    calc p * (1 + b) = p * e + p * b := by rw [mul_add, mul_one, hp_e]
      _ = p * (e + b) := (mul_add p e b).symm
      _ = p * (f + c) := by rw [hsum]
      _ = e * ((1 - f) * f) + p * c := by dsimp only [p]; rw [mul_add, mul_assoc]
      _ = p * c := by rw [hf.one_sub_mul_self, mul_zero, zero_add]
  obtain ⟨u, hu⟩ := hb.isUnit_one_add
  have hpc_nil : IsNilpotent (p * (u : R)) := by
    rw [hu, hp_eq]
    have hcomm_pc : Commute p c :=
      _root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem hp_idem c
    exact hcomm_pc.isNilpotent_mul_left hc
  have hp_uinv : (p * (u : R)) * (↑u⁻¹ : R) = p := by rw [mul_assoc, u.mul_inv, mul_one]
  have hcomm_uinv : Commute (p * (u : R)) (↑u⁻¹ : R) := by
    change (p * (u : R)) * (↑u⁻¹ : R) = (↑u⁻¹ : R) * (p * (u : R))
    rw [hp_uinv, ← mul_assoc,
      (_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem hp_idem (↑u⁻¹ : R)).symm.eq,
      mul_assoc, u.inv_mul, mul_one]
  have hp_nil : IsNilpotent p := hp_uinv ▸ hcomm_uinv.isNilpotent_mul_right hpc_nil
  have hp0 : e * (1 - f) = 0 := eq_zero_of_isIdempotentElem_of_isNilpotent hp_idem hp_nil
  exact sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hp0)

/-- **Diesl's Uniquely Nil-Clean Structure Theorem**: for an associative unital ring `R`, the
following three conditions are equivalent:
1. `R` is uniquely nil-clean (`PaperLib.Ring.IsUniquelyNilCleanRing R`);
2. `R` is abelian and strongly nil-clean;
3. `R` is abelian, `Ring.jacobson R` is nil, and `R ⧸ Ring.jacobson R` is Boolean. -/
theorem isUniquelyNilCleanRing_tfae_abelian :
    List.TFAE
      [IsUniquelyNilCleanRing R,
       _root_.Ring.IsIdempotentCentral R ∧ Ring.IsStronglyNilCleanRing R,
       _root_.Ring.IsIdempotentCentral R ∧ (∀ x ∈ _root_.Ring.jacobson R, IsNilpotent x) ∧
         IsBoolean (R ⧸ _root_.Ring.jacobson R)] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨inferInstance, inferInstance⟩
  tfae_have 2 → 3 := by
    rintro ⟨hab, hsnc⟩
    refine ⟨hab, fun j hj ↦ ?_, ?_⟩
    · obtain ⟨e, q, he, ⟨k, hk⟩, _, rfl⟩ := hsnc.isStronglyNilCleanElement j
      have hq_nil : IsNilpotent q := ⟨k, hk⟩
      obtain ⟨u, hu⟩ := (hq_nil.isUnit_one_add).pow (k + 1)
      have hej : e * (e + q) = e * (1 + q) := by rw [mul_add, mul_add, he.eq, mul_one]
      have hcomm : Commute e (1 + q) :=
        @_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab e he (1 + q)
      have hpow : (e * (e + q)) ^ (k + 1) = e * (u : R) := by
        rw [hej, hcomm.mul_pow, he.pow_succ_eq k, hu]
      have he_eq : e = (e * (e + q)) ^ (k + 1) * (↑u⁻¹ : R) := by
        rw [hpow, mul_assoc, u.mul_inv, mul_one]
      have heJ : e ∈ _root_.Ring.jacobson R := by
        rw [he_eq]
        exact _root_.Ideal.mul_mem_right _ _
          (_root_.Ideal.pow_mem_of_mem _ (_root_.Ideal.mul_mem_left _ e hj)
            (k + 1) (Nat.succ_pos k))
      rw [eq_zero_of_isIdempotentElem_of_mem_jacobson he heJ, zero_add]
      exact hq_nil
    · rw [isBoolean_quotient_iff]
      intro a
      by_contra ha
      have hsemi : IsSemipotentRing R := inferInstance
      obtain ⟨t, he0, he⟩ := (isSemipotentRing_iff_exists_mul_right.mp hsemi) (a - a ^ 2) ha
      let e : R := (a - a ^ 2) * t
      let v₁ : R := e * a + (1 - e)
      let v₂ : R := e * (1 - a) + (1 - e)
      have hv₁ : IsUnit v₁ :=
        isUnit_mul_add_one_sub_of_eq_sub_sq_mul he rfl (by noncomm_ring : a * (1 - a) = a - a ^ 2)
      have hv₂ : IsUnit v₂ :=
        isUnit_mul_add_one_sub_of_eq_sub_sq_mul he rfl (by noncomm_ring : (1 - a) * a = a - a ^ 2)
      obtain ⟨n, hn, hv₁_eq⟩ :=
        (Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit hv₁).mp
          (hsnc.isStronglyNilCleanElement v₁)
      have hn_eq : -(v₁ - 1) = e * (1 - a) := by dsimp only [v₁]; noncomm_ring
      have hv₁_sub : n = v₁ - 1 := eq_sub_of_add_eq' hv₁_eq.symm
      obtain ⟨k, hk⟩ := (hv₁_sub ▸ hn).neg
      rw [hn_eq] at hk
      have hk1 : (e * (1 - a)) ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
      have hv₂e : v₂ * e = e * (1 - a) := by
        dsimp only [v₂]
        rw [add_mul, he.one_sub_mul_self, add_zero, mul_assoc,
          (@_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem
            R _ hab e he (1 - a)).symm.eq,
          ← mul_assoc, he.eq]
      have hcomm_v₂e : Commute v₂ e :=
        (@_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab e he v₂).symm
      have hzero : v₂ ^ (k + 1) * e = 0 := by
        calc v₂ ^ (k + 1) * e = v₂ ^ (k + 1) * e ^ (k + 1) := by rw [he.pow_succ_eq k]
          _ = (v₂ * e) ^ (k + 1) := (hcomm_v₂e.mul_pow (k + 1)).symm
          _ = 0 := by rw [hv₂e, hk1]
      exact he0 ((hv₂.pow (k + 1)).mul_right_eq_zero.mp hzero)
  tfae_have 3 → 1 := by
    rintro ⟨hab, hJnil, hbool⟩
    have hsq : ∀ a : R, a ^ 2 - a ∈ _root_.Ring.jacobson R := fun a ↦ by
      simpa only [neg_sub] using
        (_root_.Ring.jacobson R).neg_mem
          ((isBoolean_quotient_iff (_root_.Ring.jacobson R)).mp hbool a)
    have hsnc : Ring.IsStronglyNilCleanRing R :=
      Ring.isStronglyNilCleanRing_of_sq_sub_self_mem_of_isNil
        (_root_.Ring.jacobson R) hJnil hsq
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨e, n, he, hn, _, hx⟩ := hsnc.isStronglyNilCleanElement x
    have hsub : n = x - e := eq_sub_of_add_eq' hx.symm
    refine ⟨e, ⟨he, hsub ▸ hn⟩, fun f ⟨hf, hxf⟩ ↦ ?_⟩
    have hsum : f + (x - f) = e + (x - e) := by rw [add_sub_cancel, add_sub_cancel]
    have hfe : f = f * e := eq_mul_of_idempotent_add_nilpotent_eq hf he hxf (hsub ▸ hn) hsum
    have hef : e = e * f :=
      eq_mul_of_idempotent_add_nilpotent_eq he hf (hsub ▸ hn) hxf hsum.symm
    have hcomm : f * e = e * f :=
      (@_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab e he f).symm.eq
    exact hfe.trans (hcomm.trans hef.symm)
  tfae_finish

/-- Every uniquely nil-clean ring is also a uniquely clean ring. -/
instance (priority := 100) IsUniquelyNilCleanRing.toIsUniquelyCleanRing
    [IsUniquelyNilCleanRing R] : _root_.Ring.IsUniquelyCleanRing R := by
  obtain ⟨hab, hJnil, hbool⟩ :=
    ((isUniquelyNilCleanRing_tfae_abelian (R := R)).out 1 3).mp ‹_›
  exact _root_.Ring.isUniquelyCleanRing_iff_isIdempotentCentral_and_exists_sub_mem_jacobson.mpr
    ⟨hab, fun x ↦ by
      obtain ⟨e, he_idem, he_mk⟩ :=
        PaperLib.Ideal.exists_isIdempotentElem_mk_eq_of_isNil (_root_.Ring.jacobson R) hJnil
          (IsBoolean.isIdempotentElem (_root_.Ideal.Quotient.mk (_root_.Ring.jacobson R) x))
      exact ⟨e, he_idem, _root_.Ideal.Quotient.eq.mp he_mk.symm⟩⟩

end StructureTheorems
end Ring

/-! ### 4. Concrete `[Nontrivial]` Separation Witnesses -/

/-- `ZMod 2` is a Boolean ring (`x * x = x` for every `x : ZMod 2`). -/
instance ZMod.instIsBooleanTwo : PaperLib.Ring.IsBoolean (_root_.ZMod 2) where
  isIdempotentElem x := by rw [_root_.IsIdempotentElem]; fin_cases x <;> rfl

/-- `ZMod 4` is a nontrivial ring that is both uniquely nil-clean and uniquely clean yet is not
Boolean (`2 ^ 2 = 0 ≠ 2`). -/
theorem ZMod.isUniquelyNilCleanRing_and_not_isBoolean_four :
    Nontrivial (_root_.ZMod 4) ∧
      PaperLib.Ring.IsUniquelyNilCleanRing (_root_.ZMod 4) ∧
      _root_.Ring.IsUniquelyCleanRing (_root_.ZMod 4) ∧
      ¬ PaperLib.Ring.IsBoolean (_root_.ZMod 4) := by
  have hunc : PaperLib.Ring.IsUniquelyNilCleanRing (_root_.ZMod 4) :=
    ((PaperLib.Ring.isUniquelyNilCleanRing_tfae_abelian (R := _root_.ZMod 4)).out 2 1).mp
      (⟨inferInstance, Ring.isStronglyNilCleanRing_zmod_four.2⟩ :
        _root_.Ring.IsIdempotentCentral (_root_.ZMod 4) ∧
          Ring.IsStronglyNilCleanRing (_root_.ZMod 4))
  refine ⟨Ring.isStronglyNilCleanRing_zmod_four.1, hunc, inferInstance, fun hbool ↦ ?_⟩
  exact absurd (@PaperLib.Ring.IsBoolean.two_eq_zero (_root_.ZMod 4) _ hbool) (by decide)

/-- The formal power series ring `(ZMod 2)⟦X⟧` is a nontrivial uniquely clean ring that is not
uniquely nil-clean (`X ∈ Ring.jacobson (ZMod 2)⟦X⟧` is not nilpotent). -/
theorem PowerSeries.isUniquelyCleanRing_and_not_isUniquelyNilCleanRing_zmod_two :
    Nontrivial (_root_.ZMod 2)⟦X⟧ ∧
      _root_.Ring.IsUniquelyCleanRing (_root_.ZMod 2)⟦X⟧ ∧
      ¬ PaperLib.Ring.IsUniquelyNilCleanRing (_root_.ZMod 2)⟦X⟧ := by
  have hbool :
      PaperLib.Ring.IsBoolean ((_root_.ZMod 2)⟦X⟧ ⧸ _root_.Ring.jacobson (_root_.ZMod 2)⟦X⟧) :=
    (RingEquiv.isBoolean_iff (_root_.PowerSeries.quotientJacobsonRingEquiv (_root_.ZMod 2))).mpr
      inferInstance
  have huc : _root_.Ring.IsUniquelyCleanRing (_root_.ZMod 2)⟦X⟧ :=
    _root_.Ring.isUniquelyCleanRing_iff_isIdempotentCentral_and_exists_sub_mem_jacobson.mpr
      ⟨inferInstance, fun x ↦ by
        obtain ⟨e, he_idem, he_mk⟩ :=
          _root_.Ring.IsExchangeRing.exists_isIdempotentElem_mk_eq
            (_root_.Ring.jacobson (_root_.ZMod 2)⟦X⟧)
            (PaperLib.Ring.IsBoolean.isIdempotentElem
              (_root_.Ideal.Quotient.mk (_root_.Ring.jacobson (_root_.ZMod 2)⟦X⟧) x))
        exact ⟨e, he_idem, _root_.Ideal.Quotient.eq.mp he_mk.symm⟩⟩
  refine ⟨inferInstance, huc, fun hunc ↦ ?_⟩
  obtain ⟨_, hJnil, _⟩ :=
    ((PaperLib.Ring.isUniquelyNilCleanRing_tfae_abelian (R := (_root_.ZMod 2)⟦X⟧)).out 1 3).mp hunc
  have hXJ :
      (_root_.PowerSeries.X : (_root_.ZMod 2)⟦X⟧) ∈ _root_.Ring.jacobson (_root_.ZMod 2)⟦X⟧ :=
    _root_.PowerSeries.mem_jacobson_iff.mpr (by simp)
  obtain ⟨k, hk⟩ := hJnil _root_.PowerSeries.X hXJ
  have h1 : (1 : _root_.ZMod 2) = 0 := by simpa using congrArg (_root_.PowerSeries.coeff k) hk
  exact one_ne_zero h1

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is a nontrivial semipotent (and Artinian/exchange) ring that
is neither uniquely clean nor uniquely nil-clean because its idempotents are not central. -/
theorem Matrix.isSemipotentRing_and_not_isUniquelyCleanRing_two_zmod_two :
    Nontrivial (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) ∧
      IsSemipotentRing (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) ∧
      ¬ _root_.Ring.IsUniquelyCleanRing (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) ∧
      ¬ PaperLib.Ring.IsUniquelyNilCleanRing (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) := by
  have _ : IsArtinianRing (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) :=
    IsArtinianRing.of_finite (_root_.ZMod 2) (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2))
  have hnot_ab :
      ¬ _root_.Ring.IsIdempotentCentral (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) := by
    intro hab
    let E₀₀ : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2) := _root_.Matrix.single 0 0 1
    let E₀₁ : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2) := _root_.Matrix.single 0 1 1
    have hE₀₀ : _root_.IsIdempotentElem E₀₀ := by simp [E₀₀, _root_.IsIdempotentElem]
    have hcomm : E₀₀ * E₀₁ = E₀₁ * E₀₀ :=
      (@_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem
        _ _ hab E₀₀ hE₀₀ E₀₁).eq
    have h01 : (E₀₀ * E₀₁) 0 1 = 1 := by simp [E₀₀, E₀₁]
    rw [hcomm] at h01
    simp [E₀₀, E₀₁] at h01
  exact ⟨inferInstance, inferInstance, fun h ↦ hnot_ab h.isIdempotentCentral,
    fun h ↦ hnot_ab h.toIsIdempotentCentral⟩

/-- `ℤ` is not a semipotent ring (`2 ∉ Ring.jacobson ℤ`, yet `2ℤ` contains no nonzero idempotent).
-/
theorem Int.not_isSemipotentRing : ¬ IsSemipotentRing ℤ := by
  intro h
  have h2J : (2 : ℤ) ∉ _root_.Ring.jacobson ℤ := fun hmem ↦ by
    have hu : IsUnit (1 + (1 : ℤ) * 2) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem 1
    rcases _root_.Int.isUnit_iff.mp hu with h1 | hm1 <;> omega
  obtain ⟨t, he0, he⟩ := (isSemipotentRing_iff_exists_mul_right.mp h) 2 h2J
  rcases _root_.IsIdempotentElem.iff_eq_zero_or_one.mp he with h0 | h1
  · exact he0 h0
  · omega

end PaperLib
