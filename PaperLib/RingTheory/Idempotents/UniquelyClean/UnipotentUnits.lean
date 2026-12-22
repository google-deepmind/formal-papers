module

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.LinearAlgebra.Matrix.NilClean.Ring
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.MonoidAlgebra.Exactness
public import TauCeti.GroupTheory.LocallyFinite

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.Idempotents.Corner.Jacobson

/-!
# Rings with Unipotent Units and Connell's Nil Augmentation Ideal Theorem

This module develops Danchev–Lam's theory of $UU$-rings (unital associative rings in which every
unit is unipotent, i.e. $R^\times = 1 + \mathrm{nil}(R)$) together with Connell's nil augmentation
ideal theorem for group algebras of locally finite $p$-groups:

* `PaperLib.Ring.IsUURing`, `PaperLib.Ring.isUURing_iff`,
  `PaperLib.Ring.isUURing_iff_forall_isUnipotentElement`,
  `PaperLib.Ring.isUURing_iff_setOf_isUnit_eq`: the class of $UU$-rings and its elementwise and
  setwise characterizations.
* `PaperLib.Ring.IsUURing.isNilpotent_two`, `PaperLib.Ring.IsUURing.two_mem_jacobson`,
  `PaperLib.Ring.isUURing_quotient_iff_of_isNil`,
  `PaperLib.Ring.isUURing_iff_jacobson_isNil_and_quotient`: nilpotency and Jacobson-radical
  membership of $2$, invariance under quotients by nil two-sided ideals, and the Jacobson-radical
  characterization.
* `PaperLib.Ring.IsIdempotentCentral.of_nonUnitalRingHom_injective`,
  `PaperLib.Ring.IsUURing.of_nonUnitalRingHom_injective`, `PaperLib.Subring.instIsUURing`,
  `PaperLib.IsIdempotentElem.instIsUURingCorner`, `PaperLib.Prod.isUURing_iff`,
  `PaperLib.Pi.forall_isUURing_of_isUURing`, `PaperLib.Pi.isUURing_iff`: inheritance of abelianity
  and the $UU$-property along injective non-unital ring homomorphisms (even when the identity maps
  to a proper idempotent), unital subrings, idempotent corners, and products.
* `PaperLib.PowerSeries.isUURing_iff_subsingleton`, `PaperLib.PowerSeries.not_isUURing`,
  `PaperLib.Polynomial.isUURing_iff`, `PaperLib.Matrix.isUURing_upperTriangularSubring_iff`: formal
  power series, commutative polynomial extensions, and upper-triangular matrix subrings.
* `PaperLib.MonoidAlgebra.isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup`,
  `PaperLib.MonoidAlgebra.isUURing_of_isLocallyFinite_of_isPGroup_two`: Connell's nil augmentation
  ideal theorem over locally finite $p$-groups and its $UU$ consequence for locally finite
  $2$-groups.
* `PaperLib.ZMod.instIsUURingTwoPow`, `PaperLib.ZMod.not_isUURing_pi_two_pow_succ`,
  `PaperLib.Matrix.isUURing_and_not_isIdempotentCentral_upperTriangular_two_zmod_two`,
  `PaperLib.MonoidAlgebra.exists_not_isNilpotent_mem_ker_augmentation_zmod_two_zmod_three`:
  concrete nontrivial witnesses and hypothesis-sharpness counterexamples.

## Main definitions

* `PaperLib.Ring.IsUURing`: typeclass of unital associative rings in which `u - 1` is nilpotent
  for every unit `u`.

## Main results

* `PaperLib.Ring.isUURing_iff`, `PaperLib.Ring.isUURing_iff_forall_isUnipotentElement`,
  `PaperLib.Ring.isUURing_iff_setOf_isUnit_eq`,
  `PaperLib.Ring.IsUURing.isUnipotentElement_of_isUnit`,
  `PaperLib.Ring.instIsUURingOfSubsingleton`, `PaperLib.RingEquiv.isUURing_iff`.
* `PaperLib.Ring.IsUURing.isNilpotent_two`, `PaperLib.Ring.IsUURing.two_mem_jacobson`,
  `PaperLib.Ring.isUURing_quotient_iff_of_isNil`,
  `PaperLib.Ring.isUURing_iff_jacobson_isNil_and_quotient`.
* `PaperLib.Ring.IsIdempotentCentral.of_nonUnitalRingHom_injective`,
  `PaperLib.Ring.IsUURing.of_nonUnitalRingHom_injective`, `PaperLib.Subring.instIsUURing`,
  `PaperLib.IsIdempotentElem.instIsUURingCorner`, `PaperLib.Prod.instIsUURing`,
  `PaperLib.Prod.isUURing_iff`, `PaperLib.Pi.forall_isUURing_of_isUURing`,
  `PaperLib.Pi.instIsUURing`, `PaperLib.Pi.isUURing_iff`.
* `PaperLib.PowerSeries.isUURing_iff_subsingleton`, `PaperLib.PowerSeries.not_isUURing`,
  `PaperLib.Polynomial.instIsUURing`, `PaperLib.Polynomial.isUURing_iff`,
  `PaperLib.Matrix.instIsUURingUpperTriangularSubring`,
  `PaperLib.Matrix.isUURing_upperTriangularSubring_iff`.
* `PaperLib.MonoidAlgebra.isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup`,
  `PaperLib.MonoidAlgebra.isUURing_of_isLocallyFinite_of_isPGroup_two`.
* `PaperLib.ZMod.instIsUURingTwoPow`, `PaperLib.ZMod.not_isUURing_pi_two_pow_succ`,
  `PaperLib.Matrix.isUURing_and_not_isIdempotentCentral_upperTriangular_two_zmod_two`,
  `PaperLib.MonoidAlgebra.exists_not_isNilpotent_mem_ker_augmentation_zmod_two_zmod_three`.

## Implementation notes

Plain `public section` suffices since `PaperLib.Ring.IsUURing` is `Prop`-valued.

## References

* P. V. Danchev and T. Y. Lam, *Rings with unipotent units*, Publ. Math. Debrecen **88** (2016),
  449–466, DOI `10.5486/pmd.2016.7405`.
* I. G. Connell, *On the group ring*, Canad. J. Math. **15** (1963), 650–685,
  DOI `10.4153/cjm-1963-067-0`.
* A. J. Diesl, *Nil clean rings*, J. Algebra **383** (2013), 197–211,
  DOI `10.1016/j.jalgebra.2013.02.020`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics
  **131**, Springer, New York, 2001, DOI `10.1007/978-1-4419-8616-0`.
* H. Chen, *Rings Related to Stable Range Conditions*, Series in Algebra **11**, World Scientific,
  Hackensack, NJ, 2011, DOI `10.1142/8006`.
* Jian Cui, Peter Danchev, Danya Jin, *Rings whose Nil-Clean and Clean Elements are Uniquely
  Nil-Clean*, arXiv:2307.16237 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial PowerSeries

namespace PaperLib

/-! ### 1. Definition and Characterizations of $UU$-Rings -/

namespace Ring

/-- A unital associative ring `R` is a *$UU$-ring* (a ring with unipotent units, following Danchev
and Lam) if `u - 1` is nilpotent for every unit `u` of `R`, equivalently `Rˣ = 1 + nil(R)`. -/
class IsUURing (R : Type*) [_root_.Ring R] : Prop where
  /-- For every unit `u` of `R`, `u - 1` is nilpotent. -/
  isNilpotent_sub_one_of_isUnit : ∀ ⦃u : R⦄, IsUnit u → IsNilpotent (u - 1)

section Defs

variable {R S : Type*} [_root_.Ring R] [_root_.Ring S]

/-- Unfolding characterization of `PaperLib.Ring.IsUURing`. -/
@[grind =]
theorem isUURing_iff :
    IsUURing R ↔ ∀ ⦃u : R⦄, IsUnit u → IsNilpotent (u - 1) :=
  ⟨fun h ↦ h.isNilpotent_sub_one_of_isUnit, fun h ↦ ⟨h⟩⟩

/-- In a $UU$-ring, every unit is a unipotent element (`u = 1 + q` with `q` nilpotent). -/
theorem IsUURing.isUnipotentElement_of_isUnit [IsUURing R] {u : R} (hu : IsUnit u) :
    Ring.IsUnipotentElement u :=
  Ring.isUnipotentElement_iff.mpr ⟨u - 1, IsUURing.isNilpotent_sub_one_of_isUnit hu, by abel⟩

/-- A ring `R` is a $UU$-ring if and only if every unit of `R` is a unipotent element. -/
theorem isUURing_iff_forall_isUnipotentElement :
    IsUURing R ↔ ∀ u : R, IsUnit u → Ring.IsUnipotentElement u := by
  refine ⟨fun _ u hu ↦ IsUURing.isUnipotentElement_of_isUnit hu, fun h ↦ ⟨fun u hu ↦ ?_⟩⟩
  obtain ⟨q, hq, rfl⟩ := Ring.isUnipotentElement_iff.mp (h u hu)
  rwa [add_sub_cancel_left]

/-- Exact setwise characterization `U(R) = 1 + nil(R)`: `R` is a $UU$-ring if and only if the set
of units of `R` equals `(1 + ·) '' {q : R | IsNilpotent q}`. -/
theorem isUURing_iff_setOf_isUnit_eq :
    IsUURing R ↔ {u : R | IsUnit u} = (1 + ·) '' {q : R | IsNilpotent q} := by
  rw [isUURing_iff_forall_isUnipotentElement]
  refine ⟨fun h ↦ Set.ext fun u ↦ ⟨fun hu ↦ ?_, ?_⟩, fun h u hu ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Ring.isUnipotentElement_iff.mp (h u hu)
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact hq.isUnit_one_add
  · have hmem : u ∈ (1 + ·) '' {q : R | IsNilpotent q} := h ▸ hu
    obtain ⟨q, hq, rfl⟩ := hmem
    exact Ring.isUnipotentElement_iff.mpr ⟨q, hq, rfl⟩

/-- Every subsingleton ring is a $UU$-ring. -/
instance instIsUURingOfSubsingleton [Subsingleton R] : IsUURing R :=
  ⟨fun {_} _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩

end Defs

end Ring

/-- Ring equivalences preserve and reflect `PaperLib.Ring.IsUURing`. -/
theorem RingEquiv.isUURing_iff {R S : Type*} [_root_.Ring R] [_root_.Ring S] (e : R ≃+* S) :
    Ring.IsUURing R ↔ Ring.IsUURing S := by
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_⟩, fun h ↦ ⟨fun u hu ↦ ?_⟩⟩
  · have hn : IsNilpotent (e.symm u - 1) :=
      @Ring.IsUURing.isNilpotent_sub_one_of_isUnit R _ h _ (hu.map e.symm.toRingHom)
    have hmap := hn.map e.toRingHom
    rwa [map_sub, map_one, _root_.RingEquiv.coe_toRingHom, e.apply_symm_apply] at hmap
  · have hn : IsNilpotent (e u - 1) :=
      @Ring.IsUURing.isNilpotent_sub_one_of_isUnit S _ h _ (hu.map e.toRingHom)
    have hmap := hn.map e.symm.toRingHom
    rwa [map_sub, map_one, _root_.RingEquiv.coe_toRingHom, e.symm_apply_apply] at hmap

namespace Ring

/-! ### 2. Danchev–Lam Radical, Quotient, Subring, Product, and Extension Properties -/

section RadicalAndQuotient

variable {R : Type*} [_root_.Ring R]

/-- In any $UU$-ring `R`, `2` is nilpotent (`-1` is a unit, so `(-1) - 1 = -2` is nilpotent). -/
theorem IsUURing.isNilpotent_two [IsUURing R] : IsNilpotent (2 : R) := by
  have hneg1 : (-1 : R) * (-1 : R) = 1 := by rw [neg_mul_neg, one_mul]
  have hu : IsUnit (-1 : R) := isUnit_iff_exists.mpr ⟨-1, hneg1, hneg1⟩
  have hneg : IsNilpotent (-1 - 1 : R) := IsUURing.isNilpotent_sub_one_of_isUnit hu
  have heq : (2 : R) = -(-1 - 1 : R) := by
    rw [neg_sub, sub_neg_eq_add, one_add_one_eq_two]
  rw [heq]
  exact hneg.neg

/-- In any $UU$-ring `R`, `2` belongs to the Jacobson radical `Ring.jacobson R`. -/
theorem IsUURing.two_mem_jacobson [IsUURing R] : (2 : R) ∈ _root_.Ring.jacobson R := by
  refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ?_
  have hcomm : Commute (2 : R) y := by
    rw [← one_add_one_eq_two]
    exact (Commute.one_left y).add_left (Commute.one_left y)
  exact hcomm.symm.isNilpotent_mul_left IsUURing.isNilpotent_two

/-- **Danchev–Lam Nil-Ideal Quotient Theorem**: for any nil two-sided ideal `I` of `R`, `R ⧸ I` is
a $UU$-ring if and only if `R` is a $UU$-ring. -/
theorem isUURing_quotient_iff_of_isNil (I : Ideal R) [I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) :
    IsUURing (R ⧸ I) ↔ IsUURing R := by
  refine ⟨fun hq ↦ ⟨fun u hu ↦ ?_⟩, fun hR ↦ ⟨fun ubar hubar ↦ ?_⟩⟩
  · have hubar : IsUnit (Ideal.Quotient.mk I u) := hu.map (Ideal.Quotient.mk I)
    obtain ⟨m, hm⟩ := @IsUURing.isNilpotent_sub_one_of_isUnit (R ⧸ I) _ hq _ hubar
    have hmem : (u - 1) ^ m ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, map_one, hm]
    obtain ⟨k, hk⟩ := hI _ hmem
    exact ⟨m * k, by rw [pow_mul, hk]⟩
  · obtain ⟨w, hw⟩ := hubar
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (w : R ⧸ I)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑w⁻¹ : R ⧸ I)
    have huv_mem : u * v - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hu, hv, Units.mul_inv,
        sub_self]
    have hvu_mem : v * u - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hv, hu, Units.inv_mul,
        sub_self]
    have huv_unit : IsUnit (u * v) := by
      simpa only [add_sub_cancel] using (hI _ huv_mem).isUnit_one_add
    have hvu_unit : IsUnit (v * u) := by
      simpa only [add_sub_cancel] using (hI _ hvu_mem).isUnit_one_add
    obtain ⟨a, ha⟩ := huv_unit
    obtain ⟨b, hb⟩ := hvu_unit
    have hu_unit : IsUnit u := isUnit_iff_exists_and_exists.mpr
      ⟨⟨v * ↑a⁻¹, by rw [← mul_assoc, ← ha, Units.mul_inv]⟩,
       ⟨↑b⁻¹ * v, by rw [mul_assoc, ← hb, Units.inv_mul]⟩⟩
    have hnil : IsNilpotent (u - 1) :=
      @IsUURing.isNilpotent_sub_one_of_isUnit R _ hR u hu_unit
    have hubar_eq : Ideal.Quotient.mk I u = ubar := hu.trans hw
    simpa only [map_sub, map_one, hubar_eq] using hnil.map (Ideal.Quotient.mk I)

/-- **Danchev–Lam Jacobson Radical Theorem**: `R` is a $UU$-ring if and only if the Jacobson
radical `Ring.jacobson R` is nil and `R ⧸ Ring.jacobson R` is a $UU$-ring. -/
theorem isUURing_iff_jacobson_isNil_and_quotient :
    IsUURing R ↔
      (∀ x ∈ _root_.Ring.jacobson R, IsNilpotent x) ∧ IsUURing (R ⧸ _root_.Ring.jacobson R) := by
  refine ⟨fun hR ↦ ?_, fun ⟨hJ, hq⟩ ↦
    (isUURing_quotient_iff_of_isNil (_root_.Ring.jacobson R) hJ).mp hq⟩
  have hJ : ∀ x ∈ _root_.Ring.jacobson R, IsNilpotent x := fun x hx ↦ by
    have hu : IsUnit (1 + x) := by
      simpa only [one_mul] using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx 1)
    simpa only [add_sub_cancel_left] using @IsUURing.isNilpotent_sub_one_of_isUnit R _ hR _ hu
  exact ⟨hJ, (isUURing_quotient_iff_of_isNil (_root_.Ring.jacobson R) hJ).mpr hR⟩

end RadicalAndQuotient

section NonUnitalSubring

/-- Abelianity (`Ring.IsIdempotentCentral`) descends along any injective non-unital ring
homomorphism `f : S →ₙ+* R` between unital rings, even when `f 1` is a proper idempotent of `R`. -/
theorem IsIdempotentCentral.of_nonUnitalRingHom_injective {S R : Type*} [_root_.Ring S]
    [_root_.Ring R] [_root_.Ring.IsIdempotentCentral R] (f : S →ₙ+* R)
    (hf : Function.Injective f) : _root_.Ring.IsIdempotentCentral S := by
  refine ⟨fun {p} hp ↦ Subsemiring.mem_center_iff.mpr fun s ↦ hf ?_⟩
  have hfp : _root_.IsIdempotentElem (f p) := by
    rw [_root_.IsIdempotentElem, ← map_mul, hp.eq]
  rw [map_mul, map_mul]
  exact (_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem hfp (f s)).symm.eq

/-- The $UU$-property (`PaperLib.Ring.IsUURing`) descends along any injective non-unital ring
homomorphism `f : S →ₙ+* R` between unital rings, even when `f 1` is a proper idempotent of `R`. -/
theorem IsUURing.of_nonUnitalRingHom_injective {S R : Type*} [_root_.Ring S] [_root_.Ring R]
    [IsUURing R] (f : S →ₙ+* R) (hf : Function.Injective f) : IsUURing S := by
  refine ⟨fun v hv ↦ ?_⟩
  obtain ⟨w, hw⟩ := hv
  let e : R := f 1
  have he : _root_.IsIdempotentElem e := by
    change f 1 * f 1 = f 1
    rw [← map_mul, one_mul]
  have hmul_right (s : S) : f s * (1 - e) = 0 := by
    rw [mul_sub, mul_one, ← map_mul, mul_one, sub_self]
  have hmul_left (s : S) : (1 - e) * f s = 0 := by
    rw [sub_mul, one_mul, ← map_mul, one_mul, sub_self]
  let u : R := f (w : S) + (1 - e)
  let u' : R := f (↑w⁻¹ : S) + (1 - e)
  have huu' : u * u' = 1 := by
    change (f (w : S) + (1 - e)) * (f (↑w⁻¹ : S) + (1 - e)) = 1
    rw [add_mul, mul_add, mul_add, ← map_mul, Units.mul_inv, hmul_right, hmul_left,
      he.one_sub.eq, add_zero, zero_add]
    exact add_sub_cancel e 1
  have hu'u : u' * u = 1 := by
    change (f (↑w⁻¹ : S) + (1 - e)) * (f (w : S) + (1 - e)) = 1
    rw [add_mul, mul_add, mul_add, ← map_mul, Units.inv_mul, hmul_right, hmul_left,
      he.one_sub.eq, add_zero, zero_add]
    exact add_sub_cancel e 1
  have hu_unit : IsUnit u := isUnit_iff_exists.mpr ⟨u', huu', hu'u⟩
  have hsub : u - 1 = f (v - 1) := by
    rw [← hw]
    change f (w : S) + (1 - f 1) - 1 = f ((w : S) - 1)
    rw [map_sub]
    abel
  obtain ⟨k, hk⟩ := IsUURing.isNilpotent_sub_one_of_isUnit hu_unit
  rw [hsub] at hk
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero] at hk
    have hsubR : Subsingleton R := subsingleton_of_zero_eq_one hk.symm
    have hsubS : Subsingleton S := hf.subsingleton
    exact ⟨1, Subsingleton.elim _ _⟩
  · have hmap_pow : ∀ d : ℕ, f ((v - 1) ^ (d + 1)) = f (v - 1) ^ (d + 1) := by
      intro d
      induction d with
      | zero => rw [pow_one, pow_one]
      | succ d ih => rw [pow_succ _ (d + 1), map_mul, ih, ← pow_succ]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    refine ⟨d + 1, hf ?_⟩
    rw [hmap_pow d, hk, map_zero]

end NonUnitalSubring

end Ring

/-- Every unital subring `S` of a $UU$-ring `R` is a $UU$-ring. -/
instance Subring.instIsUURing {R : Type*} [_root_.Ring R] [Ring.IsUURing R] (S : _root_.Subring R) :
    Ring.IsUURing S :=
  Ring.IsUURing.of_nonUnitalRingHom_injective S.subtype.toNonUnitalRingHom Subtype.val_injective

/-- Every idempotent corner `e R e` of a $UU$-ring `R` is a $UU$-ring. -/
instance IsIdempotentElem.instIsUURingCorner {R : Type*} [_root_.Ring R] [Ring.IsUURing R] {e : R}
    (he : _root_.IsIdempotentElem e) : Ring.IsUURing he.Corner :=
  Ring.IsUURing.of_nonUnitalRingHom_injective
    { toFun := fun x ↦ x.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
    Subtype.val_injective

section Products

/-- Binary direct products of $UU$-rings are $UU$-rings. -/
instance Prod.instIsUURing {R₁ R₂ : Type*} [_root_.Ring R₁] [_root_.Ring R₂]
    [Ring.IsUURing R₁] [Ring.IsUURing R₂] : Ring.IsUURing (R₁ × R₂) where
  isNilpotent_sub_one_of_isUnit {u} hu := by
    obtain ⟨k₁, hk₁⟩ := Ring.IsUURing.isNilpotent_sub_one_of_isUnit
      (hu.map (RingHom.fst R₁ R₂))
    obtain ⟨k₂, hk₂⟩ := Ring.IsUURing.isNilpotent_sub_one_of_isUnit
      (hu.map (RingHom.snd R₁ R₂))
    refine ⟨k₁ + k₂, _root_.Prod.ext ?_ ?_⟩
    · exact pow_eq_zero_of_le (Nat.le_add_right k₁ k₂) hk₁
    · exact pow_eq_zero_of_le (Nat.le_add_left k₂ k₁) hk₂

/-- A binary direct product `R₁ × R₂` is a $UU$-ring if and only if both `R₁` and `R₂` are
$UU$-rings. -/
theorem Prod.isUURing_iff {R₁ R₂ : Type*} [_root_.Ring R₁] [_root_.Ring R₂] :
    Ring.IsUURing (R₁ × R₂) ↔ Ring.IsUURing R₁ ∧ Ring.IsUURing R₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · exact @Ring.IsUURing.of_nonUnitalRingHom_injective R₁ (R₁ × R₂) _ _ h
      ((NonUnitalRingHom.id R₁).prod 0) fun _ _ hxy ↦ congrArg _root_.Prod.fst hxy
  · exact @Ring.IsUURing.of_nonUnitalRingHom_injective R₂ (R₁ × R₂) _ _ h
      ((0 : R₂ →ₙ+* R₁).prod (NonUnitalRingHom.id R₂)) fun _ _ hxy ↦ congrArg _root_.Prod.snd hxy

/-- Over any (possibly infinite) index type `ι`, if `∀ i, R i` is a $UU$-ring, then each factor
`R i` is a $UU$-ring. -/
theorem Pi.forall_isUURing_of_isUURing {ι : Type*} {R : ι → Type*} [∀ i, _root_.Ring (R i)]
    (h : Ring.IsUURing (∀ i, R i)) (i : ι) : Ring.IsUURing (R i) := by
  classical
  let singleHom : R i →ₙ+* ∀ j, R j :=
    { toFun := _root_.Pi.single i
      map_zero' := _root_.Pi.single_zero i
      map_add' := fun x y ↦ _root_.Pi.single_add i x y
      map_mul' := fun x y ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [_root_.Pi.single_eq_of_ne hj] }
  refine @Ring.IsUURing.of_nonUnitalRingHom_injective (R i) (∀ j, R j) _ _ h singleHom
    fun x y hxy ↦ ?_
  have hxy_i : _root_.Pi.single (M := R) i x i = _root_.Pi.single (M := R) i y i :=
    congrFun hxy i
  simpa only [_root_.Pi.single_eq_same] using hxy_i

/-- Finite indexed direct products of $UU$-rings are $UU$-rings. -/
instance Pi.instIsUURing {ι : Type*} {R : ι → Type*} [∀ i, _root_.Ring (R i)] [Finite ι]
    [∀ i, Ring.IsUURing (R i)] : Ring.IsUURing (∀ i, R i) where
  isNilpotent_sub_one_of_isUnit {u} hu := by
    have hu_coord (i : ι) : IsUnit (u i) := hu.map (_root_.Pi.evalRingHom R i)
    choose k hk using fun i ↦ Ring.IsUURing.isNilpotent_sub_one_of_isUnit (hu_coord i)
    let _ := Fintype.ofFinite ι
    refine ⟨∑ i : ι, k i, ?_⟩
    ext i
    rw [_root_.Pi.pow_apply, _root_.Pi.zero_apply]
    exact pow_eq_zero_of_le (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j))
      (Finset.mem_univ i)) (hk i)

/-- Over a finite index type `ι`, `∀ i, R i` is a $UU$-ring if and only if each `R i` is a
$UU$-ring. -/
theorem Pi.isUURing_iff {ι : Type*} {R : ι → Type*} [∀ i, _root_.Ring (R i)] [Finite ι] :
    Ring.IsUURing (∀ i, R i) ↔ ∀ i, Ring.IsUURing (R i) :=
  ⟨Pi.forall_isUURing_of_isUURing, fun _ ↦ inferInstance⟩

end Products

/-! ### 3. Power Series, Polynomials, and Upper-Triangular Matrices -/

namespace PowerSeries

/-- Over any ring `R`, the formal power series ring `R⟦X⟧` is a $UU$-ring if and only if `R` is a
subsingleton (`1 + X` is always a unit in `R⟦X⟧`, while `X` is nilpotent only when `1 = 0`). -/
theorem isUURing_iff_subsingleton {R : Type*} [_root_.Ring R] :
    Ring.IsUURing R⟦X⟧ ↔ Subsingleton R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hu : IsUnit (1 + _root_.PowerSeries.X : R⟦X⟧) := by
    rw [_root_.PowerSeries.isUnit_iff_constantCoeff, map_add, map_one,
      ← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.PowerSeries.coeff_zero_X,
      add_zero]
    exact isUnit_one
  obtain ⟨k, hk⟩ := @Ring.IsUURing.isNilpotent_sub_one_of_isUnit R⟦X⟧ _ h _ hu
  rw [add_sub_cancel_left] at hk
  have h10 : (1 : R) = 0 := by
    have hc := congrArg (_root_.PowerSeries.coeff k) hk
    simpa only [_root_.PowerSeries.coeff_X_pow_self, map_zero] using hc
  exact subsingleton_of_zero_eq_one h10.symm

/-- Over any nontrivial ring `R`, the formal power series ring `R⟦X⟧` is never a $UU$-ring. -/
theorem not_isUURing {R : Type*} [_root_.Ring R] [Nontrivial R] : ¬ Ring.IsUURing R⟦X⟧ := by
  rw [isUURing_iff_subsingleton]
  exact not_subsingleton R

end PowerSeries

namespace Polynomial

/-- Over a commutative $UU$-ring `R`, the polynomial ring `R[X]` is a $UU$-ring. -/
instance instIsUURing {R : Type*} [CommRing R] [Ring.IsUURing R] : Ring.IsUURing R[X] where
  isNilpotent_sub_one_of_isUnit {f} hf := by
    obtain ⟨hc0, hci⟩ := _root_.Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp hf
    rw [_root_.Polynomial.isNilpotent_iff]
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · rw [_root_.Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero]
      exact Ring.IsUURing.isNilpotent_sub_one_of_isUnit hc0
    · rw [_root_.Polynomial.coeff_sub, _root_.Polynomial.coeff_one, ite_eq_right hi, sub_zero]
      exact hci i hi

/-- Over a commutative ring `R`, `R[X]` is a $UU$-ring if and only if `R` is a $UU$-ring. -/
theorem isUURing_iff {R : Type*} [CommRing R] :
    Ring.IsUURing R[X] ↔ Ring.IsUURing R :=
  ⟨fun h ↦ @Ring.IsUURing.of_nonUnitalRingHom_injective R R[X] _ _ h
    _root_.Polynomial.C.toNonUnitalRingHom _root_.Polynomial.C_injective, fun _ ↦ inferInstance⟩

end Polynomial

namespace Matrix

/-- Over any $UU$-ring `R` and any finite linearly ordered index type `n`, the upper-triangular
matrix subring `Matrix.upperTriangularSubring n R` is a $UU$-ring. -/
instance instIsUURingUpperTriangularSubring {n R : Type*} [Fintype n] [LinearOrder n]
    [_root_.Ring R] [Ring.IsUURing R] :
    Ring.IsUURing (_root_.Matrix.upperTriangularSubring n R) where
  isNilpotent_sub_one_of_isUnit {M} hM := by
    obtain ⟨U, hU⟩ := hM
    let Uval : _root_.Matrix n n R := (U : _root_.Matrix.upperTriangularSubring n R).val
    let Vval : _root_.Matrix n n R := ((↑U⁻¹ : _root_.Matrix.upperTriangularSubring n R)).val
    have hUtri : Uval.IsUpperTriangular :=
      _root_.Matrix.mem_upperTriangularSubring.mp
        (U : _root_.Matrix.upperTriangularSubring n R).property
    have hVtri : Vval.IsUpperTriangular :=
      _root_.Matrix.mem_upperTriangularSubring.mp
        ((↑U⁻¹ : _root_.Matrix.upperTriangularSubring n R)).property
    have hMtri : M.val.IsUpperTriangular := _root_.Matrix.mem_upperTriangularSubring.mp M.property
    have hdiag_unit (i : n) : IsUnit (M.val i i) := by
      rw [← hU]
      refine isUnit_iff_exists.mpr ⟨Vval i i, ?_, ?_⟩
      · have hm := congrFun (congrFun (congrArg Subtype.val (Units.mul_inv U)) i) i
        rwa [_root_.Subring.coe_mul,
          _root_.Matrix.mul_apply_diag_of_isUpperTriangular hUtri hVtri i,
          OneMemClass.coe_one, _root_.Matrix.one_apply_eq] at hm
      · have hm := congrFun (congrFun (congrArg Subtype.val (Units.inv_mul U)) i) i
        rwa [_root_.Subring.coe_mul,
          _root_.Matrix.mul_apply_diag_of_isUpperTriangular hVtri hUtri i,
          OneMemClass.coe_one, _root_.Matrix.one_apply_eq] at hm
    have hnil_val : IsNilpotent (M.val - 1) :=
      hMtri.isNilpotent_sub_one_of_diag fun i ↦
        Ring.IsUURing.isNilpotent_sub_one_of_isUnit (hdiag_unit i)
    obtain ⟨k, hk⟩ := hnil_val
    refine ⟨k, Subtype.ext ?_⟩
    rwa [_root_.Subring.coe_pow, AddSubgroupClass.coe_sub, OneMemClass.coe_one]

/-- Over any ring `R` and any finite linearly ordered index type `n`, the upper-triangular matrix
subring `Matrix.upperTriangularSubring n R` is a $UU$-ring if and only if `n` is empty or `R` is a
$UU$-ring. -/
theorem isUURing_upperTriangularSubring_iff {n R : Type*} [Fintype n] [LinearOrder n]
    [_root_.Ring R] :
    Ring.IsUURing (_root_.Matrix.upperTriangularSubring n R) ↔ IsEmpty n ∨ Ring.IsUURing R := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hemp : IsEmpty n
    · exact Or.inl hemp
    · right
      obtain ⟨i₀⟩ := not_isEmpty_iff.mp hemp
      let diagEmb : R →ₙ+* _root_.Matrix.upperTriangularSubring n R :=
        { toFun := fun r ↦
            ⟨_root_.Matrix.diagonal fun _ ↦ r,
              _root_.Matrix.mem_upperTriangularSubring.mpr
                (_root_.Matrix.blockTriangular_diagonal _)⟩
          map_zero' := Subtype.ext (by ext i j; simp [_root_.Matrix.diagonal])
          map_add' := fun r s ↦
            Subtype.ext (by ext i j; by_cases hij : i = j <;> simp [hij])
          map_mul' := fun r s ↦
            Subtype.ext (by ext i j; by_cases hij : i = j <;> simp [hij]) }
      refine @Ring.IsUURing.of_nonUnitalRingHom_injective R
        (_root_.Matrix.upperTriangularSubring n R) _ _ h diagEmb fun r s hrs ↦ ?_
      have h0 : _root_.Matrix.diagonal (fun _ : n ↦ r) i₀ i₀ =
          _root_.Matrix.diagonal (fun _ : n ↦ s) i₀ i₀ :=
        congrFun (congrFun (congrArg Subtype.val hrs) i₀) i₀
      simpa only [_root_.Matrix.diagonal_apply_eq] using h0
  · rintro (hemp | _)
    · have : Subsingleton (_root_.Matrix.upperTriangularSubring n R) :=
        ⟨fun A B ↦ Subtype.ext <| _root_.Matrix.ext fun i ↦ hemp.elim i⟩
      exact inferInstance
    · exact inferInstance

end Matrix

/-! ### 4. Connell's Nil Augmentation Ideal Theorem for Locally Finite $p$-Groups -/

namespace MonoidAlgebra

section ConnellHelpers

private lemma single_sub_one_mem_span_zpowers {S H : Type*} [_root_.Ring S] [Group H] (z : H)
    {x : H} (hx : x ∈ Subgroup.zpowers z) :
    _root_.MonoidAlgebra.single x (1 : S) - 1 ∈
      Ideal.span ({_root_.MonoidAlgebra.single z (1 : S) -
        1} : Set (_root_.MonoidAlgebra S H)) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hcl : z ^ k ∈ Subgroup.closure ({z} : Set H) :=
    Subgroup.mem_closure_singleton.mpr ⟨k, rfl⟩
  have h1 := TauCeti.MonoidAlgebra.single_sub_one_mem_span_of_mem_closure S hcl
  rwa [Set.image_singleton] at h1

private lemma commute_single_sub_one_of_mem_center {S H : Type*} [_root_.Ring S] [Group H] {z : H}
    (hz : z ∈ Subgroup.center H) (y : _root_.MonoidAlgebra S H) :
    Commute (_root_.MonoidAlgebra.single z (1 : S) - 1) y := by
  refine Commute.sub_left ?_ (Commute.one_left y)
  induction y using _root_.MonoidAlgebra.induction_linear with
  | zero => exact Commute.zero_right _
  | add a b ha hb => exact ha.add_right hb
  | single g r =>
    change _root_.MonoidAlgebra.single z (1 : S) * _root_.MonoidAlgebra.single g r =
      _root_.MonoidAlgebra.single g r * _root_.MonoidAlgebra.single z (1 : S)
    rw [_root_.MonoidAlgebra.single_mul_single, _root_.MonoidAlgebra.single_mul_single, one_mul,
      mul_one, (Subgroup.mem_center_iff.mp hz g).symm]

private lemma single_sub_one_pow_eq_zero_of_natCast_eq_zero {p : ℕ} [hp : Fact p.Prime]
    {S H : Type*} [_root_.Ring S] [Group H] (hpS : (p : S) = 0) {z : H} (hz : z ^ p = 1) :
    (_root_.MonoidAlgebra.single z (1 : S) - 1) ^ p = 0 := by
  have hp_prime : p.Prime := hp.out
  have hcomm : Commute (_root_.MonoidAlgebra.single z (1 : S)) (-1 : _root_.MonoidAlgebra S H) :=
    (Commute.one_right _).neg_right
  rw [sub_eq_add_neg, hcomm.add_pow, Finset.sum_range_succ]
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp_prime.ne_zero
  rw [hq, Finset.sum_range_succ', ← hq]
  have hmid : ∑ k ∈ Finset.range q,
      _root_.MonoidAlgebra.single z (1 : S) ^ (k + 1) *
        (-1 : _root_.MonoidAlgebra S H) ^ (p - (k + 1)) *
        (p.choose (k + 1) : _root_.MonoidAlgebra S H) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k + 1 < p := by rw [hq]; exact Nat.succ_lt_succ (Finset.mem_range.mp hk)
    obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp_prime (Nat.succ_ne_zero k) hk_lt
    have hcast : (p.choose (k + 1) : _root_.MonoidAlgebra S H) = 0 := by
      have hcastS : (p.choose (k + 1) : S) = 0 := by
        rw [hc, Nat.cast_mul, hpS, zero_mul]
      rw [_root_.MonoidAlgebra.natCast_def, hcastS, _root_.MonoidAlgebra.single_zero]
    rw [hcast, mul_zero]
  rw [hmid, zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
    _root_.MonoidAlgebra.single_pow, one_pow, hz, ← _root_.MonoidAlgebra.one_def]
  rcases hp_prime.eq_two_or_odd' with rfl | hodd
  · have hneg1 : (-1 : _root_.MonoidAlgebra S H) ^ 2 = 1 := by
      rw [sq, neg_mul_neg, one_mul]
    have h2S : ((2 : ℕ) : S) = 0 := hpS
    rw [hneg1, one_add_one_eq_two, ← Nat.cast_two, _root_.MonoidAlgebra.natCast_def, h2S,
      _root_.MonoidAlgebra.single_zero]
  · rw [hodd.neg_one_pow, neg_add_cancel]

private lemma isNilpotent_step1_card :
    ∀ (n : ℕ) {p : ℕ} [Fact p.Prime] {S H : Type*} [_root_.Ring S] [Group H] [Finite H],
      Nat.card H = n → (p : S) = 0 → IsPGroup p H →
      ∀ {x : _root_.MonoidAlgebra S H},
        x ∈ RingHom.ker (_root_.MonoidAlgebra.augmentation S H) → IsNilpotent x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp S H _ _ _ hcard hpS hH x hx
    by_cases hle : n ≤ 1
    · have hsub : Subsingleton H := by
        rw [← Finite.card_le_one_iff_subsingleton, hcard]
        exact hle
      have hx0 : x = 0 := by
        ext g
        rw [_root_.MonoidAlgebra.coeff_zero, zero_apply]
        have hg1 : g = 1 := Subsingleton.elim g 1
        subst hg1
        have haug : _root_.MonoidAlgebra.augmentation S H x = x.coeff 1 := by
          conv_lhs => rw [← x.sum_coeff_single]
          rw [Finsupp.sum, map_sum]
          rcases eq_or_ne (x.coeff 1) 0 with h0 | hne
          · rw [h0]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk1 : k = 1 := Subsingleton.elim k 1
            subst hk1
            exact absurd (Finsupp.mem_support_iff.mp hk h0) False.elim
          · rw [Finset.sum_eq_single 1]
            · simp
            · intro b _ hb; exact absurd (Subsingleton.elim b 1) hb
            · intro h1; exact absurd (Finsupp.mem_support_iff.mpr hne) h1
        rw [← haug]
        exact RingHom.mem_ker.mp hx
      exact hx0 ▸ IsNilpotent.zero
    · have hgt : 1 < Nat.card H := by omega
      have hnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hgt
      have hcent_nt : Nontrivial (Subgroup.center H) := hH.center_nontrivial
      have hHcent : IsPGroup p (Subgroup.center H) := hH.to_subgroup (Subgroup.center H)
      obtain ⟨r, hr_pos, hr_card⟩ := hHcent.nontrivial_iff_card.mp hcent_nt
      have hp_dvd : p ∣ Nat.card (Subgroup.center H) := by
        rw [hr_card]
        exact dvd_pow_self p hr_pos.ne'
      obtain ⟨z₀, hz₀_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
      let z : H := z₀.val
      have hz_cent : z ∈ Subgroup.center H := z₀.property
      have hz_ord : orderOf z = p := by
        rw [← Subgroup.orderOf_mk z z₀.property]
        exact hz₀_ord
      let N : Subgroup H := Subgroup.zpowers z
      have hN_norm : N.Normal :=
        ⟨fun a ha g ↦ by
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
          have hcomm : Commute g z := Subgroup.mem_center_iff.mp hz_cent g
          have hconj : g * z ^ k * g⁻¹ = z ^ k := by
            rw [(hcomm.zpow_right k).eq, mul_assoc, mul_inv_cancel, mul_one]
          rw [hconj]
          exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
      have hN_card : Nat.card N = p := by
        rw [Nat.card_zpowers, hz_ord]
      have hquot_lt : Nat.card (H ⧸ N) < n := by
        have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        rw [hcard, hN_card] at hprod
        have _hq_pos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
        have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
        nlinarith
      let π : _root_.MonoidAlgebra S H →+* _root_.MonoidAlgebra S (H ⧸ N) :=
        _root_.MonoidAlgebra.mapDomainRingHom S (QuotientGroup.mk' N)
      have hπx : π x ∈ RingHom.ker (_root_.MonoidAlgebra.augmentation S (H ⧸ N)) := by
        rw [RingHom.mem_ker]
        have hcomp := RingHom.congr_fun
          (_root_.MonoidAlgebra.augmentation_comp_mapDomainRingHom S (QuotientGroup.mk' N)) x
        simpa only [RingHom.comp_apply] using hcomp.trans (RingHom.mem_ker.mp hx)
      obtain ⟨m, hm⟩ := ih (Nat.card (H ⧸ N)) hquot_lt rfl hpS (hH.to_quotient N) hπx
      have hxm_ker : x ^ m ∈ RingHom.ker π := by
        rw [RingHom.mem_ker, map_pow, hm]
      have hker_le : RingHom.ker π ≤
          Ideal.span ({_root_.MonoidAlgebra.single z (1 : S) - 1} :
            Set (_root_.MonoidAlgebra S H)) := by
        rw [TauCeti.MonoidAlgebra.ker_mapDomainRingHom_eq_span S (QuotientGroup.mk' N),
          Ideal.span_le]
        rintro _ ⟨⟨k, hk⟩, rfl⟩
        rw [QuotientGroup.ker_mk' N] at hk
        exact single_sub_one_mem_span_zpowers z hk
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hker_le hxm_ker)
      have hzp : z ^ p = 1 := by
        rw [← hz_ord]
        exact pow_orderOf_eq_one z
      have hcomm_zy : Commute y (_root_.MonoidAlgebra.single z (1 : S) - 1) :=
        (commute_single_sub_one_of_mem_center hz_cent y).symm
      refine ⟨m * p, ?_⟩
      rw [pow_mul, ← hy, hcomm_zy.mul_pow,
        single_sub_one_pow_eq_zero_of_natCast_eq_zero hpS hzp, mul_zero]

private lemma isNilpotent_step2_finite {p : ℕ} [Fact p.Prime] {R H : Type*} [_root_.Ring R]
    [Group H]
    [Finite H] (hp : IsNilpotent (p : R)) (hH : IsPGroup p H) {x : _root_.MonoidAlgebra R H}
    (hx : x ∈ RingHom.ker (_root_.MonoidAlgebra.augmentation R H)) :
    IsNilpotent x := by
  let P : Ideal R := Ideal.span ({(p : R)} : Set R)
  have hP_two : P.IsTwoSided :=
    ⟨fun {a} b ha ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      refine Ideal.mem_span_singleton'.mpr ⟨c * b, ?_⟩
      have hcp : Commute (p : R) b := Nat.cast_commute p b
      rw [mul_assoc, ← hcp.eq, ← mul_assoc]⟩
  let ψ : _root_.MonoidAlgebra R H →+* _root_.MonoidAlgebra (R ⧸ P) H :=
    _root_.MonoidAlgebra.mapRingHom H (Ideal.Quotient.mk P)
  have hp_quot : (p : R ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P) p, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self (p : R)
  have hψx : ψ x ∈ RingHom.ker (_root_.MonoidAlgebra.augmentation (R ⧸ P) H) := by
    rw [RingHom.mem_ker]
    have haug_comm : ∀ z : _root_.MonoidAlgebra R H,
        _root_.MonoidAlgebra.augmentation (R ⧸ P) H (ψ z) =
          Ideal.Quotient.mk P (_root_.MonoidAlgebra.augmentation R H z) := by
      intro z
      induction z using _root_.MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single g r => simp [ψ]
    rw [haug_comm x, RingHom.mem_ker.mp hx, map_zero]
  obtain ⟨M, hM⟩ := isNilpotent_step1_card (Nat.card H) rfl hp_quot hH hψx
  have hcoeff_mem (g : H) : (x ^ M).coeff g ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hc : (ψ (x ^ M)).coeff g = 0 := by
      rw [map_pow, hM, _root_.MonoidAlgebra.coeff_zero, zero_apply]
    simpa only [ψ, _root_.MonoidAlgebra.coeff_mapRingHom] using hc
  choose wcoeff hwcoeff using fun g ↦ Ideal.mem_span_singleton'.mp (hcoeff_mem g)
  classical
  let w : _root_.MonoidAlgebra R H :=
    ∑ g ∈ (x ^ M).coeff.support, _root_.MonoidAlgebra.single g (wcoeff g)
  have hfactor : x ^ M = w * (p : _root_.MonoidAlgebra R H) := by
    conv_lhs => rw [← (x ^ M).sum_coeff_single]
    change (x ^ M).coeff.sum _root_.MonoidAlgebra.single =
      (∑ g ∈ (x ^ M).coeff.support, _root_.MonoidAlgebra.single g (wcoeff g)) *
        (p : _root_.MonoidAlgebra R H)
    rw [Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [_root_.MonoidAlgebra.natCast_def, _root_.MonoidAlgebra.single_mul_single, mul_one,
      hwcoeff g]
  obtain ⟨k, hk⟩ := hp
  have hp_pow : (p : _root_.MonoidAlgebra R H) ^ k = 0 := by
    rw [_root_.MonoidAlgebra.natCast_def, _root_.MonoidAlgebra.single_pow, one_pow, hk,
      _root_.MonoidAlgebra.single_zero]
  have hw_comm : Commute w (p : _root_.MonoidAlgebra R H) := (Nat.cast_commute p w).symm
  refine ⟨M * k, ?_⟩
  rw [pow_mul, hfactor, hw_comm.mul_pow, hp_pow, mul_zero]

end ConnellHelpers

/-- **Connell's Nil Augmentation Ideal Theorem**: for any prime `p`, any unital associative ring
`R` in which `(p : R)` is nilpotent, and any locally finite `p`-group `G`, every element of the
augmentation ideal `RingHom.ker (MonoidAlgebra.augmentation R G)` is nilpotent in
`MonoidAlgebra R G`. -/
theorem isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup
    {p : ℕ} [Fact p.Prime] {R G : Type*} [_root_.Ring R] [Group G]
    [TauCeti.Group.IsLocallyFinite G] (hp : IsNilpotent (p : R)) (hG : IsPGroup p G)
    {x : _root_.MonoidAlgebra R G}
    (hx : x ∈ RingHom.ker (_root_.MonoidAlgebra.augmentation R G)) :
    IsNilpotent x := by
  classical
  let H : Subgroup G := Subgroup.closure (x.coeff.support : Set G)
  have hH_fin : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset x.coeff.support
  have hH_p : IsPGroup p H := hG.to_subgroup H
  let ι : _root_.MonoidAlgebra R H →+* _root_.MonoidAlgebra R G :=
    _root_.MonoidAlgebra.mapDomainRingHom R H.subtype
  have hmem_H {g : G} (hg : g ∈ x.coeff.support) : g ∈ H := Subgroup.subset_closure hg
  let xH : _root_.MonoidAlgebra R H :=
    ∑ g ∈ x.coeff.support.attach, _root_.MonoidAlgebra.single ⟨g.val, hmem_H g.property⟩
        (x.coeff g.val)
  have hι_xH : ι xH = x := by
    rw [map_sum]
    conv_rhs => rw [← x.sum_coeff_single, Finsupp.sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [ι]
  have hxH_ker : xH ∈ RingHom.ker (_root_.MonoidAlgebra.augmentation R H) := by
    rw [RingHom.mem_ker]
    have hcomp := RingHom.congr_fun
      (_root_.MonoidAlgebra.augmentation_comp_mapDomainRingHom R H.subtype) xH
    rw [RingHom.comp_apply, hι_xH, RingHom.mem_ker.mp hx] at hcomp
    exact hcomp.symm
  obtain ⟨N, hN⟩ := isNilpotent_step2_finite hp hH_p hxH_ker
  exact ⟨N, by rw [← hι_xH, ← map_pow, hN, map_zero]⟩

/-- Over any $UU$-ring `R` and any locally finite $2$-group `G`, the group ring
`MonoidAlgebra R G` is a $UU$-ring. -/
theorem isUURing_of_isLocallyFinite_of_isPGroup_two {R G : Type*} [_root_.Ring R] [Ring.IsUURing R]
    [Group G] [TauCeti.Group.IsLocallyFinite G] (hG : IsPGroup 2 G) :
    Ring.IsUURing (_root_.MonoidAlgebra R G) := by
  let ε := _root_.MonoidAlgebra.augmentation R G
  have hker_nil : ∀ x ∈ RingHom.ker ε, IsNilpotent x := fun x hx ↦
    isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup
      Ring.IsUURing.isNilpotent_two hG hx
  let quotEquiv : (_root_.MonoidAlgebra R G ⧸ RingHom.ker ε) ≃+* R :=
    { (_root_.MonoidAlgebra.quotientKerAugmentationEquiv R G).toAddEquiv with
      map_mul' := by
        rintro ⟨x⟩ ⟨y⟩
        change _root_.MonoidAlgebra.quotientKerAugmentationEquiv R G
            (Ideal.Quotient.mk _ x * Ideal.Quotient.mk _ y) =
          _root_.MonoidAlgebra.quotientKerAugmentationEquiv R G (Ideal.Quotient.mk _ x) *
            _root_.MonoidAlgebra.quotientKerAugmentationEquiv R G (Ideal.Quotient.mk _ y)
        rw [← map_mul, _root_.MonoidAlgebra.quotientKerAugmentationEquiv_mk,
          _root_.MonoidAlgebra.quotientKerAugmentationEquiv_mk,
          _root_.MonoidAlgebra.quotientKerAugmentationEquiv_mk, map_mul] }
  have hquot : Ring.IsUURing (_root_.MonoidAlgebra R G ⧸ RingHom.ker ε) :=
    (RingEquiv.isUURing_iff quotEquiv.symm).mp inferInstance
  exact (Ring.isUURing_quotient_iff_of_isNil (RingHom.ker ε) hker_nil).mp hquot

end MonoidAlgebra

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

namespace ZMod

/-- For every `n : ℕ`, `ZMod (2 ^ n)` is a $UU$-ring. -/
instance instIsUURingTwoPow : ∀ n : ℕ, Ring.IsUURing (_root_.ZMod (2 ^ n))
  | 0 => by
    change Ring.IsUURing (_root_.ZMod 1)
    exact inferInstance
  | n + 1 =>
    ⟨fun {u} hu ↦ by
      have hd : 0 < n + 1 := Nat.succ_pos n
      have hu_eq : ((u.val : ℕ) : _root_.ZMod (2 ^ (n + 1))) = u :=
        _root_.ZMod.natCast_zmod_val u
      rw [← hu_eq, _root_.ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two hd] at hu
      have _hmod : u.val % 2 = 1 := by omega
      let k : ℕ := u.val / 2
      have hval : u.val = 2 * k + 1 := by omega
      have hsub : u - 1 =
          (2 : _root_.ZMod (2 ^ (n + 1))) * (k : _root_.ZMod (2 ^ (n + 1))) := by
        calc u - 1 = ((u.val : ℕ) : _root_.ZMod (2 ^ (n + 1))) - 1 := by rw [hu_eq]
          _ = ((2 * k + 1 : ℕ) : _root_.ZMod (2 ^ (n + 1))) - 1 := by rw [hval]
          _ = (2 : _root_.ZMod (2 ^ (n + 1))) * (k : _root_.ZMod (2 ^ (n + 1))) := by
              push_cast; ring
      have h2pow : (2 : _root_.ZMod (2 ^ (n + 1))) ^ (n + 1) = 0 := by
        have hcast : ((2 ^ (n + 1) : ℕ) : _root_.ZMod (2 ^ (n + 1))) = 0 :=
          _root_.ZMod.natCast_self (2 ^ (n + 1))
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
      refine ⟨n + 1, ?_⟩
      rw [hsub, mul_pow, h2pow, zero_mul]⟩

/-- Sharpness of `[Finite ι]` in `PaperLib.Pi.instIsUURing`: every factor `ZMod (2 ^ (n + 1))` is
a nontrivial $UU$-ring, yet the infinite direct product `∀ n : ℕ, ZMod (2 ^ (n + 1))` is not a
$UU$-ring because `2` is not nilpotent in the product. -/
theorem not_isUURing_pi_two_pow_succ :
    (∀ n : ℕ,
      Nontrivial (_root_.ZMod (2 ^ (n + 1))) ∧ Ring.IsUURing (_root_.ZMod (2 ^ (n + 1)))) ∧
      ¬ Ring.IsUURing (∀ n : ℕ, _root_.ZMod (2 ^ (n + 1))) := by
  refine ⟨fun n ↦ ⟨?_, inferInstance⟩, fun h ↦ ?_⟩
  · have hlt : 1 < 2 ^ (n + 1) := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos n)
    have : Fact (1 < 2 ^ (n + 1)) := ⟨hlt⟩
    exact inferInstance
  · obtain ⟨k, hk⟩ := @Ring.IsUURing.isNilpotent_two (∀ n : ℕ, _root_.ZMod (2 ^ (n + 1))) _ h
    have hk_eval : ((2 : _root_.ZMod (2 ^ (k + 1))) ^ k) = 0 := congrFun hk k
    have hk_cast : ((2 ^ k : ℕ) : _root_.ZMod (2 ^ (k + 1))) = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hk_eval
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ k :=
      (_root_.ZMod.natCast_eq_zero_iff (2 ^ k) (2 ^ (k + 1))).mp hk_cast
    have hle : 2 ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (Nat.two_pow_pos k) hdvd
    have _hlt : 2 ^ k < 2 ^ (k + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
    omega

end ZMod

namespace Matrix

/-- The `[Nontrivial]` upper-triangular matrix ring `T_2(ZMod 2)` is a $UU$-ring yet is not abelian
(`E₁₁ * E₁₂ ≠ E₁₂ * E₁₁`). -/
theorem isUURing_and_not_isIdempotentCentral_upperTriangular_two_zmod_two :
    Nontrivial (_root_.Matrix.upperTriangularSubring (Fin 2) (_root_.ZMod 2)) ∧
      Ring.IsUURing (_root_.Matrix.upperTriangularSubring (Fin 2) (_root_.ZMod 2)) ∧
      ¬ _root_.Ring.IsIdempotentCentral
        (_root_.Matrix.upperTriangularSubring (Fin 2) (_root_.ZMod 2)) := by
  have hZ2 : Ring.IsUURing (_root_.ZMod 2) := ZMod.instIsUURingTwoPow 1
  refine ⟨⟨⟨0, 1, fun h ↦ zero_ne_one (α := _root_.ZMod 2)
      (congrFun (congrFun (congrArg Subtype.val h) 0) 0)⟩⟩,
    inferInstance, fun hab ↦ ?_⟩
  let E₀₀ : _root_.Matrix.upperTriangularSubring (Fin 2) (_root_.ZMod 2) :=
    ⟨_root_.Matrix.single 0 0 1, _root_.Matrix.single_mem_upperTriangularSubring le_rfl 1⟩
  let E₀₁ : _root_.Matrix.upperTriangularSubring (Fin 2) (_root_.ZMod 2) :=
    ⟨_root_.Matrix.single 0 1 1,
      _root_.Matrix.single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1⟩
  have he : _root_.IsIdempotentElem E₀₀ := Subtype.ext <| by
    change _root_.Matrix.single (0 : Fin 2) 0 (1 : _root_.ZMod 2) *
        _root_.Matrix.single 0 0 1 = _root_.Matrix.single 0 0 1
    rw [_root_.Matrix.single_mul_single_same, mul_one]
  have hcomm := @_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem _ _ hab E₀₀ he E₀₁
  have hlhs : (E₀₀ * E₀₁).val 0 1 = 1 := by
    have hm : (E₀₀ * E₀₁).val =
        _root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : _root_.ZMod 2) := by
      change _root_.Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : _root_.ZMod 2) *
          _root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : _root_.ZMod 2) =
        _root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : _root_.ZMod 2)
      rw [_root_.Matrix.single_mul_single_same, mul_one]
    rw [hm, _root_.Matrix.single_apply_same]
  have hrhs : (E₀₁ * E₀₀).val 0 1 = 0 := by
    change (_root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : _root_.ZMod 2) *
        _root_.Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : _root_.ZMod 2)) 0 1 = 0
    rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
    decide
  have h10 : (1 : _root_.ZMod 2) = 0 := by
    rw [← hlhs, hcomm.eq, hrhs]
  exact one_ne_zero h10

end Matrix

namespace MonoidAlgebra

/-- Sharpness of the `IsPGroup` hypothesis in Connell's theorem: over `ZMod 2` (where `(2 : ZMod 2)
= 0` is nilpotent) and the finite cyclic group `Multiplicative (ZMod 3)` (which is locally finite
but not a `2`-group), `single g 1 + single (g ^ 2) 1` lies in the augmentation ideal and is a
nonzero idempotent, hence not nilpotent. -/
theorem exists_not_isNilpotent_mem_ker_augmentation_zmod_two_zmod_three :
    TauCeti.Group.IsLocallyFinite (Multiplicative (_root_.ZMod 3)) ∧
      ¬ IsPGroup 2 (Multiplicative (_root_.ZMod 3)) ∧
      ∃ x : _root_.MonoidAlgebra (_root_.ZMod 2) (Multiplicative (_root_.ZMod 3)),
        x ∈ RingHom.ker
          (_root_.MonoidAlgebra.augmentation (_root_.ZMod 2) (Multiplicative (_root_.ZMod 3))) ∧
        _root_.IsIdempotentElem x ∧ x ≠ 0 ∧ ¬ IsNilpotent x := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro h2
    have hcard : ∃ n : ℕ, Nat.card (Multiplicative (_root_.ZMod 3)) = 2 ^ n :=
      (IsPGroup.iff_card (p := 2) (G := Multiplicative (_root_.ZMod 3))).mp h2
    obtain ⟨n, hn⟩ := hcard
    have hc3 : Nat.card (Multiplicative (_root_.ZMod 3)) = 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, _root_.ZMod.card 3]
    rw [hc3] at hn
    rcases n with _ | _ | n
    · omega
    · omega
    · have _hge : 4 ≤ 2 ^ (n + 2) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · let g : Multiplicative (_root_.ZMod 3) := Multiplicative.ofAdd (1 : _root_.ZMod 3)
    let g2 : Multiplicative (_root_.ZMod 3) := g ^ 2
    have hg2 : g2 = Multiplicative.ofAdd (2 : _root_.ZMod 3) := by
      change Multiplicative.ofAdd ((1 : _root_.ZMod 3) + 1) =
        Multiplicative.ofAdd (2 : _root_.ZMod 3)
      rfl
    have hgg2 : g * g2 = 1 := by
      rw [hg2]
      decide
    have hg2_sq : g2 * g2 = g := by
      rw [hg2]
      decide
    let x : _root_.MonoidAlgebra (_root_.ZMod 2) (Multiplicative (_root_.ZMod 3)) :=
      _root_.MonoidAlgebra.single g 1 + _root_.MonoidAlgebra.single g2 1
    have hx_ker : x ∈ RingHom.ker
        (_root_.MonoidAlgebra.augmentation (_root_.ZMod 2) (Multiplicative (_root_.ZMod 3))) := by
      rw [RingHom.mem_ker, map_add, _root_.MonoidAlgebra.augmentation_single,
        _root_.MonoidAlgebra.augmentation_single]
      decide
    have hx_idem : _root_.IsIdempotentElem x := by
      change (_root_.MonoidAlgebra.single g (1 : _root_.ZMod 2) +
          _root_.MonoidAlgebra.single g2 1) *
        (_root_.MonoidAlgebra.single g 1 + _root_.MonoidAlgebra.single g2 1) =
        _root_.MonoidAlgebra.single g 1 + _root_.MonoidAlgebra.single g2 1
      have hg_sq : g * g = g2 := (sq g).symm
      have hg2g : g2 * g = 1 := by rw [mul_comm, hgg2]
      have h11 : (1 : _root_.ZMod 2) + 1 = 0 := by decide
      calc (_root_.MonoidAlgebra.single g (1 : _root_.ZMod 2) + _root_.MonoidAlgebra.single g2 1) *
            (_root_.MonoidAlgebra.single g 1 + _root_.MonoidAlgebra.single g2 1)
          = (_root_.MonoidAlgebra.single g 1 * _root_.MonoidAlgebra.single g 1 +
              _root_.MonoidAlgebra.single g 1 * _root_.MonoidAlgebra.single g2 1) +
              (_root_.MonoidAlgebra.single g2 1 * _root_.MonoidAlgebra.single g 1 +
                _root_.MonoidAlgebra.single g2 1 * _root_.MonoidAlgebra.single g2 1) := by
            rw [mul_add, add_mul, add_mul, add_add_add_comm]
        _ = (_root_.MonoidAlgebra.single g2 1 + _root_.MonoidAlgebra.single 1 1) +
              (_root_.MonoidAlgebra.single 1 1 + _root_.MonoidAlgebra.single g 1) := by
            simp only [_root_.MonoidAlgebra.single_mul_single, one_mul, hg_sq, hgg2, hg2g, hg2_sq]
        _ = _root_.MonoidAlgebra.single g2 1 +
              (_root_.MonoidAlgebra.single 1 1 + _root_.MonoidAlgebra.single 1 1) +
              _root_.MonoidAlgebra.single g 1 := by abel
        _ = _root_.MonoidAlgebra.single g 1 + _root_.MonoidAlgebra.single g2 1 := by
            rw [← _root_.MonoidAlgebra.single_add, h11, _root_.MonoidAlgebra.single_zero,
              add_zero, add_comm]
    have hx_ne : x ≠ 0 := by
      intro h0
      have hc := congrArg
        (fun z : _root_.MonoidAlgebra (_root_.ZMod 2) (Multiplicative (_root_.ZMod 3)) ↦
          z.coeff g) h0
      have hne_g2g : g2 ≠ g := by
        rw [hg2]
        decide
      rw [_root_.MonoidAlgebra.coeff_add, _root_.MonoidAlgebra.coeff_single,
        _root_.MonoidAlgebra.coeff_single, _root_.MonoidAlgebra.coeff_zero, add_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne_g2g), add_zero,
        zero_apply] at hc
      exact one_ne_zero hc
    have hx_not_nil : ¬ IsNilpotent x := by
      rintro ⟨k, hk⟩
      rcases k with _ | d
      · rw [pow_zero] at hk
        have hc := congrArg
          (fun z : _root_.MonoidAlgebra (_root_.ZMod 2) (Multiplicative (_root_.ZMod 3)) ↦
            z.coeff 1) hk
        rw [_root_.MonoidAlgebra.one_def, _root_.MonoidAlgebra.coeff_single,
          _root_.MonoidAlgebra.coeff_zero, Finsupp.single_eq_same, zero_apply] at hc
        exact one_ne_zero hc
      · rw [hx_idem.pow_succ_eq d] at hk
        exact hx_ne hk
    exact ⟨x, hx_ker, hx_idem, hx_ne, hx_not_nil⟩

end MonoidAlgebra

end PaperLib
