module

public import PaperLib.RingTheory.OreLocalization.GoldieRing
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Defs
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.RingTheory.Jacobson.Semiperfect

import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.SimpleRing.Basic
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Noncommutative Semilocal Rings and Radical Quotients

Following Bass (1964) and Lam (*A First Course in Noncommutative Rings*, §20), an associative
unital ring `R` is **semilocal** (`PaperLib.IsSemilocalRing R`) if its radical quotient
`R ⧸ Ring.jacobson R` is a semisimple ring (`IsSemisimpleRing (R ⧸ Ring.jacobson R)`). Because the
Jacobson radical has zero image in `R ⧸ Ring.jacobson R` and respects opposite rings, semilocality
is equivalent to both left and right Artinianness of `R ⧸ Ring.jacobson R` and over commutative
rings recovers finiteness of `MaximalSpectrum R`.

This module (`PaperLib.RingTheory.LocalRing.Semilocal.Basic`) establishes:

1. **Core class and radical-quotient characterizations**: `PaperLib.IsSemilocalRing`, its instance
   projection `PaperLib.IsSemilocalRing.isSemisimpleRing_quotient_jacobson`, left and right
   Artinian radical-quotient equivalences
   (`PaperLib.isSemilocalRing_iff_isArtinianRing_quotient_jacobson`,
   `PaperLib.isSemilocalRing_iff_isArtinianRing_mulOpposite_quotient_jacobson`,
   `PaperLib.isSemilocalRing_tfae`), opposite-ring symmetry
   (`PaperLib.IsSemilocalRing.mulOpposite`, `PaperLib.isSemilocalRing_mulOpposite_iff`), and the
   commutative maximal-spectrum characterization and Chinese Remainder splitting
   (`PaperLib.CommRing.quotientJacobsonEquivPiQuotient`,
   `PaperLib.CommRing.isSemilocalRing_iff_finite_maximalSpectrum`).
2. **Hierarchy and permanence**: safe instances from `[Subsingleton R]`, `[IsLocalRing R]`,
   `[IsSemiprimaryRing R]`, `[IsArtinianRing R]`, `[IsSemisimpleRing R]`, and
   `[TauCeti.IsSemiperfectRing R]`; invariance under ring equivalences
   (`PaperLib.RingEquiv.quotientJacobson`, `PaperLib.RingEquiv.isSemilocalRing_iff`); descent along
   surjective ring homomorphisms and two-sided ideal quotients
   (`PaperLib.IsSemilocalRing.of_surjective`, `PaperLib.IsSemilocalRing.quotient`); and radical
   product splitting (`PaperLib.Ring.jacobson_prod`, `PaperLib.Ring.quotientJacobsonProdEquiv`,
   `PaperLib.IsSemilocalRing.prod`, `PaperLib.isSemilocalRing_prod_iff`,
   `PaperLib.IsSemilocalRing.pi`).
3. **Collapse on simple unital rings and separation witnesses**: every simple semilocal ring has
   vanishing Jacobson radical (`PaperLib.IsSimpleRing.jacobson_eq_bot`) and is semisimple, left and
   right Artinian, and two-sided Goldie
   (`PaperLib.IsSimpleRing.isSemisimpleRing_of_isSemilocalRing`,
   `PaperLib.IsSimpleRing.isArtinianRing_of_isSemilocalRing`,
   `PaperLib.IsSimpleRing.isRightGoldieRing_of_isSemilocalRing`,
   `PaperLib.IsSimpleRing.isGoldieRing_of_isSemilocalRing`); concrete `[Nontrivial]` witnesses
   separate semilocal rings from local rings on `ZMod 6` and `ℚ × ℚ` and refute semilocality on
   `ℤ`.

## Main declarations

* `PaperLib.IsSemilocalRing`, `PaperLib.IsSemilocalRing.isSemisimpleRing_quotient_jacobson`,
  `PaperLib.isSemilocalRing_iff`, `PaperLib.isSemilocalRing_iff_isArtinianRing_quotient_jacobson`,
  `PaperLib.IsSemilocalRing.mulOpposite`, `PaperLib.isSemilocalRing_mulOpposite_iff`,
  `PaperLib.isSemilocalRing_iff_isArtinianRing_mulOpposite_quotient_jacobson`,
  `PaperLib.isSemilocalRing_tfae`: definition and noncommutative radical-quotient characterizations
  of semilocal rings.
* `PaperLib.CommRing.quotientJacobsonEquivPiQuotient`,
  `PaperLib.CommRing.quotientJacobsonEquivPiQuotient_mk`,
  `PaperLib.CommRing.isSemilocalRing_of_finite_maximalSpectrum`,
  `PaperLib.CommRing.finite_maximalSpectrum_of_isSemilocalRing`,
  `PaperLib.CommRing.isSemilocalRing_iff_finite_maximalSpectrum`: Chinese Remainder splitting of
  `R ⧸ Ring.jacobson R` and equivalence between `PaperLib.IsSemilocalRing R` and
  `Finite (MaximalSpectrum R)` over commutative rings.
* `PaperLib.IsSemilocalRing.of_subsingleton`, `PaperLib.IsSemilocalRing.of_isLocalRing`,
  `PaperLib.IsSemilocalRing.of_isSemiprimaryRing`, `PaperLib.IsSemilocalRing.of_isArtinianRing`,
  `PaperLib.IsSemilocalRing.of_isArtinianRing_mulOpposite`,
  `PaperLib.IsSemilocalRing.of_isSemisimpleRing`, `PaperLib.IsSemilocalRing.of_isSemiperfectRing`:
  hierarchy instances and implications.
* `PaperLib.IsSemilocalRing.of_surjective`, `PaperLib.IsSemilocalRing.quotient`,
  `PaperLib.RingEquiv.quotientJacobson`, `PaperLib.RingEquiv.isSemilocalRing`,
  `PaperLib.RingEquiv.isSemilocalRing_iff`, `PaperLib.Ring.mem_jacobson_prod_iff`,
  `PaperLib.Ring.jacobson_prod`, `PaperLib.Ring.quotientJacobsonProdHom`,
  `PaperLib.Ring.quotientJacobsonProdEquiv`, `PaperLib.IsSemilocalRing.prod`,
  `PaperLib.isSemilocalRing_prod_iff`, `PaperLib.IsSemilocalRing.pi`: quotient, isomorphism, and
  product permanence.
* `PaperLib.IsSimpleRing.jacobson_eq_bot`,
  `PaperLib.IsSimpleRing.isSemisimpleRing_of_isSemilocalRing`,
  `PaperLib.IsSimpleRing.isArtinianRing_of_isSemilocalRing`,
  `PaperLib.IsSimpleRing.isArtinianRing_mulOpposite_of_isSemilocalRing`,
  `PaperLib.IsSimpleRing.isLeftGoldieRing_of_isSemilocalRing`,
  `PaperLib.IsSimpleRing.isRightGoldieRing_of_isSemilocalRing`,
  `PaperLib.IsSimpleRing.isGoldieRing_of_isSemilocalRing`: Wedderburn–Artin and Goldie collapse on
  simple semilocal rings.
* `PaperLib.isSemilocalRing_zmod_six`, `PaperLib.isSemilocalRing_and_not_isLocalRing_zmod_six`,
  `PaperLib.isSemilocalRing_rat_prod_rat`,
  `PaperLib.isSemilocalRing_and_not_isLocalRing_rat_prod_rat`, `PaperLib.not_isSemilocalRing_int`,
  `PaperLib.exists_nontrivial_isSemilocalRing_and_not_isLocalRing`,
  `PaperLib.exists_nontrivial_not_isSemilocalRing`: nontrivial separation witnesses.

## References

* Simion Breaz, Yiqiang Zhou, *When is every non central-unit a sum of two nilpotents?*,
  arXiv:2101.05449 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Definition, Artinian radical-quotient equivalences, and commutative characterization -/

/-- An associative unital ring `R` is **semilocal** (Bass; Lam, *A First Course in Noncommutative
Rings*, §20) if its quotient `R ⧸ Ring.jacobson R` by the Jacobson radical is a semisimple ring. -/
class IsSemilocalRing (R : Type*) [Ring R] : Prop where
  /-- The radical quotient `R ⧸ Ring.jacobson R` of a semilocal ring is semisimple. -/
  isSemisimpleRing_quotient_jacobson : IsSemisimpleRing (R ⧸ Ring.jacobson R)

attribute [scoped instance] IsSemilocalRing.isSemisimpleRing_quotient_jacobson

section RadicalQuotientTFAE

variable {R : Type*} [Ring R]

/-- Unfolding characterization of `IsSemilocalRing R` as semisimplicity of `R ⧸ Ring.jacobson R`. -/
@[grind =]
theorem isSemilocalRing_iff :
    IsSemilocalRing R ↔ IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
  ⟨fun h ↦ h.isSemisimpleRing_quotient_jacobson, fun h ↦ ⟨h⟩⟩

/-- A ring `R` is semilocal if and only if its radical quotient `R ⧸ Ring.jacobson R` is left
Artinian. -/
theorem isSemilocalRing_iff_isArtinianRing_quotient_jacobson :
    IsSemilocalRing R ↔ IsArtinianRing (R ⧸ Ring.jacobson R) :=
  ⟨fun _ ↦ inferInstance,
    fun _ ↦ ⟨IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)⟩⟩

/-- Left–right symmetry of semilocality: the opposite ring `Rᵐᵒᵖ` of a semilocal ring `R` is
semilocal. -/
instance IsSemilocalRing.mulOpposite [IsSemilocalRing R] : IsSemilocalRing Rᵐᵒᵖ :=
  ⟨(TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff R).mpr inferInstance⟩

/-- `Rᵐᵒᵖ` is semilocal if and only if `R` is semilocal. -/
theorem isSemilocalRing_mulOpposite_iff :
    IsSemilocalRing Rᵐᵒᵖ ↔ IsSemilocalRing R := by
  rw [isSemilocalRing_iff, isSemilocalRing_iff,
    TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff]

/-- A ring `R` is semilocal if and only if `(R ⧸ Ring.jacobson R)ᵐᵒᵖ` is left Artinian (that is,
`R ⧸ Ring.jacobson R` is right Artinian). -/
theorem isSemilocalRing_iff_isArtinianRing_mulOpposite_quotient_jacobson :
    IsSemilocalRing R ↔ IsArtinianRing (R ⧸ Ring.jacobson R)ᵐᵒᵖ := by
  rw [← isSemilocalRing_mulOpposite_iff, isSemilocalRing_iff_isArtinianRing_quotient_jacobson]
  exact ⟨fun _ ↦ (TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R).isArtinianRing,
    fun _ ↦ (TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R).symm.isArtinianRing⟩

variable (R) in
/-- **Four-way equivalence (`TFAE`) for noncommutative semilocal rings**: for any associative
unital ring `R`, `IsSemilocalRing R`, `IsSemisimpleRing (R ⧸ Ring.jacobson R)`,
`IsArtinianRing (R ⧸ Ring.jacobson R)`, and `IsArtinianRing (R ⧸ Ring.jacobson R)ᵐᵒᵖ` are
equivalent. -/
theorem isSemilocalRing_tfae :
    List.TFAE
      [IsSemilocalRing R,
        IsSemisimpleRing (R ⧸ Ring.jacobson R),
        IsArtinianRing (R ⧸ Ring.jacobson R),
        IsArtinianRing (R ⧸ Ring.jacobson R)ᵐᵒᵖ] := by
  tfae_have 1 ↔ 2 := isSemilocalRing_iff
  tfae_have 1 ↔ 3 := isSemilocalRing_iff_isArtinianRing_quotient_jacobson
  tfae_have 1 ↔ 4 := isSemilocalRing_iff_isArtinianRing_mulOpposite_quotient_jacobson
  tfae_finish

end RadicalQuotientTFAE

section CommCharacterization

variable {R : Type*} [CommRing R]

variable (R) in
/-- Canonical Chinese Remainder ring isomorphism splitting `R ⧸ Ring.jacobson R` into the finite
product `∀ m : MaximalSpectrum R, R ⧸ m.asIdeal` of residue fields when `MaximalSpectrum R` is
finite. -/
noncomputable def CommRing.quotientJacobsonEquivPiQuotient [Finite (MaximalSpectrum R)] :
    (R ⧸ Ring.jacobson R) ≃+* ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal :=
  (Ideal.quotEquivOfEq (by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact le_antisymm (le_iInf fun m ↦ sInf_le m.isMaximal)
      (le_sInf fun M hM ↦ iInf_le_of_le ⟨M, hM⟩ le_rfl))).trans
    (Ideal.quotientInfRingEquivPiQuotient MaximalSpectrum.asIdeal
      fun _ _ hne ↦ MaximalSpectrum.isCoprime_of_ne hne)

/-- Definitional action of `PaperLib.CommRing.quotientJacobsonEquivPiQuotient` on a residue class
modulo `Ring.jacobson R` as the diagonal projection to `∀ m : MaximalSpectrum R, R ⧸ m.asIdeal`. -/
theorem CommRing.quotientJacobsonEquivPiQuotient_def [Finite (MaximalSpectrum R)] (r : R) :
    CommRing.quotientJacobsonEquivPiQuotient R (Ideal.Quotient.mk (Ring.jacobson R) r) =
      fun m : MaximalSpectrum R ↦ Ideal.Quotient.mk m.asIdeal r := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.CommRing.quotientJacobsonEquivPiQuotient` on the residue
class of `r : R` modulo `Ring.jacobson R`. -/
@[simp, grind =]
theorem CommRing.quotientJacobsonEquivPiQuotient_mk [Finite (MaximalSpectrum R)] (r : R)
    (m : MaximalSpectrum R) :
    CommRing.quotientJacobsonEquivPiQuotient R (Ideal.Quotient.mk (Ring.jacobson R) r) m =
      Ideal.Quotient.mk m.asIdeal r := by
  rfl

/-- Every commutative ring with finitely many maximal ideals (`Finite (MaximalSpectrum R)`) is
semilocal, via Chinese Remainder splitting of `R ⧸ Ring.jacobson R` into residue fields. -/
theorem CommRing.isSemilocalRing_of_finite_maximalSpectrum [Finite (MaximalSpectrum R)] :
    IsSemilocalRing R := by
  let _ : ∀ m : MaximalSpectrum R, Field (R ⧸ m.asIdeal) := fun m ↦ Ideal.Quotient.field m.asIdeal
  exact ⟨(CommRing.quotientJacobsonEquivPiQuotient R).symm.isSemisimpleRing⟩

variable (R) in
/-- Every commutative semilocal ring has only finitely many maximal ideals. -/
theorem CommRing.finite_maximalSpectrum_of_isSemilocalRing [IsSemilocalRing R] :
    Finite (MaximalSpectrum R) := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) :=
    isSemilocalRing_iff_isArtinianRing_quotient_jacobson.mp ‹_›
  have hfin : {M : Ideal R | M.IsMaximal}.Finite :=
    (Ideal.finite_setOfPred_isMaximal_and_le (Ring.jacobson R)).subset fun M hM ↦ by
      have : M.IsMaximal := hM
      exact ⟨hM, Ring.jacobson_le_of_isMaximal M⟩
  have : Finite {M : Ideal R // M.IsMaximal} := hfin.to_subtype
  exact Finite.of_equiv _ (MaximalSpectrum.equivSubtype R).symm

/-- **Commutative characterization of semilocal rings**: a commutative ring `R` is semilocal if and
only if its maximal ideal spectrum `MaximalSpectrum R` is finite. -/
theorem CommRing.isSemilocalRing_iff_finite_maximalSpectrum :
    IsSemilocalRing R ↔ Finite (MaximalSpectrum R) :=
  ⟨fun _ ↦ CommRing.finite_maximalSpectrum_of_isSemilocalRing R,
    fun _ ↦ CommRing.isSemilocalRing_of_finite_maximalSpectrum⟩

end CommCharacterization

/-! ### 2. Hierarchy instances, surjective homomorphisms, ring equivalences, and products -/

section Hierarchy

variable {R : Type*} [Ring R]

/-- Every subsingleton ring is semilocal. -/
instance (priority := 100) IsSemilocalRing.of_subsingleton [Subsingleton R] :
    IsSemilocalRing R :=
  ⟨inferInstance⟩

/-- Every (not necessarily commutative) local ring is semilocal, since `R ⧸ Ring.jacobson R` is a
division ring. -/
instance (priority := 100) IsSemilocalRing.of_isLocalRing [IsLocalRing R] :
    IsSemilocalRing R :=
  ⟨inferInstance⟩

/-- Every semiprimary ring is semilocal. -/
instance (priority := 100) IsSemilocalRing.of_isSemiprimaryRing [IsSemiprimaryRing R] :
    IsSemilocalRing R :=
  ⟨inferInstance⟩

/-- Every left Artinian ring is semilocal. -/
instance (priority := 100) IsSemilocalRing.of_isArtinianRing [IsArtinianRing R] :
    IsSemilocalRing R :=
  inferInstance

/-- Every right Artinian ring (`IsArtinianRing Rᵐᵒᵖ`) is semilocal. -/
theorem IsSemilocalRing.of_isArtinianRing_mulOpposite [IsArtinianRing Rᵐᵒᵖ] :
    IsSemilocalRing R :=
  isSemilocalRing_mulOpposite_iff.mp inferInstance

/-- Every semisimple ring is semilocal. -/
instance (priority := 100) IsSemilocalRing.of_isSemisimpleRing [IsSemisimpleRing R] :
    IsSemilocalRing R :=
  ⟨RingHom.isSemisimpleRing_of_surjective (Ideal.Quotient.mk (Ring.jacobson R))
    Ideal.Quotient.mk_surjective⟩

/-- Every semiperfect ring is semilocal. -/
instance (priority := 100) IsSemilocalRing.of_isSemiperfectRing [TauCeti.IsSemiperfectRing R] :
    IsSemilocalRing R :=
  ⟨inferInstance⟩

end Hierarchy

section Permanence

variable {R S : Type*} [Ring R] [Ring S]

/-- Semilocality descends along any surjective unital ring homomorphism `f : R →+* S`: since
`f(J(R)) ⊆ J(S)`, `f` induces a surjective ring homomorphism
`R ⧸ Ring.jacobson R →+* S ⧸ Ring.jacobson S`. -/
theorem IsSemilocalRing.of_surjective (f : R →+* S) (hf : Function.Surjective f)
    [IsSemilocalRing R] : IsSemilocalRing S := by
  have : RingHomSurjective f := ⟨hf⟩
  let fbar : R ⧸ Ring.jacobson R →+* S ⧸ Ring.jacobson S :=
    Ideal.Quotient.lift (Ring.jacobson R) ((Ideal.Quotient.mk (Ring.jacobson S)).comp f)
      fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ring.le_comap_jacobson f hx)
  have hfbar : Function.Surjective fbar := fun q ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨r, rfl⟩ := hf s
    exact ⟨Ideal.Quotient.mk (Ring.jacobson R) r, rfl⟩
  exact ⟨RingHom.isSemisimpleRing_of_surjective fbar hfbar⟩

/-- Every quotient ring `R ⧸ I` of a semilocal ring `R` by a two-sided ideal `I` is semilocal. -/
instance IsSemilocalRing.quotient [IsSemilocalRing R] (I : Ideal R) [I.IsTwoSided] :
    IsSemilocalRing (R ⧸ I) :=
  IsSemilocalRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- A ring isomorphism `e : R ≃+* S` between associative unital rings induces a canonical ring
isomorphism `(R ⧸ Ring.jacobson R) ≃+* (S ⧸ Ring.jacobson S)` between their radical quotients. -/
def RingEquiv.quotientJacobson (e : R ≃+* S) :
    (R ⧸ Ring.jacobson R) ≃+* (S ⧸ Ring.jacobson S) where
  toFun := Ideal.Quotient.lift (Ring.jacobson R)
    ((Ideal.Quotient.mk (Ring.jacobson S)).comp e.toRingHom)
    fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr <| by
      have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
      exact Ring.le_comap_jacobson e.toRingHom hx
  invFun := Ideal.Quotient.lift (Ring.jacobson S)
    ((Ideal.Quotient.mk (Ring.jacobson R)).comp e.symm.toRingHom)
    fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr <| by
      have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
      exact Ring.le_comap_jacobson e.symm.toRingHom hx
  left_inv q := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact congrArg (Ideal.Quotient.mk (Ring.jacobson R)) (e.symm_apply_apply r)
  right_inv q := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact congrArg (Ideal.Quotient.mk (Ring.jacobson S)) (e.apply_symm_apply s)
  map_mul' := map_mul _
  map_add' := map_add _

/-- Definitional characterization of `(PaperLib.RingEquiv.quotientJacobson e).toRingHom` via
`Ideal.Quotient.lift`. -/
theorem RingEquiv.quotientJacobson_def (e : R ≃+* S) :
    (RingEquiv.quotientJacobson e : R ⧸ Ring.jacobson R →+* S ⧸ Ring.jacobson S) =
      Ideal.Quotient.lift (Ring.jacobson R)
        ((Ideal.Quotient.mk (Ring.jacobson S)).comp e.toRingHom)
        (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr <| by
          have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
          exact Ring.le_comap_jacobson e.toRingHom hx) := by
  rfl

/-- `PaperLib.RingEquiv.quotientJacobson e` sends the residue class of `r` to that of `e r`. -/
@[simp, grind =]
theorem RingEquiv.quotientJacobson_mk (e : R ≃+* S) (r : R) :
    RingEquiv.quotientJacobson e (Ideal.Quotient.mk (Ring.jacobson R) r) =
      Ideal.Quotient.mk (Ring.jacobson S) (e r) := by
  rfl

/-- `(PaperLib.RingEquiv.quotientJacobson e).symm` sends the residue class of `s` to that of
`e.symm s`. -/
@[grind =]
theorem RingEquiv.quotientJacobson_symm_mk (e : R ≃+* S) (s : S) :
    (RingEquiv.quotientJacobson e).symm (Ideal.Quotient.mk (Ring.jacobson S) s) =
      Ideal.Quotient.mk (Ring.jacobson R) (e.symm s) := by
  rfl

/-- The inverse of `PaperLib.RingEquiv.quotientJacobson e` is
`PaperLib.RingEquiv.quotientJacobson e.symm`. -/
@[simp]
theorem RingEquiv.quotientJacobson_symm (e : R ≃+* S) :
    (RingEquiv.quotientJacobson e).symm = RingEquiv.quotientJacobson e.symm := by
  rfl

/-- `PaperLib.RingEquiv.quotientJacobson` sends `RingEquiv.refl R` to `RingEquiv.refl _`. -/
@[simp]
theorem RingEquiv.quotientJacobson_refl (A : Type*) [Ring A] :
    RingEquiv.quotientJacobson (RingEquiv.refl A) = RingEquiv.refl (A ⧸ Ring.jacobson A) :=
  RingEquiv.toRingHom_injective (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl))

/-- `PaperLib.RingEquiv.quotientJacobson` commutes with `RingEquiv.trans`. -/
@[simp]
theorem RingEquiv.quotientJacobson_trans {T : Type*} [Ring T] (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    RingEquiv.quotientJacobson (e₁.trans e₂) =
      (RingEquiv.quotientJacobson e₁).trans (RingEquiv.quotientJacobson e₂) :=
  RingEquiv.toRingHom_injective (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl))

/-- Transport of `IsSemilocalRing` along a ring equivalence `e : R ≃+* S`. -/
theorem RingEquiv.isSemilocalRing (e : R ≃+* S) [IsSemilocalRing R] : IsSemilocalRing S :=
  ⟨(RingEquiv.quotientJacobson e).isSemisimpleRing⟩

/-- A ring equivalence `e : R ≃+* S` preserves and reflects `IsSemilocalRing`. -/
theorem RingEquiv.isSemilocalRing_iff (e : R ≃+* S) :
    IsSemilocalRing R ↔ IsSemilocalRing S :=
  ⟨fun _ ↦ RingEquiv.isSemilocalRing e, fun _ ↦ RingEquiv.isSemilocalRing e.symm⟩

/-- In a binary product `R × S` of associative unital rings, an element `x` belongs to
`Ring.jacobson (R × S)` if and only if `x.1 ∈ Ring.jacobson R` and `x.2 ∈ Ring.jacobson S`. -/
@[grind =]
theorem Ring.mem_jacobson_prod_iff {x : R × S} :
    x ∈ Ring.jacobson (R × S) ↔ x.1 ∈ Ring.jacobson R ∧ x.2 ∈ Ring.jacobson S := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩, fun ⟨h₁, h₂⟩ p ↦ ?_⟩
  · simpa using (Prod.isUnit_iff.mp (h (y, 0))).1
  · simpa using (Prod.isUnit_iff.mp (h (0, z))).2
  · exact Prod.isUnit_iff.mpr ⟨h₁ p.1, h₂ p.2⟩

variable (R S) in
/-- For associative unital rings `R` and `S`, the Jacobson radical of `R × S` is the product ideal
`Ideal.prod (Ring.jacobson R) (Ring.jacobson S)`. -/
theorem Ring.jacobson_prod :
    Ring.jacobson (R × S) = Ideal.prod (Ring.jacobson R) (Ring.jacobson S) := by
  ext x
  rw [Ring.mem_jacobson_prod_iff, Ideal.mem_prod]

variable (R S) in
/-- Canonical ring homomorphism `(R × S) ⧸ Ring.jacobson (R × S) →+*
(R ⧸ Ring.jacobson R) × (S ⧸ Ring.jacobson S)` descending coordinatewise modulo Jacobson
radicals. -/
def Ring.quotientJacobsonProdHom :
    ((R × S) ⧸ Ring.jacobson (R × S)) →+* (R ⧸ Ring.jacobson R) × (S ⧸ Ring.jacobson S) :=
  Ideal.Quotient.lift (Ring.jacobson (R × S))
    ((Ideal.Quotient.mk (Ring.jacobson R)).prodMap (Ideal.Quotient.mk (Ring.jacobson S)))
    fun _ hx ↦ Prod.ext
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ring.mem_jacobson_prod_iff.mp hx).1)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ring.mem_jacobson_prod_iff.mp hx).2)

variable (R S) in
/-- Definitional characterization of `PaperLib.Ring.quotientJacobsonProdHom`. -/
theorem Ring.quotientJacobsonProdHom_def :
    Ring.quotientJacobsonProdHom R S =
      Ideal.Quotient.lift (Ring.jacobson (R × S))
        ((Ideal.Quotient.mk (Ring.jacobson R)).prodMap (Ideal.Quotient.mk (Ring.jacobson S)))
        fun _ hx ↦ Prod.ext
          (Ideal.Quotient.eq_zero_iff_mem.mpr (Ring.mem_jacobson_prod_iff.mp hx).1)
          (Ideal.Quotient.eq_zero_iff_mem.mpr (Ring.mem_jacobson_prod_iff.mp hx).2) := by
  rfl

/-- Evaluation of `PaperLib.Ring.quotientJacobsonProdHom` on a residue class modulo
`Ring.jacobson (R × S)`. -/
@[simp, grind =]
theorem Ring.quotientJacobsonProdHom_mk (x : R × S) :
    Ring.quotientJacobsonProdHom R S (Ideal.Quotient.mk (Ring.jacobson (R × S)) x) =
      (Ideal.Quotient.mk (Ring.jacobson R) x.1, Ideal.Quotient.mk (Ring.jacobson S) x.2) := by
  rfl

variable (R S) in
/-- `PaperLib.Ring.quotientJacobsonProdHom R S` is bijective. -/
theorem Ring.quotientJacobsonProdHom_bijective :
    Function.Bijective (Ring.quotientJacobsonProdHom R S) := by
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (eq_bot_iff.mpr fun q hq ↦ ?_), fun p ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker, Ring.quotientJacobsonProdHom_mk, Prod.mk_eq_zero,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      ← Ring.mem_jacobson_prod_iff, ← Ideal.Quotient.eq_zero_iff_mem] at hq
    exact Ideal.mem_bot.mpr hq
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective p.1
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective p.2
    exact ⟨Ideal.Quotient.mk (Ring.jacobson (R × S)) (r, s), Prod.ext hr hs⟩

variable (R S) in
/-- Canonical ring isomorphism splitting `((R × S) ⧸ Ring.jacobson (R × S))` as the product of
radical quotients `(R ⧸ Ring.jacobson R) × (S ⧸ Ring.jacobson S)`. -/
noncomputable def Ring.quotientJacobsonProdEquiv :
    ((R × S) ⧸ Ring.jacobson (R × S)) ≃+* (R ⧸ Ring.jacobson R) × (S ⧸ Ring.jacobson S) :=
  RingEquiv.ofBijective (Ring.quotientJacobsonProdHom R S)
    (Ring.quotientJacobsonProdHom_bijective R S)

variable (R S) in
/-- Underlying ring homomorphism of `PaperLib.Ring.quotientJacobsonProdEquiv` is
`PaperLib.Ring.quotientJacobsonProdHom`. -/
theorem Ring.quotientJacobsonProdEquiv_def :
    (Ring.quotientJacobsonProdEquiv R S :
      ((R × S) ⧸ Ring.jacobson (R × S)) →+* (R ⧸ Ring.jacobson R) × (S ⧸ Ring.jacobson S)) =
      Ring.quotientJacobsonProdHom R S := by
  rfl

/-- Evaluation of `PaperLib.Ring.quotientJacobsonProdEquiv` on a residue class modulo
`Ring.jacobson (R × S)`. -/
@[simp, grind =]
theorem Ring.quotientJacobsonProdEquiv_mk (x : R × S) :
    Ring.quotientJacobsonProdEquiv R S (Ideal.Quotient.mk (Ring.jacobson (R × S)) x) =
      (Ideal.Quotient.mk (Ring.jacobson R) x.1, Ideal.Quotient.mk (Ring.jacobson S) x.2) := by
  rfl

/-- Evaluation of `(PaperLib.Ring.quotientJacobsonProdEquiv R S).symm` on a pair of residue
classes. -/
@[simp, grind =]
theorem Ring.quotientJacobsonProdEquiv_symm_mk (r : R) (s : S) :
    (Ring.quotientJacobsonProdEquiv R S).symm
        (Ideal.Quotient.mk (Ring.jacobson R) r, Ideal.Quotient.mk (Ring.jacobson S) s) =
      Ideal.Quotient.mk (Ring.jacobson (R × S)) (r, s) :=
  (Ring.quotientJacobsonProdEquiv R S).symm_apply_eq.mpr rfl

/-- The binary product `R × S` of two semilocal rings is semilocal. -/
instance IsSemilocalRing.prod [IsSemilocalRing R] [IsSemilocalRing S] :
    IsSemilocalRing (R × S) :=
  ⟨(Ring.quotientJacobsonProdEquiv R S).symm.isSemisimpleRing⟩

/-- A binary product `R × S` is semilocal if and only if both `R` and `S` are semilocal. -/
@[grind =]
theorem isSemilocalRing_prod_iff :
    IsSemilocalRing (R × S) ↔ IsSemilocalRing R ∧ IsSemilocalRing S :=
  ⟨fun _ ↦ ⟨IsSemilocalRing.of_surjective (RingHom.fst R S) Prod.fst_surjective,
    IsSemilocalRing.of_surjective (RingHom.snd R S) Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Any finite indexed product `∀ i, R i` of semilocal rings is semilocal. -/
instance IsSemilocalRing.pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, IsSemilocalRing (A i)] : IsSemilocalRing (∀ i, A i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have : ∀ a, IsSemilocalRing (A (e a)) := fun _ ↦ inferInstance
    exact (RingEquiv.isSemilocalRing_iff (RingEquiv.piCongrLeft' A e.symm)).mpr ih
  | h_empty =>
    have : Subsingleton (∀ i, A i) := ⟨fun f g ↦ funext isEmptyElim⟩
    infer_instance
  | h_option ih =>
    have : IsSemilocalRing (∀ i, A (some i)) := ih
    exact (RingEquiv.isSemilocalRing_iff RingEquiv.piOptionEquivProd).mpr inferInstance

end Permanence

/-! ### 3. Collapse on simple unital rings -/

section SimpleCollapse

variable {R : Type*} [Ring R] [IsSimpleRing R]

variable (R) in
/-- Every simple unital ring has zero Jacobson radical (`Ring.jacobson R = ⊥`). -/
theorem IsSimpleRing.jacobson_eq_bot : Ring.jacobson R = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ Ideal.mem_bot.mpr <|
    (Ideal.Quotient.mk (Ring.jacobson R)).injective
      ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).trans (map_zero _).symm)

/-- Every simple unital semilocal ring is semisimple: simplicity forces `Ring.jacobson R = ⊥`, so
`R ≃+* R ⧸ Ring.jacobson R` is semisimple. -/
theorem IsSimpleRing.isSemisimpleRing_of_isSemilocalRing [IsSemilocalRing R] :
    IsSemisimpleRing R :=
  (RingEquiv.ofBijective (Ideal.Quotient.mk (Ring.jacobson R))
    ⟨(Ideal.Quotient.mk (Ring.jacobson R)).injective,
      Ideal.Quotient.mk_surjective⟩).symm.isSemisimpleRing

/-- Every simple unital semilocal ring is left Artinian. -/
theorem IsSimpleRing.isArtinianRing_of_isSemilocalRing [IsSemilocalRing R] : IsArtinianRing R := by
  have : IsSemisimpleRing R := IsSimpleRing.isSemisimpleRing_of_isSemilocalRing
  infer_instance

/-- Every simple unital semilocal ring is right Artinian (`IsArtinianRing Rᵐᵒᵖ`). -/
theorem IsSimpleRing.isArtinianRing_mulOpposite_of_isSemilocalRing [IsSemilocalRing R] :
    IsArtinianRing Rᵐᵒᵖ :=
  IsSimpleRing.isArtinianRing_of_isSemilocalRing (R := Rᵐᵒᵖ)

/-- Every simple unital semilocal ring is a left Goldie ring. -/
theorem IsSimpleRing.isLeftGoldieRing_of_isSemilocalRing [IsSemilocalRing R] :
    IsLeftGoldieRing R := by
  have : IsArtinianRing R := IsSimpleRing.isArtinianRing_of_isSemilocalRing
  exact isLeftGoldieRing_of_isNoetherianRing

/-- Every simple unital semilocal ring is a right Goldie ring. -/
theorem IsSimpleRing.isRightGoldieRing_of_isSemilocalRing [IsSemilocalRing R] :
    IsRightGoldieRing R := by
  have : IsArtinianRing Rᵐᵒᵖ := IsSimpleRing.isArtinianRing_mulOpposite_of_isSemilocalRing
  exact isRightGoldieRing_of_isNoetherianRing_mulOpposite

/-- Every simple unital semilocal ring is a two-sided Goldie ring. -/
theorem IsSimpleRing.isGoldieRing_of_isSemilocalRing [IsSemilocalRing R] : IsGoldieRing R :=
  (isGoldieRing_iff R).mpr
    ⟨IsSimpleRing.isLeftGoldieRing_of_isSemilocalRing,
      IsSimpleRing.isRightGoldieRing_of_isSemilocalRing⟩

end SimpleCollapse

/-! ### 4. Concrete `[Nontrivial]` separation witnesses -/

section Witnesses

private lemma not_isLocalRing_zmod_six_aux : ¬ IsLocalRing (ZMod 6) := fun h ↦ by
  rcases h.isUnit_or_isUnit_of_add_one (show (3 : ZMod 6) + 4 = 1 by decide) with h3 | h4
  · exact (by decide : ¬ IsUnit (3 : ZMod 6)) h3
  · exact (by decide : ¬ IsUnit (4 : ZMod 6)) h4

private lemma not_isLocalRing_rat_prod_rat_aux : ¬ IsLocalRing (ℚ × ℚ) := fun h ↦ by
  have hsum : ((1 : ℚ), (0 : ℚ)) + (0, 1) = 1 := by ext <;> simp
  rcases h.isUnit_or_isUnit_of_add_one hsum with hu | hu
  · exact not_isUnit_zero (Prod.isUnit_iff.mp hu).2
  · exact not_isUnit_zero (Prod.isUnit_iff.mp hu).1

/-- The finite ring `ZMod 6` is semilocal. -/
theorem isSemilocalRing_zmod_six : IsSemilocalRing (ZMod 6) := by
  have : IsArtinianRing (ZMod 6) := isArtinianRing_iff.mpr isArtinian_of_finite
  infer_instance

/-- `ZMod 6` is a nontrivial commutative semilocal ring that is not a local ring. -/
theorem isSemilocalRing_and_not_isLocalRing_zmod_six :
    IsSemilocalRing (ZMod 6) ∧ ¬ IsLocalRing (ZMod 6) :=
  ⟨isSemilocalRing_zmod_six, not_isLocalRing_zmod_six_aux⟩

/-- The product ring `ℚ × ℚ` is semilocal. -/
theorem isSemilocalRing_rat_prod_rat : IsSemilocalRing (ℚ × ℚ) :=
  inferInstance

/-- `ℚ × ℚ` is a nontrivial reduced commutative semilocal ring that is not a local ring. -/
theorem isSemilocalRing_and_not_isLocalRing_rat_prod_rat :
    IsSemilocalRing (ℚ × ℚ) ∧ ¬ IsLocalRing (ℚ × ℚ) :=
  ⟨isSemilocalRing_rat_prod_rat, not_isLocalRing_rat_prod_rat_aux⟩

/-- The ring of integers `ℤ` is not semilocal (`ℤ ⧸ Ring.jacobson ℤ ≃+* ℤ` is not Artinian). -/
theorem not_isSemilocalRing_int : ¬ IsSemilocalRing ℤ := by
  intro h
  have hjac : Ring.jacobson ℤ = ⊥ := by
    rw [eq_bot_iff]
    intro n hn
    rw [Ideal.mem_bot]
    have hu1 : IsUnit (1 + 2 * n) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hn 2
    have hu2 : IsUnit (1 + (-2) * n) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hn (-2)
    rcases Int.isUnit_iff.mp hu1 with h1 | h1 <;>
      rcases Int.isUnit_iff.mp hu2 with h2 | h2 <;> omega
  have heq : IsSemilocalRing ℤ := h
  have hArtQuot : IsArtinianRing (ℤ ⧸ Ring.jacobson ℤ) :=
    isSemilocalRing_iff_isArtinianRing_quotient_jacobson.mp heq
  let eqv : (ℤ ⧸ Ring.jacobson ℤ) ≃+* ℤ :=
    (Ideal.quotEquivOfEq hjac).trans (RingEquiv.quotientBot ℤ)
  have : IsArtinianRing ℤ := eqv.isArtinianRing
  obtain ⟨k, hk⟩ := (IsArtinianRing.isField_of_isDomain ℤ).mul_inv_cancel (by decide : (2 : ℤ) ≠ 0)
  have hu2 : IsUnit (2 : ℤ) := ⟨⟨2, k, hk, by rw [mul_comm, hk]⟩, rfl⟩
  rcases Int.isUnit_iff.mp hu2 with h2 | h2 <;> norm_num at h2

/-- Existential `[Nontrivial]` separation witness: there exists a nontrivial commutative semilocal
ring (`ZMod 6`) that is not a local ring. -/
theorem exists_nontrivial_isSemilocalRing_and_not_isLocalRing :
    ∃ (R : Type) (_ : CommRing R), Nontrivial R ∧ IsSemilocalRing R ∧ ¬ IsLocalRing R :=
  ⟨ZMod 6, inferInstance, ⟨⟨0, 1, by decide⟩⟩, isSemilocalRing_zmod_six,
    not_isLocalRing_zmod_six_aux⟩

/-- Existential `[Nontrivial]` negative witness: there exists a nontrivial commutative integral
domain (`ℤ`) that is not semilocal. -/
theorem exists_nontrivial_not_isSemilocalRing :
    ∃ (R : Type) (_ : CommRing R), Nontrivial R ∧ IsDomain R ∧ ¬ IsSemilocalRing R :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, not_isSemilocalRing_int⟩

end Witnesses

end PaperLib
