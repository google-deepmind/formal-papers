module

public import PaperLib.Algebra.AffineMonoid.Normal.GroupAlgebra
public import PaperLib.Algebra.AffineMonoid.Seminormal.Characterization

import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.MonoidAlgebra.GroupCompletion
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.MonoidAlgebra.Saturation

/-!
# The Hochster--Gilmer Normality Criterion and Module-Finiteness of Normalization

This module builds on `PaperLib.Algebra.AffineMonoid.Normal.GroupAlgebra` to establish:

1. **Localization to `R[Gp(M)]` and the Hochster--Gilmer normality criterion**: realizes
   `AddMonoidAlgebra R (GrothendieckAddGroup M)` as the monomial localization of
   `AddMonoidAlgebra R M`, identifies `R[AddCommMonoid.normalization M]` with the integral closure
   of `R[M]` in `FractionRing R[M] ≃ₐ[R[M]] FractionRing R[Gp(M)]`, and proves the Hochster--Gilmer
   equivalence `IsIntegrallyClosed R[M] ↔ IsIntegrallyClosed R ∧ IsNormalAddMonoid M` in both
   additive and multiplicative forms.
2. **Module-finiteness of monoid algebra normalization**: proves that for any commutative ring `R`
   and finitely generated additive commutative monoid `M`, `R[M] →+* R[normalization M]` is
   module-finite, and hence over an integrally closed domain `R` and affine additive monoid `M`,
   `integralClosure R[M] (FractionRing R[M])` is a finitely generated `R[M]`-module.
3. **Separating witnesses**: verifies positive normality witnesses on `ℕ`, `ℤ`, `ℕ × ℕ`, and
   `Multiplicative ℕ`, negative normality witnesses on `whitneySubmonoid` and `cuspSubmonoid`, and
   active integrality and module-finiteness witnesses on `cuspSubmonoid`.

## Main declarations

- `AddMonoidAlgebra.isLocalization_grothendieckAddGroup`,
  `AddMonoidAlgebra.fractionRingGrothendieckAlgEquiv`,
  `AddMonoidAlgebra.isIntegralClosure_normalization_fractionRing_grothendieck`,
  `AddMonoidAlgebra.isIntegralClosure_normalization_fractionRing`,
  `AddMonoidAlgebra.normalizationMonoidAlgebraEquivIntegralClosure`: localization structure of
  `R[Gp(M)]`, fraction-field equivalence, and realization of `integralClosure R[M] (Frac R[M])`.
- `AddMonoidAlgebra.isIntegrallyClosed_normalization`, `AddMonoidAlgebra.isIntegrallyClosed_iff`,
  `MonoidAlgebra.isIntegrallyClosed_iff`: the Hochster--Gilmer normality criterion.
- `AddMonoidAlgebra.finite_mapDomainRingHom_toNormalization`,
  `AddMonoidAlgebra.moduleFinite_integralClosure_fractionRing`: module-finiteness of monoid algebra
  normalization and of the integral closure of an affine monoid algebra.
- `one_neg_two_mem_nonnegHalfspace_fst`, `neg_one_two_notMem_nonnegHalfspace_fst`,
  `isIntegrallyClosed_addMonoidAlgebra_int_nat`, `isIntegrallyClosed_addMonoidAlgebra_int_int`,
  `AffineAddMonoid.not_isIntegrallyClosed_addMonoidAlgebra_int_whitneySubmonoid`,
  `AffineAddMonoid.not_isIntegrallyClosed_addMonoidAlgebra_int_cuspSubmonoid`,
  `AffineAddMonoid.isIntegralElem_single_cuspMissingGen`,
  `AffineAddMonoid.moduleFinite_integralClosure_cuspSubmonoid`: separating witnesses.
-/

@[expose] public section

open Algebra Function Polynomial
open scoped nonZeroDivisors

/-! ### Localization to `R[Gp(M)]` and the Hochster--Gilmer Normality Criterion -/

section HochsterGilmer

namespace AddMonoidAlgebra

section AlgebraTower

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M]

/-- Canonical `AddMonoidAlgebra R M`-algebra structure on
`AddMonoidAlgebra R (AddCommMonoid.normalization M)` via `AddCommMonoid.toNormalization`. -/
noncomputable instance instAlgebraToNormalization :
    Algebra (AddMonoidAlgebra R M) (AddMonoidAlgebra R (AddCommMonoid.normalization M)) :=
  (mapDomainRingHom R (AddCommMonoid.toNormalization (M := M))).toAlgebra

/-- Canonical `AddMonoidAlgebra R M`-algebra structure on
`AddMonoidAlgebra R (GrothendieckAddGroup M)` via `GrothendieckAddGroup.of`. -/
noncomputable instance instAlgebraGrothendieckAddGroup :
    Algebra (AddMonoidAlgebra R M) (AddMonoidAlgebra R (GrothendieckAddGroup M)) :=
  (mapDomainRingHom R (GrothendieckAddGroup.of (M := M))).toAlgebra

/-- Canonical `AddMonoidAlgebra R (AddCommMonoid.normalization M)`-algebra structure on
`AddMonoidAlgebra R (GrothendieckAddGroup M)` via `(AddCommMonoid.normalization M).subtype`. -/
noncomputable instance instAlgebraNormalizationGrothendieckAddGroup :
    Algebra (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (AddMonoidAlgebra R (GrothendieckAddGroup M)) :=
  (mapDomainRingHom R (AddCommMonoid.normalization M).subtype).toAlgebra

/-- Scalar tower compatibility `R[M] → R[normalization M] → R[GrothendieckAddGroup M]`. -/
instance instIsScalarTowerNormalizationGrothendieck :
    IsScalarTower (AddMonoidAlgebra R M)
      (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (AddMonoidAlgebra R (GrothendieckAddGroup M)) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    change mapDomain GrothendieckAddGroup.of x =
      mapDomain (AddCommMonoid.normalization M).subtype
        (mapDomain AddCommMonoid.toNormalization x)
    rw [mapDomain_mapDomain]; rfl

end AlgebraTower

private lemma mem_groupClosure_mrange_grothendieckOf {M : Type*} [AddCommMonoid M]
    (x : GrothendieckAddGroup M) :
    x ∈ AddSubgroup.closure
      (AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) :
        Set (GrothendieckAddGroup M)) := by
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
  exact sub_mem (AddSubgroup.subset_closure ⟨a, rfl⟩) (AddSubgroup.subset_closure ⟨b, rfl⟩)

private lemma groupClosure_mrange_grothendieckOf_eq_top (M : Type*) [AddCommMonoid M] :
    AddSubgroup.closure
      (AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) :
        Set (GrothendieckAddGroup M)) = ⊤ :=
  _root_.eq_top_iff.mpr fun x _ ↦ mem_groupClosure_mrange_grothendieckOf x

section GrothendieckLocalization

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [IsCancelAdd M]

/-- For a cancellative additive commutative monoid `M` and commutative semiring `R`,
`AddMonoidAlgebra R (GrothendieckAddGroup M)` is the localization of `AddMonoidAlgebra R M` at the
submonoid `MonoidHom.mrange (AddMonoidAlgebra.of R M)` of coefficient-one monomials. -/
theorem isLocalization_grothendieckAddGroup :
    IsLocalization (MonoidHom.mrange (of R M))
      (AddMonoidAlgebra R (GrothendieckAddGroup M)) := by
  let S : AddSubmonoid (GrothendieckAddGroup M) :=
    AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M))
  let algS : Algebra (AddMonoidAlgebra R S)
      (AddMonoidAlgebra R (AddSubgroup.closure (S : Set (GrothendieckAddGroup M)))) :=
    (mapDomainRingHom R S.toGroupClosure).toAlgebra
  have hlocS : @IsLocalization _ _ (MonoidHom.mrange (of R S))
      (AddMonoidAlgebra R (AddSubgroup.closure (S : Set (GrothendieckAddGroup M)))) _ algS :=
    S.isLocalization_addMonoidAlgebra_groupClosure R
  let eM : M ≃+ S :=
    AddEquiv.ofBijective (GrothendieckAddGroup.of (M := M)).mrangeRestrict
      ⟨fun a b hab ↦ GrothendieckAddGroup.of_injective (congrArg Subtype.val hab),
        fun ⟨_, m, hm⟩ ↦ ⟨m, Subtype.ext hm⟩⟩
  let eG : AddSubgroup.closure (S : Set (GrothendieckAddGroup M)) ≃+ GrothendieckAddGroup M :=
    { toFun := Subtype.val
      invFun := fun g ↦ ⟨g, mem_groupClosure_mrange_grothendieckOf g⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have halgS : ∀ x : AddMonoidAlgebra R S,
      @algebraMap _ _ _ _ algS x = mapDomain S.toGroupClosure x := fun _ ↦ rfl
  have hcomp : ∀ a : AddMonoidAlgebra R M,
      algebraMap (AddMonoidAlgebra R M) (AddMonoidAlgebra R (GrothendieckAddGroup M)) a =
        mapDomainRingEquiv R eG (@algebraMap _ _ _ _ algS (mapDomainRingEquiv R eM a)) := by
    intro a; rw [halgS]
    change mapDomain (GrothendieckAddGroup.of (M := M)) a = _
    rw [mapDomainRingEquiv_eq_mapDomain, mapDomainRingEquiv_eq_mapDomain, mapDomain_mapDomain,
      mapDomain_mapDomain]
    exact congrArg (fun f ↦ mapDomain f a) (funext fun x ↦ (S.coe_toGroupClosure (eM x)).symm)
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, m, rfl⟩; rw [hcomp]
    have hm_S : mapDomainRingEquiv R eM (of R M m) ∈ MonoidHom.mrange (of R S) :=
      ⟨Multiplicative.ofAdd (eM m.toAdd), by simp [of_apply]⟩
    exact (@IsLocalization.map_units _ _ _ _ _ algS hlocS ⟨_, hm_S⟩).map
      (mapDomainRingEquiv R eG).toRingHom.toMonoidHom
  · intro p
    obtain ⟨⟨aS, sS⟩, haS⟩ :=
      @IsLocalization.surj _ _ _ _ _ algS hlocS ((mapDomainRingEquiv R eG).symm p)
    obtain ⟨u, hu⟩ := sS.property
    let m : Multiplicative M := Multiplicative.ofAdd (eM.symm u.toAdd)
    have hm_img : mapDomainRingEquiv R eM (of R M m) = sS.val := by rw [← hu]; simp [m, of_apply]
    refine ⟨⟨(mapDomainRingEquiv R eM).symm aS, ⟨of R M m, ⟨m, rfl⟩⟩⟩, ?_⟩
    have hmap := congrArg (mapDomainRingEquiv R eG) haS
    rw [map_mul, RingEquiv.apply_symm_apply] at hmap
    change p * algebraMap _ _ (of R M m) = algebraMap _ _ ((mapDomainRingEquiv R eM).symm aS)
    rw [hcomp, hcomp, RingEquiv.apply_symm_apply, hm_img]; exact hmap
  · intro a b hab
    rw [hcomp, hcomp] at hab
    obtain ⟨cS, hcS⟩ := @IsLocalization.exists_of_eq _ _ (MonoidHom.mrange (of R S)) _ _
      algS hlocS _ _ ((mapDomainRingEquiv R eG).injective hab)
    obtain ⟨u, hu⟩ := cS.property
    let m : Multiplicative M := Multiplicative.ofAdd (eM.symm u.toAdd)
    have hm_img : mapDomainRingEquiv R eM (of R M m) = cS.val := by rw [← hu]; simp [m, of_apply]
    refine ⟨⟨of R M m, ⟨m, rfl⟩⟩, (mapDomainRingEquiv R eM).injective ?_⟩
    simpa only [map_mul, hm_img] using hcS

/-- `IsLocalization` instance realizing `AddMonoidAlgebra R (GrothendieckAddGroup M)` as the
monomial localization of `AddMonoidAlgebra R M`. -/
instance instIsLocalizationGrothendieckAddGroup :
    IsLocalization (MonoidHom.mrange (of R M))
      (AddMonoidAlgebra R (GrothendieckAddGroup M)) :=
  isLocalization_grothendieckAddGroup R M

end GrothendieckLocalization

section FractionRingAndIntegralClosure

variable (R M : Type*) [CommRing R] [IsDomain R]
  [AddCommMonoid M] [IsCancelAdd M] [HasUniqueDiv M]

/-- Over an integral domain `R` and cancellative torsion-free `M`, every coefficient-one monomial
in `AddMonoidAlgebra R M` is a non-zero-divisor. -/
theorem mrange_of_le_nonZeroDivisors_hochster_gilmer :
    MonoidHom.mrange (of R M) ≤ (AddMonoidAlgebra R M)⁰ := by
  rintro _ ⟨m, rfl⟩
  rw [mem_nonZeroDivisors_iff_ne_zero, of_apply]; exact single_ne_zero.mpr one_ne_zero

/-- Canonical `R[GrothendieckAddGroup M]`-algebra structure on `FractionRing R[M]`. -/
noncomputable instance instAlgebraGrothendieckFractionRing :
    Algebra (AddMonoidAlgebra R (GrothendieckAddGroup M))
      (FractionRing (AddMonoidAlgebra R M)) :=
  IsLocalization.localizationAlgebraOfSubmonoidLe
    (AddMonoidAlgebra R (GrothendieckAddGroup M)) (FractionRing (AddMonoidAlgebra R M))
    (MonoidHom.mrange (of R M)) (AddMonoidAlgebra R M)⁰
    (mrange_of_le_nonZeroDivisors_hochster_gilmer R M)

/-- Scalar tower `R[M] → R[GrothendieckAddGroup M] → FractionRing R[M]`. -/
instance instIsScalarTowerGrothendieckFractionRing :
    IsScalarTower (AddMonoidAlgebra R M)
      (AddMonoidAlgebra R (GrothendieckAddGroup M))
      (FractionRing (AddMonoidAlgebra R M)) :=
  IsLocalization.localization_isScalarTower_of_submonoid_le
    (AddMonoidAlgebra R (GrothendieckAddGroup M)) (FractionRing (AddMonoidAlgebra R M))
    (MonoidHom.mrange (of R M)) (AddMonoidAlgebra R M)⁰
    (mrange_of_le_nonZeroDivisors_hochster_gilmer R M)

/-- `FractionRing R[M]` is canonically a fraction ring of `R[GrothendieckAddGroup M]`. -/
instance instIsFractionRingGrothendieckFractionRing :
    IsFractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M))
      (FractionRing (AddMonoidAlgebra R M)) :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (MonoidHom.mrange (of R M))
    (AddMonoidAlgebra R (GrothendieckAddGroup M)) (FractionRing (AddMonoidAlgebra R M))

/-- Canonical `R[normalization M]`-algebra structure on `FractionRing R[M]`. -/
noncomputable instance instAlgebraNormalizationFractionRing :
    Algebra (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (FractionRing (AddMonoidAlgebra R M)) :=
  ((algebraMap (AddMonoidAlgebra R (GrothendieckAddGroup M))
      (FractionRing (AddMonoidAlgebra R M))).comp
    (algebraMap (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (AddMonoidAlgebra R (GrothendieckAddGroup M)))).toAlgebra

/-- Scalar tower `R[normalization M] → R[GrothendieckAddGroup M] → FractionRing R[M]`. -/
instance instIsScalarTowerNormalizationGrothendieckFractionRing :
    IsScalarTower (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (AddMonoidAlgebra R (GrothendieckAddGroup M))
      (FractionRing (AddMonoidAlgebra R M)) :=
  IsScalarTower.of_algebraMap_eq'
    (R := AddMonoidAlgebra R (AddCommMonoid.normalization M))
    (S := AddMonoidAlgebra R (GrothendieckAddGroup M))
    (A := FractionRing (AddMonoidAlgebra R M)) rfl

/-- Scalar tower `R[M] → R[normalization M] → FractionRing R[M]`. -/
instance instIsScalarTowerNormalizationFractionRing :
    IsScalarTower (AddMonoidAlgebra R M)
      (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (FractionRing (AddMonoidAlgebra R M)) := by
  let A := AddMonoidAlgebra R M
  let N := AddMonoidAlgebra R (AddCommMonoid.normalization M)
  let B := AddMonoidAlgebra R (GrothendieckAddGroup M)
  let K := FractionRing A
  refine IsScalarTower.of_algebraMap_eq (R := A) (S := N) (A := K) fun x ↦ ?_
  rw [IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A N B,
    IsScalarTower.algebraMap_apply N B K]

/-- Canonical `AddMonoidAlgebra R M`-algebra isomorphism between
`FractionRing (AddMonoidAlgebra R M)` and
`FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M))`. -/
noncomputable def fractionRingGrothendieckAlgEquiv :
    FractionRing (AddMonoidAlgebra R M) ≃ₐ[AddMonoidAlgebra R M]
      FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M)) :=
  (IsLocalization.algEquiv (AddMonoidAlgebra R (GrothendieckAddGroup M))⁰
    (FractionRing (AddMonoidAlgebra R M))
    (FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M)))).restrictScalars
      (AddMonoidAlgebra R M)

/-- Definitional unfolding of `AddMonoidAlgebra.fractionRingGrothendieckAlgEquiv`. -/
lemma fractionRingGrothendieckAlgEquiv_def :
    fractionRingGrothendieckAlgEquiv R M =
      (IsLocalization.algEquiv (AddMonoidAlgebra R (GrothendieckAddGroup M))⁰
        (FractionRing (AddMonoidAlgebra R M))
        (FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M)))).restrictScalars
          (AddMonoidAlgebra R M) :=
  rfl

variable {R M} in
/-- `fractionRingGrothendieckAlgEquiv` commutes with `algebraMap` from
`R[GrothendieckAddGroup M]`. -/
@[simp, grind =]
theorem fractionRingGrothendieckAlgEquiv_algebraMap_grothendieck
    (b : AddMonoidAlgebra R (GrothendieckAddGroup M)) :
    fractionRingGrothendieckAlgEquiv R M
      (algebraMap (AddMonoidAlgebra R (GrothendieckAddGroup M))
        (FractionRing (AddMonoidAlgebra R M)) b) =
      algebraMap (AddMonoidAlgebra R (GrothendieckAddGroup M))
        (FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M))) b :=
  (IsLocalization.algEquiv (AddMonoidAlgebra R (GrothendieckAddGroup M))⁰
    (FractionRing (AddMonoidAlgebra R M))
    (FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M)))).commutes b

variable {R M} in
/-- `(fractionRingGrothendieckAlgEquiv R M).symm` commutes with `algebraMap` from
`R[GrothendieckAddGroup M]`. -/
@[simp, grind =]
theorem fractionRingGrothendieckAlgEquiv_symm_algebraMap_grothendieck
    (b : AddMonoidAlgebra R (GrothendieckAddGroup M)) :
    (fractionRingGrothendieckAlgEquiv R M).symm
      (algebraMap (AddMonoidAlgebra R (GrothendieckAddGroup M))
        (FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M))) b) =
      algebraMap (AddMonoidAlgebra R (GrothendieckAddGroup M))
        (FractionRing (AddMonoidAlgebra R M)) b :=
  (IsLocalization.algEquiv (AddMonoidAlgebra R (GrothendieckAddGroup M))⁰
    (FractionRing (AddMonoidAlgebra R M))
    (FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M)))).symm.commutes b

private lemma isIntegralClosure_normalization_of_isFractionRing [IsIntegrallyClosed R]
    (K : Type*) [CommRing K] [Algebra (AddMonoidAlgebra R M) K]
    [Algebra (AddMonoidAlgebra R (AddCommMonoid.normalization M)) K]
    [Algebra (AddMonoidAlgebra R (GrothendieckAddGroup M)) K]
    [IsScalarTower (AddMonoidAlgebra R M) (AddMonoidAlgebra R (GrothendieckAddGroup M)) K]
    [IsScalarTower (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (AddMonoidAlgebra R (GrothendieckAddGroup M)) K]
    [IsFractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M)) K] :
    IsIntegralClosure (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (AddMonoidAlgebra R M) K := by
  let N := AddMonoidAlgebra R (AddCommMonoid.normalization M)
  let B := AddMonoidAlgebra R (GrothendieckAddGroup M)
  have hB_ic : IsIntegrallyClosed B := isIntegrallyClosed_of_hasUniqueDiv R (GrothendieckAddGroup M)
  have hinj_norm : Injective (algebraMap N K) := by
    rw [IsScalarTower.algebraMap_eq N B K]
    exact (IsFractionRing.injective B K).comp
      (mapDomain_injective (AddCommMonoid.normalization M).subtype_injective)
  refine ⟨hinj_norm, fun {z} ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · obtain ⟨b, rfl⟩ := (isIntegrallyClosed_iff K).mp hB_ic (IsIntegral.tower_top (A := B) hz)
    have : FaithfulSMul B K :=
      (faithfulSMul_iff_algebraMap_injective B K).mpr (IsFractionRing.injective B K)
    have hb_int_M : (mapDomainRingHom R (GrothendieckAddGroup.of (M := M))).IsIntegralElem b :=
      (isIntegral_algebraMap_iff (A := B) (B := K)).mp hz
    obtain ⟨a, ha⟩ := RingHom.mem_range.mp
      ((isIntegralElem_grothendieckOf_iff_mem_range_normalization b).mp hb_int_M)
    exact ⟨a, by rw [IsScalarTower.algebraMap_apply N B K]; exact congrArg (algebraMap B K) ha⟩
  · rintro ⟨a, rfl⟩
    rw [IsScalarTower.algebraMap_apply N B K]
    have ha_int : IsIntegral (AddMonoidAlgebra R M) (algebraMap N B a) := by
      change (mapDomainRingHom R (GrothendieckAddGroup.of (M := M))).IsIntegralElem _
      exact (isIntegralElem_grothendieckOf_iff_mem_range_normalization _).mpr ⟨a, rfl⟩
    exact ha_int.map (IsScalarTower.toAlgHom (AddMonoidAlgebra R M) B K)

/-- Over an integrally closed integral domain `R` and cancellative torsion-free `M`,
`AddMonoidAlgebra R (AddCommMonoid.normalization M)` is the integral closure of
`AddMonoidAlgebra R M` inside `FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M))`. -/
theorem isIntegralClosure_normalization_fractionRing_grothendieck [IsIntegrallyClosed R] :
    IsIntegralClosure (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M))) :=
  isIntegralClosure_normalization_of_isFractionRing R M _

/-- `IsIntegralClosure` instance for `R[normalization M]` inside
`FractionRing R[GrothendieckAddGroup M]`. -/
instance instIsIntegralClosureNormalizationFractionRingGrothendieck [IsIntegrallyClosed R] :
    IsIntegralClosure (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R (GrothendieckAddGroup M))) :=
  isIntegralClosure_normalization_fractionRing_grothendieck R M

/-- Over an integrally closed integral domain `R` and cancellative torsion-free `M`,
`AddMonoidAlgebra R (AddCommMonoid.normalization M)` is the integral closure of
`AddMonoidAlgebra R M` inside `FractionRing (AddMonoidAlgebra R M)`. -/
theorem isIntegralClosure_normalization_fractionRing [IsIntegrallyClosed R] :
    IsIntegralClosure (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M)) :=
  isIntegralClosure_normalization_of_isFractionRing R M _

/-- `IsIntegralClosure` instance for `R[normalization M]` inside `FractionRing R[M]`. -/
instance instIsIntegralClosureNormalizationFractionRing [IsIntegrallyClosed R] :
    IsIntegralClosure (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M)) :=
  isIntegralClosure_normalization_fractionRing R M

/-- Canonical `AddMonoidAlgebra R M`-algebra isomorphism between
`AddMonoidAlgebra R (AddCommMonoid.normalization M)` and
`integralClosure (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M))`. -/
noncomputable def normalizationMonoidAlgebraEquivIntegralClosure [IsIntegrallyClosed R] :
    AddMonoidAlgebra R (AddCommMonoid.normalization M) ≃ₐ[AddMonoidAlgebra R M]
      integralClosure (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M)) :=
  IsIntegralClosure.equiv (AddMonoidAlgebra R M)
    (AddMonoidAlgebra R (AddCommMonoid.normalization M))
    (FractionRing (AddMonoidAlgebra R M))
    (integralClosure (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M)))

/-- Definitional unfolding of `AddMonoidAlgebra.normalizationMonoidAlgebraEquivIntegralClosure`. -/
lemma normalizationMonoidAlgebraEquivIntegralClosure_def [IsIntegrallyClosed R] :
    normalizationMonoidAlgebraEquivIntegralClosure R M =
      IsIntegralClosure.equiv (AddMonoidAlgebra R M)
        (AddMonoidAlgebra R (AddCommMonoid.normalization M))
        (FractionRing (AddMonoidAlgebra R M))
        (integralClosure (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M))) :=
  rfl

variable {R M} in
/-- Coercing `normalizationMonoidAlgebraEquivIntegralClosure R M x` to `FractionRing R[M]` gives
`algebraMap _ _ x`. -/
@[simp, grind =]
theorem coe_normalizationMonoidAlgebraEquivIntegralClosure_apply [IsIntegrallyClosed R]
    (x : AddMonoidAlgebra R (AddCommMonoid.normalization M)) :
    (normalizationMonoidAlgebraEquivIntegralClosure R M x :
      FractionRing (AddMonoidAlgebra R M)) =
      algebraMap (AddMonoidAlgebra R (AddCommMonoid.normalization M))
        (FractionRing (AddMonoidAlgebra R M)) x :=
  IsIntegralClosure.algebraMap_equiv (AddMonoidAlgebra R M)
    (AddMonoidAlgebra R (AddCommMonoid.normalization M))
    (FractionRing (AddMonoidAlgebra R M))
    (integralClosure (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M))) x

variable {R M} in
/-- Applying `algebraMap` to `(normalizationMonoidAlgebraEquivIntegralClosure R M).symm y` recovers
`(y : FractionRing R[M])`. -/
@[simp, grind =]
theorem algebraMap_normalizationMonoidAlgebraEquivIntegralClosure_symm [IsIntegrallyClosed R]
    (y : integralClosure (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M))) :
    algebraMap (AddMonoidAlgebra R (AddCommMonoid.normalization M))
      (FractionRing (AddMonoidAlgebra R M))
      ((normalizationMonoidAlgebraEquivIntegralClosure R M).symm y) =
      (y : FractionRing (AddMonoidAlgebra R M)) := by
  rw [← coe_normalizationMonoidAlgebraEquivIntegralClosure_apply, AlgEquiv.apply_symm_apply]

/-- Over an integrally closed integral domain `R` and cancellative torsion-free `M`, the
normalization monoid algebra `AddMonoidAlgebra R (AddCommMonoid.normalization M)` is an integrally
closed integral domain. -/
theorem isIntegrallyClosed_normalization [IsIntegrallyClosed R] :
    IsIntegrallyClosed (AddMonoidAlgebra R (AddCommMonoid.normalization M)) := by
  let N := AddMonoidAlgebra R (AddCommMonoid.normalization M)
  let K := FractionRing (AddMonoidAlgebra R M)
  have : FaithfulSMul N K :=
    (faithfulSMul_iff_algebraMap_injective N K).mpr
      (IsIntegralClosure.algebraMap_injective N (AddMonoidAlgebra R M) K)
  have : IsIntegrallyClosedIn N K :=
    IsIntegrallyClosedIn.of_isIntegralClosure (R := AddMonoidAlgebra R M)
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn N K

/-- `IsIntegrallyClosed` instance on `AddMonoidAlgebra R (AddCommMonoid.normalization M)`. -/
instance instIsIntegrallyClosedNormalization [IsIntegrallyClosed R] :
    IsIntegrallyClosed (AddMonoidAlgebra R (AddCommMonoid.normalization M)) :=
  isIntegrallyClosed_normalization R M

end FractionRingAndIntegralClosure

section NormalityCriterion

variable {R M : Type*} [CommRing R] [IsDomain R]
  [AddCommMonoid M] [IsCancelAdd M] [HasUniqueDiv M]

private lemma isIntegrallyClosed_base_of_addMonoidAlgebra
    (hRM : IsIntegrallyClosed (AddMonoidAlgebra R M)) : IsIntegrallyClosed R := by
  let A := AddMonoidAlgebra R M
  let ι : R →+* A := singleZeroRingHom
  have hcomap : R⁰ ≤ A⁰.comap ι := fun s hs ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact fun hs0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp hs (single_eq_zero.mp hs0)
  let φ : FractionRing R →+* FractionRing A := IsLocalization.map (FractionRing A) ι hcomap
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z ⟨P, hPmonic, hPeval⟩
  obtain ⟨⟨r, s, hs⟩, hz_spec⟩ := IsLocalization.surj R⁰ z
  have hs_ne : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have hφ_int : IsIntegral A (φ z) := by
    refine ⟨P.map ι, hPmonic.map ι, ?_⟩
    have hcomp : (algebraMap A (FractionRing A)).comp ι = φ.comp (algebraMap R (FractionRing R)) :=
      (IsLocalization.map_comp (M := R⁰) (S := FractionRing R) (T := A⁰) hcomap).symm
    rw [eval₂_map, hcomp, ← hom_eval₂, hPeval, map_zero]
  obtain ⟨f, hf⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp hRM hφ_int
  have hfs_eq : f * single 0 s = single 0 r := by
    apply IsFractionRing.injective A (FractionRing A)
    have hφ_spec := congrArg φ hz_spec
    rw [map_mul, IsLocalization.map_eq hcomap s, IsLocalization.map_eq hcomap r] at hφ_spec
    rwa [map_mul, hf]
  have hr_eq : f.coeff 0 * s = r := by
    simpa [coeff_mul_single_zero] using congrArg (fun x : A ↦ x.coeff 0) hfs_eq
  refine ⟨f.coeff 0, ?_⟩
  have hsK_ne : algebraMap R (FractionRing R) s ≠ 0 :=
    fun h0 ↦ hs_ne (IsFractionRing.injective R (FractionRing R) (by simpa only [map_zero] using h0))
  exact mul_right_cancel₀ hsK_ne (by rw [← map_mul, hr_eq, hz_spec])

omit [HasUniqueDiv M] in
private lemma isNormalAddMonoid_of_addMonoidAlgebra
    (hRM : IsIntegrallyClosed (AddMonoidAlgebra R M)) : IsNormalAddMonoid M := by
  let S : AddSubmonoid (GrothendieckAddGroup M) :=
    AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M))
  let eM : M ≃+ S :=
    AddEquiv.ofBijective (GrothendieckAddGroup.of (M := M)).mrangeRestrict
      ⟨fun a b hab ↦ GrothendieckAddGroup.of_injective (congrArg Subtype.val hab),
        fun ⟨_, m, hm⟩ ↦ ⟨m, Subtype.ext hm⟩⟩
  let _ : IsIntegrallyClosed (AddMonoidAlgebra R S) :=
    let _ := hRM; IsIntegrallyClosed.of_equiv (mapDomainRingEquiv R eM)
  have hsat := S.nsmulSaturation_inf_closure_eq_self_of_isIntegrallyClosed_addMonoidAlgebra R
  rw [groupClosure_mrange_grothendieckOf_eq_top M, AddSubgroup.top_toAddSubmonoid, inf_top_eq]
    at hsat
  rw [isNormalAddMonoid_iff]
  intro x n hn hnx
  have hx_sat : x ∈ S.nsmulSaturation := AddSubmonoid.mem_nsmulSaturation.mpr ⟨n, hn, hnx⟩
  rwa [hsat] at hx_sat

private lemma isIntegrallyClosed_of_normal [IsIntegrallyClosed R] [IsNormalAddMonoid M] :
    IsIntegrallyClosed (AddMonoidAlgebra R M) := by
  have heq : AddCommMonoid.normalization M =
      AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) :=
    AddSubmonoid.nsmulSaturation_eq_self ((isNormalAddMonoid_iff_nsmulSaturated M).mp inferInstance)
  let eNorm : M ≃+ AddCommMonoid.normalization M :=
    AddEquiv.ofBijective (AddCommMonoid.toNormalization (M := M))
      ⟨fun a b hab ↦ GrothendieckAddGroup.of_injective (congrArg Subtype.val hab),
        fun ⟨g, hg⟩ ↦ by obtain ⟨m, rfl⟩ := heq ▸ hg; exact ⟨m, Subtype.ext rfl⟩⟩
  exact IsIntegrallyClosed.of_equiv (mapDomainRingEquiv R eNorm.symm)

/-- **Hochster--Gilmer normality criterion (additive form)**: over an integral domain `R` and a
cancellative torsion-free additive commutative monoid `M`, `AddMonoidAlgebra R M` is integrally
closed if and only if `R` is integrally closed and `M` is a normal additive monoid. -/
theorem isIntegrallyClosed_iff :
    IsIntegrallyClosed (AddMonoidAlgebra R M) ↔ IsIntegrallyClosed R ∧ IsNormalAddMonoid M :=
  ⟨fun h ↦ ⟨isIntegrallyClosed_base_of_addMonoidAlgebra h,
      isNormalAddMonoid_of_addMonoidAlgebra h⟩,
    fun ⟨hR, hM⟩ ↦ by let _ := hR; let _ := hM; exact isIntegrallyClosed_of_normal⟩

/-- `AddMonoidAlgebra R M` is integrally closed whenever `R` is an integrally closed domain and `M`
is a cancellative torsion-free normal additive commutative monoid. -/
instance instIsIntegrallyClosed [IsIntegrallyClosed R] [IsNormalAddMonoid M] :
    IsIntegrallyClosed (AddMonoidAlgebra R M) :=
  isIntegrallyClosed_of_normal

end NormalityCriterion

end AddMonoidAlgebra

namespace MonoidAlgebra

variable {R M : Type*} [CommRing R] [IsDomain R]
  [CommMonoid M] [IsCancelMul M] [HasUniqueRoots M]

/-- **Hochster--Gilmer normality criterion (multiplicative form)**: over an integral domain `R` and
a cancellative torsion-free commutative monoid `M`, `MonoidAlgebra R M` is integrally closed if and
only if `R` is integrally closed and `M` is a normal monoid. -/
@[to_additive existing]
theorem isIntegrallyClosed_iff :
    IsIntegrallyClosed (MonoidAlgebra R M) ↔ IsIntegrallyClosed R ∧ IsNormalMonoid M := by
  have hequiv : IsIntegrallyClosed (MonoidAlgebra R M) ↔
      IsIntegrallyClosed (AddMonoidAlgebra R (Additive M)) :=
    ⟨fun h ↦ by let _ := h; exact IsIntegrallyClosed.of_equiv (toAdditive R M),
      fun h ↦ by let _ := h; exact IsIntegrallyClosed.of_equiv (toAdditive R M).symm⟩
  rw [hequiv, AddMonoidAlgebra.isIntegrallyClosed_iff, isNormalAddMonoid_additive_iff]

/-- `MonoidAlgebra R M` is integrally closed whenever `R` is an integrally closed domain and `M` is
a cancellative torsion-free normal commutative monoid. -/
@[to_additive existing]
instance instIsIntegrallyClosed [IsIntegrallyClosed R] [IsNormalMonoid M] :
    IsIntegrallyClosed (MonoidAlgebra R M) :=
  isIntegrallyClosed_iff.mpr ⟨inferInstance, inferInstance⟩

end MonoidAlgebra

end HochsterGilmer

/-! ### Module-Finiteness of Monoid Algebra Normalization -/

section FiniteNormalization

namespace AddMonoidAlgebra

/-- **Module-finiteness of monoid algebra normalization**: for any commutative ring `R` and
finitely generated additive commutative monoid `M`, the canonical ring homomorphism
`AddMonoidAlgebra R M →+* AddMonoidAlgebra R (AddCommMonoid.normalization M)` is module-finite. -/
theorem finite_mapDomainRingHom_toNormalization (R M : Type*) [CommRing R] [AddCommMonoid M]
    [AddMonoid.FG M] :
    (mapDomainRingHom R (AddCommMonoid.toNormalization (M := M))).Finite := by
  let S : AddSubmonoid (GrothendieckAddGroup M) :=
    AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M))
  let p : M →+ S := (GrothendieckAddGroup.of (M := M)).mrangeRestrict
  let j : S →+ AddCommMonoid.normalization M := AddSubmonoid.inclusion S.le_nsmulSaturation
  have hfac : AddCommMonoid.toNormalization (M := M) = j.comp p := rfl
  have hp_fin : (mapDomainRingHom R p).Finite :=
    RingHom.Finite.of_surjective _ (mapDomain_surjective fun ⟨_, m, hm⟩ ↦ ⟨m, Subtype.ext hm⟩)
  have hj_int : (mapDomainRingHom R j).IsIntegral :=
    S.isIntegral_mapDomainRingHom_inclusion_nsmulSaturation R
  have hj_ft : (mapDomainRingHom R j).FiniteType := by
    let _ : Algebra (AddMonoidAlgebra R S) (AddMonoidAlgebra R (AddCommMonoid.normalization M)) :=
      (mapDomainRingHom R j).toAlgebra
    have : IsScalarTower R (AddMonoidAlgebra R S)
        (AddMonoidAlgebra R (AddCommMonoid.normalization M)) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by change single 0 r = mapDomain j (single 0 r); simp
    exact Algebra.FiniteType.of_restrictScalars_finiteType R (AddMonoidAlgebra R S)
      (AddMonoidAlgebra R (AddCommMonoid.normalization M))
  rw [hfac, mapDomainRingHom_comp]
  exact (RingHom.Finite.of_isIntegral_of_finiteType hj_int hj_ft).comp hp_fin

/-- `Module.Finite` instance on `AddMonoidAlgebra R (AddCommMonoid.normalization M)` over
`AddMonoidAlgebra R M` when `M` is finitely generated. -/
instance instModuleFiniteToNormalization {R M : Type*} [CommRing R] [AddCommMonoid M]
    [AddMonoid.FG M] :
    Module.Finite (AddMonoidAlgebra R M)
      (AddMonoidAlgebra R (AddCommMonoid.normalization M)) :=
  finite_mapDomainRingHom_toNormalization R M

/-- **Finiteness of the integral closure of an affine monoid algebra**: over an integrally closed
integral domain `R` and affine additive monoid `M`, the integral closure of `AddMonoidAlgebra R M`
in `FractionRing (AddMonoidAlgebra R M)` is a finitely generated `AddMonoidAlgebra R M`-module. -/
theorem moduleFinite_integralClosure_fractionRing (R M : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [AddCommMonoid M] [IsAffineAddMonoid M] :
    Module.Finite (AddMonoidAlgebra R M)
      (integralClosure (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M))) :=
  Module.Finite.equiv (normalizationMonoidAlgebraEquivIntegralClosure R M).toLinearEquiv

/-- `Module.Finite` instance on `integralClosure (AddMonoidAlgebra R M) (FractionRing _)` for an
integrally closed domain `R` and affine additive monoid `M`. -/
instance instModuleFiniteIntegralClosureFractionRing {R M : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [AddCommMonoid M] [IsAffineAddMonoid M] :
    Module.Finite (AddMonoidAlgebra R M)
      (integralClosure (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M))) :=
  moduleFinite_integralClosure_fractionRing R M

end AddMonoidAlgebra

end FiniteNormalization

/-! ### Nontrivial Positive and Negative Separating Witnesses -/

section Witnesses

/-- Positive witness for `AddMonoidHom.nonnegHalfspace`: `(1, -2)` lies in the right halfplane
`(AddMonoidHom.fst ℤ ℤ).nonnegHalfspace`. -/
theorem one_neg_two_mem_nonnegHalfspace_fst :
    ((1 : ℤ), (-2 : ℤ)) ∈ (AddMonoidHom.fst ℤ ℤ).nonnegHalfspace := by simp

/-- Negative witness for `AddMonoidHom.nonnegHalfspace`: `(-1, 2)` does not lie in the right
halfplane `(AddMonoidHom.fst ℤ ℤ).nonnegHalfspace`. -/
theorem neg_one_two_notMem_nonnegHalfspace_fst :
    ((-1 : ℤ), (2 : ℤ)) ∉ (AddMonoidHom.fst ℤ ℤ).nonnegHalfspace := by simp

namespace AddMonoidHom

/-- Nontriviality witness for `(AddMonoidHom.fst ℤ ℤ).nonnegHalfspace`. -/
scoped instance instNontrivialNonnegHalfspaceFst :
    Nontrivial (AddMonoidHom.fst ℤ ℤ).nonnegHalfspace :=
  ⟨⟨0, ⟨(1, -2), one_neg_two_mem_nonnegHalfspace_fst⟩, nofun⟩⟩

end AddMonoidHom

/-- Positive normality witness: `AddMonoidAlgebra ℤ ℕ` (`≃+* ℤ[X]`) is integrally closed. -/
theorem isIntegrallyClosed_addMonoidAlgebra_int_nat :
    IsIntegrallyClosed (AddMonoidAlgebra ℤ ℕ) := inferInstance

/-- Positive Laurent witness: `AddMonoidAlgebra ℤ ℤ` (`= ℤ[T, T⁻¹]`) is integrally closed. -/
theorem isIntegrallyClosed_addMonoidAlgebra_int_int :
    IsIntegrallyClosed (AddMonoidAlgebra ℤ ℤ) := inferInstance

/-- Positive two-dimensional witness: `AddMonoidAlgebra ℤ (ℕ × ℕ)` is integrally closed. -/
theorem isIntegrallyClosed_addMonoidAlgebra_int_nat_prod_nat :
    IsIntegrallyClosed (AddMonoidAlgebra ℤ (ℕ × ℕ)) := inferInstance

/-- Positive multiplicative witness: `MonoidAlgebra ℤ (Multiplicative ℕ)` is integrally closed. -/
theorem isIntegrallyClosed_monoidAlgebra_int_multiplicative_nat :
    IsIntegrallyClosed (MonoidAlgebra ℤ (Multiplicative ℕ)) := by
  have : IsNormalMonoid (Multiplicative ℕ) := isNormalMonoid_multiplicative_iff.mpr inferInstance
  infer_instance

namespace AffineAddMonoid

/-- Negative witness: `AddMonoidAlgebra ℤ whitneySubmonoid` is a two-dimensional seminormal pointed
affine monoid algebra over `ℤ` that is *not* integrally closed. -/
theorem not_isIntegrallyClosed_addMonoidAlgebra_int_whitneySubmonoid :
    ¬ IsIntegrallyClosed (AddMonoidAlgebra ℤ whitneySubmonoid) := by
  rw [AddMonoidAlgebra.isIntegrallyClosed_iff]
  exact fun ⟨_, hN⟩ ↦ not_isNormalAddMonoid_whitneySubmonoid hN

/-- Negative multiplicative witness: `MonoidAlgebra ℤ (Multiplicative whitneySubmonoid)` is not
integrally closed. -/
theorem not_isIntegrallyClosed_monoidAlgebra_int_multiplicative_whitneySubmonoid :
    ¬ IsIntegrallyClosed (MonoidAlgebra ℤ (Multiplicative whitneySubmonoid)) := by
  rw [MonoidAlgebra.isIntegrallyClosed_iff]
  exact fun ⟨_, hN⟩ ↦ not_isNormalMonoid_multiplicative_whitneySubmonoid hN

/-- Negative witness: the cusp monoid algebra `AddMonoidAlgebra ℤ cuspSubmonoid` (`ℤ[t², t³]`) is
not integrally closed. -/
theorem not_isIntegrallyClosed_addMonoidAlgebra_int_cuspSubmonoid :
    ¬ IsIntegrallyClosed (AddMonoidAlgebra ℤ cuspSubmonoid) := by
  rw [AddMonoidAlgebra.isIntegrallyClosed_iff]
  exact fun ⟨_, hN⟩ ↦ not_isNormalAddMonoid_cuspSubmonoid hN

/-- Active integrality witness on `cuspSubmonoid`: `single cuspMissingGen 1` in
`AddMonoidAlgebra ℤ (GrothendieckAddGroup cuspSubmonoid)` is integral over
`AddMonoidAlgebra ℤ cuspSubmonoid`. -/
theorem isIntegralElem_single_cuspMissingGen :
    (AddMonoidAlgebra.mapDomainRingHom ℤ
      (GrothendieckAddGroup.of (M := cuspSubmonoid))).IsIntegralElem
      (AddMonoidAlgebra.single cuspMissingGen 1) := by
  rw [AddMonoidAlgebra.isIntegralElem_grothendieckOf_iff_support_subset_normalization]
  intro g hg
  rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero] at hg
  rw [Finset.mem_singleton.mp hg]; exact cuspMissingGen_mem_normalization

/-- Negative integrality witness on `cuspSubmonoid`: `single (-cuspMissingGen) 1` in
`AddMonoidAlgebra ℤ (GrothendieckAddGroup cuspSubmonoid)` is *not* integral over
`AddMonoidAlgebra ℤ cuspSubmonoid`. -/
theorem not_isIntegralElem_single_neg_cuspMissingGen :
    ¬ (AddMonoidAlgebra.mapDomainRingHom ℤ
      (GrothendieckAddGroup.of (M := cuspSubmonoid))).IsIntegralElem
      (AddMonoidAlgebra.single (-cuspMissingGen) 1) := by
  rw [AddMonoidAlgebra.isIntegralElem_grothendieckOf_iff_support_subset_normalization]
  intro hsub
  have hmem : -cuspMissingGen ∈
      (AddMonoidAlgebra.single (-cuspMissingGen) (1 : ℤ)).coeff.support := by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self _
  exact neg_cuspMissingGen_notMem_normalization (hsub hmem)

/-- Active module-finiteness witness: the integral closure of `AddMonoidAlgebra ℤ cuspSubmonoid` in
its fraction field is a finitely generated `AddMonoidAlgebra ℤ cuspSubmonoid`-module. -/
theorem moduleFinite_integralClosure_cuspSubmonoid :
    Module.Finite (AddMonoidAlgebra ℤ cuspSubmonoid)
      (integralClosure (AddMonoidAlgebra ℤ cuspSubmonoid)
        (FractionRing (AddMonoidAlgebra ℤ cuspSubmonoid))) :=
  inferInstance

end AffineAddMonoid

end Witnesses
