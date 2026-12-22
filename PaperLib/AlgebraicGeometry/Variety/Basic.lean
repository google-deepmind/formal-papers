module

public import PaperLib.AlgebraicGeometry.OpenImmersion.OpenSubscheme
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import Mathlib.FieldTheory.FinTrdeg
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SeparablePoint
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-!
# Algebraic Varieties over a Field: Hierarchy, Subvarieties, Krull Dimension, and Rational Points

For an arbitrary ground field `K` and a scheme `X` equipped with a structure morphism
`X ↘ Spec (.of K)`, an algebraic variety over `K` (`AlgebraicGeometry.Scheme.IsVarietyOver`) is an
integral scheme whose structure morphism to `Spec (.of K)` is separated, locally of finite type,
and quasi-compact. This module establishes the variety class hierarchy (affine, quasi-affine,
proper, smooth, and smooth proper varieties over `K`), the algebraic dimension `X.varietyDim K`
defined as the transcendence degree of `X.functionField` over `K`, invariance under
`K`-isomorphisms, permanence along nonempty open immersions and integral closed immersions,
Noetherianity and Jacobson structure, exact equality between `topologicalKrullDim X` and
`X.varietyDim K`, closed-point and rational-point dimension and residue-degree formulas, relative
dimension and regularity of smooth varieties, dominant function-field injections, and
domain-authentic `[Nontrivial]` positive and negative witnesses over arbitrary fields.

## Main declarations

* `AlgebraicGeometry.Scheme.IsVarietyOver`, `AlgebraicGeometry.Scheme.IsAffineVarietyOver`,
  `AlgebraicGeometry.Scheme.IsQuasiAffineVarietyOver`,
  `AlgebraicGeometry.Scheme.IsProperVarietyOver`, `AlgebraicGeometry.Scheme.IsSmoothVarietyOver`,
  `AlgebraicGeometry.Scheme.IsSmoothProperVarietyOver`: the structural hierarchy of varieties over
  a field `K`.
* `AlgebraicGeometry.Scheme.varietyDim`: the algebraic dimension `trdeg_K K(X) ∈ ℕ` of an integral
  `K`-scheme, accompanied by `trdeg_functionField_lt_aleph0`,
  `cast_varietyDim_eq_trdeg_functionField`, and `topologicalKrullDim_eq_varietyDim`.
* `Scheme.isAffineVarietyOver_iff_isIntegral_and_isAffine_and_locallyOfFiniteType`,
  `AlgebraicGeometry.Scheme.isAffineVarietyOver_spec_iff`,
  `AlgebraicGeometry.Scheme.isVarietyOver_spec_iff`,
  `AlgebraicGeometry.Scheme.isProperVarietyOver_iff_isIntegral_and_isProper`,
  `Scheme.isSmoothProperVarietyOver_iff_isSmoothVarietyOver_and_isProperVarietyOver`:
  coordinate and morphism characterizations of affine, proper, and smooth proper varieties.
* `AlgebraicGeometry.Scheme.isVarietyOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isAffineVarietyOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isQuasiAffineVarietyOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isProperVarietyOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isSmoothVarietyOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isSmoothProperVarietyOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.varietyDim_eq_of_iso`: invariance under `K`-scheme isomorphisms.
* `AlgebraicGeometry.Scheme.IsVarietyOver.of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.IsQuasiAffineVarietyOver.of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.IsSmoothVarietyOver.of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.IsVarietyOver.of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.IsAffineVarietyOver.of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.IsQuasiAffineVarietyOver.of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.IsProperVarietyOver.of_isClosedImmersion`: open and integral closed
  subvariety permanence (with open-subscheme instances on `V : X.Opens`).
* `AlgebraicGeometry.Scheme.IsVarietyOver.isNoetherian`,
  `AlgebraicGeometry.Scheme.IsVarietyOver.jacobsonSpace`,
  `AlgebraicGeometry.Scheme.IsVarietyOver.isSeparated_scheme`,
  `AlgebraicGeometry.Scheme.IsVarietyOver.exists_isClosed_singleton_mem`: topological and
  scheme-theoretic permanence of varieties over `K`.
* `AlgebraicGeometry.Scheme.Hom.functionFieldAlgEquivOfOpenImmersion`,
  `AlgebraicGeometry.Scheme.IsVarietyOver.topologicalKrullDim_eq_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.varietyDim_eq_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.varietyDim_lt_of_isClosedImmersion`: open-immersion birational
  invariance and strict dimension drop along proper integral closed immersions.
* `AlgebraicGeometry.Scheme.ringKrullDim_stalk_eq_varietyDim_of_isClosed`,
  `AlgebraicGeometry.Scheme.coheight_eq_varietyDim_of_isClosed`,
  `AlgebraicGeometry.Scheme.finiteDimensional_residueField_of_isClosed`,
  `AlgebraicGeometry.Scheme.coheight_section_closedPoint`: local dimension and residue degree at
  closed points and `K`-rational points (alongside Layer 2 `Hom.residueDegree_ne_zero_of_isClosed`,
  `TauCeti.AlgebraicGeometry.isClosed_singleton_of_section`, and
  `TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section`).
* `AlgebraicGeometry.Scheme.IsSmoothVarietyOver.smoothOfRelativeDimension`,
  `AlgebraicGeometry.Scheme.IsSmoothVarietyOver.isRegularLocalRing_stalk`,
  `AlgebraicGeometry.Scheme.IsSmoothVarietyOver.isRegular`,
  `AlgebraicGeometry.Scheme.IsSmoothVarietyOver.exists_finite_isSeparable_point`: relative
  dimension, stalk regularity, and separable closed points on smooth varieties.
* `AlgebraicGeometry.Scheme.Hom.functionFieldAlgHom_injective`,
  `AlgebraicGeometry.Scheme.varietyDim_le_of_isDominant`,
  `AlgebraicGeometry.Scheme.Hom.eq_iff_functionFieldAlgHom_eq`: dominant `K`-morphisms of varieties.
* `AlgebraicGeometry.Scheme.isAffineVarietyOver_spec_polynomial`,
  `AlgebraicGeometry.Scheme.instIsSmoothVarietyOverSpecPolynomial`,
  `AlgebraicGeometry.Scheme.not_isProperVarietyOver_spec_polynomial`,
  `AlgebraicGeometry.Scheme.instIsSmoothProperVarietyOverSpecSelf`,
  `AlgebraicGeometry.Scheme.not_isVarietyOver_spec_prod`,
  `AlgebraicGeometry.Scheme.not_isVarietyOver_spec_mvPolynomial_nat`: `[Nontrivial]` separation and
  non-vacuity witnesses over arbitrary fields.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-! ### Variety class hierarchy and algebraic dimension -/

section Hierarchy

variable {X : Scheme.{u}}

/-- An algebraic variety over a field `K` is an integral scheme `X` whose structure morphism
`X ↘ Spec (.of K)` is separated, locally of finite type, and quasi-compact (that is, separated and
of finite type). -/
class IsVarietyOver (K : Type u) [Field K] [X.Over (Spec (.of K))] : Prop
    extends IsSeparated (X ↘ Spec (.of K)), LocallyOfFiniteType (X ↘ Spec (.of K)),
      QuasiCompact (X ↘ Spec (.of K)) where
  /-- The underlying scheme `X` is integral. -/
  toIsIntegral : IsIntegral X

/-- An affine variety over a field `K` is an algebraic variety over `K` that is an affine scheme. -/
class IsAffineVarietyOver (K : Type u) [Field K] [X.Over (Spec (.of K))] : Prop
    extends X.IsVarietyOver K where
  /-- The underlying scheme `X` is affine. -/
  toIsAffine : IsAffine X

/-- A quasi-affine variety over a field `K` is an algebraic variety over `K` that is a quasi-affine
scheme. -/
class IsQuasiAffineVarietyOver (K : Type u) [Field K]
    [X.Over (Spec (.of K))] : Prop
    extends X.IsVarietyOver K where
  /-- The underlying scheme `X` is quasi-affine. -/
  toIsQuasiAffine : X.IsQuasiAffine

/-- A proper variety over a field `K` is an algebraic variety over `K` whose structure morphism
`X ↘ Spec (.of K)` is proper. -/
class IsProperVarietyOver (K : Type u) [Field K] [X.Over (Spec (.of K))] : Prop
    extends X.IsVarietyOver K, IsProper (X ↘ Spec (.of K))

/-- A smooth variety over a field `K` is an algebraic variety over `K` whose structure morphism
`X ↘ Spec (.of K)` is smooth. -/
class IsSmoothVarietyOver (K : Type u) [Field K] [X.Over (Spec (.of K))] : Prop
    extends X.IsVarietyOver K, Smooth (X ↘ Spec (.of K))

/-- A smooth proper variety over a field `K` is a smooth variety over `K` whose structure morphism
`X ↘ Spec (.of K)` is proper. -/
class IsSmoothProperVarietyOver (K : Type u) [Field K]
    [X.Over (Spec (.of K))] : Prop
    extends X.IsSmoothVarietyOver K, IsProper (X ↘ Spec (.of K))

namespace IsAffineVarietyOver

/-- Every affine variety over `K` is a quasi-affine variety over `K`. -/
instance toIsQuasiAffineVarietyOver (K : Type u) {instK : Field K}
    {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsAffineVarietyOver X K instK instO] : @IsQuasiAffineVarietyOver X K instK instO :=
  let _ := instK
  let _ := instO
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : IsAffine X := hX.toIsAffine
  ⟨inferInstance⟩

end IsAffineVarietyOver

namespace IsSmoothProperVarietyOver

/-- Every smooth proper variety over `K` is a proper variety over `K`. -/
instance toIsProperVarietyOver (K : Type u) {instK : Field K}
    {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsSmoothProperVarietyOver X K instK instO] : @IsProperVarietyOver X K instK instO :=
  let _ := instK
  let _ := instO
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : IsProper (X ↘ Spec (.of K)) := hX.toIsProper
  ⟨⟩

end IsSmoothProperVarietyOver

/-- A `K`-scheme `X` is a variety over `K` if and only if `X` is integral and `X ↘ Spec (.of K)` is
separated, locally of finite type, and quasi-compact. -/
@[grind =]
theorem isVarietyOver_iff (K : Type u) [Field K] [X.Over (Spec (.of K))] :
    X.IsVarietyOver K ↔ IsIntegral X ∧ IsSeparated (X ↘ Spec (.of K)) ∧
      LocallyOfFiniteType (X ↘ Spec (.of K)) ∧ QuasiCompact (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsIntegral, h.toIsSeparated, h.toLocallyOfFiniteType, h.toQuasiCompact⟩,
    fun ⟨hI, _, _, _⟩ ↦ ⟨hI⟩⟩

/-- A `K`-scheme `X` is an affine variety over `K` if and only if it is a variety over `K` and an
affine scheme. -/
@[grind =]
theorem isAffineVarietyOver_iff (K : Type u) [Field K] [X.Over (Spec (.of K))] :
    X.IsAffineVarietyOver K ↔ X.IsVarietyOver K ∧ IsAffine X :=
  ⟨fun h ↦ ⟨h.toIsVarietyOver, h.toIsAffine⟩, fun ⟨_, hA⟩ ↦ ⟨hA⟩⟩

/-- A `K`-scheme `X` is a quasi-affine variety over `K` if and only if it is a variety over `K` and
a quasi-affine scheme. -/
@[grind =]
theorem isQuasiAffineVarietyOver_iff (K : Type u) [Field K]
    [X.Over (Spec (.of K))] :
    X.IsQuasiAffineVarietyOver K ↔ X.IsVarietyOver K ∧ X.IsQuasiAffine :=
  ⟨fun h ↦ ⟨h.toIsVarietyOver, h.toIsQuasiAffine⟩, fun ⟨_, hQA⟩ ↦ ⟨hQA⟩⟩

/-- A `K`-scheme `X` is a proper variety over `K` if and only if it is a variety over `K` and
`X ↘ Spec (.of K)` is proper. -/
@[grind =]
theorem isProperVarietyOver_iff (K : Type u) [Field K] [X.Over (Spec (.of K))] :
    X.IsProperVarietyOver K ↔ X.IsVarietyOver K ∧ IsProper (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsVarietyOver, h.toIsProper⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- A `K`-scheme `X` is a smooth variety over `K` if and only if it is a variety over `K` and
`X ↘ Spec (.of K)` is smooth. -/
@[grind =]
theorem isSmoothVarietyOver_iff (K : Type u) [Field K] [X.Over (Spec (.of K))] :
    X.IsSmoothVarietyOver K ↔ X.IsVarietyOver K ∧ Smooth (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsVarietyOver, h.toSmooth⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- A `K`-scheme `X` is a smooth proper variety over `K` if and only if it is a smooth variety over
`K` and `X ↘ Spec (.of K)` is proper. -/
@[grind =]
theorem isSmoothProperVarietyOver_iff (K : Type u) [Field K]
    [X.Over (Spec (.of K))] :
    X.IsSmoothProperVarietyOver K ↔ X.IsSmoothVarietyOver K ∧ IsProper (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsSmoothVarietyOver, h.toIsProper⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- The algebraic dimension of an integral scheme `X` over `Spec (.of K)`, defined as the
transcendence degree of its function field `X.functionField` over `K` as a natural number. When
`X ↘ Spec (.of K)` is locally of finite type, `trdeg_functionField_lt_aleph0` shows that
`Algebra.trdeg K X.functionField` is finite, so casting back to `Cardinal` or `WithBot ℕ∞` recovers
`Algebra.trdeg K X.functionField` and `topologicalKrullDim X` without truncation. -/
noncomputable def varietyDim (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsIntegral X] : ℕ :=
  Cardinal.toNat (Algebra.trdeg K X.functionField)

/-- Unfolded formula for `AlgebraicGeometry.Scheme.varietyDim`. -/
theorem varietyDim_def (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsIntegral X] : X.varietyDim K = Cardinal.toNat (Algebra.trdeg K X.functionField) := rfl

/-- For an integral scheme locally of finite type over `Spec (.of K)`, the function field
`X.functionField` has finite transcendence degree over `K`. -/
theorem trdeg_functionField_lt_aleph0 (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    Algebra.trdeg K X.functionField < Cardinal.aleph0 :=
  trdeg_lt_aleph0 K X.functionField

/-- When `X` is an integral scheme locally of finite type over `Spec (.of K)`, casting
`X.varietyDim K` to `Cardinal` recovers `Algebra.trdeg K X.functionField` exactly. -/
@[simp]
theorem cast_varietyDim_eq_trdeg_functionField (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    (X.varietyDim K : Cardinal) = Algebra.trdeg K X.functionField :=
  Cardinal.cast_toNat_of_lt_aleph0 (trdeg_functionField_lt_aleph0 K)

/-- For an integral scheme `X` locally of finite type over `Spec (.of K)`, the topological Krull
dimension of `X` equals its algebraic dimension `X.varietyDim K`. -/
theorem topologicalKrullDim_eq_varietyDim (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    topologicalKrullDim X = X.varietyDim K :=
  TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K

end Hierarchy

/-! ### Characterizations of affine, proper, and smooth proper varieties -/

section Characterizations

variable (K : Type u) [Field K]

/-- An integral affine `K`-scheme locally of finite type over `Spec (.of K)` is an affine variety
over `K`, since any morphism between affine schemes is separated and quasi-compact. -/
theorem IsAffineVarietyOver.of_isAffine {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsAffine X] [LocallyOfFiniteType (X ↘ Spec (.of K))] : X.IsAffineVarietyOver K where
  toIsIntegral := inferInstance
  toIsAffine := inferInstance

/-- A `K`-scheme `X` is an affine variety over `K` if and only if `X` is integral, affine, and
locally of finite type over `Spec (.of K)`. -/
theorem isAffineVarietyOver_iff_isIntegral_and_isAffine_and_locallyOfFiniteType {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsAffineVarietyOver K ↔
      IsIntegral X ∧ IsAffine X ∧ LocallyOfFiniteType (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsIntegral, h.toIsAffine, h.toLocallyOfFiniteType⟩,
    fun ⟨_, _, _⟩ ↦ IsAffineVarietyOver.of_isAffine K⟩

/-- For a commutative `K`-algebra `A`, the affine `K`-scheme `Spec (.of A)` is an affine variety
over `K` if and only if `A` is an integral domain and a finitely generated `K`-algebra. -/
theorem isAffineVarietyOver_spec_iff (A : Type u) [CommRing A] [Algebra K A] :
    (Spec (.of A)).IsAffineVarietyOver K ↔ IsDomain A ∧ Algebra.FiniteType K A := by
  rw [isAffineVarietyOver_iff_isIntegral_and_isAffine_and_locallyOfFiniteType,
    affine_isIntegral_iff (.of A), specOverSpec_over,
    HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
    RingHom.finiteType_algebraMap]
  exact ⟨fun ⟨hdom, _, hft⟩ ↦ ⟨hdom, hft⟩, fun ⟨hdom, hft⟩ ↦ ⟨hdom, inferInstance, hft⟩⟩

/-- For a commutative `K`-algebra `A`, the affine `K`-scheme `Spec (.of A)` is a variety over `K`
if and only if `A` is an integral domain and a finitely generated `K`-algebra. -/
theorem isVarietyOver_spec_iff (A : Type u) [CommRing A] [Algebra K A] :
    (Spec (.of A)).IsVarietyOver K ↔ IsDomain A ∧ Algebra.FiniteType K A := by
  rw [← isAffineVarietyOver_spec_iff K A, isAffineVarietyOver_iff,
    and_iff_left (inferInstance : IsAffine (Spec (.of A)))]

/-- Every finitely generated integral domain `A` over `K` gives an affine variety `Spec (.of A)`
over `K`. -/
instance instIsAffineVarietyOverSpec (A : Type u) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] : (Spec (.of A)).IsAffineVarietyOver K :=
  (isAffineVarietyOver_spec_iff K A).mpr ⟨inferInstance, inferInstance⟩

/-- An integral `K`-scheme proper over `Spec (.of K)` is a proper variety over `K`. -/
theorem IsProperVarietyOver.of_isProper {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of K))] : X.IsProperVarietyOver K where
  toIsIntegral := inferInstance

/-- A `K`-scheme `X` is a proper variety over `K` if and only if `X` is integral and
`X ↘ Spec (.of K)` is proper. -/
theorem isProperVarietyOver_iff_isIntegral_and_isProper {X : Scheme.{u}} [X.Over (Spec (.of K))] :
    X.IsProperVarietyOver K ↔ IsIntegral X ∧ IsProper (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsIntegral, h.toIsProper⟩, fun ⟨_, _⟩ ↦ IsProperVarietyOver.of_isProper K⟩

/-- A `K`-scheme `X` is a smooth proper variety over `K` if and only if it is both a smooth variety
over `K` and a proper variety over `K`. -/
theorem isSmoothProperVarietyOver_iff_isSmoothVarietyOver_and_isProperVarietyOver {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsSmoothProperVarietyOver K ↔ X.IsSmoothVarietyOver K ∧ X.IsProperVarietyOver K :=
  ⟨fun h ↦ ⟨h.toIsSmoothVarietyOver, inferInstance⟩,
    fun ⟨hS, hP⟩ ↦
      have : X.IsSmoothVarietyOver K := hS
      have : IsProper (X ↘ Spec (.of K)) := hP.toIsProper
      ⟨⟩⟩

end Characterizations

/-! ### Open-immersion function-field equivalence and `K`-isomorphism invariance -/

namespace Hom

/-- Along an open immersion `j : U ⟶ X` over `Spec (.of K)` from a nonempty scheme `U` into an
integral scheme `X`, pullback of rational functions `j.functionFieldAlgHom K` is bijective. -/
theorem functionFieldAlgHom_bijective_of_isOpenImmersion (K : Type u) [CommRing K]
    {U X : Scheme.{u}} [Scheme.Over U (Spec (.of K))] [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j] [Hom.IsOver j (Spec (.of K))] :
    have : IsIntegral U := isIntegral_of_isOpenImmersion j
    Function.Bijective (j.functionFieldAlgHom K) := by
  let _ : IsIntegral U := isIntegral_of_isOpenImmersion j
  refine ⟨fun a b hab ↦ j.functionFieldMap.hom.injective (by simpa using hab), fun a ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, map_zero _⟩
  · obtain ⟨V, _, f, hne, rfl, -⟩ := exists_isUnit_germ_eq U a ha
    obtain ⟨v⟩ := hne
    have : Nonempty (j ''ᵁ V) := ⟨⟨j v.val, ⟨v.val, v.property, rfl⟩⟩⟩
    refine ⟨X.germToFunctionField (j ''ᵁ V) ((j.appIso V).inv f), ?_⟩
    rw [functionFieldAlgHom_apply, ← CommRingCat.comp_apply,
      germToFunctionField_functionFieldMap, CommRingCat.comp_apply]
    have happ : j.app (j ''ᵁ V) ((j.appIso V).inv f) =
        U.presheaf.map (eqToHom (j.preimage_image_eq V)).op f :=
      congr($(j.appIso_inv_app V) f)
    rw [happ]
    exact U.presheaf.germ_res_apply (eqToHom (j.preimage_image_eq V)) (genericPoint U) _ f

/-- Canonical `K`-algebra isomorphism `X.functionField ≃ₐ[K] U.functionField` induced by an open
immersion `j : U ⟶ X` over `Spec (.of K)` from a nonempty scheme `U` into an integral scheme `X`. -/
noncomputable def functionFieldAlgEquivOfOpenImmersion (K : Type u) [CommRing K]
    {U X : Scheme.{u}} [Scheme.Over U (Spec (.of K))] [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j] [Hom.IsOver j (Spec (.of K))] :
    have : IsIntegral U := isIntegral_of_isOpenImmersion j
    X.functionField ≃ₐ[K] U.functionField :=
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  AlgEquiv.ofBijective (j.functionFieldAlgHom K)
    (j.functionFieldAlgHom_bijective_of_isOpenImmersion K)

/-- Unfolded definition of `AlgebraicGeometry.Scheme.Hom.functionFieldAlgEquivOfOpenImmersion`. -/
theorem functionFieldAlgEquivOfOpenImmersion_def (K : Type u) [CommRing K]
    {U X : Scheme.{u}} [Scheme.Over U (Spec (.of K))] [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j] [Hom.IsOver j (Spec (.of K))] :
    have : IsIntegral U := isIntegral_of_isOpenImmersion j
    j.functionFieldAlgEquivOfOpenImmersion K =
      AlgEquiv.ofBijective (j.functionFieldAlgHom K)
        (j.functionFieldAlgHom_bijective_of_isOpenImmersion K) :=
  rfl

/-- Evaluating `j.functionFieldAlgEquivOfOpenImmersion K` agrees with `j.functionFieldMap`. -/
@[simp]
theorem functionFieldAlgEquivOfOpenImmersion_apply (K : Type u) [CommRing K]
    {U X : Scheme.{u}} [Scheme.Over U (Spec (.of K))] [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j] [Hom.IsOver j (Spec (.of K))]
    (a : X.functionField) :
    have : IsIntegral U := isIntegral_of_isOpenImmersion j
    j.functionFieldAlgEquivOfOpenImmersion K a = j.functionFieldMap a := by
  let _ : IsIntegral U := isIntegral_of_isOpenImmersion j
  exact (AlgEquiv.ofBijective_apply _ _ a).trans (j.functionFieldAlgHom_apply K a)

/-- Action of `(j.functionFieldAlgEquivOfOpenImmersion K).symm` on the germ of a section over a
nonempty open `V : U.Opens`. -/
@[simp]
theorem functionFieldAlgEquivOfOpenImmersion_symm_germToFunctionField
    (K : Type u) [CommRing K] {U X : Scheme.{u}} [Scheme.Over U (Spec (.of K))]
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    [Hom.IsOver j (Spec (.of K))] (V : U.Opens) [hne : Nonempty V] (f : Γ(U, V)) :
    have : IsIntegral U := isIntegral_of_isOpenImmersion j
    have : Nonempty (j ''ᵁ V) := ⟨⟨j hne.some.val, ⟨hne.some.val, hne.some.property, rfl⟩⟩⟩
    (j.functionFieldAlgEquivOfOpenImmersion K).symm (U.germToFunctionField V f) =
      X.germToFunctionField (j ''ᵁ V) ((j.appIso V).inv f) := by
  let _ : IsIntegral U := isIntegral_of_isOpenImmersion j
  let _ : Nonempty (j ''ᵁ V) := ⟨⟨j hne.some.val, ⟨hne.some.val, hne.some.property, rfl⟩⟩⟩
  apply (j.functionFieldAlgEquivOfOpenImmersion K).injective
  rw [AlgEquiv.apply_symm_apply, functionFieldAlgEquivOfOpenImmersion_apply,
    ← CommRingCat.comp_apply, germToFunctionField_functionFieldMap, CommRingCat.comp_apply]
  have happ : j.app (j ''ᵁ V) ((j.appIso V).inv f) =
      U.presheaf.map (eqToHom (j.preimage_image_eq V)).op f :=
    congr($(j.appIso_inv_app V) f)
  rw [happ]
  exact (U.presheaf.germ_res_apply (eqToHom (j.preimage_image_eq V)) (genericPoint U) _ f).symm

/-- The function-field equivalence induced by `𝟙 X` is `AlgEquiv.refl`. -/
@[simp]
theorem functionFieldAlgEquivOfOpenImmersion_id (K : Type u) [CommRing K]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of K))] [IsIntegral X] :
    Scheme.Hom.functionFieldAlgEquivOfOpenImmersion K (𝟙 X) = AlgEquiv.refl := by
  ext a; simp

/-- Functoriality of `functionFieldAlgEquivOfOpenImmersion` under composition of open immersions
over `Spec (.of K)`. -/
@[simp]
theorem functionFieldAlgEquivOfOpenImmersion_comp (K : Type u) [CommRing K]
    {W U X : Scheme.{u}} [Scheme.Over W (Spec (.of K))] [Scheme.Over U (Spec (.of K))]
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [Nonempty W] (j₁ : W ⟶ U) (j₂ : U ⟶ X)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂] [Hom.IsOver j₁ (Spec (.of K))]
    [Hom.IsOver j₂ (Spec (.of K))] :
    have : Nonempty U := Nonempty.map j₁ inferInstance
    have : IsIntegral U := isIntegral_of_isOpenImmersion j₂
    have : IsIntegral W := isIntegral_of_isOpenImmersion (j₁ ≫ j₂)
    (j₁ ≫ j₂).functionFieldAlgEquivOfOpenImmersion K =
      (j₂.functionFieldAlgEquivOfOpenImmersion K).trans
        (j₁.functionFieldAlgEquivOfOpenImmersion K) := by
  let _ : Nonempty U := Nonempty.map j₁ inferInstance
  let _ : IsIntegral U := isIntegral_of_isOpenImmersion j₂
  let _ : IsIntegral W := isIntegral_of_isOpenImmersion (j₁ ≫ j₂)
  ext a; simp

end Hom

section IsoInvariance

variable (K : Type u) [Field K] {X' X : Scheme.{u}} [Scheme.Over X' (Spec (.of K))]
  [Scheme.Over X (Spec (.of K))]

private lemma isIntegral_iff_of_iso_aux (e : X' ≅ X) : IsIntegral X' ↔ IsIntegral X := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : Nonempty X := Nonempty.map e.hom inferInstance
    exact isIntegral_of_isOpenImmersion e.inv
  · have : Nonempty X' := Nonempty.map e.inv inferInstance
    exact isIntegral_of_isOpenImmersion e.hom

/-- Being a variety over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isVarietyOver_iff_of_iso (e : X' ≅ X) [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsVarietyOver K ↔ X.IsVarietyOver K := by
  have he : e.hom ≫ (X ↘ Spec (.of K)) = X' ↘ Spec (.of K) := comp_over e.hom (Spec (.of K))
  have hinv : e.inv ≫ (X' ↘ Spec (.of K)) = X ↘ Spec (.of K) := by rw [← he, Iso.inv_hom_id_assoc]
  rw [isVarietyOver_iff, isVarietyOver_iff, isIntegral_iff_of_iso_aux e]
  refine and_congr_right fun _ ↦ ⟨fun ⟨_, _, _⟩ ↦ ?_, fun ⟨_, _, _⟩ ↦ ?_⟩
  · rw [← hinv]; exact ⟨inferInstance, inferInstance, inferInstance⟩
  · rw [← he]; exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Being an affine variety over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isAffineVarietyOver_iff_of_iso (e : X' ≅ X) [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsAffineVarietyOver K ↔ X.IsAffineVarietyOver K := by
  rw [isAffineVarietyOver_iff, isAffineVarietyOver_iff, isVarietyOver_iff_of_iso K e]
  exact and_congr_right fun _ ↦
    ⟨fun _ ↦ isAffine_of_isAffineHom e.inv, fun _ ↦ isAffine_of_isAffineHom e.hom⟩

/-- Being a quasi-affine variety over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isQuasiAffineVarietyOver_iff_of_iso (e : X' ≅ X) [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsQuasiAffineVarietyOver K ↔ X.IsQuasiAffineVarietyOver K := by
  rw [isQuasiAffineVarietyOver_iff, isQuasiAffineVarietyOver_iff, isVarietyOver_iff_of_iso K e]
  exact and_congr_right fun _ ↦
    ⟨fun _ ↦ IsQuasiAffine.of_isAffineHom e.inv, fun _ ↦ IsQuasiAffine.of_isAffineHom e.hom⟩

/-- Being a proper variety over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isProperVarietyOver_iff_of_iso (e : X' ≅ X) [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsProperVarietyOver K ↔ X.IsProperVarietyOver K := by
  have he : e.hom ≫ (X ↘ Spec (.of K)) = X' ↘ Spec (.of K) := comp_over e.hom (Spec (.of K))
  have hinv : e.inv ≫ (X' ↘ Spec (.of K)) = X ↘ Spec (.of K) := by rw [← he, Iso.inv_hom_id_assoc]
  rw [isProperVarietyOver_iff, isProperVarietyOver_iff, isVarietyOver_iff_of_iso K e]
  exact and_congr_right fun _ ↦
    ⟨fun _ ↦ by rw [← hinv]; infer_instance, fun _ ↦ by rw [← he]; infer_instance⟩

/-- Being a smooth variety over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isSmoothVarietyOver_iff_of_iso (e : X' ≅ X) [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsSmoothVarietyOver K ↔ X.IsSmoothVarietyOver K := by
  have he : e.hom ≫ (X ↘ Spec (.of K)) = X' ↘ Spec (.of K) := comp_over e.hom (Spec (.of K))
  have hinv : e.inv ≫ (X' ↘ Spec (.of K)) = X ↘ Spec (.of K) := by rw [← he, Iso.inv_hom_id_assoc]
  rw [isSmoothVarietyOver_iff, isSmoothVarietyOver_iff, isVarietyOver_iff_of_iso K e]
  exact and_congr_right fun _ ↦
    ⟨fun _ ↦ by rw [← hinv]; infer_instance, fun _ ↦ by rw [← he]; infer_instance⟩

/-- Being a smooth proper variety over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isSmoothProperVarietyOver_iff_of_iso (e : X' ≅ X) [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsSmoothProperVarietyOver K ↔ X.IsSmoothProperVarietyOver K := by
  rw [isSmoothProperVarietyOver_iff_isSmoothVarietyOver_and_isProperVarietyOver,
    isSmoothProperVarietyOver_iff_isSmoothVarietyOver_and_isProperVarietyOver,
    isSmoothVarietyOver_iff_of_iso K e, isProperVarietyOver_iff_of_iso K e]

/-- Algebraic dimension over `K` is invariant under isomorphisms of integral `K`-schemes. -/
theorem varietyDim_eq_of_iso [IsIntegral X'] [IsIntegral X] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.varietyDim K = X.varietyDim K := by
  rw [varietyDim_def, varietyDim_def,
    (e.hom.functionFieldAlgEquivOfOpenImmersion K).trdeg_eq]

end IsoInvariance

/-! ### Noetherianity, Jacobson structure, and open and closed subvariety permanence -/

section Permanence

variable (K : Type u) [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- Every variety over a field `K` is a Noetherian scheme. -/
theorem IsVarietyOver.isNoetherian [hX : X.IsVarietyOver K] : IsNoetherian X :=
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hX.toLocallyOfFiniteType
  have : QuasiCompact (X ↘ Spec (.of K)) := hX.toQuasiCompact
  TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))

/-- Every variety over a field `K` has a Jacobson underlying topological space. -/
theorem IsVarietyOver.jacobsonSpace [hX : X.IsVarietyOver K] : JacobsonSpace X :=
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hX.toLocallyOfFiniteType
  LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of K))

/-- Every variety over a field `K` is separated as an absolute scheme. -/
theorem IsVarietyOver.isSeparated_scheme [hX : X.IsVarietyOver K] : X.IsSeparated :=
  have : IsSeparated (X ↘ Spec (.of K)) := hX.toIsSeparated
  IsSeparated.of_isSeparated (X ↘ Spec (.of K))

/-- Every nonempty locally closed subset of a variety over `K` contains a closed point of `X`. -/
theorem IsVarietyOver.exists_isClosed_singleton_mem [X.IsVarietyOver K] {s : Set X}
    (hs : IsLocallyClosed s) (hne : s.Nonempty) :
    ∃ x ∈ s, IsClosed ({x} : Set X) := by
  have : JacobsonSpace X := IsVarietyOver.jacobsonSpace K
  obtain ⟨x, hxs, hxc⟩ := nonempty_inter_closedPoints hne hs
  exact ⟨x, hxs, mem_closedPoints_iff.mp hxc⟩

/-- Any nonempty open subscheme `j : U ⟶ X` over `Spec (.of K)` of a variety `X` over `K` is again
a variety over `K`. -/
theorem IsVarietyOver.of_isOpenImmersion [hX : X.IsVarietyOver K] {U : Scheme.{u}}
    [Scheme.Over U (Spec (.of K))] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    [Hom.IsOver j (Spec (.of K))] : U.IsVarietyOver K := by
  have : IsIntegral X := hX.toIsIntegral
  have : IsNoetherian X := IsVarietyOver.isNoetherian K
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  have hj : j ≫ (X ↘ Spec (.of K)) = U ↘ Spec (.of K) := comp_over j (Spec (.of K))
  have : IsSeparated (U ↘ Spec (.of K)) := hj ▸ MorphismProperty.comp_mem @IsSeparated j _
    (IsSeparated.isSeparated_of_mono j) hX.toIsSeparated
  have : LocallyOfFiniteType (U ↘ Spec (.of K)) :=
    hj ▸ MorphismProperty.comp_mem @LocallyOfFiniteType j _ inferInstance hX.toLocallyOfFiniteType
  have : QuasiCompact (U ↘ Spec (.of K)) :=
    hj ▸ MorphismProperty.comp_mem @QuasiCompact j _ inferInstance hX.toQuasiCompact
  exact ⟨inferInstance⟩

/-- Any nonempty open subscheme `j : U ⟶ X` over `Spec (.of K)` of a quasi-affine variety `X` over
`K` is a quasi-affine variety over `K`. -/
theorem IsQuasiAffineVarietyOver.of_isOpenImmersion [hX : X.IsQuasiAffineVarietyOver K]
    {U : Scheme.{u}} [Scheme.Over U (Spec (.of K))] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    [Hom.IsOver j (Spec (.of K))] : U.IsQuasiAffineVarietyOver K := by
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : X.IsQuasiAffine := hX.toIsQuasiAffine
  have hvarU : U.IsVarietyOver K := IsVarietyOver.of_isOpenImmersion K j
  have hnoethU : IsNoetherian U := IsVarietyOver.isNoetherian K (X := U)
  have : CompactSpace U := hnoethU.toCompactSpace
  have : U.IsQuasiAffine := IsQuasiAffine.of_isImmersion j
  exact ⟨inferInstance⟩

/-- Any nonempty open subscheme `j : U ⟶ X` over `Spec (.of K)` of a smooth variety `X` over `K` is
a smooth variety over `K`. -/
theorem IsSmoothVarietyOver.of_isOpenImmersion [hX : X.IsSmoothVarietyOver K] {U : Scheme.{u}}
    [Scheme.Over U (Spec (.of K))] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    [Hom.IsOver j (Spec (.of K))] : U.IsSmoothVarietyOver K := by
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : U.IsVarietyOver K := IsVarietyOver.of_isOpenImmersion K j
  have hj : j ≫ (X ↘ Spec (.of K)) = U ↘ Spec (.of K) := comp_over j (Spec (.of K))
  have : Smooth (U ↘ Spec (.of K)) :=
    hj ▸ MorphismProperty.comp_mem @Smooth j _ inferInstance hX.toSmooth
  exact ⟨⟩

/-- Every nonempty open `V : X.Opens` of a variety `X` over `K` is a variety over `K`. -/
instance instIsVarietyOverOpens [X.IsVarietyOver K] (V : X.Opens) [Nonempty V] :
    V.toScheme.IsVarietyOver K :=
  IsVarietyOver.of_isOpenImmersion K V.ι

/-- Every nonempty open `V : X.Opens` of a quasi-affine variety `X` over `K` is a quasi-affine
variety over `K`. -/
instance instIsQuasiAffineVarietyOverOpens [X.IsQuasiAffineVarietyOver K] (V : X.Opens)
    [Nonempty V] : V.toScheme.IsQuasiAffineVarietyOver K :=
  IsQuasiAffineVarietyOver.of_isOpenImmersion K V.ι

/-- Every nonempty open `V : X.Opens` of a smooth variety `X` over `K` is a smooth variety over
`K`. -/
instance instIsSmoothVarietyOverOpens [X.IsSmoothVarietyOver K] (V : X.Opens) [Nonempty V] :
    V.toScheme.IsSmoothVarietyOver K :=
  IsSmoothVarietyOver.of_isOpenImmersion K V.ι

/-- Any integral closed subscheme `i : Z ⟶ X` over `Spec (.of K)` of a variety `X` over `K` is a
variety over `K`. -/
theorem IsVarietyOver.of_isClosedImmersion [hX : X.IsVarietyOver K] {Z : Scheme.{u}}
    [Scheme.Over Z (Spec (.of K))] [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    [Hom.IsOver i (Spec (.of K))] : Z.IsVarietyOver K := by
  have hi : i ≫ (X ↘ Spec (.of K)) = Z ↘ Spec (.of K) := comp_over i (Spec (.of K))
  have : IsSeparated (Z ↘ Spec (.of K)) :=
    hi ▸ MorphismProperty.comp_mem @IsSeparated i _ inferInstance hX.toIsSeparated
  have : LocallyOfFiniteType (Z ↘ Spec (.of K)) :=
    hi ▸ MorphismProperty.comp_mem @LocallyOfFiniteType i _ inferInstance hX.toLocallyOfFiniteType
  have : QuasiCompact (Z ↘ Spec (.of K)) :=
    hi ▸ MorphismProperty.comp_mem @QuasiCompact i _ inferInstance hX.toQuasiCompact
  exact ⟨inferInstance⟩

/-- Any integral closed subscheme `i : Z ⟶ X` over `Spec (.of K)` of an affine variety `X` over
`K` is an affine variety over `K`. -/
theorem IsAffineVarietyOver.of_isClosedImmersion [hX : X.IsAffineVarietyOver K] {Z : Scheme.{u}}
    [Scheme.Over Z (Spec (.of K))] [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    [Hom.IsOver i (Spec (.of K))] : Z.IsAffineVarietyOver K := by
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : IsAffine X := hX.toIsAffine
  have : Z.IsVarietyOver K := IsVarietyOver.of_isClosedImmersion K i
  have : IsAffine Z := isAffine_of_isAffineHom i
  exact ⟨inferInstance⟩

/-- Any integral closed subscheme `i : Z ⟶ X` over `Spec (.of K)` of a quasi-affine variety `X`
over `K` is a quasi-affine variety over `K`. -/
theorem IsQuasiAffineVarietyOver.of_isClosedImmersion [hX : X.IsQuasiAffineVarietyOver K]
    {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of K))] [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    [Hom.IsOver i (Spec (.of K))] : Z.IsQuasiAffineVarietyOver K := by
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : X.IsQuasiAffine := hX.toIsQuasiAffine
  have : Z.IsVarietyOver K := IsVarietyOver.of_isClosedImmersion K i
  have : Z.IsQuasiAffine := IsQuasiAffine.of_isAffineHom i
  exact ⟨inferInstance⟩

/-- Any integral closed subscheme `i : Z ⟶ X` over `Spec (.of K)` of a proper variety `X` over `K`
is a proper variety over `K`. -/
theorem IsProperVarietyOver.of_isClosedImmersion [hX : X.IsProperVarietyOver K] {Z : Scheme.{u}}
    [Scheme.Over Z (Spec (.of K))] [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    [Hom.IsOver i (Spec (.of K))] : Z.IsProperVarietyOver K := by
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : Z.IsVarietyOver K := IsVarietyOver.of_isClosedImmersion K i
  have hi : i ≫ (X ↘ Spec (.of K)) = Z ↘ Spec (.of K) := comp_over i (Spec (.of K))
  have : IsProper (Z ↘ Spec (.of K)) :=
    hi ▸ MorphismProperty.comp_mem @IsProper i _ inferInstance hX.toIsProper
  exact ⟨⟩

end Permanence

/-! ### Krull dimension, open immersions, proper closed subvarieties, and closed/rational points -/

section DimensionAndPoints

variable (K : Type u) [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- An integral scheme locally of finite type over `Spec (.of K)` has finite topological Krull
dimension. -/
theorem topologicalKrullDim_ne_top [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    topologicalKrullDim X ≠ ⊤ := by
  rw [topologicalKrullDim_eq_varietyDim K]
  exact fun h ↦ ENat.natCast_ne_top (X.varietyDim K) (WithBot.coe_inj.mp h)

/-- Every point `x` of an integral scheme locally of finite type over `Spec (.of K)` has
specialization coheight at most `X.varietyDim K`. -/
theorem coheight_le_varietyDim [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))] (x : X) :
    Order.coheight x ≤ X.varietyDim K := by
  exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans_eq
    (topologicalKrullDim_eq_varietyDim K)

/-- An integral scheme locally of finite type over `Spec (.of K)` has algebraic dimension zero if
and only if its underlying topological space is a subsingleton. -/
theorem varietyDim_eq_zero_iff_subsingleton [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    X.varietyDim K = 0 ↔ Subsingleton X := by
  rw [← TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton, topologicalKrullDim_eq_varietyDim K]
  exact_mod_cast Iff.rfl

/-- An integral scheme locally of finite type over `Spec (.of K)` has positive algebraic dimension
if and only if its underlying topological space is nontrivial (has at least two points). -/
theorem varietyDim_pos_iff_nontrivial [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    0 < X.varietyDim K ↔ Nontrivial X := by
  rw [Nat.pos_iff_ne_zero, Ne, varietyDim_eq_zero_iff_subsingleton K,
    not_subsingleton_iff_nontrivial]

/-- Along an open immersion `j : U ⟶ X` from a nonempty scheme `U` into a variety `X` over `K`,
topological Krull dimension is preserved (`topologicalKrullDim U = topologicalKrullDim X`). -/
theorem IsVarietyOver.topologicalKrullDim_eq_of_isOpenImmersion [hX : X.IsVarietyOver K]
    {U : Scheme.{u}} [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j] :
    topologicalKrullDim U = topologicalKrullDim X := by
  have : IsIntegral X := hX.toIsIntegral
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hX.toLocallyOfFiniteType
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    (X ↘ Spec (.of K)) j.isOpenEmbedding

/-- Along an open immersion `j : U ⟶ X` over `Spec (.of K)` from a nonempty scheme into an integral
scheme `X`, the algebraic dimension `varietyDim K` is preserved. -/
theorem varietyDim_eq_of_isOpenImmersion [IsIntegral X] {U : Scheme.{u}}
    [Scheme.Over U (Spec (.of K))] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    [Hom.IsOver j (Spec (.of K))] :
    have : IsIntegral U := isIntegral_of_isOpenImmersion j
    U.varietyDim K = X.varietyDim K := by
  let _ : IsIntegral U := isIntegral_of_isOpenImmersion j
  change U.varietyDim K = X.varietyDim K
  rw [varietyDim_def K U, varietyDim_def K X,
    (j.functionFieldAlgEquivOfOpenImmersion K).trdeg_eq]

/-- Any nonempty open `V : X.Opens` of an integral `K`-scheme `X` has the same algebraic dimension
as `X`. -/
@[simp]
theorem varietyDim_opens [IsIntegral X] (V : X.Opens) [Nonempty V] :
    V.toScheme.varietyDim K = X.varietyDim K :=
  varietyDim_eq_of_isOpenImmersion K V.ι

/-- Strict dimension drop along non-dense closed immersions: if `i : Z ⟶ X` is a closed immersion
over `Spec (.of K)` from an integral scheme `Z` into an integral scheme `X` locally of finite type
over `Spec (.of K)` and `¬ DenseRange i`, then `Z.varietyDim K < X.varietyDim K`. -/
theorem varietyDim_lt_of_isClosedImmersion_of_not_denseRange [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of K))]
    [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i] [Hom.IsOver i (Spec (.of K))]
    (hd : ¬ DenseRange i) :
    Z.varietyDim K < X.varietyDim K := by
  have : LocallyOfFiniteType (Z ↘ Spec (.of K)) := by
    rw [← comp_over i (Spec (.of K))]
    infer_instance
  have hlt : topologicalKrullDim Z < topologicalKrullDim X :=
    i.isClosedEmbedding.isInducing.topologicalKrullDim_lt hd (topologicalKrullDim_ne_top K)
  rw [topologicalKrullDim_eq_varietyDim K, topologicalKrullDim_eq_varietyDim K] at hlt
  exact_mod_cast hlt

/-- Strict dimension drop along proper integral closed subschemes: if `i : Z ⟶ X` is a closed
immersion over `Spec (.of K)` from an integral scheme `Z` into an integral scheme `X` locally of
finite type over `Spec (.of K)` whose image is a proper subset of `X` (`Set.range i ≠ Set.univ`),
then `Z.varietyDim K < X.varietyDim K`. -/
theorem varietyDim_lt_of_isClosedImmersion [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of K))]
    [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i] [Hom.IsOver i (Spec (.of K))]
    (hrange : Set.range i ≠ Set.univ) :
    Z.varietyDim K < X.varietyDim K := by
  refine varietyDim_lt_of_isClosedImmersion_of_not_denseRange K i ?_
  rwa [DenseRange, dense_iff_closure_eq, i.isClosedEmbedding.isClosed_range.closure_eq]

/-- At any closed point `x` of an integral scheme `X` locally of finite type over `Spec (.of K)`,
the Krull dimension of the stalk `X.presheaf.stalk x` equals `X.varietyDim K`. -/
theorem ringKrullDim_stalk_eq_varietyDim_of_isClosed [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {x : X} (hx : IsClosed ({x} : Set X)) :
    ringKrullDim (X.presheaf.stalk x) = X.varietyDim K :=
  (TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
    (X ↘ Spec (.of K)) hx).trans (topologicalKrullDim_eq_varietyDim K)

/-- At any closed point `x` of an integral scheme `X` locally of finite type over `Spec (.of K)`,
the specialization coheight of `x` equals `X.varietyDim K`. -/
theorem coheight_eq_varietyDim_of_isClosed [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {x : X} (hx : IsClosed ({x} : Set X)) :
    Order.coheight x = X.varietyDim K := by
  have h := (ringKrullDim_stalk_eq_coheight x).symm.trans
    (ringKrullDim_stalk_eq_varietyDim_of_isClosed K hx)
  exact_mod_cast h

/-- At any closed point `x` of a scheme locally of finite type over `Spec (.of K)`, the residue
field `X.residueField x` is finite-dimensional over `K`. -/
theorem finiteDimensional_residueField_of_isClosed [LocallyOfFiniteType (X ↘ Spec (.of K))] {x : X}
    (hx : IsClosed ({x} : Set X)) :
    FiniteDimensional K (X.residueField x) := by
  have hpos : 0 < Module.finrank K (X.residueField x) := by
    rw [residueFieldBaseAlgebra_eq_compHom K X x,
      ← (X ↘ Spec (.of K)).residueDegree_eq_finrank x, Nat.pos_iff_ne_zero]
    exact (X ↘ Spec (.of K)).residueDegree_ne_zero_of_isClosed hx
  exact Module.finite_of_finrank_pos hpos

/-- For any `K`-rational point `σ : Spec (.of K) ⟶ X` (`σ ≫ (X ↘ Spec (.of K)) = 𝟙 _`) of an
integral scheme `X` locally of finite type over `Spec (.of K)`, its image point
`σ (IsLocalRing.closedPoint K)` has specialization coheight `X.varietyDim K`. -/
theorem coheight_section_closedPoint [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {σ : Spec (.of K) ⟶ X} (hσ : σ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    Order.coheight (σ (IsLocalRing.closedPoint K)) = X.varietyDim K :=
  coheight_eq_varietyDim_of_isClosed K (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hσ)

end DimensionAndPoints

/-! ### Smooth varieties and dominant morphisms -/

section SmoothAndDominant

variable (K : Type u) [Field K]

/-- Every smooth variety `X` over `K` is smooth over `Spec (.of K)` of relative dimension
`X.varietyDim K`. -/
theorem IsSmoothVarietyOver.smoothOfRelativeDimension {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [hX : X.IsSmoothVarietyOver K] :
    have : IsIntegral X := hX.toIsIntegral
    SmoothOfRelativeDimension (X.varietyDim K) (X ↘ Spec (.of K)) := by
  let _ : IsIntegral X := hX.toIsIntegral
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hX.toLocallyOfFiniteType
  have : Smooth (X ↘ Spec (.of K)) := hX.toSmooth
  exact TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
    (X ↘ Spec (.of K)) (topologicalKrullDim_eq_varietyDim K)

/-- Every stalk `X.presheaf.stalk x` of a smooth variety `X` over `K` is a regular local ring. -/
theorem IsSmoothVarietyOver.isRegularLocalRing_stalk {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [hX : X.IsSmoothVarietyOver K] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  have : Smooth (X ↘ Spec (.of K)) := hX.toSmooth
  exact TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of K)) x

/-- Every smooth variety `X` over `K` is a regular scheme (`TauCeti.AlgebraicGeometry.IsRegular`).
-/
theorem IsSmoothVarietyOver.isRegular {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [hX : X.IsSmoothVarietyOver K] :
    TauCeti.AlgebraicGeometry.IsRegular X := by
  have : Smooth (X ↘ Spec (.of K)) := hX.toSmooth
  exact TauCeti.AlgebraicGeometry.IsRegular.of_smooth (X ↘ Spec (.of K))

/-- Every smooth variety `X` over an arbitrary field `K` admits a point valued in a finite
separable field extension `L / K` over `Spec (.of K)`. -/
theorem IsSmoothVarietyOver.exists_finite_isSeparable_point {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [hX : X.IsSmoothVarietyOver K] :
    ∃ L : Type u, ∃ (_ : Field L) (_ : Algebra K L),
      Module.Finite K L ∧ Algebra.IsSeparable K L ∧
      ∃ g : Spec (.of L) ⟶ X, Hom.IsOver g (Spec (.of K)) ∧
        g ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  have : IsIntegral X := hX.toIsIntegral
  have : Smooth (X ↘ Spec (.of K)) := hX.toSmooth
  obtain ⟨L, hFL, hAL, hfin, hsep, g, hg⟩ :=
    (X ↘ Spec (.of K)).exists_finite_isSeparable_comp_eq
  refine ⟨L, hFL, hAL, hfin, hsep, g, ⟨?_⟩, hg⟩
  rw [hg, specOverSpec_over]

/-- Along any dominant `K`-morphism `φ : X ⟶ Y` between integral `K`-schemes, pullback of rational
functions `φ.functionFieldAlgHom K : Y.functionField →ₐ[K] X.functionField` is injective. -/
theorem Hom.functionFieldAlgHom_injective {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral X] [IsIntegral Y] (φ : X ⟶ Y) [IsDominant φ]
    [Hom.IsOver φ (Spec (.of K))] :
    Function.Injective (φ.functionFieldAlgHom K) :=
  (φ.functionFieldAlgHom K).toRingHom.injective

/-- If `φ : X ⟶ Y` is a dominant `K`-morphism between integral schemes locally of finite type over
`Spec (.of K)`, then `Y.varietyDim K ≤ X.varietyDim K`. -/
theorem varietyDim_le_of_isDominant {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral X] [IsIntegral Y]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (φ : X ⟶ Y) [IsDominant φ] [Hom.IsOver φ (Spec (.of K))] :
    Y.varietyDim K ≤ X.varietyDim K := by
  have hle : Algebra.trdeg K Y.functionField ≤ Algebra.trdeg K X.functionField :=
    trdeg_le_of_injective (φ.functionFieldAlgHom K) (φ.functionFieldAlgHom_injective K)
  have hcast : (Y.varietyDim K : Cardinal) ≤ (X.varietyDim K : Cardinal) := by
    rw [cast_varietyDim_eq_trdeg_functionField K, cast_varietyDim_eq_trdeg_functionField K]
    exact hle
  exact Nat.cast_le.mp hcast

/-- Two dominant `K`-morphisms `φ₁, φ₂ : X ⟶ Y` from an integral `K`-scheme `X` to an integral
`K`-scheme `Y` separated over `Spec (.of K)` (in particular, between varieties over `K`) coincide
if and only if they induce the same `K`-algebra map on function fields. -/
theorem Hom.eq_iff_functionFieldAlgHom_eq {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral X] [IsIntegral Y] [IsSeparated (Y ↘ Spec (.of K))]
    (φ₁ φ₂ : X ⟶ Y) [IsDominant φ₁] [IsDominant φ₂] [Hom.IsOver φ₁ (Spec (.of K))]
    [Hom.IsOver φ₂ (Spec (.of K))] :
    φ₁ = φ₂ ↔ φ₁.functionFieldAlgHom K = φ₂.functionFieldAlgHom K := by
  refine ⟨fun h ↦ by subst h; rfl, fun h ↦ Hom.ext_of_functionFieldMap_eq (Spec (.of K)) ?_⟩
  ext a; simpa only [Hom.functionFieldAlgHom_apply] using AlgHom.congr_fun h a

end SmoothAndDominant

/-! ### `[Nontrivial]` positive and negative witnesses over an arbitrary field `K` -/

section Witnesses

variable (K : Type u) [Field K]

/-- The affine line `Spec (.of (Polynomial K))` has at least two scheme points (the generic point
`(0)` and the origin `(X)`). -/
instance instNontrivialSpecPolynomial : Nontrivial (Spec (.of (Polynomial K))) :=
  AlgebraicGeometry.nontrivial_Spec_polynomial_field K

/-- The affine line `Spec (.of (Polynomial K))` is an affine variety over `K`. -/
theorem isAffineVarietyOver_spec_polynomial :
    (Spec (.of (Polynomial K))).IsAffineVarietyOver K :=
  inferInstance

/-- The affine line `Spec (.of (Polynomial K))` is a smooth variety over `K`. -/
instance instIsSmoothVarietyOverSpecPolynomial :
    (Spec (.of (Polynomial K))).IsSmoothVarietyOver K :=
  have : (Spec (.of (Polynomial K))).IsVarietyOver K :=
    (isAffineVarietyOver_spec_polynomial K).toIsVarietyOver
  have : Smooth (Spec (.of (Polynomial K)) ↘ Spec (.of K)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  ⟨⟩

/-- The affine line `Spec (.of (Polynomial K))` has algebraic dimension `1` over `K`. -/
@[simp]
theorem varietyDim_spec_polynomial : (Spec (.of (Polynomial K))).varietyDim K = 1 := by
  let e := Hom.functionFieldAlgEquivOfIsOpenImmersion
    (k := K) (R := Polynomial K) (Y := Spec (.of (Polynomial K))) (𝟙 _)
    (by simp [specOverSpec_over]) (FractionRing (Polynomial K))
  have htr : Algebra.trdeg K (Spec (.of (Polynomial K))).functionField = 1 := by
    rw [e.trdeg_eq, ← trdeg_add_eq K (Polynomial K) (A := FractionRing (Polynomial K)),
      trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (FractionRing (Polynomial K))
        (nonZeroDivisors (Polynomial K))), add_zero, Polynomial.trdeg_of_isDomain]
  rw [varietyDim_def, htr]; simp

/-- The affine line `Spec (.of (Polynomial K))` is a quasi-affine variety over `K`. -/
theorem isQuasiAffineVarietyOver_spec_polynomial :
    (Spec (.of (Polynomial K))).IsQuasiAffineVarietyOver K :=
  inferInstance

/-- The affine line `Spec (.of (Polynomial K))` is not a proper variety over `K` (separating
`IsAffineVarietyOver` and `IsSmoothVarietyOver` from `IsProperVarietyOver` on a `[Nontrivial]`
carrier). -/
theorem not_isProperVarietyOver_spec_polynomial :
    ¬ (Spec (.of (Polynomial K))).IsProperVarietyOver K := by
  rw [isProperVarietyOver_iff_isIntegral_and_isProper, not_and, specOverSpec_over,
    IsProper.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  exact fun _ ↦ Polynomial.not_finite

/-- The affine line `Spec (.of (Polynomial K))` is not a smooth proper variety over `K` (a
`[Nontrivial]` negative witness for `IsSmoothProperVarietyOver`). -/
theorem not_isSmoothProperVarietyOver_spec_polynomial :
    ¬ (Spec (.of (Polynomial K))).IsSmoothProperVarietyOver K := fun hSP ↦
  let _ := hSP
  not_isProperVarietyOver_spec_polynomial K inferInstance

/-- The point `Spec (.of K)` is an affine variety over `K`. -/
theorem isAffineVarietyOver_spec_self : (Spec (.of K)).IsAffineVarietyOver K :=
  inferInstance

/-- The point `Spec (.of K)` is a smooth proper variety over `K`. -/
instance instIsSmoothProperVarietyOverSpecSelf : (Spec (.of K)).IsSmoothProperVarietyOver K :=
  have : (Spec (.of K)).IsVarietyOver K := (isAffineVarietyOver_spec_self K).toIsVarietyOver
  have : Smooth (Spec (.of K) ↘ Spec (.of K)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  have : (Spec (.of K)).IsSmoothVarietyOver K := ⟨⟩
  have : IsProper (Spec (.of K) ↘ Spec (.of K)) := by
    rw [specOverSpec_over, IsProper.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.finite_algebraMap]; infer_instance
  ⟨⟩

/-- The point `Spec (.of K)` has algebraic dimension `0` over `K`. -/
@[simp]
theorem varietyDim_spec_self : (Spec (.of K)).varietyDim K = 0 :=
  (varietyDim_eq_zero_iff_subsingleton K).mpr inferInstance

/-- The two-point finite `K`-scheme `Spec (.of (K × K))` is `[Nontrivial]`. -/
instance instNontrivialSpecProd : Nontrivial (Spec (.of (K × K))) := by
  refine ⟨⟨PrimeSpectrum.comap (RingHom.fst K K) (⊥ : PrimeSpectrum K),
    PrimeSpectrum.comap (RingHom.snd K K) (⊥ : PrimeSpectrum K), fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun p : PrimeSpectrum (K × K) ↦ ((1 : K), (0 : K)) ∈ p.asIdeal) h
  simp [PrimeSpectrum.comap_asIdeal] at h1

/-- The two-point affine `K`-scheme `Spec (.of (K × K))` is proper (and finite) over `K`, yet is
not a variety over `K` because it is reducible. -/
theorem isProper_and_not_isVarietyOver_spec_prod :
    IsProper (Spec (.of (K × K)) ↘ Spec (.of K)) ∧ ¬ (Spec (.of (K × K))).IsVarietyOver K := by
  refine ⟨?_, ?_⟩
  · rw [specOverSpec_over, IsProper.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  · rw [isVarietyOver_spec_iff]
    rintro ⟨hdom, -⟩
    let _ : IsDomain (K × K) := hdom
    have hmul : ((1 : K), (0 : K)) * ((0 : K), (1 : K)) = 0 := by ext <;> simp
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact one_ne_zero (congrArg Prod.fst h1)
    · exact one_ne_zero (congrArg Prod.snd h2)

/-- The two-point `K`-scheme `Spec (.of (K × K))` is not a variety over `K`. -/
theorem not_isVarietyOver_spec_prod : ¬ (Spec (.of (K × K))).IsVarietyOver K :=
  (isProper_and_not_isVarietyOver_spec_prod K).2

/-- The two-point `K`-scheme `Spec (.of (K × K))` is not an affine variety over `K`. -/
theorem not_isAffineVarietyOver_spec_prod : ¬ (Spec (.of (K × K))).IsAffineVarietyOver K :=
  fun h ↦ not_isVarietyOver_spec_prod K h.toIsVarietyOver

/-- The two-point `K`-scheme `Spec (.of (K × K))` is not a quasi-affine variety over `K`. -/
theorem not_isQuasiAffineVarietyOver_spec_prod :
    ¬ (Spec (.of (K × K))).IsQuasiAffineVarietyOver K :=
  fun h ↦ not_isVarietyOver_spec_prod K h.toIsVarietyOver

/-- The two-point `K`-scheme `Spec (.of (K × K))` is not a smooth variety over `K`. -/
theorem not_isSmoothVarietyOver_spec_prod : ¬ (Spec (.of (K × K))).IsSmoothVarietyOver K :=
  fun h ↦ not_isVarietyOver_spec_prod K h.toIsVarietyOver

/-- Infinite-dimensional affine space `Spec (.of (MvPolynomial ℕ K))` is `[Nontrivial]`. -/
theorem nontrivial_spec_mvPolynomial_nat : Nontrivial (Spec (.of (MvPolynomial ℕ K))) := by
  refine ⟨⟨(⊥ : PrimeSpectrum (MvPolynomial ℕ K)),
    PrimeSpectrum.comap (MvPolynomial.eval (0 : ℕ → K)) (⊥ : PrimeSpectrum K), fun h ↦ ?_⟩⟩
  have hX := congrArg (fun p : PrimeSpectrum (MvPolynomial ℕ K) ↦ MvPolynomial.X 0 ∈ p.asIdeal) h
  simp [PrimeSpectrum.comap_asIdeal] at hX

/-- Infinite-dimensional affine space `Spec (.of (MvPolynomial ℕ K))` is `[Nontrivial]`, integral,
and affine, yet is not a variety over `K` because it is not locally of finite type over `Spec K`. -/
theorem isIntegral_and_not_isVarietyOver_spec_mvPolynomial_nat :
    Nontrivial (Spec (.of (MvPolynomial ℕ K))) ∧
      IsIntegral (Spec (.of (MvPolynomial ℕ K))) ∧
      ¬ (Spec (.of (MvPolynomial ℕ K))).IsVarietyOver K := by
  refine ⟨nontrivial_spec_mvPolynomial_nat K, inferInstance, ?_⟩
  rw [isVarietyOver_spec_iff]
  rintro ⟨-, hft⟩
  have hlt := trdeg_lt_aleph0_of_finiteType (R := K) (S := MvPolynomial ℕ K)
  rw [MvPolynomial.trdeg_of_isDomain] at hlt
  simp at hlt

/-- Infinite-dimensional affine space `Spec (.of (MvPolynomial ℕ K))` is not a variety over `K`. -/
theorem not_isVarietyOver_spec_mvPolynomial_nat :
    ¬ (Spec (.of (MvPolynomial ℕ K))).IsVarietyOver K :=
  (isIntegral_and_not_isVarietyOver_spec_mvPolynomial_nat K).2.2

end Witnesses

end AlgebraicGeometry.Scheme

end
