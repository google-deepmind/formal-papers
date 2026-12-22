module

public import PaperLib.AlgebraicGeometry.Variety.Basic
public import PaperLib.FieldTheory.Separable.Regular
public import TauCeti.FieldTheory.RatFunc.Valuation

import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.FieldTheory.PurelyInseparable.TensorProduct
import TauCeti.FieldTheory.Separable.Regular
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Geometrically Integral Varieties, Weil Regularity, Scalar Extensions, and Fiber Products

Over a non-algebraically closed ground field `K`, an integral `K`-variety `X` can fail to remain
integral after extending scalars along `L / K` because `X.functionField` contains nontrivial
algebraic constants over `K` or fails to be geometrically reduced over `K`. Bridging Layer 3 Weil
regular field extensions (`Algebra.IsRegularExtension` in
`PaperLib.FieldTheory.Separable.Regular`),
this module formalizes geometrically integral varieties
(`AlgebraicGeometry.Scheme.IsGeometricallyIntegralVarietyOver`), scalar extensions (`scalarExtend`),
fiber products (`prodOverField`), the four-way Weil regularity equivalence, perfect/smooth/section
criteria, constant global sections on proper geometrically integral varieties, base-change and
product permanence with dimension invariance and additivity, and `[Nontrivial]` obstruction models.

## Main declarations

* `Scheme.IsGeometricallyIntegralVarietyOver`, `Scheme.scalarExtend`, `Scheme.prodOverField`,
  `Scheme.prodOverFieldSymmIso`, `Scheme.prodOverFieldLift`: geometrically integral varieties,
  scalar extensions, and fiber products over `K`.
* `Scheme.tfae_geometricallyIntegral_of_isIntegral`,
  `Scheme.tfae_isGeometricallyIntegralVarietyOver`,
  `Scheme.isGeometricallyIntegralVarietyOver_iff_isRegularExtension`,
  `Scheme.isGeometricallyIntegralVarietyOver_iff_of_perfectField`,
  `Scheme.IsVarietyOver.isGeometricallyIntegralVarietyOver_of_isAlgClosed`,
  `Scheme.isGeometricallyIntegralVarietyOver_iff_geometricallyConnected`,
  `Scheme.IsSmoothVarietyOver.isGeometricallyIntegralVarietyOver_of_section`,
  `Scheme.bijective_baseRingToGlobalSections_of_isProperVarietyOver`: Weil regularity criteria.
* `Scheme.instIsGeometricallyIntegralVarietyOverScalarExtend`, `Scheme.varietyDim_scalarExtend`,
  `Scheme.instIsVarietyOverProdOverFieldLeft`, `Scheme.varietyDim_prodOverField`,
  `Scheme.instIsGeometricallyIntegralVarietyOverProdOverField`: base change and fiber products.
* `Scheme.gaussianRatExt`, `Scheme.not_isGeometricallyIntegralVarietyOver_spec_gaussianRatExt`,
  `Scheme.insepExt`, `Scheme.not_geometricallyReduced_spec_insepExt`,
  `Scheme.not_isGeometricallyIntegralVarietyOver_spec_insepExt`: obstruction witnesses.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct Polynomial

universe u

namespace AlgebraicGeometry.Scheme

/-! ### Geometrically integral varieties, scalar extension, and fiber products -/

section VarietyOverField
variable {X : Scheme.{u}}

/-- `X` is a *geometrically integral variety over `K`* if `X` is a `K`-variety with geometrically
integral structure morphism `X ↘ Spec (.of K)`. -/
class IsGeometricallyIntegralVarietyOver (K : Type u) [Field K] [X.Over (Spec (.of K))] : Prop
    extends X.IsVarietyOver K, GeometricallyIntegral (X ↘ Spec (.of K))

/-- A `K`-scheme `X` is a geometrically integral variety over `K` if and only if it is a variety
over `K` and `X ↘ Spec (.of K)` is geometrically integral. -/
@[grind =] theorem isGeometricallyIntegralVarietyOver_iff (K : Type u) [Field K]
    [X.Over (Spec (.of K))] : X.IsGeometricallyIntegralVarietyOver K ↔
      X.IsVarietyOver K ∧ GeometricallyIntegral (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsVarietyOver, h.toGeometricallyIntegral⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩
end VarietyOverField

section OpenAndIso
variable (K : Type u) [Field K]

/-- Every point `Spec (.of K)` is a geometrically integral variety over `K`. -/
instance instIsGeometricallyIntegralVarietyOverSpecSelf :
    (Spec (.of K)).IsGeometricallyIntegralVarietyOver K := by
  have := (isAffineVarietyOver_spec_self K).toIsVarietyOver
  have : GeometricallyIntegral (Spec (.of K) ↘ Spec (.of K)) := by
    rw [specOverSpec_over]
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]; infer_instance
    exact TauCeti.AlgebraicGeometry.geometricallyIntegral_of_isIso _
  exact ⟨⟩

/-- Being a geometrically integral variety over `K` is invariant under `K`-isomorphisms. -/
theorem isGeometricallyIntegralVarietyOver_iff_of_iso {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsGeometricallyIntegralVarietyOver K ↔ X.IsGeometricallyIntegralVarietyOver K := by
  have := TauCeti.AlgebraicGeometry.respectsIso_geometricallyIntegral
  have he : e.hom ≫ (X ↘ Spec (.of K)) = X' ↘ Spec (.of K) := comp_over e.hom (Spec (.of K))
  have hinv : e.inv ≫ (X' ↘ Spec (.of K)) = X ↘ Spec (.of K) := by rw [← he, Iso.inv_hom_id_assoc]
  rw [isGeometricallyIntegralVarietyOver_iff, isGeometricallyIntegralVarietyOver_iff,
    isVarietyOver_iff_of_iso K e]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hinv]; exact (MorphismProperty.cancel_left_of_respectsIso _ e.inv _).mpr h
  · rw [← he]; exact (MorphismProperty.cancel_left_of_respectsIso _ e.hom _).mpr h

/-- Any nonempty open `K`-subscheme of a geometrically integral `K`-variety remains so. -/
theorem IsGeometricallyIntegralVarietyOver.of_isOpenImmersion {X U : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over U (Spec (.of K))]
    [hX : X.IsGeometricallyIntegralVarietyOver K] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    [Hom.IsOver j (Spec (.of K))] : U.IsGeometricallyIntegralVarietyOver K := by
  have := hX.toIsVarietyOver; have := hX.toGeometricallyIntegral
  have := IsVarietyOver.of_isOpenImmersion K j
  have : GeometricallyIntegral (U ↘ Spec (.of K)) :=
    comp_over j (Spec (.of K)) ▸
      AlgebraicGeometry.geometricallyIntegral_of_isOpenImmersion j (X ↘ Spec (.of K))
  exact ⟨⟩

/-- Every nonempty `V : X.Opens` of a geometrically integral `K`-variety is one over `K`. -/
instance instIsGeometricallyIntegralVarietyOverOpens {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsGeometricallyIntegralVarietyOver K] (V : X.Opens) [Nonempty V] :
    V.toScheme.IsGeometricallyIntegralVarietyOver K :=
  IsGeometricallyIntegralVarietyOver.of_isOpenImmersion K V.ι
end OpenAndIso

section ScalarExtend
variable (K L : Type u) [Field K] [Field L] [Algebra K L] (X : Scheme.{u}) [X.Over (Spec (.of K))]

/-- The *scalar extension* `X_L = X ×_{Spec K} Spec L` of a `K`-scheme `X` along `L / K`. -/
noncomputable def scalarExtend : Scheme.{u} :=
  pullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- Unfolded definition of `AlgebraicGeometry.Scheme.scalarExtend`. -/
theorem scalarExtend_def : X.scalarExtend K L =
    pullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))) := rfl

/-- Canonical `Spec (.of L)`-scheme structure on `X.scalarExtend K L` via the second projection. -/
noncomputable instance instCanonicallyOverScalarExtend :
    (X.scalarExtend K L).CanonicallyOver (Spec (.of L)) where
  hom := pullback.snd (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- The canonical first projection `X_L ⟶ X` from `X.scalarExtend K L` to `X`. -/
noncomputable def scalarExtendFst : X.scalarExtend K L ⟶ X :=
  pullback.fst (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- Unfolded definition of `AlgebraicGeometry.Scheme.scalarExtendFst`. -/
theorem scalarExtendFst_def : X.scalarExtendFst K L =
    pullback.fst (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))) := rfl

/-- The structure morphism of `X.scalarExtend K L` over `Spec (.of L)` is the second projection. -/
@[simp] theorem scalarExtend_over : (X.scalarExtend K L ↘ Spec (.of L)) =
    pullback.snd (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))) := rfl

/-- Commutativity of the defining pullback square for `X.scalarExtend K L`. -/
@[reassoc (attr := simp)] theorem scalarExtendFst_comp_over :
    X.scalarExtendFst K L ≫ (X ↘ Spec (.of K)) =
      (X.scalarExtend K L ↘ Spec (.of L)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
  pullback.condition

/-- The defining square of `X.scalarExtend K L` is a pullback square in `Scheme.{u}`. -/
theorem isPullback_scalarExtend :
    IsPullback (X.scalarExtendFst K L) (X.scalarExtend K L ↘ Spec (.of L))
      (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  IsPullback.of_hasPullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- The first projection `X.scalarExtendFst K L : X_L ⟶ X` is an affine morphism. -/
instance instIsAffineHomScalarExtendFst : IsAffineHom (X.scalarExtendFst K L) :=
  MorphismProperty.of_isPullback (isPullback_scalarExtend K L X).flip inferInstance
end ScalarExtend

section ProdOverField
variable (K : Type u) [Field K] (X Y : Scheme.{u}) [Scheme.Over X (Spec (.of K))]
  [Scheme.Over Y (Spec (.of K))]

/-- The *fiber product over `K`* (`X ×_K Y = X ×_{Spec K} Y`) of two `K`-schemes `X` and `Y`. -/
noncomputable def prodOverField : Scheme.{u} := pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))

/-- Unfolded definition of `AlgebraicGeometry.Scheme.prodOverField`. -/
theorem prodOverField_def : X.prodOverField K Y = pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) :=
  rfl

/-- Canonical `Spec (.of K)`-scheme structure on `X.prodOverField K Y`. -/
noncomputable instance instCanonicallyOverProdOverField :
    (X.prodOverField K Y).CanonicallyOver (Spec (.of K)) where
  hom := pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ≫ (X ↘ Spec (.of K))

/-- The first projection `X ×_K Y ⟶ X` from `X.prodOverField K Y` to `X`. -/
noncomputable def prodOverFieldFst : X.prodOverField K Y ⟶ X :=
  pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))

/-- Unfolded definition of `AlgebraicGeometry.Scheme.prodOverFieldFst`. -/
theorem prodOverFieldFst_def :
    X.prodOverFieldFst K Y = pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) := rfl

/-- The second projection `X ×_K Y ⟶ Y` from `X.prodOverField K Y` to `Y`. -/
noncomputable def prodOverFieldSnd : X.prodOverField K Y ⟶ Y :=
  pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))

/-- Unfolded definition of `AlgebraicGeometry.Scheme.prodOverFieldSnd`. -/
theorem prodOverFieldSnd_def :
    X.prodOverFieldSnd K Y = pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) := rfl

/-- The first projection `X.prodOverFieldFst K Y` is a morphism over `Spec (.of K)`. -/
instance instIsOverProdOverFieldFst : (X.prodOverFieldFst K Y).IsOver (Spec (.of K)) := ⟨rfl⟩

/-- The second projection `X.prodOverFieldSnd K Y` is a morphism over `Spec (.of K)`. -/
instance instIsOverProdOverFieldSnd : (X.prodOverFieldSnd K Y).IsOver (Spec (.of K)) :=
  ⟨pullback.condition.symm⟩

/-- The defining square of `X.prodOverField K Y` is a pullback square in `Scheme.{u}`. -/
theorem isPullback_prodOverField :
    IsPullback (X.prodOverFieldFst K Y) (X.prodOverFieldSnd K Y)
      (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) :=
  IsPullback.of_hasPullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))

/-- Extensionality of morphisms into `X.prodOverField K Y`. -/
theorem prodOverField_hom_ext {Z : Scheme.{u}} {u₁ u₂ : Z ⟶ X.prodOverField K Y}
    (h₁ : u₁ ≫ X.prodOverFieldFst K Y = u₂ ≫ X.prodOverFieldFst K Y)
    (h₂ : u₁ ≫ X.prodOverFieldSnd K Y = u₂ ≫ X.prodOverFieldSnd K Y) : u₁ = u₂ :=
  pullback.hom_ext h₁ h₂

/-- Canonical symmetry isomorphism `X ×_K Y ≅ Y ×_K X` of fiber products over `K`. -/
noncomputable def prodOverFieldSymmIso : X.prodOverField K Y ≅ Y.prodOverField K X :=
  pullbackSymmetry (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))

/-- Unfolded definition of `AlgebraicGeometry.Scheme.prodOverFieldSymmIso`. -/
theorem prodOverFieldSymmIso_def :
    X.prodOverFieldSymmIso K Y = pullbackSymmetry (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) := rfl

/-- Composing `(X.prodOverFieldSymmIso K Y).hom` with the first projection yields
`X.prodOverFieldSnd K Y`. -/
@[reassoc (attr := simp)] theorem prodOverFieldSymmIso_hom_fst :
    (X.prodOverFieldSymmIso K Y).hom ≫ Y.prodOverFieldFst K X = X.prodOverFieldSnd K Y :=
  pullbackSymmetry_hom_comp_fst _ _

/-- Composing `(X.prodOverFieldSymmIso K Y).hom` with the second projection yields
`X.prodOverFieldFst K Y`. -/
@[reassoc (attr := simp)] theorem prodOverFieldSymmIso_hom_snd :
    (X.prodOverFieldSymmIso K Y).hom ≫ Y.prodOverFieldSnd K X = X.prodOverFieldFst K Y :=
  pullbackSymmetry_hom_comp_snd _ _

/-- Composing `(X.prodOverFieldSymmIso K Y).inv` with the first projection yields
`Y.prodOverFieldSnd K X`. -/
@[reassoc (attr := simp)] theorem prodOverFieldSymmIso_inv_fst :
    (X.prodOverFieldSymmIso K Y).inv ≫ X.prodOverFieldFst K Y = Y.prodOverFieldSnd K X :=
  pullbackSymmetry_inv_comp_fst _ _

/-- Composing `(X.prodOverFieldSymmIso K Y).inv` with the second projection yields
`Y.prodOverFieldFst K X`. -/
@[reassoc (attr := simp)] theorem prodOverFieldSymmIso_inv_snd :
    (X.prodOverFieldSymmIso K Y).inv ≫ X.prodOverFieldSnd K Y = Y.prodOverFieldFst K X :=
  pullbackSymmetry_inv_comp_snd _ _

/-- The symmetry isomorphism `(X.prodOverFieldSymmIso K Y).hom` is a `K`-morphism. -/
instance instIsOverProdOverFieldSymmIsoHom :
    (X.prodOverFieldSymmIso K Y).hom.IsOver (Spec (.of K)) where
  comp_over := by
    change (X.prodOverFieldSymmIso K Y).hom ≫ Y.prodOverFieldFst K X ≫ (Y ↘ Spec (.of K)) = _
    rw [prodOverFieldSymmIso_hom_fst_assoc, comp_over]
end ProdOverField

section ProdOverFieldLift
variable (K : Type u) [Field K] {Z X Y : Scheme.{u}} [Scheme.Over Z (Spec (.of K))]
  [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : Z ⟶ X) (g : Z ⟶ Y)
  [Hom.IsOver f (Spec (.of K))] [Hom.IsOver g (Spec (.of K))]

/-- Universal morphism `Z ⟶ X.prodOverField K Y` induced by `f : Z ⟶ X` and `g : Z ⟶ Y`. -/
noncomputable def prodOverFieldLift : Z ⟶ X.prodOverField K Y :=
  pullback.lift f g ((comp_over f (Spec (.of K))).trans (comp_over g (Spec (.of K))).symm)

/-- Unfolded definition of `AlgebraicGeometry.Scheme.prodOverFieldLift`. -/
theorem prodOverFieldLift_def : prodOverFieldLift K f g =
    pullback.lift f g ((comp_over f (Spec (.of K))).trans (comp_over g (Spec (.of K))).symm) := rfl

/-- Composing `prodOverFieldLift K f g` with the first projection recovers `f`. -/
@[reassoc (attr := simp)] theorem prodOverFieldLift_fst :
    prodOverFieldLift K f g ≫ X.prodOverFieldFst K Y = f := pullback.lift_fst _ _ _

/-- Composing `prodOverFieldLift K f g` with the second projection recovers `g`. -/
@[reassoc (attr := simp)] theorem prodOverFieldLift_snd :
    prodOverFieldLift K f g ≫ X.prodOverFieldSnd K Y = g := pullback.lift_snd _ _ _

/-- The universal lift `prodOverFieldLift K f g` is a morphism over `Spec (.of K)`. -/
instance instIsOverProdOverFieldLift : (prodOverFieldLift K f g).IsOver (Spec (.of K)) where
  comp_over := by
    change prodOverFieldLift K f g ≫ X.prodOverFieldFst K Y ≫ (X ↘ Spec (.of K)) = _
    rw [prodOverFieldLift_fst_assoc, comp_over]
end ProdOverFieldLift

/-! ### Weil regularity equivalence and structural consequences -/

section WeilRegularity

private lemma isDomain_tensorProduct_of_embed {K L R F : Type u} [Field K] [Field L] [Algebra K L]
    [CommRing R] [IsDomain R] [Algebra K R] [Field F] [Algebra K F] [IsDomain (F ⊗[K] L)]
    (j : R →ₐ[K] F) (hj : Function.Injective j) : IsDomain (R ⊗[K] L) :=
  let φ : R ⊗[K] L →ₐ[K] F ⊗[K] L := Algebra.TensorProduct.map j (AlgHom.id K L)
  have hφ : Function.Injective φ := Module.Flat.rTensor_preserves_injective_linearMap _ hj
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K R L
    (algebraMap K R).injective (algebraMap K L).injective
  hφ.isDomain φ.toRingHom

private lemma isReduced_pullback_spec_of_isOpenImmersion
    {K L : Type u} [Field K] [Field L] [Algebra K L] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsDomain (X.functionField ⊗[K] L)] (R : CommRingCat.{u})
    (g : Spec R ⟶ X) [IsOpenImmersion g] :
    IsReduced (pullback (g ≫ (X ↘ Spec (.of K)))
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
  set s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  rcases isEmpty_or_nonempty (Spec R) with _ | _
  · have := Function.isEmpty (pullback.fst (g ≫ (X ↘ Spec (.of K))) s).base
    exact ⟨fun U ↦ by have hU : U = ⊥ := Subsingleton.elim _ _; subst hU; infer_instance⟩
  · have : IsDomain R := (affine_isIntegral_iff R).mp (isIntegral_of_isOpenImmersion g)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of K ⟶ R, Spec.map ψ = g ≫ (X ↘ Spec (.of K)) :=
      ⟨_, Spec.map_preimage _⟩
    let _ : Algebra K R := ψ.hom.toAlgebra
    have hg : g ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K R)) := hψ.symm
    let eF := Hom.functionFieldAlgEquivOfIsOpenImmersion
      (k := K) (R := R) (Y := X) g hg (FractionRing R)
    have : IsDomain (R ⊗[K] L) := isDomain_tensorProduct_of_embed
      (eF.symm.toAlgHom.comp (IsScalarTower.toAlgHom K R (FractionRing R)))
      (eF.symm.injective.comp (IsFractionRing.injective R (FractionRing R)))
    exact isReduced_of_isOpenImmersion (pullback.congrHom hg rfl ≪≫ pullbackSpecIso K R L).hom

/-- **Weil regularity equivalence on arbitrary integral `K`-schemes** (requiring neither
finite-type nor separatedness): geometric integrality of `X ↘ Spec (.of K)`, integrality of
`X.scalarExtend K (AlgebraicClosure K)`, domain preservation of `X.functionField ⊗[K] L` for all
field extensions `L / K`, and `Algebra.IsRegularExtension K X.functionField` are equivalent. -/
theorem tfae_geometricallyIntegral_of_isIntegral (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsIntegral X] :
    [GeometricallyIntegral (X ↘ Spec (.of K)),
      IsIntegral (X.scalarExtend K (AlgebraicClosure K)),
      ∀ (L : Type u) [Field L] [Algebra K L], IsDomain (X.functionField ⊗[K] L),
      Algebra.IsRegularExtension K X.functionField].TFAE := by
  tfae_have 1 → 2 := fun h ↦
    pullback_of_geometrically h.geometrically_isIntegral (AlgebraicClosure K) _
  tfae_have 2 → 4 := fun hInt ↦ by
    obtain ⟨U, _, _, _, _, _, hw⟩ :=
      TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := K) (X := X)
    have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K _ _
      (algebraMap K Γ(X, U)).injective (algebraMap K (AlgebraicClosure K)).injective
    obtain ⟨ι, _, -⟩ := TauCeti.AlgebraicGeometry.exists_isOpenImmersion_tensorProduct_of_isPullback
      hw (isPullback_scalarExtend K (AlgebraicClosure K) X)
    have : IsDomain (Γ(X, U) ⊗[K] AlgebraicClosure K) :=
      (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion ι)
    have : IsDomain (X.functionField ⊗[K] AlgebraicClosure K) :=
      TauCeti.isDomain_tensorProduct_of_isLocalization (K := K) (nonZeroDivisors Γ(X, U))
        le_rfl X.functionField (AlgebraicClosure K)
    exact (Algebra.isRegularExtension_iff_isDomain_tensorProduct_algebraicClosure
      K X.functionField).mpr this
  tfae_have 4 → 3 := fun _ L _ _ ↦ Algebra.IsRegularExtension.isDomain_tensorProduct L
  tfae_have 3 → 1 := fun hdom ↦ by
    have : GeometricallyIrreducible (X ↘ Spec (.of K)) := by
      obtain ⟨U, hU, _, _, _, _, hw⟩ :=
        TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := K) (X := X)
      have := hU.isoSpec.hom.homeomorph.nonempty_congr.mp inferInstance
      have : GeometricallyIrreducible (hU.fromSpec ≫ (X ↘ Spec (.of K))) := by
        rw [hw, geometricallyIrreducible_iff,
          geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
        intro L _ _; have := hdom L
        have := isDomain_tensorProduct_of_embed
          (IsScalarTower.toAlgHom K Γ(X, U) X.functionField)
          (IsFractionRing.injective Γ(X, U) X.functionField) (L := L)
        exact (pullbackSpecIso K Γ(X, U) L).inv.homeomorph.irreducibleSpace_iff.mp inferInstance
      exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant
        hU.fromSpec (X ↘ Spec (.of K))
    have : GeometricallyReduced (X ↘ Spec (.of K)) := by
      rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
      intro L _ _; have := hdom L
      let 𝒰 := Pullback.openCoverOfLeft X.affineOpenCover.openCover (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      exact @IsReduced.of_openCover _ 𝒰 fun (i : X.affineOpenCover.I₀) ↦
        isReduced_pullback_spec_of_isOpenImmersion (X.affineOpenCover.X i) (X.affineOpenCover.f i)
    exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  tfae_finish

/-- Geometric integrality of an integral `K`-scheme `X` is equivalent to Weil regularity of its
function field `X.functionField` over `K`. -/
theorem geometricallyIntegral_iff_isRegularExtension_functionField
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X] :
    GeometricallyIntegral (X ↘ Spec (.of K)) ↔
      Algebra.IsRegularExtension K X.functionField :=
  (tfae_geometricallyIntegral_of_isIntegral K X).out 1 4

/-- **Weil Regularity Equivalence for Geometrically Integral Varieties**: for a variety `X` over
`K`, geometric integrality over `K`, integrality over `AlgebraicClosure K`, domain preservation of
`X.functionField ⊗[K] L` for all field extensions `L / K`, and Weil regularity of
`X.functionField / K` (`Algebra.IsRegularExtension K X.functionField`) are equivalent. -/
theorem tfae_isGeometricallyIntegralVarietyOver (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [hX : X.IsVarietyOver K] :
    have : IsIntegral X := hX.toIsIntegral
    [X.IsGeometricallyIntegralVarietyOver K,
      IsIntegral (X.scalarExtend K (AlgebraicClosure K)),
      ∀ (L : Type u) [Field L] [Algebra K L], IsDomain (X.functionField ⊗[K] L),
      Algebra.IsRegularExtension K X.functionField].TFAE := by
  let _ : IsIntegral X := hX.toIsIntegral
  have hiff : X.IsGeometricallyIntegralVarietyOver K ↔ GeometricallyIntegral (X ↘ Spec (.of K)) :=
    by rw [isGeometricallyIntegralVarietyOver_iff, and_iff_right hX]
  have ht := tfae_geometricallyIntegral_of_isIntegral K X
  tfae_have 1 ↔ 2 := hiff.trans (ht.out 1 2)
  tfae_have 2 ↔ 3 := ht.out 2 3
  tfae_have 3 ↔ 4 := ht.out 3 4
  tfae_finish

/-- A variety `X` over `K` is geometrically integral iff `X.scalarExtend K (AlgebraicClosure K)` is
an integral scheme. -/
theorem isGeometricallyIntegralVarietyOver_iff_isIntegral_scalarExtend
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [hX : X.IsVarietyOver K] :
    X.IsGeometricallyIntegralVarietyOver K ↔ IsIntegral (X.scalarExtend K (AlgebraicClosure K)) :=
  have := hX.toIsIntegral; (tfae_isGeometricallyIntegralVarietyOver K X).out 1 2

/-- A variety `X` over `K` is geometrically integral iff `X.functionField ⊗[K] L` is a domain for
every field extension `L / K`. -/
theorem isGeometricallyIntegralVarietyOver_iff_forall_isDomain_tensorProduct
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [hX : X.IsVarietyOver K] :
    have : IsIntegral X := hX.toIsIntegral
    X.IsGeometricallyIntegralVarietyOver K ↔
      ∀ (L : Type u) [Field L] [Algebra K L], IsDomain (X.functionField ⊗[K] L) :=
  let _ := hX.toIsIntegral; (tfae_isGeometricallyIntegralVarietyOver K X).out 1 3

/-- A variety `X` over `K` is geometrically integral iff `X.functionField` is a Weil regular field
extension of `K`. -/
theorem isGeometricallyIntegralVarietyOver_iff_isRegularExtension
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [hX : X.IsVarietyOver K] :
    have : IsIntegral X := hX.toIsIntegral
    X.IsGeometricallyIntegralVarietyOver K ↔ Algebra.IsRegularExtension K X.functionField :=
  let _ := hX.toIsIntegral; (tfae_isGeometricallyIntegralVarietyOver K X).out 1 4

/-- Function fields of geometrically integral `K`-varieties are Weil regular extensions of `K`. -/
theorem IsGeometricallyIntegralVarietyOver.isRegularExtension_functionField
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [hX : X.IsGeometricallyIntegralVarietyOver K] :
    have : IsIntegral X := hX.toIsIntegral
    Algebra.IsRegularExtension K X.functionField :=
  let _ := hX.toIsIntegral; have := hX.toIsVarietyOver
  (isGeometricallyIntegralVarietyOver_iff_isRegularExtension K X).mp hX

/-- Over a perfect field `K`, a variety `X` over `K` is geometrically integral iff `K` is
integrally closed in `X.functionField`. -/
theorem isGeometricallyIntegralVarietyOver_iff_of_perfectField
    (K : Type u) [Field K] [PerfectField K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [hX : X.IsVarietyOver K] :
    have : IsIntegral X := hX.toIsIntegral
    X.IsGeometricallyIntegralVarietyOver K ↔ IsIntegrallyClosedIn K X.functionField :=
  let _ := hX.toIsIntegral
  (isGeometricallyIntegralVarietyOver_iff_isRegularExtension K X).trans
    (Algebra.isRegularExtension_iff_isIntegrallyClosedIn_of_perfectField K X.functionField)

/-- Over an algebraically closed field `K`, every variety over `K` is geometrically integral. -/
theorem IsVarietyOver.isGeometricallyIntegralVarietyOver_of_isAlgClosed
    (K : Type u) [Field K] [IsAlgClosed K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [hX : X.IsVarietyOver K] : X.IsGeometricallyIntegralVarietyOver K :=
  have := hX.toIsIntegral
  (isGeometricallyIntegralVarietyOver_iff_isRegularExtension K X).mpr inferInstance

/-- A smooth variety `X` over `K` is geometrically integral over `K` iff its structure morphism
`X ↘ Spec (.of K)` is geometrically connected. -/
theorem isGeometricallyIntegralVarietyOver_iff_geometricallyConnected
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [hX : X.IsSmoothVarietyOver K] :
    X.IsGeometricallyIntegralVarietyOver K ↔ GeometricallyConnected (X ↘ Spec (.of K)) := by
  have := hX.toSmooth
  rw [isGeometricallyIntegralVarietyOver_iff, and_iff_right hX.toIsVarietyOver]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- A `K`-rational point with integrally closed local stalk forces `K` to be integrally closed in
`X.functionField`. -/
theorem isIntegrallyClosedIn_functionField_of_section_isIntegrallyClosed
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    {σ : Spec (.of K) ⟶ X} (hσ : σ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    [hIC : IsIntegrallyClosed (X.presheaf.stalk (σ (IsLocalRing.closedPoint K)))] :
    IsIntegrallyClosedIn K X.functionField := by
  set x₀ : X := σ (IsLocalRing.closedPoint K)
  let ev : X.presheaf.stalk x₀ →+* K := (stalkClosedPointTo σ).hom
  have hev_alg : ∀ c : K, ev (algebraMap K (X.presheaf.stalk x₀) c) = c := fun c ↦ by
    have h3 : Spec.map (CommRingCat.ofHom (algebraMap K (X.presheaf.stalk x₀)) ≫
        stalkClosedPointTo σ) = Spec.map (𝟙 (CommRingCat.of K)) := by
      rw [Spec.map_comp, ← X.fromSpecStalk_comp_over K x₀, ← Category.assoc,
        Spec_stalkClosedPointTo_fromSpecStalk, hσ, Spec.map_id]
    exact congr($(Spec.map_injective h3) c)
  rw [isIntegrallyClosedIn_iff]
  refine ⟨(algebraMap K X.functionField).injective, fun {α} hα ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (isIntegrallyClosed_iff X.functionField).mp hIC hα.tower_top
  set c : K := ev s; refine ⟨c, ?_⟩; by_contra hne
  have hs_ne : s - algebraMap K (X.presheaf.stalk x₀) c ≠ 0 := fun h0 ↦ hne <| by
    rw [IsScalarTower.algebraMap_apply K (X.presheaf.stalk x₀) X.functionField, sub_eq_zero.mp h0]
  have hmem : s - algebraMap K (X.presheaf.stalk x₀) c ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x₀) :=
    (IsLocalRing.mem_maximalIdeal _).mpr <| mem_nonunits_iff.mpr fun hu ↦
      (hu.map ev).ne_zero (by rw [map_sub, hev_alg c, sub_self])
  have hint : _root_.IsIntegral K (algebraMap (X.presheaf.stalk x₀) X.functionField
      (s - algebraMap K (X.presheaf.stalk x₀) c)) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply K (X.presheaf.stalk x₀) X.functionField]
    exact hα.sub (isIntegral_algebraMap (x := c))
  obtain ⟨t, ht⟩ := (isIntegrallyClosed_iff X.functionField).mp hIC
    hint.isAlgebraic.inv.isIntegral.tower_top
  refine (IsLocalRing.mem_maximalIdeal _).mp hmem (.of_mul_eq_one t <|
    IsFractionRing.injective (X.presheaf.stalk x₀) X.functionField ?_)
  rw [map_mul, map_one, ht]
  exact mul_inv_cancel₀ fun h0 ↦
    hs_ne (IsFractionRing.injective _ X.functionField (h0.trans (map_zero _).symm))

/-- Every smooth `K`-variety admitting a `K`-rational point is geometrically integral over `K`. -/
theorem IsSmoothVarietyOver.isGeometricallyIntegralVarietyOver_of_section
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [hX : X.IsSmoothVarietyOver K]
    {σ : Spec (.of K) ⟶ X} (hσ : σ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    X.IsGeometricallyIntegralVarietyOver K := by
  have := hX.toIsVarietyOver; have := hX.toIsIntegral; have := hX.toSmooth
  have := IsSmoothVarietyOver.isRegularLocalRing_stalk K (σ (IsLocalRing.closedPoint K))
  have hGR : Algebra.IsGeometricallyReduced K X.functionField := by
    obtain ⟨U, _, _, _, _, _, hw⟩ :=
      TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := K) (X := X)
    have hSm : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U)))) := by
      rw [← hw]; infer_instance
    have : Algebra.Smooth K Γ(X, U) := by
      rwa [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
        RingHom.smooth_algebraMap] at hSm
    have hGRU : Algebra.IsGeometricallyReduced K Γ(X, U) := inferInstance
    rw [Algebra.isGeometricallyReduced_field_iff] at hGRU ⊢
    have : _root_.IsReduced (Γ(X, U) ⊗[K] AlgebraicClosure K) :=
      isReduced_of_injective (Algebra.TensorProduct.comm K Γ(X, U) (AlgebraicClosure K))
        (Algebra.TensorProduct.comm K Γ(X, U) (AlgebraicClosure K)).injective
    have : _root_.IsReduced (X.functionField ⊗[K] AlgebraicClosure K) :=
      TauCeti.isReduced_tensorProduct_of_isLocalization (k := K) (nonZeroDivisors Γ(X, U))
        X.functionField (AlgebraicClosure K)
    exact isReduced_of_injective
      (Algebra.TensorProduct.comm K (AlgebraicClosure K) X.functionField)
      (Algebra.TensorProduct.comm K (AlgebraicClosure K) X.functionField).injective
  exact (isGeometricallyIntegralVarietyOver_iff_isRegularExtension K X).mpr <|
    (Algebra.isRegularExtension_iff_isGeometricallyReduced_and_isIntegrallyClosedIn
      K X.functionField).mpr
      ⟨hGR, isIntegrallyClosedIn_functionField_of_section_isIntegrallyClosed K hσ⟩

/-- On any proper geometrically integral `K`-variety `X`, `Modules.baseRingToGlobalSections K X` is
bijective, even without a `K`-rational point. -/
theorem bijective_baseRingToGlobalSections_of_isProperVarietyOver
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [X.IsGeometricallyIntegralVarietyOver K] :
    Function.Bijective (Modules.baseRingToGlobalSections K X) :=
  X.baseRingToGlobalSections_bijective_of_geometricallyIntegral K

/-- On any proper geometrically integral `K`-variety `X`, `(X ↘ Spec (.of K)).appTop` is an iso. -/
instance isIso_appTop_of_isProperVarietyOver_of_isGeometricallyIntegralVarietyOver
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [X.IsGeometricallyIntegralVarietyOver K] :
    IsIso (X ↘ Spec (.of K)).appTop :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (X.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected K)

/-- The affine line `Spec (.of (Polynomial K))` is a geometrically integral variety over `K`. -/
instance instIsGeometricallyIntegralVarietyOverSpecPolynomial (K : Type u) [Field K] :
    (Spec (.of (Polynomial K))).IsGeometricallyIntegralVarietyOver K := by
  refine IsSmoothVarietyOver.isGeometricallyIntegralVarietyOver_of_section K
    (σ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))) ?_
  rw [specOverSpec_over, ← Spec.map_comp, ← Spec.map_id]; congr 1; ext c; simp
end WeilRegularity

/-! ### Scalar extension, fiber products, and dimension formulas -/

section ScalarExtendPermanence
variable (K L : Type u) [Field K] [Field L] [Algebra K L] (X : Scheme.{u}) [X.Over (Spec (.of K))]

/-- Scalar extension of a geometrically integral `K`-variety along `L / K` remains so over `L`. -/
instance instIsGeometricallyIntegralVarietyOverScalarExtend
    [hX : X.IsGeometricallyIntegralVarietyOver K] :
    (X.scalarExtend K L).IsGeometricallyIntegralVarietyOver L := by
  have := hX.toIsSeparated; have := hX.toLocallyOfFiniteType
  have := hX.toQuasiCompact; have := hX.toGeometricallyIntegral
  have hpb := isPullback_scalarExtend K L X
  have hInt : IsIntegral (X.scalarExtend K L) := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := X ↘ Spec (.of K))) L _
  have : IsSeparated (X.scalarExtend K L ↘ Spec (.of L)) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : LocallyOfFiniteType (X.scalarExtend K L ↘ Spec (.of L)) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : QuasiCompact (X.scalarExtend K L ↘ Spec (.of L)) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : GeometricallyIntegral (X.scalarExtend K L ↘ Spec (.of L)) :=
    MorphismProperty.of_isPullback hpb inferInstance
  have : (X.scalarExtend K L).IsVarietyOver L := ⟨hInt⟩
  exact ⟨⟩

/-- Scalar extension of a geometrically integral `K`-variety along `L / K` preserves
`varietyDim`. -/
@[simp] theorem varietyDim_scalarExtend [hX : X.IsGeometricallyIntegralVarietyOver K] :
    have : IsIntegral X := hX.toIsIntegral
    have : IsIntegral (X.scalarExtend K L) :=
      (instIsGeometricallyIntegralVarietyOverScalarExtend K L X).toIsIntegral
    (X.scalarExtend K L).varietyDim L = X.varietyDim K := by
  let _ := hX.toIsIntegral
  let _ := (instIsGeometricallyIntegralVarietyOverScalarExtend K L X).toIsIntegral
  have := hX.toLocallyOfFiniteType
  have := (instIsGeometricallyIntegralVarietyOverScalarExtend K L X).toLocallyOfFiniteType
  have hdim : topologicalKrullDim (X.scalarExtend K L) = topologicalKrullDim X :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field (X ↘ Spec (.of K))
  rw [topologicalKrullDim_eq_varietyDim L, topologicalKrullDim_eq_varietyDim K] at hdim
  exact_mod_cast hdim

/-- Scalar extension of an affine geometrically integral variety over `K` is affine over `L`. -/
instance instIsAffineVarietyOverScalarExtend [hX : X.IsAffineVarietyOver K]
    [X.IsGeometricallyIntegralVarietyOver K] : (X.scalarExtend K L).IsAffineVarietyOver L :=
  have := hX.toIsAffine; ⟨isAffine_of_isAffineHom (X.scalarExtendFst K L)⟩

/-- Scalar extension of a quasi-affine geometrically integral variety over `K` is quasi-affine. -/
instance instIsQuasiAffineVarietyOverScalarExtend [hX : X.IsQuasiAffineVarietyOver K]
    [X.IsGeometricallyIntegralVarietyOver K] : (X.scalarExtend K L).IsQuasiAffineVarietyOver L :=
  have := hX.toIsQuasiAffine; ⟨IsQuasiAffine.of_isAffineHom (X.scalarExtendFst K L)⟩

/-- Scalar extension of a proper geometrically integral variety over `K` is proper over `L`. -/
instance instIsProperVarietyOverScalarExtend [hX : X.IsProperVarietyOver K]
    [X.IsGeometricallyIntegralVarietyOver K] : (X.scalarExtend K L).IsProperVarietyOver L :=
  have := hX.toIsProper
  have : IsProper (X.scalarExtend K L ↘ Spec (.of L)) :=
    MorphismProperty.of_isPullback (isPullback_scalarExtend K L X) inferInstance
  ⟨⟩

/-- Scalar extension of a smooth geometrically integral variety over `K` is smooth over `L`. -/
instance instIsSmoothVarietyOverScalarExtend [hX : X.IsSmoothVarietyOver K]
    [X.IsGeometricallyIntegralVarietyOver K] : (X.scalarExtend K L).IsSmoothVarietyOver L :=
  have := hX.toSmooth
  have : Smooth (X.scalarExtend K L ↘ Spec (.of L)) :=
    MorphismProperty.of_isPullback (isPullback_scalarExtend K L X) inferInstance
  ⟨⟩

/-- Scalar extension of a smooth proper geometrically integral variety over `K` is smooth proper. -/
instance instIsSmoothProperVarietyOverScalarExtend [X.IsSmoothProperVarietyOver K]
    [X.IsGeometricallyIntegralVarietyOver K] : (X.scalarExtend K L).IsSmoothProperVarietyOver L :=
  ⟨⟩
end ScalarExtendPermanence

section ProdOverFieldPermanence
variable (K : Type u) [Field K] (X Y : Scheme.{u}) [Scheme.Over X (Spec (.of K))]
  [Scheme.Over Y (Spec (.of K))]

private lemma finiteType_sections_of_spec_over {W : Scheme.{u}} [W.Over (Spec (.of K))]
    [LocallyOfFiniteType (W ↘ Spec (.of K))] {U : W.Opens} {hU : IsAffineOpen U}
    [Algebra K Γ(W, U)] (hw : hU.fromSpec ≫ (W ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(W, U)))) : Algebra.FiniteType K Γ(W, U) := by
  have hm : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K Γ(W, U)))) := by
    rw [← hw]; infer_instance
  rwa [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
    RingHom.finiteType_algebraMap] at hm

/-- The fiber product `X ×_K Y` of a geometrically integral `K`-variety `X` and `K`-variety `Y` is a
`K`-variety. -/
instance instIsVarietyOverProdOverFieldLeft [hX : X.IsGeometricallyIntegralVarietyOver K]
    [hY : Y.IsVarietyOver K] : (X.prodOverField K Y).IsVarietyOver K := by
  have := hY.toIsIntegral; have := hX.toGeometricallyIntegral
  have := hX.toIsSeparated; have := hY.toIsSeparated
  have := hX.toLocallyOfFiniteType; have := hY.toLocallyOfFiniteType
  have := hX.toQuasiCompact; have := hY.toQuasiCompact
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have hInt : IsIntegral (X.prodOverField K Y) := by rw [prodOverField_def]; infer_instance
  set p₁ := pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  have : IsSeparated (X.prodOverField K Y ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @IsSeparated p₁ (X ↘ Spec (.of K)) inferInstance inferInstance
  have : LocallyOfFiniteType (X.prodOverField K Y ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType p₁ (X ↘ Spec (.of K)) inferInstance inferInstance
  have : QuasiCompact (X.prodOverField K Y ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @QuasiCompact p₁ (X ↘ Spec (.of K)) inferInstance inferInstance
  exact ⟨hInt⟩

/-- Symmetric version: `X.prodOverField K Y` is a `K`-variety when `Y` is geometrically integral. -/
theorem IsVarietyOver.prodOverField_of_right [X.IsVarietyOver K]
    [Y.IsGeometricallyIntegralVarietyOver K] : (X.prodOverField K Y).IsVarietyOver K :=
  (isVarietyOver_iff_of_iso K (X.prodOverFieldSymmIso K Y)).mpr inferInstance

/-- Additivity of algebraic dimension on fiber products `X ×_K Y` when `X` is geometrically
integral over `K`. -/
@[simp] theorem varietyDim_prodOverField [hX : X.IsGeometricallyIntegralVarietyOver K]
    [hY : Y.IsVarietyOver K] :
    have : IsIntegral X := hX.toIsIntegral
    have : IsIntegral Y := hY.toIsIntegral
    have : IsIntegral (X.prodOverField K Y) :=
      (instIsVarietyOverProdOverFieldLeft K X Y).toIsIntegral
    (X.prodOverField K Y).varietyDim K = X.varietyDim K + Y.varietyDim K := by
  let _ := hX.toIsIntegral; let _ := hY.toIsIntegral
  let _ := (instIsVarietyOverProdOverFieldLeft K X Y).toIsIntegral
  have := hX.toLocallyOfFiniteType; have := hY.toLocallyOfFiniteType
  have := (instIsVarietyOverProdOverFieldLeft K X Y).toLocallyOfFiniteType
  obtain ⟨U, hU, _, _, _, _, hwU⟩ :=
    TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := K) (X := X)
  obtain ⟨V, hV, _, _, _, _, hwV⟩ :=
    TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := K) (X := Y)
  have := finiteType_sections_of_spec_over K hwU; have := finiteType_sections_of_spec_over K hwV
  let j_pb : pullback (hU.fromSpec ≫ (X ↘ Spec (.of K))) (hV.fromSpec ≫ (Y ↘ Spec (.of K))) ⟶
      X.prodOverField K Y :=
    pullback.map _ _ _ _ hU.fromSpec hV.fromSpec (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  have : IsOpenImmersion j_pb := pullback_map_isOpenImmersion ..
  let j : Spec (.of (Γ(X, U) ⊗[K] Γ(Y, V))) ⟶ X.prodOverField K Y :=
    (pullbackSpecIso K Γ(X, U) Γ(Y, V)).inv ≫ (pullback.congrHom hwU.symm hwV.symm).hom ≫ j_pb
  have : IsOpenImmersion j := inferInstance
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K Γ(X, U) Γ(Y, V)
    (algebraMap K Γ(X, U)).injective (algebraMap K Γ(Y, V)).injective
  have hdimP : topologicalKrullDim (X.prodOverField K Y) = ringKrullDim (Γ(X, U) ⊗[K] Γ(Y, V)) := by
    rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      (X.prodOverField K Y ↘ Spec (.of K)) j.isOpenEmbedding]
    exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Γ(X, U) ⊗[K] Γ(Y, V))
  have := Algebra.FiniteType.isNoetherianRing K Γ(X, U)
  rw [TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType Γ(X, U) Γ(Y, V),
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K Γ(X, U) X.functionField,
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K Γ(Y, V) Y.functionField,
    topologicalKrullDim_eq_varietyDim K, ← varietyDim_def K X, ← varietyDim_def K Y] at hdimP
  change (X.prodOverField K Y).varietyDim K = X.varietyDim K + Y.varietyDim K
  rw [← Nat.cast_add] at hdimP; exact_mod_cast hdimP

/-- Fiber products of geometrically integral `K`-varieties are geometrically integral over `K`. -/
instance instIsGeometricallyIntegralVarietyOverProdOverField
    [hX : IsGeometricallyIntegralVarietyOver (X := X) K]
    [hY : IsGeometricallyIntegralVarietyOver (X := Y) K] :
    (X.prodOverField K Y).IsGeometricallyIntegralVarietyOver K := by
  have := hY.toIsVarietyOver; have := hX.toGeometricallyIntegral; have := hY.toGeometricallyIntegral
  have := TauCeti.AlgebraicGeometry.isClosedUnderIsomorphisms_isIntegral
  have : GeometricallyIntegral (X.prodOverField K Y ↘ Spec (.of K)) := by
    rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro L _ _; set s := Spec.map (CommRingCat.ofHom (algebraMap K L))
    have := hX.toLocallyOfFiniteType
    have := pullback_of_geometrically
      (GeometricallyIntegral.geometrically_isIntegral (f := X ↘ Spec (.of K))) L s
    have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (X ↘ Spec (.of K)) s)
    have hpbXY := IsPullback.of_hasPullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
    have : GeometricallyIntegral (pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) :=
      MorphismProperty.of_isPullback hpbXY.flip inferInstance
    have : Flat (pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) := inferInstance
    have : UniversallyOpen (pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) := inferInstance
    exact ObjectProperty.prop_of_iso IsIntegral
      (pullbackRightPullbackFstIso (X ↘ Spec (.of K)) s
        (pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))) inferInstance
  exact ⟨⟩

/-- Fiber product of affine varieties (with `X` geometrically integral) over `K` is affine. -/
instance instIsAffineVarietyOverProdOverField [hX : IsAffineVarietyOver (X := X) K]
    [IsGeometricallyIntegralVarietyOver (X := X) K] [hY : IsAffineVarietyOver (X := Y) K] :
    (X.prodOverField K Y).IsAffineVarietyOver K :=
  have := hY.toIsVarietyOver; have := hX.toIsAffine; have := hY.toIsAffine
  ⟨by rw [prodOverField_def]; infer_instance⟩

/-- Fiber products of quasi-affine `K`-varieties (with `X` geometrically integral) remain so. -/
instance instIsQuasiAffineVarietyOverProdOverField [hX : IsQuasiAffineVarietyOver (X := X) K]
    [IsGeometricallyIntegralVarietyOver (X := X) K] [hY : IsQuasiAffineVarietyOver (X := Y) K] :
    (X.prodOverField K Y).IsQuasiAffineVarietyOver K := by
  have := hY.toIsVarietyOver; have := hX.toIsQuasiAffine; have := hY.toIsQuasiAffine
  have hOverSpecΓ : ∀ (W : Scheme.{u}) [W.Over (Spec (.of K))],
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Modules.baseRingToGlobalSections K W)) =
        (W ↘ Spec (.of K)) := fun W _ ↦ by
    have hring : CommRingCat.ofHom (Modules.baseRingToGlobalSections K W) =
        (ΓSpecIso (.of K)).inv ≫ (W ↘ Spec (.of K)).appTop := by
      ext c; exact Modules.baseRingToGlobalSections_apply K W c
    rw [hring, Spec.map_comp, ← Category.assoc, ← toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom,
      Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  let j : X.prodOverField K Y ⟶
      pullback (Spec.map (CommRingCat.ofHom (Modules.baseRingToGlobalSections K X)))
        (Spec.map (CommRingCat.ofHom (Modules.baseRingToGlobalSections K Y))) :=
    pullback.map _ _ _ _ X.toSpecΓ Y.toSpecΓ (𝟙 _)
      (by rw [Category.comp_id, hOverSpecΓ X]) (by rw [Category.comp_id, hOverSpecΓ Y])
  have : IsOpenImmersion j := pullback_map_isOpenImmersion ..
  have := (IsVarietyOver.isNoetherian K (X := X.prodOverField K Y)).toCompactSpace
  exact ⟨IsQuasiAffine.of_isImmersion j⟩

/-- Fiber product of proper varieties (with `X` geometrically integral) over `K` is proper. -/
instance instIsProperVarietyOverProdOverField [hX : IsProperVarietyOver (X := X) K]
    [IsGeometricallyIntegralVarietyOver (X := X) K] [hY : IsProperVarietyOver (X := Y) K] :
    (X.prodOverField K Y).IsProperVarietyOver K :=
  have := hY.toIsVarietyOver; have := hX.toIsProper; have := hY.toIsProper
  have : IsProper (X.prodOverField K Y ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @IsProper (pullback.fst _ _) (X ↘ Spec (.of K))
      inferInstance inferInstance
  ⟨⟩

/-- Fiber product of smooth varieties (with `X` geometrically integral) over `K` is smooth. -/
instance instIsSmoothVarietyOverProdOverField [hX : IsSmoothVarietyOver (X := X) K]
    [IsGeometricallyIntegralVarietyOver (X := X) K] [hY : IsSmoothVarietyOver (X := Y) K] :
    (X.prodOverField K Y).IsSmoothVarietyOver K :=
  have := hY.toIsVarietyOver; have := hX.toSmooth; have := hY.toSmooth
  have : Smooth (X.prodOverField K Y ↘ Spec (.of K)) :=
    MorphismProperty.comp_mem @Smooth (pullback.fst _ _) (X ↘ Spec (.of K))
      inferInstance inferInstance
  ⟨⟩

/-- Fiber products of smooth proper `K`-varieties (with `X` geometrically integral) remain so. -/
instance instIsSmoothProperVarietyOverProdOverField [IsSmoothProperVarietyOver (X := X) K]
    [IsGeometricallyIntegralVarietyOver (X := X) K] [IsSmoothProperVarietyOver (X := Y) K] :
    (X.prodOverField K Y).IsSmoothProperVarietyOver K := ⟨⟩
end ProdOverFieldPermanence

/-! ### Obstruction witnesses -/

section ObstructionWitnesses

/-- Quadratic Gaussian rational extension `ℚ[T]/(T^2 + 1)` (separable constant-field witness). -/
noncomputable abbrev gaussianRatExt : Type := AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])

/-- Irreducibility fact for `X ^ 2 + 1` over `ℚ`, equipping `gaussianRatExt` with `Field`. -/
instance instFactIrreducibleGaussianRatPoly :
    Fact (Irreducible (Polynomial.X ^ 2 + 1 : ℚ[X])) := ⟨Polynomial.irreducible_X_sq_add_one ℚ⟩

/-- `Spec (.of gaussianRatExt)` is an affine variety over `ℚ`. -/
theorem isAffineVarietyOver_spec_gaussianRatExt :
    (Spec (.of gaussianRatExt)).IsAffineVarietyOver ℚ := inferInstance

/-- `Spec (.of gaussianRatExt)` is a smooth proper variety over `ℚ`. -/
instance instIsSmoothProperVarietyOverSpecGaussianRatExt :
    (Spec (.of gaussianRatExt)).IsSmoothProperVarietyOver ℚ := by
  have := isAffineVarietyOver_spec_gaussianRatExt.toIsVarietyOver
  have : Smooth (Spec (.of gaussianRatExt) ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    have := Algebra.FormallyEtale.of_isSeparable ℚ gaussianRatExt
    have : Algebra.Etale ℚ gaussianRatExt :=
      ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    infer_instance
  have : (Spec (.of gaussianRatExt)).IsSmoothVarietyOver ℚ := ⟨⟩
  have : IsProper (Spec (.of gaussianRatExt) ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over, IsProper.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  exact ⟨⟩

/-- The `ℚ`-variety `Spec (.of gaussianRatExt)` has algebraic dimension `0`. -/
@[simp] theorem varietyDim_spec_gaussianRatExt : (Spec (.of gaussianRatExt)).varietyDim ℚ = 0 :=
  (varietyDim_eq_zero_iff_subsingleton ℚ).mpr inferInstance

/-- `Spec (.of gaussianRatExt)` is geometrically reduced over `ℚ` (being smooth over `ℚ`). -/
theorem geometricallyReduced_spec_gaussianRatExt :
    GeometricallyReduced (Spec (.of gaussianRatExt) ↘ Spec (.of ℚ)) :=
  have := instIsSmoothProperVarietyOverSpecGaussianRatExt.toSmooth; inferInstance

/-- **Separable constant-field obstruction**: `Spec (.of gaussianRatExt)` is a `0`-dimensional
smooth proper affine geometrically reduced `ℚ`-variety not geometrically integral over `ℚ`. -/
theorem not_isGeometricallyIntegralVarietyOver_spec_gaussianRatExt :
    ¬ (Spec (.of gaussianRatExt)).IsGeometricallyIntegralVarietyOver ℚ := by
  intro _
  let e := Hom.functionFieldAlgEquivOfIsOpenImmersion
    (k := ℚ) (R := gaussianRatExt) (Y := Spec (.of gaussianRatExt)) (𝟙 _)
    (by simp [specOverSpec_over]) gaussianRatExt
  have := IsGeometricallyIntegralVarietyOver.isRegularExtension_functionField ℚ
    (Spec (.of gaussianRatExt))
  obtain ⟨q, hq⟩ := e.isRegularExtension.isIntegrallyClosedIn
    |>.algebraMap_eq_of_integral (Algebra.IsIntegral.isIntegral (AdjoinRoot.root _))
  have hsq : AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X]) ^ 2 + 1 = 0 := by
    have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : ℚ[X])
    rwa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at h0
  rw [← hq, ← map_pow, ← map_one (algebraMap ℚ gaussianRatExt), ← map_add] at hsq
  have hq2 : q ^ 2 + 1 = 0 := (algebraMap ℚ gaussianRatExt).injective (hsq.trans (map_zero _).symm)
  nlinarith [sq_nonneg q]

/-- `Spec (.of gaussianRatExt)` is not geometrically irreducible over `ℚ`. -/
theorem not_geometricallyIrreducible_spec_gaussianRatExt :
    ¬ GeometricallyIrreducible (Spec (.of gaussianRatExt) ↘ Spec (.of ℚ)) := fun _ ↦
  have := geometricallyReduced_spec_gaussianRatExt
  have := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible
    (Spec (.of gaussianRatExt) ↘ Spec (.of ℚ))
  have := isAffineVarietyOver_spec_gaussianRatExt.toIsVarietyOver
  not_isGeometricallyIntegralVarietyOver_spec_gaussianRatExt ⟨⟩

/-- **`[Nontrivial]` non-geometrically-integral variety witness**: the affine line
`Spec (.of (Polynomial gaussianRatExt))` over `ℚ[T]/(T^2 + 1)` is a `[Nontrivial]` affine variety
over `ℚ` that is not geometrically integral over `ℚ`. -/
theorem not_isGeometricallyIntegralVarietyOver_spec_polynomial_gaussianRatExt :
    Nontrivial (Spec (.of (Polynomial gaussianRatExt))) ∧
      (Spec (.of (Polynomial gaussianRatExt))).IsAffineVarietyOver ℚ ∧
      ¬ (Spec (.of (Polynomial gaussianRatExt))).IsGeometricallyIntegralVarietyOver ℚ := by
  have hft : Algebra.FiniteType ℚ (Polynomial gaussianRatExt) :=
    Algebra.FiniteType.trans (R := ℚ) (S := gaussianRatExt) (A := Polynomial gaussianRatExt)
      inferInstance inferInstance
  refine ⟨instNontrivialSpecPolynomial gaussianRatExt,
    (isAffineVarietyOver_spec_iff ℚ (Polynomial gaussianRatExt)).mpr ⟨inferInstance, hft⟩, ?_⟩
  intro _
  have hTower : @IsScalarTower ℚ (Polynomial gaussianRatExt)
      (FractionRing (Polynomial gaussianRatExt)) _ _ DivisionRing.toRatAlgebra.toSMul :=
    @IsScalarTower.of_algebraMap_eq' ℚ (Polynomial gaussianRatExt)
      (FractionRing (Polynomial gaussianRatExt)) _ _ _ _ _ DivisionRing.toRatAlgebra
      (by ext q; simp)
  let e := @Hom.functionFieldAlgEquivOfIsOpenImmersion ℚ
    (Polynomial gaussianRatExt) _ _ _ (Spec (.of (Polynomial gaussianRatExt))) _ _
    (𝟙 _) _ (by simp [specOverSpec_over]) (FractionRing (Polynomial gaussianRatExt))
    _ _ DivisionRing.toRatAlgebra _ hTower _
  have hreg := IsGeometricallyIntegralVarietyOver.isRegularExtension_functionField ℚ
    (Spec (.of (Polynomial gaussianRatExt)))
  let e_ring : (Spec (.of (Polynomial gaussianRatExt))).functionField ≃+*
      FractionRing (Polynomial gaussianRatExt) :=
    @AlgEquiv.toRingEquiv ℚ _ (FractionRing (Polynomial gaussianRatExt)) _ _ _ _ _
      DivisionRing.toRatAlgebra.toSMul e
  let f : gaussianRatExt →ₐ[ℚ] (Spec (.of (Polynomial gaussianRatExt))).functionField :=
    { toRingHom := e_ring.symm.toRingHom.comp
        ((algebraMap (Polynomial gaussianRatExt) (FractionRing (Polynomial gaussianRatExt))).comp
          (algebraMap gaussianRatExt (Polynomial gaussianRatExt)))
      commutes' := fun q ↦ by simp [Rat.cast_def] }
  have hα : _root_.IsIntegral ℚ (f (AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X]))) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ)
      (AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X]))).map f
  obtain ⟨q, hq⟩ := hreg.isIntegrallyClosedIn.algebraMap_eq_of_integral hα
  have h0 : AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X]) ^ 2 + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : ℚ[X])
    rwa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at h
  have hsq : algebraMap ℚ (Spec (.of (Polynomial gaussianRatExt))).functionField (q ^ 2 + 1) =
      0 := by
    rw [map_add, map_pow, map_one, hq, ← map_pow, ← map_one f, ← map_add, h0, map_zero]
  have hq2 : q ^ 2 + 1 = 0 :=
    (algebraMap ℚ (Spec (.of (Polynomial gaussianRatExt))).functionField).injective
      (hsq.trans (map_zero _).symm)
  nlinarith [sq_nonneg q]

/-- The purely inseparable degree-`p` extension `𝔽_p(t)[U]/(U^p - t)` over `RatFunc (ZMod p)`. -/
noncomputable abbrev insepExt (p : ℕ) [Fact p.Prime] : Type :=
  AdjoinRoot (Polynomial.X ^ p - Polynomial.C (RatFunc.X : RatFunc (ZMod p)))

/-- Irreducibility fact for `X ^ p - C RatFunc.X` over `RatFunc (ZMod p)`. -/
instance instFactIrreducibleInsepExtPoly (p : ℕ) [hp : Fact p.Prime] :
    Fact (Irreducible (Polynomial.X ^ p - Polynomial.C (RatFunc.X : RatFunc (ZMod p)))) :=
  ⟨irreducible_X_pow_sub_C_of_prime hp.out (TauCeti.ratFunc_pow_ne_X hp.out.one_lt)⟩

/-- `insepExt p` is a finite module over `RatFunc (ZMod p)`. -/
instance instModuleFiniteInsepExt (p : ℕ) [hp : Fact p.Prime] :
    Module.Finite (RatFunc (ZMod p)) (insepExt p) :=
  (Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero).finite_adjoinRoot

private lemma root_insepExt_pow (p : ℕ) [Fact p.Prime] :
    AdjoinRoot.root (Polynomial.X ^ p - Polynomial.C (RatFunc.X : RatFunc (ZMod p))) ^ p =
      algebraMap (RatFunc (ZMod p)) (insepExt p) RatFunc.X := by
  have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ p - Polynomial.C (RatFunc.X : RatFunc (ZMod p)))
  rwa [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, sub_eq_zero] at h0

/-- `insepExt p` is a purely inseparable field extension of `RatFunc (ZMod p)`. -/
instance instIsPurelyInseparableInsepExt (p : ℕ) [hp : Fact p.Prime] :
    IsPurelyInseparable (RatFunc (ZMod p)) (insepExt p) := by
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (insepExt p)).injective p
  have : ExpChar (RatFunc (ZMod p)) p := .prime hp.out
  rw [isPurelyInseparable_iff_pow_mem (RatFunc (ZMod p)) p]
  intro x; obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x; refine ⟨1, ?_⟩; rw [pow_one]
  induction q using Polynomial.induction_on' with
  | add g₁ g₂ hg₁ hg₂ => rw [map_add, add_pow_char]; exact Subring.add_mem _ hg₁ hg₂
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X,
      mul_pow, ← map_pow, ← pow_mul, mul_comm n p, pow_mul, root_insepExt_pow p, ← map_pow]
    exact ⟨c ^ p * RatFunc.X ^ n, map_mul (algebraMap (RatFunc (ZMod p)) (insepExt p)) _ _⟩

/-- `Spec (.of (insepExt p))` is an affine variety over `RatFunc (ZMod p)`. -/
theorem isAffineVarietyOver_spec_insepExt (p : ℕ) [Fact p.Prime] :
    (Spec (.of (insepExt p))).IsAffineVarietyOver (RatFunc (ZMod p)) :=
  have : Algebra.FiniteType (RatFunc (ZMod p)) (insepExt p) := Module.Finite.finiteType _
  inferInstance

/-- `Spec (.of (insepExt p))` is a proper variety over `RatFunc (ZMod p)`. -/
instance instIsProperVarietyOverSpecInsepExt (p : ℕ) [Fact p.Prime] :
    (Spec (.of (insepExt p))).IsProperVarietyOver (RatFunc (ZMod p)) := by
  have := (isAffineVarietyOver_spec_insepExt p).toIsVarietyOver
  have : IsProper (Spec (.of (insepExt p)) ↘ Spec (.of (RatFunc (ZMod p)))) := by
    rw [specOverSpec_over, IsProper.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  exact ⟨⟩

/-- The `RatFunc (ZMod p)`-variety `Spec (.of (insepExt p))` has algebraic dimension `0`. -/
@[simp] theorem varietyDim_spec_insepExt (p : ℕ) [Fact p.Prime] :
    (Spec (.of (insepExt p))).varietyDim (RatFunc (ZMod p)) = 0 :=
  have := (instIsProperVarietyOverSpecInsepExt p).toLocallyOfFiniteType
  (varietyDim_eq_zero_iff_subsingleton (RatFunc (ZMod p))).mpr inferInstance

/-- `Spec (.of (insepExt p))` is geometrically irreducible over `RatFunc (ZMod p)`. -/
theorem geometricallyIrreducible_spec_insepExt (p : ℕ) [Fact p.Prime] :
    GeometricallyIrreducible (Spec (.of (insepExt p)) ↘ Spec (.of (RatFunc (ZMod p)))) := by
  rw [specOverSpec_over]; infer_instance

/-- **Purely inseparable obstruction**: `Spec (.of (insepExt p))` is a `0`-dimensional proper affine
geometrically irreducible `RatFunc (ZMod p)`-variety that is not geometrically reduced. -/
theorem not_geometricallyReduced_spec_insepExt (p : ℕ) [hp : Fact p.Prime] :
    ¬ GeometricallyReduced (Spec (.of (insepExt p)) ↘ Spec (.of (RatFunc (ZMod p)))) := by
  intro hGR; rw [specOverSpec_over] at hGR
  have := pullback_of_geometrically hGR.geometrically_isReduced (insepExt p)
    (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc (ZMod p)) (insepExt p))))
  have := (affine_isReduced_iff (.of (insepExt p ⊗[RatFunc (ZMod p)] insepExt p))).mp <|
    isReduced_of_isOpenImmersion (pullbackSpecIso (RatFunc (ZMod p)) (insepExt p) (insepExt p)).inv
  obtain ⟨b, hb⟩ :=
    TauCeti.IsPurelyInseparable.surjective_algebraMap_of_isReduced_tensorProduct
      (RatFunc (ZMod p)) (insepExt p)
      (AdjoinRoot.root (Polynomial.X ^ p - Polynomial.C (RatFunc.X : RatFunc (ZMod p))))
  have hroot := root_insepExt_pow p
  rw [← hb, ← map_pow] at hroot
  exact TauCeti.ratFunc_pow_ne_X hp.out.one_lt b
    ((algebraMap (RatFunc (ZMod p)) (insepExt p)).injective hroot)

/-- `Spec (.of (insepExt p))` is not a geometrically integral variety over `RatFunc (ZMod p)`. -/
theorem not_isGeometricallyIntegralVarietyOver_spec_insepExt (p : ℕ) [Fact p.Prime] :
    ¬ (Spec (.of (insepExt p))).IsGeometricallyIntegralVarietyOver (RatFunc (ZMod p)) := fun hGI ↦
  have := hGI.toGeometricallyIntegral; not_geometricallyReduced_spec_insepExt p inferInstance

/-- `Spec (.of (insepExt p))` is not a smooth variety over `RatFunc (ZMod p)`. -/
theorem not_isSmoothVarietyOver_spec_insepExt (p : ℕ) [Fact p.Prime] :
    ¬ (Spec (.of (insepExt p))).IsSmoothVarietyOver (RatFunc (ZMod p)) := fun hSm ↦
  have := hSm.toSmooth; not_geometricallyReduced_spec_insepExt p inferInstance
end ObstructionWitnesses

end AlgebraicGeometry.Scheme

end
