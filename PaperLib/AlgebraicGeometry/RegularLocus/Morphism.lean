module

public import PaperLib.AlgebraicGeometry.RegularLocus.Basic

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Over
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.StalkDifferentials
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent

/-!
# Functoriality, descent, and ascent of the regular locus along morphisms

This module establishes the behaviour of `AlgebraicGeometry.Scheme.regularLocus` along open
immersions, isomorphisms, open covers, flat morphisms, étale morphisms, and smooth morphisms, with
no Noetherian hypotheses on the schemes involved.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.preimage_regularLocus_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.Hom.image_regularLocus_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.regularLocus_opens`,
  `AlgebraicGeometry.Scheme.Hom.preimage_regularLocus_of_isIso`, and
  `AlgebraicGeometry.Scheme.Iso.image_regularLocus`: behaviour of the regular locus under open
  immersions, open subschemes, and scheme isomorphisms.
* `AlgebraicGeometry.Scheme.mem_regularLocus_iff_openCover` and
  `AlgebraicGeometry.Scheme.regularLocus_eq_iUnion_image_openCover`: stalkwise and union
  characterizations of `X.regularLocus` along an open cover.
* `AlgebraicGeometry.Scheme.isOpen_regularLocus_iff_openCover` and
  `AlgebraicGeometry.Scheme.isOpen_regularLocus_iff_forall_affineOpens`: Zariski locality of
  openness of `X.regularLocus` on open covers and affine open subschemes.
* `AlgebraicGeometry.Scheme.Hom.image_regularLocus_subset_of_flat`,
  `AlgebraicGeometry.Scheme.Hom.regularLocus_subset_preimage_of_flat`, and
  `AlgebraicGeometry.Scheme.Hom.regularLocus_eq_univ_of_flat_of_surjective`: flat descent of the
  regular locus without Noetherian assumptions.
* `AlgebraicGeometry.Scheme.Hom.preimage_regularLocus_of_flat_of_formallyUnramified`,
  `AlgebraicGeometry.Scheme.Hom.preimage_regularLocus_of_etale`,
  `AlgebraicGeometry.Scheme.Hom.image_regularLocus_of_etale_of_surjective`, and
  `AlgebraicGeometry.Scheme.Hom.isOpen_regularLocus_iff_of_etale_of_surjective`: invariance of the
  regular locus and descent of its openness along flat formally unramified and étale morphisms.
* `AlgebraicGeometry.Scheme.Hom.inter_smoothLocus_regularLocus_eq`,
  `AlgebraicGeometry.Scheme.Hom.preimage_regularLocus_of_smooth`,
  `AlgebraicGeometry.Scheme.Hom.image_regularLocus_of_smooth_of_surjective`, and
  `AlgebraicGeometry.Scheme.Hom.isOpen_regularLocus_iff_of_smooth_of_surjective`: agreement on the
  relative smooth locus and invariance along smooth morphisms.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

section OpenImmersionAndCovers

/-- An open immersion pulls back the regular locus of the target to the regular locus of the
source. -/
theorem Scheme.Hom.preimage_regularLocus_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    f ⁻¹' Y.regularLocus = X.regularLocus := by
  ext x
  rw [Set.mem_preimage, Scheme.mem_regularLocus, Scheme.mem_regularLocus]
  exact TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion f x

/-- Under an open immersion `f : X ⟶ Y`, the image of `X.regularLocus` equals the intersection of
`Y.regularLocus` with `Set.range f`. -/
theorem Scheme.Hom.image_regularLocus_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    f '' X.regularLocus = Y.regularLocus ∩ Set.range f := by
  rw [← f.preimage_regularLocus_of_isOpenImmersion, Set.image_preimage_eq_inter_range]

/-- The regular locus of an open subscheme `U` of `X` is the preimage of `X.regularLocus` under
the canonical inclusion `U.ι`. -/
theorem Scheme.regularLocus_opens {X : Scheme.{u}} (U : X.Opens) :
    (U : Scheme.{u}).regularLocus = U.ι ⁻¹' X.regularLocus :=
  U.ι.preimage_regularLocus_of_isOpenImmersion.symm

/-- An isomorphism of schemes pulls back the regular locus of the target to the regular locus of
the source. -/
theorem Scheme.Hom.preimage_regularLocus_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    f ⁻¹' Y.regularLocus = X.regularLocus :=
  f.preimage_regularLocus_of_isOpenImmersion

/-- An isomorphism of schemes `e : X ≅ Y` maps `X.regularLocus` onto `Y.regularLocus`. -/
theorem Scheme.Iso.image_regularLocus {X Y : Scheme.{u}} (e : X ≅ Y) :
    e.hom '' X.regularLocus = Y.regularLocus := by
  rw [← e.hom.preimage_regularLocus_of_isIso]
  exact e.hom.surjective.image_preimage Y.regularLocus

/-- Given an open cover `𝒰` of a scheme `X`, a point `x : X` belongs to `X.regularLocus` if and
only if every preimage of `x` in any piece `𝒰.X i` belongs to `(𝒰.X i).regularLocus`. -/
theorem Scheme.mem_regularLocus_iff_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover) {x : X} :
    x ∈ X.regularLocus ↔
      ∀ (i : 𝒰.I₀) (y : 𝒰.X i), 𝒰.f i y = x → y ∈ (𝒰.X i).regularLocus := by
  refine ⟨fun hx i y hyx ↦ ?_, fun h ↦ ?_⟩
  · rw [← (𝒰.f i).preimage_regularLocus_of_isOpenImmersion, Set.mem_preimage, hyx]
    exact hx
  · obtain ⟨y, hy⟩ := 𝒰.covers x
    have hy' := h (𝒰.idx x) y hy
    rw [← (𝒰.f (𝒰.idx x)).preimage_regularLocus_of_isOpenImmersion, Set.mem_preimage, hy] at hy'
    exact hy'

/-- For any open cover `𝒰` of a scheme `X`, `X.regularLocus` is the union of the images of the
regular loci `(𝒰.X i).regularLocus`. -/
theorem Scheme.regularLocus_eq_iUnion_image_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover) :
    X.regularLocus = ⋃ i, 𝒰.f i '' (𝒰.X i).regularLocus := by
  simp_rw [(𝒰.f _).image_regularLocus_of_isOpenImmersion, ← Set.inter_iUnion, 𝒰.iUnion_range,
    Set.inter_univ]

/-- For any open cover `𝒰` of a scheme `X`, `X.regularLocus` is open in `X` if and only if
`(𝒰.X i).regularLocus` is open in `𝒰.X i` for every index `i`. -/
theorem Scheme.isOpen_regularLocus_iff_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover) :
    IsOpen X.regularLocus ↔ ∀ i, IsOpen (𝒰.X i).regularLocus := by
  refine ⟨fun hX i ↦ ?_, fun h ↦ ?_⟩
  · rw [← (𝒰.f i).preimage_regularLocus_of_isOpenImmersion]
    exact hX.preimage (𝒰.f i).continuous
  · rw [Scheme.regularLocus_eq_iUnion_image_openCover 𝒰]
    exact isOpen_iUnion fun i ↦ (𝒰.f i).isOpenEmbedding.isOpenMap _ (h i)

/-- On any scheme `X`, `X.regularLocus` is open in `X` if and only if the ring-theoretic regular
locus `TauCeti.Excellence.regularLocus Γ(X, U)` is open in `Spec Γ(X, U)` for every affine open
subscheme `U` of `X`. -/
theorem Scheme.isOpen_regularLocus_iff_forall_affineOpens {X : Scheme.{u}} :
    IsOpen X.regularLocus ↔
      ∀ U : X.affineOpens, IsOpen (TauCeti.Excellence.regularLocus Γ(X, U)) := by
  refine ⟨fun hX U ↦ ?_, fun h ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
  · rw [← Scheme.preimage_fromSpec_regularLocus U.property]
    exact hX.preimage U.property.fromSpec.continuous
  · obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    refine ⟨hU.fromSpec '' TauCeti.Excellence.regularLocus Γ(X, U), ?_,
      hU.fromSpec.isOpenEmbedding.isOpenMap _ (h ⟨U, hU⟩), ?_⟩
    · rw [← Scheme.regularLocus_Spec, hU.fromSpec.image_regularLocus_of_isOpenImmersion]
      exact Set.inter_subset_left
    · rw [← Scheme.regularLocus_Spec, hU.fromSpec.image_regularLocus_of_isOpenImmersion,
        hU.range_fromSpec]
      exact ⟨hx, hxU⟩

end OpenImmersionAndCovers

namespace Scheme.Hom

section FlatDescent

/-- Along a flat morphism `f : X ⟶ Y` (with no Noetherian assumptions), the image of
`X.regularLocus` is contained in `Y.regularLocus`. -/
theorem image_regularLocus_subset_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    f '' X.regularLocus ⊆ Y.regularLocus := by
  rintro _ ⟨x, hx, rfl⟩
  have : IsRegularLocalRing (X.presheaf.stalk x) := Scheme.mem_regularLocus.mp hx
  exact Scheme.mem_regularLocus.mpr (f.isRegularLocalRing_stalk_of_flat x)

/-- Along a flat morphism `f : X ⟶ Y` (with no Noetherian assumptions), `X.regularLocus` is
contained in the preimage `f ⁻¹' Y.regularLocus`. -/
theorem regularLocus_subset_preimage_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    X.regularLocus ⊆ f ⁻¹' Y.regularLocus :=
  Set.image_subset_iff.mp f.image_regularLocus_subset_of_flat

/-- If `f : X ⟶ Y` is flat and surjective and `X.regularLocus = Set.univ`, then
`Y.regularLocus = Set.univ` (with no Noetherian assumptions on `X` or `Y`). -/
theorem regularLocus_eq_univ_of_flat_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [Surjective f] (hX : X.regularLocus = Set.univ) :
    Y.regularLocus = Set.univ := by
  rw [← Set.univ_subset_iff, ← f.surjective.range_eq, ← Set.image_univ, ← hX]
  exact f.image_regularLocus_subset_of_flat

end FlatDescent

section Etale

/-- A flat, formally unramified morphism `f : X ⟶ Y` locally of finite type pulls back
`Y.regularLocus` to `X.regularLocus`. -/
theorem preimage_regularLocus_of_flat_of_formallyUnramified {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [FormallyUnramified f] [LocallyOfFiniteType f] :
    f ⁻¹' Y.regularLocus = X.regularLocus := by
  ext x
  rw [Set.mem_preimage, Scheme.mem_regularLocus, Scheme.mem_regularLocus]
  exact f.isRegularLocalRing_stalk_iff_of_flat_of_formallyUnramified x

/-- An étale morphism `f : X ⟶ Y` pulls back `Y.regularLocus` to `X.regularLocus`. -/
@[simp]
theorem preimage_regularLocus_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    f ⁻¹' Y.regularLocus = X.regularLocus :=
  f.preimage_regularLocus_of_flat_of_formallyUnramified

/-- A surjective étale morphism `f : X ⟶ Y` maps `X.regularLocus` onto `Y.regularLocus`. -/
theorem image_regularLocus_of_etale_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    [Surjective f] :
    f '' X.regularLocus = Y.regularLocus := by
  rw [← f.preimage_regularLocus_of_etale]
  exact f.surjective.image_preimage Y.regularLocus

/-- Along a surjective étale morphism `f : X ⟶ Y`, `X.regularLocus` is open in `X` if and only if
`Y.regularLocus` is open in `Y`. -/
theorem isOpen_regularLocus_iff_of_etale_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    [Surjective f] :
    IsOpen X.regularLocus ↔ IsOpen Y.regularLocus := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · rw [← f.image_regularLocus_of_etale_of_surjective]
    exact f.isOpenMap X.regularLocus hX
  · rw [← f.preimage_regularLocus_of_etale]
    exact hY.preimage f.continuous

end Etale

section Smooth

/-- On the relative smooth locus `f.smoothLocus` of a morphism `f : X ⟶ Y` locally of finite
presentation, membership in `X.regularLocus` coincides with membership in `f ⁻¹' Y.regularLocus`. -/
theorem inter_smoothLocus_regularLocus_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] :
    (f.smoothLocus : Set X) ∩ X.regularLocus =
      (f.smoothLocus : Set X) ∩ f ⁻¹' Y.regularLocus := by
  ext x
  refine ⟨fun ⟨hxS, hxR⟩ ↦ ⟨hxS, ?_⟩, fun ⟨hxS, hfy⟩ ↦ ⟨hxS, ?_⟩⟩
  · let z : (f.smoothLocus : Scheme.{u}) := ⟨x, hxS⟩
    have hz : z ∈ (f.smoothLocus : Scheme.{u}).regularLocus := by
      rw [Scheme.regularLocus_opens, Set.mem_preimage, Scheme.Opens.ι_apply]
      exact hxR
    have hflat : (f.smoothLocus.ι ≫ f) z ∈ Y.regularLocus :=
      (f.smoothLocus.ι ≫ f).regularLocus_subset_preimage_of_flat hz
    rwa [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] at hflat
  · let := (f.stalkMap x).hom.toAlgebra
    have : IsRegularLocalRing (Y.presheaf.stalk (f x)) := Scheme.mem_regularLocus.mp hfy
    have : Algebra.EssFiniteType (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      f.essFiniteType_stalkMap_toAlgebra x
    have : Algebra.FormallySmooth (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
      rw [← RingHom.formallySmooth_algebraMap, RingHom.algebraMap_toAlgebra]
      exact f.mem_smoothLocus.mp hxS
    exact Scheme.mem_regularLocus.mpr
      (TauCeti.IsRegularLocalRing.of_formallySmooth (R := Y.presheaf.stalk (f x)))

/-- A smooth morphism `f : X ⟶ Y` pulls back `Y.regularLocus` to `X.regularLocus`. -/
@[simp]
theorem preimage_regularLocus_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    f ⁻¹' Y.regularLocus = X.regularLocus := by
  have h := f.inter_smoothLocus_regularLocus_eq
  rw [f.smoothLocus_eq_top, TopologicalSpace.Opens.coe_top, Set.univ_inter, Set.univ_inter] at h
  exact h.symm

/-- A surjective smooth morphism `f : X ⟶ Y` maps `X.regularLocus` onto `Y.regularLocus`. -/
theorem image_regularLocus_of_smooth_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
    [Surjective f] :
    f '' X.regularLocus = Y.regularLocus := by
  rw [← f.preimage_regularLocus_of_smooth]
  exact f.surjective.image_preimage Y.regularLocus

/-- Along a surjective smooth morphism `f : X ⟶ Y`, `X.regularLocus` is open in `X` if and only if
`Y.regularLocus` is open in `Y`. -/
theorem isOpen_regularLocus_iff_of_smooth_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
    [Surjective f] :
    IsOpen X.regularLocus ↔ IsOpen Y.regularLocus := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · rw [← f.image_regularLocus_of_smooth_of_surjective]
    exact f.isOpenMap X.regularLocus hX
  · rw [← f.preimage_regularLocus_of_smooth]
    exact hY.preimage f.continuous

end Smooth

end Scheme.Hom

end AlgebraicGeometry
