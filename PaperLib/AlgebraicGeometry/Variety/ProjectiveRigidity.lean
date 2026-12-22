module

public import PaperLib.AlgebraicGeometry.Variety.AffineProper
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Coproduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.ReesAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Spreading
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth

import PaperLib.AlgebraicGeometry.Compactification.Existence
import TauCeti.AlgebraicGeometry.Descent.Contraction
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Affine
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.DominantPart
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.Rigidity.Relative

/-!
# Projective and Quasi-Projective Varieties, Projective Spaces, and Product Rigidity

Over an arbitrary ground field `K`, this module connects the algebraic variety hierarchy to
module-theoretic projective spectra `Proj (Sym_K M)`, quasi-projective schematic closures and
quasi-affine embeddings, scalar-extension stability along field extensions `L / K`, exact
smoothness and dimension formulas on `Proj (Sym_K M)`, one-dimensional proper curves, and product
rigidity and projection factorization on `X ×_K Y` and `X ×_K T`.

## Main declarations

* `AlgebraicGeometry.Scheme.IsProjectiveVarietyOver`,
  `AlgebraicGeometry.Scheme.IsSmoothProjectiveVarietyOver`,
  `AlgebraicGeometry.Scheme.IsQuasiProjectiveVarietyOver`: projective, smooth projective, and
  quasi-projective varieties over `K`, with `_iff` characterizations and hierarchy instances.
* `AlgebraicGeometry.Scheme.isProjectiveVarietyOver_iff_isIntegral_and_isProjectiveOver`,
  `isQuasiProjectiveVarietyOver_iff_isIntegral_quasiCompact_exists_isImmersion`,
  `isQuasiProjectiveVarietyOver_iff_exists_isOpenImmersion_isProjectiveVarietyOver`,
  `isQuasiProjectiveVarietyOver_iff_exists_isOpenImmersion_of_isIntegral`,
  `AlgebraicGeometry.Scheme.IsQuasiAffineVarietyOver.toIsQuasiProjectiveVarietyOver`:
  characterizations, schematic-closure equivalence, and quasi-affine projective embeddings.
* `AlgebraicGeometry.Scheme.isProjectiveVarietyOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isSmoothProjectiveVarietyOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isQuasiProjectiveVarietyOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.IsQuasiProjectiveVarietyOver.of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.IsProjectiveVarietyOver.of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.IsQuasiProjectiveVarietyOver.of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.instIsProjectiveVarietyOverScalarExtend`,
  `AlgebraicGeometry.Scheme.instIsSmoothProjectiveVarietyOverScalarExtend`,
  `AlgebraicGeometry.Scheme.instIsQuasiProjectiveVarietyOverScalarExtend`:
  isomorphism invariance, subvariety permanence, and scalar-extension stability.
* `TauCeti.SymmetricAlgebra.smoothOfRelativeDimension_proj`,
  `TauCeti.SymmetricAlgebra.geometricallyIntegral_proj`,
  `TauCeti.SymmetricAlgebra.instIsSmoothProjectiveVarietyOverProj`,
  `TauCeti.SymmetricAlgebra.instIsGeometricallyIntegralVarietyOverProj`,
  `TauCeti.SymmetricAlgebra.varietyDim_proj_add_one`, `TauCeti.SymmetricAlgebra.varietyDim_proj`,
  `TauCeti.SymmetricAlgebra.isAffine_proj_iff_finrank_eq_one`,
  `TauCeti.SymmetricAlgebra.isQuasiAffine_proj_iff_finrank_eq_one`:
  smoothness, geometric integrality, exact dimension, and affine collapse on `Proj (Sym_K M)`.
* `AlgebraicGeometry.Scheme.isProperVarietyOver_and_varietyDim_eq_one_iff_isCurveOver`,
  `AlgebraicGeometry.Scheme.eq_snd_comp_lift_comp_of_slice`,
  `AlgebraicGeometry.Scheme.existsUnique_snd_comp_eq_of_slice`,
  `AlgebraicGeometry.Scheme.isIso_pullbackSnd_app`,
  `AlgebraicGeometry.Scheme.exists_pullbackSnd_comp_eq_iff_factorsThrough`,
  `AlgebraicGeometry.Scheme.existsUnique_pullbackSnd_comp_eq_of_isQuasiAffine`,
  `AlgebraicGeometry.Scheme.existsUnique_pullbackSnd_comp_eq_over_of_isQuasiAffine`,
  `AlgebraicGeometry.Scheme.not_exists_pullbackSnd_comp_eq_fst_spec_polynomial`:
  curve bridge, pointed Mumford rigidity, universal quotient descent along `pr₂`, unpointed
  quasi-affine projection factorization, and `[Nontrivial]` affine-line sharpness witness.

## References

* Tanuj Gomez, *The stable and augmented base locus under finite morphisms*, arXiv:2209.07876
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Topology TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme
/-! ### Part 1: Projective, smooth projective, and quasi-projective varieties over a field -/

section Defs
variable {X : Scheme.{u}}

/-- A projective variety over `K` is a variety over `K` satisfying `X.IsProjectiveOver K`. -/
class IsProjectiveVarietyOver (K : Type u) [Field K] [Scheme.Over X (Spec (.of K))] : Prop
    extends X.IsVarietyOver K, X.IsProjectiveOver K

/-- A smooth projective variety over `K` is a smooth variety over `K` that is projective over
`K`. -/
class IsSmoothProjectiveVarietyOver (K : Type u) [Field K] [Scheme.Over X (Spec (.of K))] : Prop
    extends X.IsSmoothVarietyOver K, X.IsProjectiveOver K

/-- A quasi-projective variety over `K` is a variety over `K` admitting an immersion over `Spec K`
into `Proj (Sym_K M)` for some finite `K`-module `M`. -/
class IsQuasiProjectiveVarietyOver (K : Type u) [Field K] [Scheme.Over X (Spec (.of K))] : Prop
    extends X.IsVarietyOver K where
  /-- Existence of an immersion over `Spec K` into `Proj (Sym_K M)` for a finite `K`-module `M`. -/
  exists_isImmersion : ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module K M)
    (_ : Module.Finite K M)
    (i : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M)),
    IsImmersion i ∧ i.IsOver (Spec (.of K))

namespace IsProjectiveVarietyOver

/-- Every projective variety over `K` is a proper variety over `K`. -/
instance toIsProperVarietyOver (K : Type u) {instK : Field K}
    {instO : Scheme.Over X (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsProjectiveVarietyOver X K instK instO] : @IsProperVarietyOver X K instK instO :=
  let _ := instK
  let _ := instO
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : X.IsProjectiveOver K := hX.toIsProjectiveOver; ⟨⟩

/-- Every projective variety over `K` is a quasi-projective variety over `K`. -/
instance toIsQuasiProjectiveVarietyOver (K : Type u) {instK : Field K}
    {instO : Scheme.Over X (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsProjectiveVarietyOver X K instK instO] :
    @IsQuasiProjectiveVarietyOver X K instK instO := by
  let _ := instK
  let _ := instO
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  obtain ⟨M, hA, hM, hF, i, _, hiO⟩ := IsProjectiveOver.exists_isClosedImmersion (R := K) (X := X)
  exact ⟨⟨M, hA, hM, hF, i, inferInstance, hiO⟩⟩

end IsProjectiveVarietyOver

namespace IsSmoothProjectiveVarietyOver

/-- Every smooth projective variety over `K` is a smooth proper variety over `K`. -/
instance toIsSmoothProperVarietyOver (K : Type u) {instK : Field K}
    {instO : Scheme.Over X (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsSmoothProjectiveVarietyOver X K instK instO] :
    @IsSmoothProperVarietyOver X K instK instO :=
  let _ := instK
  let _ := instO
  have : X.IsSmoothVarietyOver K := hX.toIsSmoothVarietyOver
  have : X.IsProjectiveOver K := hX.toIsProjectiveOver; ⟨⟩

/-- Every smooth projective variety over `K` is a projective variety over `K`. -/
instance toIsProjectiveVarietyOver (K : Type u) {instK : Field K}
    {instO : Scheme.Over X (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsSmoothProjectiveVarietyOver X K instK instO] :
    @IsProjectiveVarietyOver X K instK instO :=
  let _ := instK
  let _ := instO
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : X.IsProjectiveOver K := hX.toIsProjectiveOver; ⟨⟩

end IsSmoothProjectiveVarietyOver

/-- A `K`-scheme `X` is a projective variety over `K` if and only if it is a variety over `K` and
projective over `K`. -/
@[grind =]
theorem isProjectiveVarietyOver_iff (K : Type u) [Field K] [Scheme.Over X (Spec (.of K))] :
    X.IsProjectiveVarietyOver K ↔ X.IsVarietyOver K ∧ X.IsProjectiveOver K :=
  ⟨fun h ↦ ⟨h.toIsVarietyOver, h.toIsProjectiveOver⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- A `K`-scheme `X` is a smooth projective variety over `K` if and only if it is a smooth variety
over `K` and projective over `K`. -/
@[grind =]
theorem isSmoothProjectiveVarietyOver_iff (K : Type u) [Field K] [Scheme.Over X (Spec (.of K))] :
    X.IsSmoothProjectiveVarietyOver K ↔ X.IsSmoothVarietyOver K ∧ X.IsProjectiveOver K :=
  ⟨fun h ↦ ⟨h.toIsSmoothVarietyOver, h.toIsProjectiveOver⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- A `K`-scheme `X` is a quasi-projective variety over `K` if and only if it is a variety over `K`
admitting an immersion over `Spec (.of K)` into `Proj (Sym_K M)` for a finite `K`-module `M`. -/
@[grind =]
theorem isQuasiProjectiveVarietyOver_iff (K : Type u) [Field K] [Scheme.Over X (Spec (.of K))] :
    X.IsQuasiProjectiveVarietyOver K ↔
      X.IsVarietyOver K ∧
        ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module K M) (_ : Module.Finite K M)
          (i : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M)),
          IsImmersion i ∧ i.IsOver (Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsVarietyOver, h.exists_isImmersion⟩, fun ⟨_, hex⟩ ↦ ⟨hex⟩⟩
end Defs

/-! ### Part 2(a): Characterizations, schematic-closure equivalence, and quasi-affine embeddings -/

section Characterizations
variable (K : Type u) [Field K]

private theorem isIntegral_image_of_quasiCompact {W Z : Scheme.{u}} [IsIntegral W] (f : W ⟶ Z)
    [QuasiCompact f] : IsIntegral f.image := by
  have : IrreducibleSpace f.image := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← f.toImage.denseRange.closure_eq, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ W).image f.toImage
      f.toImage.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced f.image

/-- An integral `K`-scheme projective over `K` is a projective variety over `K`. -/
theorem IsProjectiveVarietyOver.of_isProjectiveOver {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [X.IsProjectiveOver K] : X.IsProjectiveVarietyOver K :=
  have : X.IsVarietyOver K := (IsProperVarietyOver.of_isProper K).toIsVarietyOver; ⟨⟩

/-- `X` is a projective variety over `K` iff `X` is integral and projective over `K`. -/
theorem isProjectiveVarietyOver_iff_isIntegral_and_isProjectiveOver {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] :
    X.IsProjectiveVarietyOver K ↔ IsIntegral X ∧ X.IsProjectiveOver K :=
  ⟨fun h ↦ ⟨h.toIsIntegral, h.toIsProjectiveOver⟩, fun ⟨_, _⟩ ↦ .of_isProjectiveOver K⟩

/-- `X` is a smooth projective variety over `K` iff it is smooth and projective as varieties. -/
theorem isSmoothProjectiveVarietyOver_iff_isSmoothVarietyOver_and_isProjectiveVarietyOver
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] :
    X.IsSmoothProjectiveVarietyOver K ↔ X.IsSmoothVarietyOver K ∧ X.IsProjectiveVarietyOver K :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hS, hP⟩ ↦
    have : X.IsSmoothVarietyOver K := hS; have : X.IsProjectiveOver K := hP.toIsProjectiveOver; ⟨⟩⟩

/-- `X` is a quasi-projective variety over `K` iff `X` is integral, `X ↘ Spec K` is quasi-compact,
and `X` admits an immersion over `Spec K` into `Proj (Sym_K M)` for a finite `K`-module `M`. -/
theorem isQuasiProjectiveVarietyOver_iff_isIntegral_quasiCompact_exists_isImmersion
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] :
    X.IsQuasiProjectiveVarietyOver K ↔
      IsIntegral X ∧ QuasiCompact (X ↘ Spec (.of K)) ∧
        ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module K M) (_ : Module.Finite K M)
          (i : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M)),
          IsImmersion i ∧ i.IsOver (Spec (.of K)) := by
  refine ⟨fun h ↦ ⟨h.toIsIntegral, h.toQuasiCompact, h.exists_isImmersion⟩, ?_⟩
  rintro ⟨hInt, hQC, M, hAdd, hMod, hFin, i, hiImm, hiOver⟩
  have hi := comp_over i (Spec (.of K))
  have : IsSeparated (X ↘ Spec (.of K)) := hi ▸
    MorphismProperty.comp_mem @IsSeparated i _ (IsSeparated.isSeparated_of_mono i) inferInstance
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) :=
    hi ▸ MorphismProperty.comp_mem @LocallyOfFiniteType i _ inferInstance inferInstance
  have : X.IsVarietyOver K := ⟨hInt⟩
  exact ⟨⟨M, hAdd, hMod, hFin, i, hiImm, hiOver⟩⟩

/-- **Schematic-closure open-in-projective characterization**: `X` is a quasi-projective variety
over `K` iff `X` admits a quasi-compact, scheme-theoretically dominant open immersion over `Spec K`
into a projective variety `Y` over `K`. -/
theorem isQuasiProjectiveVarietyOver_iff_exists_isOpenImmersion_isProjectiveVarietyOver
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] :
    X.IsQuasiProjectiveVarietyOver K ↔
      ∃ (Y : Scheme.{u}) (_ : Scheme.Over Y (Spec (.of K))) (_ : Y.IsProjectiveVarietyOver K)
        (j : X ⟶ Y), IsOpenImmersion j ∧ QuasiCompact j ∧ IsSchemeTheoreticallyDominant j ∧
          j.IsOver (Spec (.of K)) := by
  constructor
  · intro hX
    have : IsIntegral X := hX.toIsIntegral
    obtain ⟨M, hAdd, hMod, hFin, i, hiImm, hiOver⟩ := hX.exists_isImmersion
    let P := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M)
    have hi : i ≫ (P ↘ Spec (.of K)) = (X ↘ Spec (.of K)) := comp_over i (Spec (.of K))
    have : QuasiCompact (i ≫ (P ↘ Spec (.of K))) := hi.symm ▸ hX.toQuasiCompact
    have : QuasiCompact i := QuasiCompact.of_comp i (P ↘ Spec (.of K))
    let oY : Scheme.Over i.image (Spec (.of K)) := ⟨i.imageι ≫ (P ↘ Spec (.of K))⟩
    have : IsIntegral i.image := isIntegral_image_of_quasiCompact i
    have : i.imageι.IsOver (Spec (.of K)) := ⟨rfl⟩
    have : i.image.IsProjectiveOver K := IsProjectiveOver.of_isClosedImmersion K i.imageι
    have : i.image.IsProjectiveVarietyOver K := IsProjectiveVarietyOver.of_isProjectiveOver K
    have hjOver : i.toImage ≫ (i.image ↘ Spec (.of K)) = (X ↘ Spec (.of K)) := by
      change i.toImage ≫ i.imageι ≫ (P ↘ Spec (.of K)) = (X ↘ Spec (.of K))
      rw [Scheme.Hom.toImage_imageι_assoc, hi]
    exact ⟨i.image, oY, inferInstance, i.toImage, inferInstance, inferInstance, inferInstance,
      ⟨hjOver⟩⟩
  · rintro ⟨Y, oY, hY, j, hjOpen, hjQC, hjDom, hjOver⟩
    have : IsIntegral Y := hY.toIsIntegral; have : IsDominant j := inferInstance
    obtain ⟨y⟩ : Nonempty Y := inferInstance
    have hy : (Set.univ ∩ Set.range j).Nonempty → Nonempty X := by
      rintro ⟨_, -, x₀, rfl⟩; exact ⟨x₀⟩
    have : Nonempty X := hy (mem_closure_iff.mp (j.denseRange y) Set.univ isOpen_univ trivial)
    have : IsIntegral X := isIntegral_of_isOpenImmersion j
    have hj : j ≫ (Y ↘ Spec (.of K)) = (X ↘ Spec (.of K)) := comp_over j (Spec (.of K))
    have : QuasiCompact (X ↘ Spec (.of K)) :=
      hj ▸ MorphismProperty.comp_mem @QuasiCompact j _ hjQC hY.toQuasiCompact
    obtain ⟨M, hA, hM, hF, iY, _, _⟩ := IsProjectiveOver.exists_isClosedImmersion (R := K) (X := Y)
    have hjiO : (j ≫ iY).IsOver (Spec (.of K)) := by
      rw [Hom.isOver_iff, Category.assoc, comp_over iY (Spec (.of K)), hj]
    exact (isQuasiProjectiveVarietyOver_iff_isIntegral_quasiCompact_exists_isImmersion
      K).mpr ⟨inferInstance, inferInstance, M, hA, hM, hF, j ≫ iY, inferInstance, hjiO⟩

/-- On an integral `K`-scheme `X`, `X` is a quasi-projective variety over `K` iff `X` admits a
quasi-compact open immersion over `Spec K` into a projective variety `Y` over `K`. -/
theorem isQuasiProjectiveVarietyOver_iff_exists_isOpenImmersion_of_isIntegral {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] :
    X.IsQuasiProjectiveVarietyOver K ↔
      ∃ (Y : Scheme.{u}) (_ : Scheme.Over Y (Spec (.of K))) (_ : Y.IsProjectiveVarietyOver K)
        (j : X ⟶ Y), IsOpenImmersion j ∧ QuasiCompact j ∧ j.IsOver (Spec (.of K)) := by
  refine ⟨fun hX ↦ ?_, ?_⟩
  · obtain ⟨Y, oY, hY, j, hjOpen, hjQC, -, hjOver⟩ :=
      (isQuasiProjectiveVarietyOver_iff_exists_isOpenImmersion_isProjectiveVarietyOver K).mp hX
    exact ⟨Y, oY, hY, j, hjOpen, hjQC, hjOver⟩
  · rintro ⟨Y, oY, hY, j, hjOpen, -, hjOver⟩
    have : X.IsVarietyOver K :=
      have : Y.IsVarietyOver K := hY.toIsVarietyOver
      IsVarietyOver.of_isOpenImmersion K j
    obtain ⟨M, hA, hM, hF, i, _, _⟩ := (IsProjectiveVarietyOver.toIsQuasiProjectiveVarietyOver
      K (X := Y)).exists_isImmersion
    refine ⟨⟨M, hA, hM, hF, j ≫ i, inferInstance, ?_⟩⟩
    rw [Hom.isOver_iff, Category.assoc, comp_over i (Spec (.of K)), comp_over j (Spec (.of K))]

end Characterizations

section BaseChangeProjAux
private theorem exists_pullback_proj_lift {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module R M] {W : Scheme.{u}} [Scheme.Over W (Spec (.of R))]
    (i : W ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M))
    [Hom.IsOver i (Spec (.of R))] {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.IsMultiplicative] (hiP : P i) :
    let W_S := pullback (W ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    ∃ i' : W_S ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] M)),
      P i' ∧ i' ≫ (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] M)) ↘
        Spec (.of S)) = pullback.snd _ _ := by
  intro W_S; let s := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let pM := Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
  have hi_over : i ≫ pM = (W ↘ Spec (.of R)) := by
    dsimp [pM]; rw [Proj.toSpecCoeff_homogeneousSubmodule,
      ← TauCeti.SymmetricAlgebra.over_eq_projToSpec, comp_over]
  let i₀ : W_S ⟶ pullback pM s := pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _)
    (by rw [Category.assoc, hi_over, pullback.condition])
  have hp : IsPullback (pullback.fst _ _) i₀ i (pullback.fst pM s) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback pM s)
    rw [show i₀ ≫ pullback.snd pM s = pullback.snd (W ↘ Spec (.of R)) s from
      pullback.lift_snd _ _ _, hi_over]
    exact IsPullback.of_hasPullback (W ↘ Spec (.of R)) s
  refine ⟨i₀ ≫ (Proj.symmetricAlgebraBaseChangeIso R S M).inv,
    P.comp_mem _ _ (MorphismProperty.of_isPullback hp hiP) (P.of_isIso _), ?_⟩
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, ← Proj.toSpecCoeff_homogeneousSubmodule,
    Category.assoc, Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff]
  exact pullback.lift_snd _ _ _

end BaseChangeProjAux

section QuasiAffineToQuasiProjective

namespace IsQuasiAffineVarietyOver

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Every quasi-affine variety over `K` is a quasi-projective variety over `K`. -/
instance toIsQuasiProjectiveVarietyOver (K : Type u) {instK : Field K}
    {X : Scheme.{u}} {instO : Scheme.Over X (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsQuasiAffineVarietyOver X K instK instO] :
    @IsQuasiProjectiveVarietyOver X K instK instO := by
  let _ := instK
  let _ := instO
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : X.IsQuasiAffine := hX.toIsQuasiAffine
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hX.toLocallyOfFiniteType
  let f := X ↘ Spec (.of K)
  let _ : Algebra Γ(Spec (.of K), ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  obtain ⟨A, hA_ft, ι, hι_open, -, -, hι_fac⟩ :=
    AlgebraicGeometry.exists_isOpenImmersion_isAffine_of_isQuasiAffine f
  let eK : K ≃+* Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  let _ : Algebra K Γ(Spec (.of K), ⊤) := eK.toRingHom.toAlgebra
  let _ : Algebra K A := ((algebraMap Γ(Spec (.of K), ⊤) A).comp eK.toRingHom).toAlgebra
  have : IsScalarTower K Γ(Spec (.of K), ⊤) A := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType K Γ(Spec (.of K), ⊤) :=
    Algebra.FiniteType.of_surjective (AlgEquiv.ofCommutes eK fun _ ↦ rfl).toAlgHom
      eK.surjective
  have hA_ftK : Algebra.FiniteType K A :=
    @Algebra.FiniteType.trans K Γ(Spec (.of K), ⊤) A _ _ _ _ _ _ _ inferInstance hA_ft
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hA_ftK
  let I := RingHom.ker (π : MvPolynomial (Fin n) K →+* A)
  let eqQ := Ideal.quotientKerAlgEquivOfSurjective hπ
  let C := TauCeti.DenseCompactification.projectiveClosure I
  let j₀ : X ⟶ Proj ((I.homogenization 0).quotientGrading) :=
    ι ≫ Spec.map eqQ.toRingEquiv.toCommRingCatIso.hom ≫ C.obj.j
  have hι_K : ι ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = f := by
    let gMap : Γ(Spec (.of K), ⊤) ⟶ CommRingCat.of A :=
      @CommRingCat.ofHom Γ(Spec (.of K), ⊤) A _ _ (algebraMap Γ(Spec (.of K), ⊤) A)
    have hmap : CommRingCat.ofHom (algebraMap K A) = (Scheme.ΓSpecIso (.of K)).inv ≫ gMap :=
      CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
    have hiso : Spec.map (Scheme.ΓSpecIso (.of K)).inv = (Spec (.of K)).isoSpec.inv := by
      rw [← cancel_epi (Spec (.of K)).isoSpec.hom, Iso.hom_inv_id, Scheme.isoSpec_hom,
        ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    rw [hmap, Spec.map_comp, hiso]
    exact hι_fac
  have hj₀_fac : j₀ ≫ (Proj ((I.homogenization 0).quotientGrading) ↘ Spec (.of K)) = f := by
    have hC : C.obj.j ≫ C.obj.p =
        Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K ⧸ I))) :=
      C.obj.obj.ι_π
    have he : CommRingCat.ofHom (algebraMap K _) ≫ eqQ.toRingEquiv.toCommRingCatIso.hom =
        CommRingCat.ofHom (algebraMap K A) := by ext1; exact eqQ.toAlgHom.comp_algebraMap
    dsimp only [j₀]
    rw [← TauCeti.DenseCompactification.projectiveClosure_p, Category.assoc, Category.assoc, hC,
      ← Spec.map_comp, he, hι_K]
  obtain ⟨M, hAdd, hMod, hFin, emb, _, _⟩ :=
    (TauCeti.DenseCompactification.isProjectiveOver_projectiveClosure I).exists_isClosedImmersion
  refine ⟨⟨M, hAdd, hMod, hFin, j₀ ≫ emb, inferInstance, ?_⟩⟩
  rw [Hom.isOver_iff, Category.assoc, comp_over emb (Spec (.of K)), hj₀_fac]

end IsQuasiAffineVarietyOver

namespace IsAffineVarietyOver

/-- Every affine variety over `K` is a quasi-projective variety over `K`. -/
instance toIsQuasiProjectiveVarietyOver (K : Type u) {instK : Field K}
    {X : Scheme.{u}} {instO : Scheme.Over X (Spec (@CommRingCat.of K instK.toCommRing))}
    [@IsAffineVarietyOver X K instK instO] : @IsQuasiProjectiveVarietyOver X K instK instO :=
  let _ := instK
  let _ := instO
  inferInstance

end IsAffineVarietyOver

end QuasiAffineToQuasiProjective

/-! ### Part 2(b): Isomorphism invariance, subvariety permanence, and scalar extension -/

section IsoInvariance
variable (K : Type u) [Field K] {X' X : Scheme.{u}} [Scheme.Over X' (Spec (.of K))]
  [Scheme.Over X (Spec (.of K))]

private theorem isProjectiveOver_iff_of_iso_aux (e : X' ≅ X) [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsProjectiveOver K ↔ X.IsProjectiveOver K := by
  have : Hom.IsOver e.inv (Spec (.of K)) :=
    ⟨by rw [← comp_over e.hom (Spec (.of K)), Iso.inv_hom_id_assoc]⟩
  exact ⟨fun _ ↦ .of_isClosedImmersion K e.inv, fun _ ↦ .of_isClosedImmersion K e.hom⟩

/-- Being a projective variety over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isProjectiveVarietyOver_iff_of_iso (e : X' ≅ X) [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsProjectiveVarietyOver K ↔ X.IsProjectiveVarietyOver K := by
  rw [isProjectiveVarietyOver_iff, isProjectiveVarietyOver_iff, isVarietyOver_iff_of_iso K e,
    isProjectiveOver_iff_of_iso_aux K e]

/-- Being a smooth projective variety over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isSmoothProjectiveVarietyOver_iff_of_iso (e : X' ≅ X) [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsSmoothProjectiveVarietyOver K ↔ X.IsSmoothProjectiveVarietyOver K := by
  rw [isSmoothProjectiveVarietyOver_iff, isSmoothProjectiveVarietyOver_iff,
    isSmoothVarietyOver_iff_of_iso K e, isProjectiveOver_iff_of_iso_aux K e]

/-- Being a quasi-projective variety over `K` is invariant under isomorphisms of `K`-schemes. -/
theorem isQuasiProjectiveVarietyOver_iff_of_iso (e : X' ≅ X) [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsQuasiProjectiveVarietyOver K ↔ X.IsQuasiProjectiveVarietyOver K := by
  have he := comp_over e.hom (Spec (.of K))
  rw [isQuasiProjectiveVarietyOver_iff, isQuasiProjectiveVarietyOver_iff,
    isVarietyOver_iff_of_iso K e]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨M, hA, hM, hF, i, _, _⟩
    exact ⟨M, hA, hM, hF, e.inv ≫ i, inferInstance,
      ⟨by rw [Category.assoc, comp_over i (Spec (.of K)), ← he, Iso.inv_hom_id_assoc]⟩⟩
  · rintro ⟨M, hA, hM, hF, i, _, _⟩
    exact ⟨M, hA, hM, hF, e.hom ≫ i, inferInstance,
      ⟨by rw [Category.assoc, comp_over i (Spec (.of K)), he]⟩⟩
end IsoInvariance

section SubvarietiesAndBaseChange
variable (K : Type u) [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- Any nonempty open subscheme `j : U ⟶ X` over `Spec K` of a quasi-projective variety `X` over
`K` is a quasi-projective variety over `K`. -/
theorem IsQuasiProjectiveVarietyOver.of_isOpenImmersion [hX : X.IsQuasiProjectiveVarietyOver K]
    {U : Scheme.{u}} [Scheme.Over U (Spec (.of K))] [Nonempty U] (j : U ⟶ X)
    [IsOpenImmersion j] [Hom.IsOver j (Spec (.of K))] : U.IsQuasiProjectiveVarietyOver K := by
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : U.IsVarietyOver K := IsVarietyOver.of_isOpenImmersion K j
  obtain ⟨M, hA, hM, hF, i, _, _⟩ := hX.exists_isImmersion
  refine ⟨⟨M, hA, hM, hF, j ≫ i, inferInstance, ?_⟩⟩
  rw [Hom.isOver_iff, Category.assoc, comp_over i (Spec (.of K)), comp_over j (Spec (.of K))]

/-- Every nonempty open `V : X.Opens` of a quasi-projective variety `X` over `K` is a
quasi-projective variety over `K`. -/
instance instIsQuasiProjectiveVarietyOverOpens [X.IsQuasiProjectiveVarietyOver K] (V : X.Opens)
    [Nonempty V] : V.toScheme.IsQuasiProjectiveVarietyOver K := .of_isOpenImmersion K V.ι

/-- Any integral closed subscheme `i : Z ⟶ X` over `Spec K` of a projective variety `X` over `K` is
a projective variety over `K`. -/
theorem IsProjectiveVarietyOver.of_isClosedImmersion [hX : X.IsProjectiveVarietyOver K]
    {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of K))] [IsIntegral Z] (i : Z ⟶ X)
    [IsClosedImmersion i] [Hom.IsOver i (Spec (.of K))] : Z.IsProjectiveVarietyOver K :=
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : X.IsProjectiveOver K := hX.toIsProjectiveOver
  have : Z.IsVarietyOver K := IsVarietyOver.of_isClosedImmersion K i
  have : Z.IsProjectiveOver K := IsProjectiveOver.of_isClosedImmersion K i; ⟨⟩

/-- Any integral closed subscheme `i : Z ⟶ X` over `Spec K` of a quasi-projective variety `X` over
`K` is a quasi-projective variety over `K`. -/
theorem IsQuasiProjectiveVarietyOver.of_isClosedImmersion [hX : X.IsQuasiProjectiveVarietyOver K]
    {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of K))] [IsIntegral Z] (i : Z ⟶ X)
    [IsClosedImmersion i] [Hom.IsOver i (Spec (.of K))] : Z.IsQuasiProjectiveVarietyOver K := by
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : Z.IsVarietyOver K := IsVarietyOver.of_isClosedImmersion K i
  obtain ⟨M, hA, hM, hF, emb, _, _⟩ := hX.exists_isImmersion
  refine ⟨⟨M, hA, hM, hF, i ≫ emb, inferInstance, ?_⟩⟩
  rw [Hom.isOver_iff, Category.assoc, comp_over emb (Spec (.of K)), comp_over i (Spec (.of K))]

/-- **Scalar-extension stability of geometrically integral projective varieties** along `L / K`. -/
instance instIsProjectiveVarietyOverScalarExtend (L : Type u) [Field L] [Algebra K L]
    [hX : X.IsProjectiveVarietyOver K] [X.IsGeometricallyIntegralVarietyOver K] :
    (X.scalarExtend K L).IsProjectiveVarietyOver L := by
  have : X.IsProjectiveOver K := hX.toIsProjectiveOver
  have : (X.scalarExtend K L).IsVarietyOver L :=
    (instIsGeometricallyIntegralVarietyOverScalarExtend K L X).toIsVarietyOver
  have : (X.scalarExtend K L).IsProjectiveOver L :=
    IsProjectiveOver.of_isPullback
      (IsPullback.of_hasPullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  exact ⟨⟩

/-- **Scalar-extension stability of geometrically integral smooth projective varieties**. -/
instance instIsSmoothProjectiveVarietyOverScalarExtend (L : Type u) [Field L] [Algebra K L]
    [X.IsSmoothProjectiveVarietyOver K] [X.IsGeometricallyIntegralVarietyOver K] :
    (X.scalarExtend K L).IsSmoothProjectiveVarietyOver L :=
  have : (X.scalarExtend K L).IsProjectiveOver L :=
    (instIsProjectiveVarietyOverScalarExtend K L (X := X)).toIsProjectiveOver
  ⟨⟩

/-- **Scalar-extension stability of geometrically integral quasi-projective varieties**. -/
instance instIsQuasiProjectiveVarietyOverScalarExtend (L : Type u) [Field L] [Algebra K L]
    [hX : X.IsQuasiProjectiveVarietyOver K] [X.IsGeometricallyIntegralVarietyOver K] :
    (X.scalarExtend K L).IsQuasiProjectiveVarietyOver L := by
  have : (X.scalarExtend K L).IsVarietyOver L :=
    (instIsGeometricallyIntegralVarietyOverScalarExtend K L X).toIsVarietyOver
  obtain ⟨M, _, _, _, i, hi, _⟩ := hX.exists_isImmersion
  obtain ⟨i', hi', hi'_over⟩ := exists_pullback_proj_lift (S := L) i (P := @IsImmersion) hi
  exact ⟨⟨L ⊗[K] M, inferInstance, inferInstance, inferInstance, i', hi', ⟨hi'_over⟩⟩⟩
end SubvarietiesAndBaseChange

/-! ### Part 2(d): One-dimensional proper varieties and curves over a field -/

section CurveBridge

namespace IsCurveOver

/-- Every integral proper curve `X` over `K` (`[X.IsCurveOver K]`) is a proper variety over `K`. -/
instance toIsProperVarietyOver (K : Type u) {instK : Field K} {X : Scheme.{u}}
    {instO : Scheme.Over X (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsCurveOver X K instK instO] : @IsProperVarietyOver X K instK instO :=
  let _ := instK
  let _ := instO
  have : IsIntegral X := hX.toIsIntegral; have : IsProper (X ↘ Spec (.of K)) := hX.toIsProper
  .of_isProper K

end IsCurveOver

variable (K : Type u) [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- Every integral proper curve `X` over `K` has algebraic dimension `X.varietyDim K = 1`. -/
@[simp]
theorem IsCurveOver.varietyDim_eq_one [hX : X.IsCurveOver K] :
    have : IsIntegral X := hX.toIsIntegral
    X.varietyDim K = 1 := by
  let _ : IsIntegral X := hX.toIsIntegral; have : IsProper (X ↘ Spec (.of K)) := hX.toIsProper
  exact_mod_cast (topologicalKrullDim_eq_varietyDim K (X := X)).symm.trans
    (IsCurveOver.topologicalKrullDim_eq_one K (X := X))

/-- **One-dimensional proper varieties and curves**: `X` is a proper variety over `K` of algebraic
dimension `1` iff `X` is an integral proper curve over `K` (`X.IsCurveOver K`). -/
theorem isProperVarietyOver_and_varietyDim_eq_one_iff_isCurveOver :
    (∃ hP : X.IsProperVarietyOver K,
      have : IsIntegral X := hP.toIsIntegral
      X.varietyDim K = 1) ↔ X.IsCurveOver K := by
  refine ⟨fun ⟨hP, hdim⟩ ↦ ?_, fun _ ↦ ⟨inferInstance, IsCurveOver.varietyDim_eq_one K⟩⟩
  let _ : IsIntegral X := hP.toIsIntegral; have : IsProper (X ↘ Spec (.of K)) := hP.toIsProper
  refine (isCurveOver_iff (k := K) (X := X)).mpr ⟨inferInstance, inferInstance, ?_⟩
  rw [topologicalKrullDim_eq_varietyDim K]; exact_mod_cast hdim

/-- On an integral `K`-scheme `X`, `X.IsProperVarietyOver K ∧ X.varietyDim K = 1 ↔ X.IsCurveOver K`.
-/
theorem isProperVarietyOver_and_varietyDim_eq_one_iff_isCurveOver_of_isIntegral [IsIntegral X] :
    X.IsProperVarietyOver K ∧ X.varietyDim K = 1 ↔ X.IsCurveOver K := by
  rw [← isProperVarietyOver_and_varietyDim_eq_one_iff_isCurveOver K]
  exact ⟨fun ⟨hP, hdim⟩ ↦ ⟨hP, hdim⟩, fun ⟨hP, hdim⟩ ↦ ⟨hP, hdim⟩⟩
end CurveBridge
end AlgebraicGeometry.Scheme

/-! ### Part 2(c): Symmetric-algebra projective space models `Proj (Sym_K M)` -/

namespace TauCeti.SymmetricAlgebra
section ProjectiveSpaceModel
open _root_.AlgebraicGeometry

variable (K : Type u) (M : Type u) [Field K] [AddCommGroup M] [Module K M]

/-- For any nonzero `K`-vector space `M`, `Proj (Sym_K M)` is geometrically integral over `K`. -/
instance geometricallyIntegral_proj [Nontrivial M] :
    GeometricallyIntegral (Proj (homogeneousSubmodule K M) ↘ Spec (.of K)) := by
  constructor; intro L _ x Z fst snd hpb
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x; algebraize [φ.hom]
  have : Nontrivial (L ⊗[K] M) := by
    let b := Module.Basis.ofVectorSpace K M; obtain ⟨m, hm⟩ := exists_ne (0 : M)
    obtain ⟨i, hi⟩ : ∃ i, b.repr m i ≠ 0 := by
      by_contra! h0; exact hm (b.repr.injective (by ext j; simp [h0 j]))
    refine ⟨⟨(b.baseChange L) i, 0, fun h ↦ ?_⟩⟩
    have h1 := congrArg (fun z ↦ (b.baseChange L).repr z i) h; simp at h1
  have hpb_sym := Proj.isPullback_symmetricAlgebra_baseChange K L M
  rw [← over_eq_projToSpec] at hpb_sym
  let e : Z ≅ Proj (homogeneousSubmodule L (L ⊗[K] M)) :=
    hpb.isoPullback ≪≫ hpb_sym.isoPullback.symm
  have : Nonempty Z := Nonempty.map e.inv inferInstance
  exact isIntegral_of_isOpenImmersion e.hom

/-- For a nonzero finite-dimensional `K`-vector space `M`, `Proj (Sym_K M)` is smooth of relative
dimension `Module.finrank K M - 1` over `Spec (.of K)`. -/
instance smoothOfRelativeDimension_proj [Module.Finite K M] [Nontrivial M] :
    SmoothOfRelativeDimension (Module.finrank K M - 1)
      (Proj (homogeneousSubmodule K M) ↘ Spec (.of K)) := by
  rw [over_eq_projToSpec, ← Nat.card_fin (Module.finrank K M)]
  exact smoothOfRelativeDimension_projToSpec K (Module.finBasis K M)

/-- For a nonzero finite-dimensional `K`-vector space `M`, `Proj (Sym_K M)` is a smooth projective
variety over `K`. -/
instance instIsSmoothProjectiveVarietyOverProj [Module.Finite K M] [Nontrivial M] :
    (Proj (homogeneousSubmodule K M)).IsSmoothProjectiveVarietyOver K :=
  have : (Proj (homogeneousSubmodule K M)).IsVarietyOver K :=
    (Scheme.IsProjectiveVarietyOver.of_isProjectiveOver K).toIsVarietyOver
  have : (Proj (homogeneousSubmodule K M)).IsSmoothVarietyOver K := ⟨⟩; ⟨⟩

/-- For a nonzero finite-dimensional `K`-vector space `M`, `Proj (Sym_K M)` is a geometrically
integral variety over `K`. -/
instance instIsGeometricallyIntegralVarietyOverProj [Module.Finite K M] [Nontrivial M] :
    (Proj (homogeneousSubmodule K M)).IsGeometricallyIntegralVarietyOver K :=
  have : (Proj (homogeneousSubmodule K M)).IsVarietyOver K :=
    (instIsSmoothProjectiveVarietyOverProj K M).toIsVarietyOver
  ⟨⟩

/-- Exact topological Krull dimension `topologicalKrullDim (Proj (Sym_K M)) = finrank K M - 1`. -/
@[simp]
theorem topologicalKrullDim_proj [Module.Finite K M] [Nontrivial M] :
    topologicalKrullDim (Proj (homogeneousSubmodule K M)) = (Module.finrank K M - 1 : ℕ) :=
  TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (Proj (homogeneousSubmodule K M) ↘ Spec (.of K))

/-- Exact addition-only dimension formula `(Proj (Sym_K M)).varietyDim K + 1 = Module.finrank K M`.
-/
theorem varietyDim_proj_add_one [Module.Finite K M] [Nontrivial M] :
    (Proj (homogeneousSubmodule K M)).varietyDim K + 1 = Module.finrank K M := by
  have hpos : 0 < Module.finrank K M := Module.finrank_pos
  have hdim :=
    (Scheme.topologicalKrullDim_eq_varietyDim K).symm.trans (topologicalKrullDim_proj K M)
  have heq : (Proj (homogeneousSubmodule K M)).varietyDim K = Module.finrank K M - 1 := by
    exact_mod_cast hdim
  omega

/-- Exact algebraic dimension `(Proj (Sym_K M)).varietyDim K = Module.finrank K M - 1`. -/
@[simp]
theorem varietyDim_proj [Module.Finite K M] [Nontrivial M] :
    (Proj (homogeneousSubmodule K M)).varietyDim K = Module.finrank K M - 1 := by
  have h := varietyDim_proj_add_one K M; omega

/-- Explicit `1 ≤ Module.finrank K M` bundle of smoothness, geometric integrality, and dimension of
`Proj (Sym_K M)`. -/
theorem isSmoothProjectiveVarietyOver_and_varietyDim_proj [Module.Finite K M]
    (hdim : 1 ≤ Module.finrank K M) :
    have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    (Proj (homogeneousSubmodule K M)).IsSmoothProjectiveVarietyOver K ∧
      GeometricallyIntegral (Proj (homogeneousSubmodule K M) ↘ Spec (.of K)) ∧
      (Proj (homogeneousSubmodule K M)).varietyDim K = Module.finrank K M - 1 := by
  let _ : Nontrivial M := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  exact ⟨inferInstance, inferInstance, varietyDim_proj K M⟩

/-- `Proj (Sym_K M)` is quasi-affine iff `Module.finrank K M = 1`. -/
@[simp]
theorem isQuasiAffine_proj_iff_finrank_eq_one [Module.Finite K M] [Nontrivial M] :
    (Proj (homogeneousSubmodule K M)).IsQuasiAffine ↔ Module.finrank K M = 1 := by
  have hP : IsProper (Proj (homogeneousSubmodule K M) ↘ Spec (.of K)) := inferInstance
  have hadd := varietyDim_proj_add_one K M
  calc (Proj (homogeneousSubmodule K M)).IsQuasiAffine
      ↔ IsProper (Proj (homogeneousSubmodule K M) ↘ Spec (.of K)) ∧
          (Proj (homogeneousSubmodule K M)).IsQuasiAffine := ⟨fun h ↦ ⟨hP, h⟩, And.right⟩
    _ ↔ (Algebra.trdeg K (Proj (homogeneousSubmodule K M)).functionField).toNat = 0 :=
        Scheme.isProper_and_isQuasiAffine_iff_trdeg_toNat_eq_zero
    _ ↔ (Proj (homogeneousSubmodule K M)).varietyDim K = 0 := Iff.rfl
    _ ↔ Module.finrank K M = 1 := by omega

/-- `Proj (Sym_K M)` is an affine scheme iff `Module.finrank K M = 1`. -/
@[simp]
theorem isAffine_proj_iff_finrank_eq_one [Module.Finite K M] [Nontrivial M] :
    IsAffine (Proj (homogeneousSubmodule K M)) ↔ Module.finrank K M = 1 := by
  have hP : IsProper (Proj (homogeneousSubmodule K M) ↘ Spec (.of K)) := inferInstance
  calc IsAffine (Proj (homogeneousSubmodule K M))
      ↔ (Proj (homogeneousSubmodule K M)).IsQuasiAffine :=
        ⟨fun _ ↦ inferInstance, fun _ ↦ Scheme.isAffine_of_isProper_of_isQuasiAffine
          (Proj (homogeneousSubmodule K M) ↘ Spec (.of K))⟩
    _ ↔ Module.finrank K M = 1 := isQuasiAffine_proj_iff_finrank_eq_one K M

/-- Whenever `2 ≤ Module.finrank K M`, `Proj (Sym_K M)` has at least two distinct scheme points. -/
theorem nontrivial_proj_of_two_le_finrank [Module.Finite K M] (hdim : 2 ≤ Module.finrank K M) :
    Nontrivial (Proj (homogeneousSubmodule K M)) := by
  have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have h := varietyDim_proj_add_one K M
  exact (Scheme.varietyDim_pos_iff_nontrivial K).mp (by omega)
end ProjectiveSpaceModel
end TauCeti.SymmetricAlgebra

/-! ### Part 3: Product rigidity and projection factorization on `X ×_K Y` and `X ×_K T` -/

namespace AlgebraicGeometry.Scheme
section PointedRigidity
variable (K : Type u) [Field K] {X Y Z : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
  [GeometricallyIntegral (X ↘ Spec (.of K))]
  [Scheme.Over Y (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
  [GeometricallyIntegral (Y ↘ Spec (.of K))]
  [Scheme.Over Z (Spec (.of K))] [IsSeparated (Z ↘ Spec (.of K))]
  [LocallyOfFiniteType (Z ↘ Spec (.of K))]
  (Φ : pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ⟶ Z)
  (hΦ : Φ ≫ (Z ↘ Spec (.of K)) =
    pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ≫ (Y ↘ Spec (.of K)))
  (x₀ : Spec (.of K) ⟶ X) (hx₀ : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
  (y₀ : Spec (.of K) ⟶ Y) (hy₀ : y₀ ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
  (z₀ : Spec (.of K) ⟶ Z) (hz₀ : z₀ ≫ (Z ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
  (hslice : pullback.lift (𝟙 X) ((X ↘ Spec (.of K)) ≫ y₀)
    (by simp [Category.assoc, hy₀]) ≫ Φ = (X ↘ Spec (.of K)) ≫ z₀)

include hΦ hx₀ hy₀ hz₀ hslice in
/-- **Pointed Mumford product rigidity**: if `Φ : X ×_K Y ⟶ Z` over `Spec K` collapses the slice
over a `K`-point `y₀` of `Y` to a `K`-point `z₀` of `Z`, then `Φ` factors through `pullback.snd` via
the `x₀`-slice morphism `pullback.lift ((Y ↘ Spec K) ≫ x₀) (𝟙 Y) _ ≫ Φ`. -/
theorem eq_snd_comp_lift_comp_of_slice :
    Φ = pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ≫
      (pullback.lift ((Y ↘ Spec (.of K)) ≫ x₀) (𝟙 Y) (by simp [Category.assoc, hx₀]) ≫ Φ) := by
  let X' : CategoryTheory.Over (Spec (.of K)) := CategoryTheory.Over.mk (X ↘ Spec (.of K))
  let Y' : CategoryTheory.Over (Spec (.of K)) := CategoryTheory.Over.mk (Y ↘ Spec (.of K))
  let Z' : CategoryTheory.Over (Spec (.of K)) := CategoryTheory.Over.mk (Z ↘ Spec (.of K))
  have : IsProper X'.hom := inferInstanceAs (IsProper (X ↘ Spec (.of K)))
  have : GeometricallyIntegral X'.hom := inferInstanceAs (GeometricallyIntegral (X ↘ Spec (.of K)))
  have : LocallyOfFiniteType Y'.hom := inferInstanceAs (LocallyOfFiniteType (Y ↘ Spec (.of K)))
  have : GeometricallyIntegral Y'.hom := inferInstanceAs (GeometricallyIntegral (Y ↘ Spec (.of K)))
  have : IsSeparated Z'.hom := inferInstanceAs (IsSeparated (Z ↘ Spec (.of K)))
  have : LocallyOfFiniteType Z'.hom := inferInstanceAs (LocallyOfFiniteType (Z ↘ Spec (.of K)))
  let f' : X' ⊗ Y' ⟶ Z' :=
    CategoryTheory.Over.homMk Φ (by dsimp [X', Y', Z']; rw [hΦ, pullback.condition])
  let x₀' : 𝟙_ _ ⟶ X' := CategoryTheory.Over.homMk x₀ (by simpa [X'] using hx₀)
  let y₀' : 𝟙_ _ ⟶ Y' := CategoryTheory.Over.homMk y₀ (by simpa [Y'] using hy₀)
  let z₀' : 𝟙_ _ ⟶ Z' := CategoryTheory.Over.homMk z₀ (by simpa [Z'] using hz₀)
  have hf' : lift (𝟙 X') (toUnit X' ≫ y₀') ≫ f' = toUnit X' ≫ z₀' := by
    ext1; simpa [X', Y', Z', f', y₀', z₀'] using hslice
  simpa [X', Y', Z', f', x₀'] using congrArg CategoryTheory.Over.Hom.left
    (TauCeti.AlgebraicGeometry.eq_snd_comp_lift_comp f' x₀' y₀' z₀' hf')

include hΦ hx₀ hy₀ hz₀ hslice in
/-- **Unique projection factorization in pointed Mumford rigidity**: there exists a unique morphism
`ψ : Y ⟶ Z` satisfying `pullback.snd (X ↘ Spec K) (Y ↘ Spec K) ≫ ψ = Φ`, and `ψ` lies over `Spec K`.
-/
theorem existsUnique_snd_comp_eq_of_slice :
    ∃! ψ : Y ⟶ Z, pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ≫ ψ = Φ ∧
      Hom.IsOver ψ (Spec (.of K)) := by
  let secY : Y ⟶ pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) :=
    pullback.lift ((Y ↘ Spec (.of K)) ≫ x₀) (𝟙 Y)
      (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])
  have hfac : pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) ≫ (secY ≫ Φ) = Φ :=
    (eq_snd_comp_lift_comp_of_slice K Φ hΦ x₀ hx₀ y₀ hy₀ z₀ hz₀ hslice).symm
  have hOver : Hom.IsOver (secY ≫ Φ) (Spec (.of K)) := by
    rw [Hom.isOver_iff, Category.assoc, hΦ, pullback.lift_snd_assoc, Category.id_comp]
  refine ⟨secY ≫ Φ, ⟨hfac, hOver⟩, fun ψ hψ ↦ ?_⟩
  calc ψ = (secY ≫ pullback.snd _ _) ≫ ψ := by
        dsimp [secY]; rw [pullback.lift_snd, Category.id_comp]
    _ = secY ≫ Φ := by rw [Category.assoc, hψ.1]
end PointedRigidity

section QuotientDescent
variable (K : Type u) [Field K] {X T : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [Scheme.Over T (Spec (.of K))]

/-- **Universal structure-sheaf pushforward isomorphism along `pr₂`**: if `X` is universally
closed, quasi-separated, geometrically reduced, and geometrically connected over `K`, then for
every `K`-scheme `T` and every open `U : T.Opens`, `pr₂.app U` is an isomorphism. -/
theorem isIso_pullbackSnd_app [UniversallyClosed (X ↘ Spec (.of K))]
    [QuasiSeparated (X ↘ Spec (.of K))] [GeometricallyReduced (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))] (U : T.Opens) :
    IsIso ((pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K))).app U) := by
  have hfst : IsIso ((pullback.fst (T ↘ Spec (.of K)) (X ↘ Spec (.of K))).app U) :=
    Hom.isIso_app_pullback_fst_of_geometricallyReduced_of_geometricallyConnected
      (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) U
  let s := pullbackSymmetry (X ↘ Spec (.of K)) (T ↘ Spec (.of K))
  have hs : IsIso (s.hom.app (pullback.fst (T ↘ Spec (.of K)) (X ↘ Spec (.of K)) ⁻¹ᵁ U)) :=
    inferInstance
  have hcomp : IsIso ((s.hom ≫ pullback.fst (T ↘ Spec (.of K)) (X ↘ Spec (.of K))).app U) := by
    rw [Hom.comp_app]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hfst hs
  rwa [pullbackSymmetry_hom_comp_fst] at hcomp

variable [IsProper (X ↘ Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))]

/-- When `X` is proper and geometrically integral over `K`, `pr₂ : X ×_K T ⟶ T` is proper,
surjective, a topological quotient map, and an isomorphism on sections over every `U : T.Opens`. -/
theorem isQuotientMap_pullbackSnd :
    let pr₂ := pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K))
    IsProper pr₂ ∧ Surjective pr₂ ∧ IsQuotientMap pr₂ ∧ ∀ U : T.Opens, IsIso (pr₂.app U) := by
  intro pr₂
  exact ⟨inferInstance, inferInstance, pr₂.isClosedMap.isQuotientMap pr₂.continuous pr₂.surjective,
    isIso_pullbackSnd_app K⟩

/-- **Universal quotient descent along `pr₂` (exact `iff`)**: for `X` proper and geometrically
integral over `K`, an arbitrary `K`-scheme `T`, and an arbitrary scheme `Z`, a morphism
`Φ : X ×_K T ⟶ Z` factors through `pr₂ : X ×_K T ⟶ T` iff `Function.FactorsThrough Φ pr₂`. -/
theorem exists_pullbackSnd_comp_eq_iff_factorsThrough {Z : Scheme.{u}}
    (Φ : pullback (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ⟶ Z) :
    (∃ ψ : T ⟶ Z, pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ≫ ψ = Φ) ↔
      Function.FactorsThrough Φ (pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K))) := by
  let pr₂ := pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K))
  refine ⟨fun ⟨ψ, hψ⟩ x y hxy ↦ by rw [← hψ, Hom.comp_apply, Hom.comp_apply, hxy], fun hft ↦ ?_⟩
  obtain ⟨ψ, hψ, -⟩ := pr₂.existsUnique_comp_eq_of_universallyClosed (isIso_pullbackSnd_app K) Φ hft
  exact ⟨ψ, hψ⟩

/-- **Unique descent along `pr₂`**: when `Function.FactorsThrough Φ pr₂` holds, there exists a
unique morphism `ψ : T ⟶ Z` satisfying `pr₂ ≫ ψ = Φ`. -/
theorem existsUnique_pullbackSnd_comp_eq_of_factorsThrough {Z : Scheme.{u}}
    (Φ : pullback (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ⟶ Z)
    (hft : Function.FactorsThrough Φ (pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K)))) :
    ∃! ψ : T ⟶ Z, pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ≫ ψ = Φ :=
  (pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K))).existsUnique_comp_eq_of_universallyClosed
    (isIso_pullbackSnd_app K) Φ hft

/-- Descent along `pr₂` preserves morphisms over `Spec (.of K)`. -/
theorem isOver_of_pullbackSnd_comp_eq {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of K))]
    {Φ : pullback (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ⟶ Z} {ψ : T ⟶ Z}
    (hψ : pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ≫ ψ = Φ)
    (hΦ : Φ ≫ (Z ↘ Spec (.of K)) =
      pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ≫ (T ↘ Spec (.of K))) :
    Hom.IsOver ψ (Spec (.of K)) := by
  let pr₂ := pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K))
  have hq : IsQuotientMap pr₂ := pr₂.isClosedMap.isQuotientMap pr₂.continuous pr₂.surjective
  have hc : ∀ U : T.Opens, IsIso (pr₂.app U) := isIso_pullbackSnd_app K
  have hft := (exists_pullbackSnd_comp_eq_iff_factorsThrough K Φ).mp ⟨ψ, hψ⟩
  rw [Hom.isOver_iff, pr₂.eq_descOfIsQuotientMap hq hc Φ hft hψ]
  exact pr₂.descOfIsQuotientMap_comp_eq hq hc Φ hft hΦ

/-- **Unpointed projection factorization into quasi-affine targets**: for any proper geometrically
integral `K`-scheme `X`, any `K`-scheme `T`, and any quasi-affine scheme `W`, every scheme morphism
`Ψ : X ×_K T ⟶ W` factors uniquely through `pr₂ : X ×_K T ⟶ T`. -/
theorem existsUnique_pullbackSnd_comp_eq_of_isQuasiAffine {W : Scheme.{u}} [W.IsQuasiAffine]
    (Ψ : pullback (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ⟶ W) :
    ∃! ψ : T ⟶ W, pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ≫ ψ = Ψ := by
  let pr₂ := pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K))
  have : IsIso pr₂.appTop := isIso_pullbackSnd_app K ⊤
  let ψ₁ : T ⟶ Spec Γ(W, ⊤) := T.toSpecΓ ≫ Spec.map (Ψ.appTop ≫ inv pr₂.appTop)
  have hψ₁ : pr₂ ≫ ψ₁ = Ψ ≫ W.toSpecΓ := by
    dsimp only [ψ₁]
    rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← Scheme.toSpecΓ_naturality]
  have hrange : Set.range ψ₁ ⊆ Set.range W.toSpecΓ := by
    rintro _ ⟨t, rfl⟩; obtain ⟨z, rfl⟩ := pr₂.surjective t
    have hz : (pr₂ ≫ ψ₁) z = (Ψ ≫ W.toSpecΓ) z := congr($hψ₁ z)
    rw [Hom.comp_apply, Hom.comp_apply] at hz; exact ⟨Ψ z, hz.symm⟩
  have hfac : pr₂ ≫ IsOpenImmersion.lift W.toSpecΓ ψ₁ hrange = Ψ := by
    rw [← cancel_mono W.toSpecΓ, Category.assoc, IsOpenImmersion.lift_fac, hψ₁]
  exact existsUnique_pullbackSnd_comp_eq_of_factorsThrough K Ψ
    ((exists_pullbackSnd_comp_eq_iff_factorsThrough K Ψ).mp ⟨_, hfac⟩)

/-- **`K`-morphism unpointed projection factorization into quasi-affine `K`-schemes**: if `W` is a
quasi-affine `K`-scheme and `Ψ : X ×_K T ⟶ W` is a `K`-morphism, there exists a unique `K`-morphism
`ψ : T ⟶ W` satisfying `pr₂ ≫ ψ = Ψ`. -/
theorem existsUnique_pullbackSnd_comp_eq_over_of_isQuasiAffine {W : Scheme.{u}}
    [Scheme.Over W (Spec (.of K))] [W.IsQuasiAffine]
    (Ψ : pullback (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ⟶ W)
    (hΨ : Ψ ≫ (W ↘ Spec (.of K)) =
      pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ≫ (T ↘ Spec (.of K))) :
    ∃! ψ : T ⟶ W, pullback.snd (X ↘ Spec (.of K)) (T ↘ Spec (.of K)) ≫ ψ = Ψ ∧
      Hom.IsOver ψ (Spec (.of K)) := by
  obtain ⟨ψ, hfac, huniq⟩ := existsUnique_pullbackSnd_comp_eq_of_isQuasiAffine K Ψ
  exact ⟨ψ, ⟨hfac, isOver_of_pullbackSnd_comp_eq K hfac hΨ⟩, fun ψ' hψ' ↦ huniq ψ' hψ'.1⟩
end QuotientDescent

/-! ### Part 4: `[Nontrivial]` witnesses and properness counterexample on `𝔸¹_K` -/

section Witnesses
variable (K : Type u) [Field K]

/-- Over any field `K`, the projective line `Proj (Sym_K (Fin 2 → K))` is `[Nontrivial]`, a smooth
projective variety of algebraic dimension `1` (hence `IsCurveOver K`), and not quasi-affine. -/
theorem isSmoothProjectiveVarietyOver_and_isCurveOver_proj_fin_two :
    let P1 := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
    Nontrivial P1 ∧ P1.IsSmoothProjectiveVarietyOver K ∧ P1.IsCurveOver K ∧ ¬ P1.IsQuasiAffine := by
  intro P1
  have hfin : Module.finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun K
  have : Nontrivial (Fin 2 → K) := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have hnt := TauCeti.SymmetricAlgebra.nontrivial_proj_of_two_le_finrank K (Fin 2 → K) (by omega)
  have hdim : P1.varietyDim K = 1 := by rw [TauCeti.SymmetricAlgebra.varietyDim_proj, hfin]
  have hcurve : P1.IsCurveOver K :=
    (isProperVarietyOver_and_varietyDim_eq_one_iff_isCurveOver_of_isIntegral K).mp
      ⟨inferInstance, hdim⟩
  have hnotQA : ¬ P1.IsQuasiAffine := by
    rw [TauCeti.SymmetricAlgebra.isQuasiAffine_proj_iff_finrank_eq_one, hfin]; omega
  exact ⟨hnt, inferInstance, hcurve, hnotQA⟩

/-- Over any field `K`, the projective line `Proj (Sym_K (Fin 2 → K))` is `[Nontrivial]`, a
projective, proper, and smooth proper variety over `K`, and not a quasi-affine variety over `K`. -/
theorem isSmoothProperVarietyOver_and_not_isQuasiAffineVarietyOver_proj_fin_two :
    let P1 := Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
    Nontrivial P1 ∧ P1.IsProjectiveVarietyOver K ∧ P1.IsProperVarietyOver K ∧
      P1.IsSmoothProperVarietyOver K ∧ ¬ P1.IsQuasiAffineVarietyOver K := by
  intro P1
  obtain ⟨hnt, hSP, -, hnotQA⟩ :=
    isSmoothProjectiveVarietyOver_and_isCurveOver_proj_fin_two K
  let _ := hSP
  exact ⟨hnt, inferInstance, inferInstance, inferInstance, fun hQA ↦ hnotQA hQA.toIsQuasiAffine⟩

/-- Over any field `K`, the affine line `Spec (.of (Polynomial K))` is `[Nontrivial]` and a
quasi-projective variety over `K`, yet is *not* a projective variety over `K`. -/
theorem isQuasiProjectiveVarietyOver_and_not_isProjectiveVarietyOver_spec_polynomial :
    Nontrivial (Spec (.of (Polynomial K))) ∧
      (Spec (.of (Polynomial K))).IsQuasiProjectiveVarietyOver K ∧
      ¬ (Spec (.of (Polynomial K))).IsProjectiveVarietyOver K :=
  ⟨inferInstance, inferInstance, fun hP ↦ by
    let _ : (Spec (.of (Polynomial K))).IsProjectiveVarietyOver K := hP
    exact not_isProperVarietyOver_spec_polynomial K inferInstance⟩

/-- Over any field `K`, the affine line `Spec (.of (Polynomial K))` is `[Nontrivial]` and a smooth
quasi-projective variety over `K`, yet is *not* a smooth projective variety over `K`. -/
theorem not_isSmoothProjectiveVarietyOver_spec_polynomial :
    ¬ (Spec (.of (Polynomial K))).IsSmoothProjectiveVarietyOver K := fun hSP ↦
  let _ := hSP
  (isQuasiProjectiveVarietyOver_and_not_isProjectiveVarietyOver_spec_polynomial K).2.2 inferInstance

/-- Over any field `K`, the `[Nontrivial]` integral affine `K`-scheme
`Spec (.of (MvPolynomial ℕ K))` is not a quasi-projective variety over `K`. -/
theorem not_isQuasiProjectiveVarietyOver_spec_mvPolynomial_nat :
    Nontrivial (Spec (.of (MvPolynomial ℕ K))) ∧
      ¬ (Spec (.of (MvPolynomial ℕ K))).IsQuasiProjectiveVarietyOver K :=
  ⟨nontrivial_spec_mvPolynomial_nat K, fun hQP ↦
    not_isVarietyOver_spec_mvPolynomial_nat K hQP.toIsVarietyOver⟩

/-- **Sharpness of properness in unpointed projection factorization**: for the smooth,
geometrically integral, `[Nontrivial]` affine variety `X = T = W = Spec (.of (Polynomial K))`
(`𝔸¹_K`, which is not proper over `K`), `pullback.fst : 𝔸¹_K ×_K 𝔸¹_K ⟶ 𝔸¹_K` lies over `Spec K`
into an affine target `W`, yet does *not* factor through `pullback.snd : 𝔸¹_K ×_K 𝔸¹_K ⟶ 𝔸¹_K`. -/
theorem not_exists_pullbackSnd_comp_eq_fst_spec_polynomial :
    let A1 : Scheme.{u} := Spec (.of (Polynomial K))
    Nontrivial A1 ∧ GeometricallyIntegral (A1 ↘ Spec (.of K)) ∧ A1.IsAffineVarietyOver K ∧
      ¬ ∃ ψ : A1 ⟶ A1,
        pullback.snd (A1 ↘ Spec (.of K)) (A1 ↘ Spec (.of K)) ≫ ψ =
          pullback.fst (A1 ↘ Spec (.of K)) (A1 ↘ Spec (.of K)) := by
  intro A1
  have hGI : GeometricallyIntegral (A1 ↘ Spec (.of K)) :=
    (instIsGeometricallyIntegralVarietyOverSpecPolynomial K).toGeometricallyIntegral
  refine ⟨inferInstance, hGI, isAffineVarietyOver_spec_polynomial K, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  let x0 : Spec (.of K) ⟶ A1 := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
  let x1 : Spec (.of K) ⟶ A1 := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 1))
  have hx (c : K) : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫
      (A1 ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    rw [specOverSpec_over, ← Spec.map_comp, ← Spec.map_id]; congr 1; ext a; simp
  let p00 := pullback.lift x0 x0 ((hx 0).trans (hx 0).symm)
  let p10 := pullback.lift x1 x0 ((hx 1).trans (hx 0).symm)
  have heq : x0 = x1 :=
    (pullback.lift_fst _ _ _).symm.trans <| (congrArg (p00 ≫ ·) hψ.symm).trans <|
      (pullback.lift_snd_assoc _ _ _ _).trans <| (pullback.lift_snd_assoc _ _ _ _).symm.trans <|
        (congrArg (p10 ≫ ·) hψ).trans (pullback.lift_fst _ _ _)
  have hval := congr($(Spec.map_injective heq) Polynomial.X)
  dsimp only [x0, x1] at hval
  simp at hval
end Witnesses
end AlgebraicGeometry.Scheme
end
