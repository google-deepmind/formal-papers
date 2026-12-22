module

public import PaperLib.AlgebraicGeometry.Compactification.Permanence
public import PaperLib.AlgebraicGeometry.IdealSheaf.FiniteType
public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
public import TauCeti.AlgebraicGeometry.Compactification.AffineLine
public import TauCeti.AlgebraicGeometry.IdealSheaf.FiniteType
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Coproduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.ReesAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Spreading

import PaperLib.AlgebraicGeometry.Descent.Contraction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Characterization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.RelativeProj.ClosedImmersion
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Projective Morphisms, Quasi-Projective Compactifications, and Blowup Projectivity

Building on `PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle`, this module proves
affine-base equivalences (`Scheme.IsProjectiveOver` and `MvPolynomial` projective space),
schematic-closure open-in-projective factorizations and compactifiability of quasi-projective
morphisms, projectivity of blowups along finite-type quasi-coherent ideal sheaves, permanence and
base-change laws for `IsProjective` and `IsQuasiProjective`, and `[Nontrivial]` field witnesses.

## Main declarations

- `AlgebraicGeometry.isProjective_iff_exists_proj_symmetricAlgebra`,
  `AlgebraicGeometry.Scheme.isProjectiveOver_iff_isProjective`,
  `AlgebraicGeometry.isProjective_iff_exists_proj_mvPolynomial`
- `AlgebraicGeometry.isQuasiProjective_iff_exists_isOpenImmersion_isProjective`,
  `AlgebraicGeometry.isCompactifiable_of_isQuasiProjective`,
  `AlgebraicGeometry.isSeparated_of_isQuasiProjective`
- `AlgebraicGeometry.Scheme.IdealSheafData.blowupToProjectiveBundle`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isProjective_blowupToBase`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isProjective_blowupToBase_of_fg`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isProjective_blowupToBase_of_isLocallyNoetherian`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isIso_blowupToBase_top`
- `AlgebraicGeometry.IsProjective.pullback_snd_of_isOpenImmersion`,
  `AlgebraicGeometry.IsProjective.pullback_snd_spec_algebraMap`,
  `AlgebraicGeometry.IsQuasiProjective.pullback_snd_of_isOpenImmersion`,
  `AlgebraicGeometry.IsQuasiProjective.pullback_snd_spec_algebraMap`
-/

public section

open CategoryTheory Limits Opposite DirectSum

universe u

namespace AlgebraicGeometry

/-! ### Affine-base characterization -/

section AffineCharacterization

/-- Over `Spec R`, a morphism `f : X ⟶ Spec R` is projective if and only if `X` embeds as a closed
`Spec R`-subscheme of `Proj (Sym_R M)` for some finite `R`-module `M`. -/
theorem isProjective_iff_exists_proj_symmetricAlgebra {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) :
    IsProjective f ↔
      ∃ (M : Type u) (_ : AddCommMonoid M) (_ : Module R M) (_ : Module.Finite R M)
        (i : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)),
        IsClosedImmersion i ∧ i ≫ TauCeti.SymmetricAlgebra.projToSpec R M = f := by
  constructor
  · rintro ⟨E, hE, i, hi, rfl⟩
    let Emod : (Spec (.of R)).Modules := E.obj
    let M : ModuleCat.{u} R := (moduleSpecΓFunctor (R := .of R)).obj Emod
    have : Emod.IsQuasicoherent := E.property; have : Emod.IsFiniteType := hE
    let eE : (⟨tilde (R := .of R) M, inferInstance⟩ :
        TauCeti.AlgebraicGeometry.QuasicoherentSheaf (Spec (.of R))) ≅ E :=
      ObjectProperty.isoMk _ (@asIso (Spec (.of R)).Modules _ _ _ Emod.fromTildeΓ
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent Emod))
    let isoP := Scheme.projectiveBundleCongr eE ≪≫ Scheme.projectiveBundleSpecIso R M
    refine ⟨M, inferInstance, inferInstance, Scheme.Modules.finite_moduleSpecΓ Emod,
      i ≫ isoP.hom, inferInstance, ?_⟩
    simp only [isoP, Iso.trans_hom, Category.assoc, Scheme.projectiveBundleSpecIso_hom_projToSpec,
      Scheme.projectiveBundleCongr_hom_toBase]
  · rintro ⟨M, _, _, hMfin, i, hi, rfl⟩
    let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
    have : (tilde (R := .of R) (ModuleCat.of R M)).IsFiniteType :=
      (ModuleCat.isFiniteType_tilde_iff (R := .of R) (ModuleCat.of R M)).mpr hMfin
    refine ⟨⟨tilde (R := .of R) (ModuleCat.of R M), inferInstance⟩, this,
      i ≫ (Scheme.projectiveBundleSpecModuleIso R M).inv, inferInstance, ?_⟩
    rw [Category.assoc, Scheme.projectiveBundleSpecModuleIso_inv_toBase]

/-- A scheme `X` over `Spec R` satisfies `X.IsProjectiveOver R` if and only if its structure
morphism `X ↘ Spec R` satisfies `IsProjective`. -/
theorem Scheme.isProjectiveOver_iff_isProjective (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] : X.IsProjectiveOver R ↔ IsProjective (X ↘ Spec (.of R)) := by
  rw [isProjective_iff_exists_proj_symmetricAlgebra]
  exact ⟨fun ⟨M, h1, h2, h3, i, hi, hio⟩ ↦ ⟨M, h1, h2, h3, i, hi, hio.comp_over⟩,
    fun ⟨M, h1, h2, h3, i, hi, hio⟩ ↦ ⟨⟨M, h1, h2, h3, i, hi, ⟨hio⟩⟩⟩⟩

namespace Scheme.IsProjectiveOver

/-- Every scheme projective over `R` has a projective structure morphism to `Spec R`. -/
instance isProjective (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] : IsProjective (X ↘ Spec (.of R)) :=
  (Scheme.isProjectiveOver_iff_isProjective R X).mp inferInstance

end Scheme.IsProjectiveOver

/-- If `X ↘ Spec R` is projective, then `X` is projective over `R`. -/
theorem IsProjective.isProjectiveOver (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [IsProjective (X ↘ Spec (.of R))] : X.IsProjectiveOver R :=
  (Scheme.isProjectiveOver_iff_isProjective R X).mpr inferInstance

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def projSymFinIsoMvPolynomial (R : Type u) [CommRing R] (n : ℕ) :
    Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  let b := Pi.basisFun R (Fin (n + 1))
  Proj.mapIso
    { __ := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingHom
      map_mem := fun {d q} hq ↦ (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _ b d
        ((SymmetricAlgebra.equivMvPolynomial b).symm q)).mp <| by
          rw [AlgEquiv.apply_symm_apply]; exact (MvPolynomial.mem_homogeneousSubmodule d q).mp hq }
    { __ := (SymmetricAlgebra.equivMvPolynomial b).toRingHom
      map_mem := fun {d p} hp ↦ (MvPolynomial.mem_homogeneousSubmodule d _).mpr
        ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _ b d p).mpr hp) }
    (SymmetricAlgebra.equivMvPolynomial b).symm_apply_apply
    (SymmetricAlgebra.equivMvPolynomial b).apply_symm_apply

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma projSymFinIsoMvPolynomial_hom_toSpecCoeff (R : Type u) [CommRing R] (n : ℕ) :
    (projSymFinIsoMvPolynomial R n).hom ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) =
      TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 1) → R) := by
  rw [← Proj.toSpecCoeff_homogeneousSubmodule]
  refine (congrArg (· ≫ _) (Proj.mapIso_hom _ _ _ _)).trans
    (Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext ?_)
  rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
    SetLike.GradeZero.coe_algebraMap]
  exact (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (n + 1)))).symm.commutes r

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Over `Spec R`, a morphism `f : X ⟶ Spec R` is projective if and only if there exists `n : ℕ`
and a closed `Spec R`-immersion `X ⟶ Proj R[T₀, …, Tₙ]` into standard projective `n`-space. -/
theorem isProjective_iff_exists_proj_mvPolynomial {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) :
    IsProjective f ↔
      ∃ (n : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
        IsClosedImmersion i ∧
          i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) = f := by
  rw [isProjective_iff_exists_proj_symmetricAlgebra]; constructor
  · rintro ⟨M, _, _, hMfin, i, hi, rfl⟩
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
    let π : (Fin (n + 1) → R) →ₗ[R] M := g.comp (LinearMap.funLeft R R (Fin.castLE (Nat.le_succ n)))
    have hπ : Function.Surjective π := fun m ↦ by
      obtain ⟨v, rfl⟩ := hg m
      refine ⟨fun j ↦ if h : j.val < n then v ⟨j.val, h⟩ else 0, congrArg g (funext fun k ↦ ?_)⟩
      change (if h : k.val < n then v ⟨k.val, h⟩ else 0) = v k
      split_ifs with hk; · rfl
      exact absurd k.isLt hk
    have hsurj : Function.Surjective (SymmetricAlgebra.gradedMap R π) := fun b ↦ by
      have htop : Algebra.adjoin R (Set.range (SymmetricAlgebra.ι R M ∘ π)) ≤
          (SymmetricAlgebra.map R π).range := Algebra.adjoin_le <| by
        rintro _ ⟨v, rfl⟩; exact ⟨SymmetricAlgebra.ι R _ v, SymmetricAlgebra.map_apply_ι R π v⟩
      rw [hπ.range_comp, SymmetricAlgebra.adjoin_range_ι] at htop
      obtain ⟨a, ha⟩ := htop Algebra.mem_top
      exact ⟨a, (SymmetricAlgebra.gradedMap_apply R π a).trans ha⟩
    let mProj := Proj.map (SymmetricAlgebra.gradedMap R π)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj)
    have : IsClosedImmersion mProj := Proj.isClosedImmersion_map _ _ hsurj
    refine ⟨n, i ≫ mProj ≫ (projSymFinIsoMvPolynomial R n).hom, inferInstance, ?_⟩
    rw [Category.assoc, Category.assoc, projSymFinIsoMvPolynomial_hom_toSpecCoeff,
      ← Proj.toSpecCoeff_homogeneousSubmodule, ← Proj.toSpecCoeff_homogeneousSubmodule]
    exact congrArg (i ≫ ·) <| Proj.map_toSpecCoeff (f := SymmetricAlgebra.gradedMap R π)
      (hf := HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj)
      (hR := fun r ↦ Subtype.ext <| by
        rw [GradedRingHom.gradedZeroRingHom_apply_coe, SymmetricAlgebra.gradedMap_apply,
          SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap, AlgHom.commutes])
  · rintro ⟨n, i, hi, rfl⟩
    refine ⟨Fin (n + 1) → R, inferInstance, inferInstance, inferInstance,
      i ≫ (projSymFinIsoMvPolynomial R n).inv, inferInstance, ?_⟩
    rw [Category.assoc, (projSymFinIsoMvPolynomial R n).inv_comp_eq.mpr
      (projSymFinIsoMvPolynomial_hom_toSpecCoeff R n).symm]

end AffineCharacterization

/-! ### Schematic-closure compactification of quasi-projective morphisms -/

/-- Composing a quasi-compact open immersion with a projective morphism is quasi-projective. -/
theorem IsQuasiProjective.of_isOpenImmersion_isProjective {X Y S : Scheme.{u}}
    (j : X ⟶ Y) (p : Y ⟶ S) [IsOpenImmersion j] [QuasiCompact j] [hp : IsProjective p] :
    IsQuasiProjective (j ≫ p) where
  exists_isImmersion := by
    obtain ⟨E, hE, i, _, rfl⟩ := hp.exists_isClosedImmersion
    exact ⟨E, hE, j ≫ i, inferInstance, Category.assoc _ _ _⟩

/-- **Schematic-closure compactification characterization**: a morphism `f : X ⟶ S` is
quasi-projective if and only if `f` factors as `j ≫ p` where `j : X ⟶ Y` is a quasi-compact,
scheme-theoretically dominant, topologically dense open immersion and `p : Y ⟶ S` is projective. -/
theorem isQuasiProjective_iff_exists_isOpenImmersion_isProjective {X S : Scheme.{u}} (f : X ⟶ S) :
    IsQuasiProjective f ↔
      ∃ (Y : Scheme.{u}) (j : X ⟶ Y) (p : Y ⟶ S),
        IsOpenImmersion j ∧ QuasiCompact j ∧ IsSchemeTheoreticallyDominant j ∧
          Dense (Set.range j) ∧ IsProjective p ∧ j ≫ p = f := by
  constructor
  · intro hf
    obtain ⟨E, hE, i, hi, hfac⟩ := hf.exists_isImmersion
    have : QuasiCompact (i ≫ S.projectiveBundleToBase E) := hfac.symm ▸ hf.toQuasiCompact
    have : QuasiCompact i := QuasiCompact.of_comp i (S.projectiveBundleToBase E)
    exact ⟨i.image, i.toImage, i.imageι ≫ S.projectiveBundleToBase E, inferInstance, inferInstance,
      inferInstance, i.toImage.denseRange, ⟨⟨E, hE, i.imageι, inferInstance, rfl⟩⟩, by
      rw [← Category.assoc, i.toImage_imageι, hfac]⟩
  · rintro ⟨Y, j, p, hj, hqc, _, _, hp, rfl⟩
    exact IsQuasiProjective.of_isOpenImmersion_isProjective j p

/-- Every quasi-projective morphism of schemes is compactifiable. -/
instance isCompactifiable_of_isQuasiProjective {X S : Scheme.{u}} (f : X ⟶ S)
    [IsQuasiProjective f] : IsCompactifiable f :=
  let ⟨_, j, p, _, _, _, _, _, h⟩ :=
    (isQuasiProjective_iff_exists_isOpenImmersion_isProjective f).mp ‹_›
  h ▸ ⟨⟨TauCeti.Compactification.ofHom j p rfl⟩⟩

/-- Every quasi-projective morphism of schemes is separated. -/
instance isSeparated_of_isQuasiProjective {X S : Scheme.{u}} (f : X ⟶ S) [IsQuasiProjective f] :
    IsSeparated f := IsCompactifiable.isSeparated f

/-! ### Projectivity of blowups along finite-type ideal sheaves -/

namespace Scheme.IdealSheafData

section BlowupProjective

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The quasi-coherent ideal sheaf `I` packaged as an object of `QuasicoherentSheaf X`. -/
@[expose]
noncomputable def toQuasicoherentSheaf : QuasicoherentSheaf X :=
  ⟨(I.sheaf : SheafOfModules X.ringCatSheaf), inferInstance⟩

/-- Definitional expansion of `Scheme.IdealSheafData.toQuasicoherentSheaf`. -/
theorem toQuasicoherentSheaf_def :
    I.toQuasicoherentSheaf = ⟨(I.sheaf : SheafOfModules X.ringCatSheaf), inferInstance⟩ := rfl

/-- The underlying module sheaf of `I.toQuasicoherentSheaf` is `I.sheaf`. -/
@[simp, grind =]
theorem toQuasicoherentSheaf_obj : I.toQuasicoherentSheaf.obj = I.sheaf := rfl

private noncomputable def reesDegreeOneIso :
    GradedQuasicoherentAlgebra.degreeOne.obj I.reesAlgebra ≅ I.toQuasicoherentSheaf :=
  ObjectProperty.isoMk _ (eqToIso
    ((GradedQuasicoherentAlgebra.degree_obj_obj I.reesAlgebra 1).trans
      ((congrFun I.reesAlgebra_obj_X 1).trans (congrArg Scheme.IdealSheafData.sheaf (pow_one I)))))

/-- The canonical morphism `Bl_I(X) ⟶ ℙ_X(I)` induced by the graded algebra surjection
`Sym_{𝒪_X}(I) ↠ ⨁ₙ Iⁿ`. -/
noncomputable def blowupToProjectiveBundle :
    I.blowup ⟶ X.projectiveBundle I.toQuasicoherentSheaf :=
  CommMon.relativeProjMap
    (gradedSymmetricAlgebraLift (𝟙 (GradedQuasicoherentAlgebra.degreeOne.obj I.reesAlgebra))).hom
    (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
      (GradedQuasicoherentAlgebra.grade_subset_range_gradedSymmetricAlgebraLift
        I.reesAlgebra U hU (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp
          I.isGeneratedInDegreeOne_reesAlgebra U hU))) ≫
    (Scheme.projectiveBundleCongr (reesDegreeOneIso I).symm).hom

/-- The canonical embedding `Bl_I(X) ⟶ ℙ_X(I)` is a closed immersion. -/
instance isClosedImmersion_blowupToProjectiveBundle :
    IsClosedImmersion I.blowupToProjectiveBundle :=
  @IsClosedImmersion.comp _ _ _ _ _
    (GradedQuasicoherentAlgebra.isClosedImmersion_relativeProjMap_gradedSymmetricAlgebraLift
      I.reesAlgebra I.isGeneratedInDegreeOne_reesAlgebra)
    (Scheme.isClosedImmersion_projectiveBundleCongr_hom _)

/-- `blowupToProjectiveBundle` commutes with the projections to the base scheme `X`. -/
@[reassoc (attr := simp)]
theorem blowupToProjectiveBundle_toBase :
    I.blowupToProjectiveBundle ≫ X.projectiveBundleToBase I.toQuasicoherentSheaf = I.blowupToBase :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Scheme.projectiveBundleCongr_hom_toBase (reesDegreeOneIso I).symm)).trans
    (CommMon.relativeProjMap_relativeProjToBase _ _))

/-- **Projectivity of blowups**: for any quasi-coherent ideal sheaf `I` of finite type on `X`, the
blowup `Bl_I(X) ⟶ X` is projective. -/
instance isProjective_blowupToBase [I.sheaf.IsFiniteType] : IsProjective I.blowupToBase :=
  ⟨⟨I.toQuasicoherentSheaf, ‹_›, I.blowupToProjectiveBundle, inferInstance,
    I.blowupToProjectiveBundle_toBase⟩⟩

/-- If `I.ideal U` is finitely generated on every affine open `U` of `X`, then `Bl_I(X) ⟶ X` is
projective. -/
theorem isProjective_blowupToBase_of_fg (hI : ∀ U : X.affineOpens, (I.ideal U).FG) :
    IsProjective I.blowupToBase :=
  have : I.sheaf.IsFiniteType := (I.isFiniteType_sheaf_iff).mpr hI; inferInstance

/-- On a locally Noetherian scheme `X`, every blowup along a quasi-coherent ideal is projective. -/
instance isProjective_blowupToBase_of_isLocallyNoetherian [IsLocallyNoetherian X] :
    IsProjective I.blowupToBase := inferInstance

/-- The inverse image ideal sheaf `(I.comap I.blowupToBase).sheaf` on `Bl_I(X)` is invertible. -/
instance isInvertible_comap_blowupToBase_sheaf :
    SheafOfModules.isInvertible I.blowup (I.comap I.blowupToBase).sheaf :=
  I.isEffectiveCartier_comap_blowupToBase.isInvertible_sheaf

/-- Every twisting sheaf `𝒪_{Bl_I(X)}(n)` on `Bl_I(X)` is invertible. -/
instance isInvertible_blowup_twistingSheaf (n : ℤ) :
    SheafOfModules.isInvertible I.blowup (I.reesAlgebra.obj.relativeProjTwistingSheaf n) :=
  CommMon.isInvertible_relativeProjTwistingSheaf _ I.isGeneratedInDegreeOne_reesAlgebra n

/-- The blowup of any scheme `X` along the unit ideal sheaf `⊤` is an isomorphism. -/
instance isIso_blowupToBase_top (X : Scheme.{u}) : IsIso (⊤ : X.IdealSheafData).blowupToBase :=
  ((⊤ : X.IdealSheafData).isIso_blowupToBase_iff).mpr (isEffectiveCartier_top X)

end BlowupProjective

end Scheme.IdealSheafData

/-! ### Permanence properties and base change -/

section Permanence

private noncomputable def pullbackMapFst {X P S' S : Scheme.{u}}
    (i : X ⟶ P) (p : P ⟶ S) (g : S' ⟶ S) : pullback (i ≫ p) g ⟶ pullback p g :=
  pullback.map (i ≫ p) g p g i (𝟙 S') (𝟙 S) (Category.comp_id _) (by simp)

private lemma isPullback_pullbackMapFst {X P S' S : Scheme.{u}}
    (i : X ⟶ P) (p : P ⟶ S) (g : S' ⟶ S) :
    IsPullback (pullback.fst (i ≫ p) g) (pullbackMapFst i p g) i (pullback.fst p g) :=
  (IsPullback.of_right (by simpa [pullbackMapFst] using (IsPullback.of_hasPullback (i ≫ p) g).flip)
    (by simp [pullbackMapFst]) (IsPullback.of_hasPullback p g).flip).flip

private lemma pullbackMapFst_snd {X P S' S : Scheme.{u}} (i : X ⟶ P) (p : P ⟶ S) (g : S' ⟶ S) :
    pullbackMapFst i p g ≫ pullback.snd p g = pullback.snd (i ≫ p) g := by simp [pullbackMapFst]

/-- Precomposing a projective morphism with a closed immersion yields a projective morphism. -/
theorem IsProjective.comp_closedImmersion {Z X S : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ S)
    [IsClosedImmersion g] [hf : IsProjective f] : IsProjective (g ≫ f) := by
  obtain ⟨E, hE, i, _, rfl⟩ := hf.exists_isClosedImmersion
  exact ⟨⟨E, hE, g ≫ i, inferInstance, Category.assoc _ _ _⟩⟩

/-- Precomposing a quasi-projective morphism with a quasi-compact immersion is quasi-projective. -/
theorem IsQuasiProjective.comp_immersion {Z X S : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ S)
    [IsImmersion g] [QuasiCompact g] [hf : IsQuasiProjective f] : IsQuasiProjective (g ≫ f) := by
  have : LocallyOfFiniteType g := by rw [← g.toImage_imageι]; infer_instance
  obtain ⟨E, hE, i, _, rfl⟩ := hf.exists_isImmersion
  exact { exists_isImmersion := ⟨E, hE, g ≫ i, inferInstance, Category.assoc _ _ _⟩ }

section OpenImmersionBaseChange

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
  (pullbackGradedSections pullbackGradedSections_algebraMap pullbackGradedSectionsGradedHom
    pullbackGradedSectionsGradedHom_apply
    restrictGradedSectionsGradedHom_comp_pullbackGradedSectionsGradedHom
    pullbackGradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom
    isPushout_pullbackGradedSections adjoin_gradedSectionsGrading_zero_union_one_eq_top_pullback
    isClosedImmersion_relativeProjMap_gradedSymmetricAlgebraLift
    grade_subset_range_gradedSymmetricAlgebraLift)

private noncomputable def gradedRingHomInvOfBijective {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (hbij : Function.Bijective φ) : ℬ →+*ᵍ 𝒜 where
  __ := (RingEquiv.ofBijective φ.toRingHom hbij).symm.toRingHom
  map_mem {n y} hy := by
    let e := RingEquiv.ofBijective φ.toRingHom hbij
    have hφe : φ (e.symm y) = y := e.apply_symm_apply y
    have hx : (DirectSum.decompose 𝒜 (e.symm y) n : A) = e.symm y := hbij.1 <| by
      rw [GradedRingHom.map_directSumDecompose, hφe, DirectSum.decompose_of_mem_same ℬ hy]
    exact hx ▸ SetLike.coe_mem (DirectSum.decompose 𝒜 (e.symm y) n)

section OpenPullbackAux

variable {S' S : Scheme.{u}} (g : S' ⟶ S) [IsOpenImmersion g] (A : GradedQuasicoherentAlgebra S)

private def openMapSite (V : S'.AffineZariskiSite) : S.AffineZariskiSite :=
  ⟨g ''ᵁ V.toOpens, (g.isAffineOpen_iff_of_isOpenImmersion).mpr V.property⟩

private noncomputable def openPullbackChartGradedHom (V : S'.AffineZariskiSite) :
    A.obj.gradedSectionsGrading (openMapSite g V).toOpens →+*ᵍ
      (((GradedQuasicoherentAlgebra.pullback g).obj A).obj).gradedSectionsGrading V.toOpens :=
  pullbackGradedSectionsGradedHom g A (U := (openMapSite g V).toOpens)
    (g.preimage_image_eq V.toOpens).symm.le

private lemma bijective_openPullbackChartGradedHom (V : S'.AffineZariskiSite) :
    Function.Bijective (openPullbackChartGradedHom g A V) := by
  have heq : g ⁻¹ᵁ (openMapSite g V).toOpens = V.toOpens := g.preimage_image_eq V.toOpens
  have hVU : V.toOpens ≤ g ⁻¹ᵁ (openMapSite g V).toOpens := heq.symm.le
  have happ : IsIso (g.appLE (openMapSite g V).toOpens V.toOpens hVU) := by
    rw [Scheme.Hom.appLE, show homOfLE hVU = eqToHom heq.symm from Subsingleton.elim _ _]
    have : IsIso (g.app (openMapSite g V).toOpens) :=
      g.isIso_app (g ''ᵁ V.toOpens) (Set.image_subset_range _ _)
    infer_instance
  have hiso : IsIso (CommRingCat.ofHom (pullbackGradedSections g A hVU)) :=
    (isPushout_pullbackGradedSections g A hVU
        (openMapSite g V).property V.property).isIso_inr_of_isIso happ
  have hfun : ⇑(openPullbackChartGradedHom g A V) =
      ⇑(CommRingCat.ofHom (pullbackGradedSections g A hVU)) :=
    funext (pullbackGradedSectionsGradedHom_apply g A hVU)
  exact hfun ▸ ConcreteCategory.bijective_of_isIso _

private noncomputable def openPullbackChartIso (V : S'.AffineZariskiSite) :
    Proj ((((GradedQuasicoherentAlgebra.pullback g).obj A).obj).gradedSectionsGrading V.toOpens) ≅
      Proj (A.obj.gradedSectionsGrading (openMapSite g V).toOpens) :=
  let φ := openPullbackChartGradedHom g A V; let hbij := bijective_openPullbackChartGradedHom g A V
  Proj.mapIso φ (gradedRingHomInvOfBijective φ hbij)
    (RingEquiv.ofBijective φ.toRingHom hbij).apply_symm_apply
    (RingEquiv.ofBijective φ.toRingHom hbij).symm_apply_apply

private lemma openPullbackChartIso_hom (V : S'.AffineZariskiSite) :
    (openPullbackChartIso g A V).hom = Proj.map (openPullbackChartGradedHom g A V)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (bijective_openPullbackChartGradedHom g A V).2) :=
  Proj.mapIso_hom _ _ _ _

private noncomputable def openPullbackProjHom :
    (((GradedQuasicoherentAlgebra.pullback g).obj A).obj).relativeProj ⟶ A.obj.relativeProj :=
  colimit.desc (((GradedQuasicoherentAlgebra.pullback g).obj A).obj).relativeProjGluingData.functor
    { pt := A.obj.relativeProj
      ι :=
        { app (V : S'.AffineZariskiSite) :=
            (openPullbackChartIso g A V).hom ≫ A.obj.relativeProjCover.f (openMapSite g V)
          naturality := fun {V₁ V₂ : S'.AffineZariskiSite} i ↦ by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]; rw [Category.comp_id]
            obtain ⟨s, hs⟩ := leOfHom i
            let j : openMapSite g V₁ ⟶ openMapSite g V₂ := homOfLE ⟨(g.appIso V₂.toOpens).inv s, by
              change S.basicOpen _ = g ''ᵁ V₁.toOpens; rw [← hs]
              exact (Scheme.image_basicOpen g s).symm⟩
            refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_)
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                (colimit.w A.obj.relativeProjGluingData.functor j))))
            rw [openPullbackChartIso_hom, openPullbackChartIso_hom]
            refine (Proj.map_comp _ _ _ _).symm.trans (Eq.trans ?_ (Proj.map_comp _ _ _ _))
            refine Proj.map_congr ?_ _ _
            exact (restrictGradedSectionsGradedHom_comp_pullbackGradedSectionsGradedHom g A
              (g.preimage_image_eq V₂.toOpens).symm.le
              ((Scheme.AffineZariskiSite.toOpensFunctor S').map i)).trans
              (pullbackGradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom g A
                ((Scheme.AffineZariskiSite.toOpensFunctor S).map j)
                (g.preimage_image_eq V₁.toOpens).symm.le).symm } }

private lemma projMapIso_hom_toSpecCoeff_aux {R₁ R₂ : CommRingCat.{u}}
    {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] [Algebra R₁ A₁] [Algebra R₂ A₂]
    (𝒜 : ℕ → Submodule R₁ A₁) (ℬ : ℕ → Submodule R₂ A₂) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (φ₀ : R₁ ⟶ R₂) (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒜)
    (hright : Function.RightInverse ψ φ) (hleft : Function.LeftInverse ψ φ)
    (halg : ∀ r : R₁, (φ (algebraMap R₁ A₁ r) : A₂) = algebraMap R₂ A₂ (φ₀ r)) :
    (Proj.mapIso φ ψ hright hleft).hom ≫ Proj.toSpecCoeff 𝒜 =
      Proj.toSpecCoeff ℬ ≫ Spec.map φ₀ := by
  have hring : CommRingCat.ofHom (algebraMap R₁ (𝒜 0)) ≫ CommRingCat.ofHom φ.gradedZeroRingHom =
      φ₀ ≫ CommRingCat.ofHom (algebraMap R₂ (ℬ 0)) :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext <| by
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom,
        CommRingCat.hom_ofHom, RingHom.comp_apply, RingHom.comp_apply,
        GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
        SetLike.GradeZero.coe_algebraMap]
      exact halg r)
  rw [Proj.mapIso_hom, Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc, Proj.toSpecCoeff_def,
    Category.assoc, ← Spec.map_comp, ← Spec.map_comp, hring]

private lemma openPullbackProjHom_toBase :
    openPullbackProjHom g A ≫ A.obj.relativeProjToBase =
      (((GradedQuasicoherentAlgebra.pullback g).obj A).obj).relativeProjToBase ≫ g := by
  let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  refine colimit.hom_ext fun (V : S'.AffineZariskiSite) ↦ ?_
  have he : V.toOpens ≤ g ⁻¹ᵁ (openMapSite g V).toOpens := (g.preimage_image_eq V.toOpens).symm.le
  have hcoeff : (openPullbackChartIso g A V).hom ≫
      Proj.toSpecCoeff (A.obj.gradedSectionsGrading (openMapSite g V).toOpens) =
      Proj.toSpecCoeff (B.obj.gradedSectionsGrading V.toOpens) ≫
        Spec.map (g.appLE (openMapSite g V).toOpens V.toOpens he) :=
    projMapIso_hom_toSpecCoeff_aux (A.obj.gradedSectionsGrading (openMapSite g V).toOpens)
      (B.obj.gradedSectionsGrading V.toOpens) (g.appLE (openMapSite g V).toOpens V.toOpens he)
      (openPullbackChartGradedHom g A V) _ _ _ fun r ↦
        (pullbackGradedSectionsGradedHom_apply g A he _).trans
          (pullbackGradedSections_algebraMap g A he r)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (colimit.ι_desc _ V)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (A.obj.relativeProjCover_f_relativeProjToBase (openMapSite g V))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcoeff).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (IsAffineOpen.SpecMap_appLE_fromSpec g (openMapSite g V).property V.property he)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g)
      (B.obj.relativeProjCover_f_relativeProjToBase V).symm).trans (Category.assoc _ _ _))))))))))

private lemma isPullback_openPullbackProjHom :
    IsPullback ((((GradedQuasicoherentAlgebra.pullback g).obj A).obj).relativeProjToBase)
      (openPullbackProjHom g A) g A.obj.relativeProjToBase := by
  let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  refine Scheme.isPullback_of_openCover B.obj.relativeProjToBase (openPullbackProjHom g A)
    g A.obj.relativeProjToBase (Scheme.AffineZariskiSite.directedCover S')
    fun (V : S'.AffineZariskiSite) ↦ ?_
  have hB := B.obj.isPullback_relativeProjCover V
  have hP := IsPullback.of_hasPullback B.obj.relativeProjToBase V.toOpens.ι
  have hA := A.obj.isPullback_relativeProjCover (openMapSite g V)
  have hrange : Set.range ⇑(V.toOpens.ι ≫ g) = Set.range ⇑(openMapSite g V).toOpens.ι := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]; rfl
  let eOpen := IsOpenImmersion.isoOfRangeEq (V.toOpens.ι ≫ g) (openMapSite g V).toOpens.ι hrange
  have heOpen : eOpen.symm.hom ≫ (V.toOpens.ι ≫ g) = (openMapSite g V).toOpens.ι :=
    IsOpenImmersion.isoOfRangeEq_inv_fac (V.toOpens.ι ≫ g) (openMapSite g V).toOpens.ι hrange
  have hι : B.obj.relativeProjCover.f V ≫ openPullbackProjHom g A =
      (openPullbackChartIso g A V).hom ≫ A.obj.relativeProjCover.f (openMapSite g V) :=
    colimit.ι_desc _ V
  have hchart : IsPullback (Proj.toSpecCoeff (B.obj.gradedSectionsGrading V.toOpens) ≫
      V.property.isoSpec.inv) (B.obj.relativeProjCover.f V ≫ openPullbackProjHom g A)
      (V.toOpens.ι ≫ g) A.obj.relativeProjToBase := by
    refine hA.of_iso (openPullbackChartIso g A V).symm eOpen.symm (Iso.refl _) (Iso.refl _) ?_
      ((Category.comp_id _).trans ((openPullbackChartIso g A V).eq_inv_comp.mpr hι.symm))
      ((Category.comp_id _).trans heOpen.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    have : Mono (V.toOpens.ι ≫ g) := mono_comp _ _
    rw [← cancel_mono (V.toOpens.ι ≫ g), ← cancel_epi (openPullbackChartIso g A V).hom]
    have hL₁ := (congrArg ((openPullbackChartIso g A V).hom ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) heOpen).trans hA.w))).trans
      (Category.assoc _ _ _).symm
    have hL₂ := (congrArg (· ≫ _) hι.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (openPullbackProjHom_toBase g A)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) hB.w.symm).trans (Category.assoc _ _ _)))))
    have hR : (openPullbackChartIso g A V).hom ≫ (((openPullbackChartIso g A V).symm.hom ≫
        (Proj.toSpecCoeff (B.obj.gradedSectionsGrading V.toOpens) ≫ V.property.isoSpec.inv)) ≫
          (V.toOpens.ι ≫ g)) =
        (Proj.toSpecCoeff (B.obj.gradedSectionsGrading V.toOpens) ≫ V.property.isoSpec.inv) ≫
          (V.toOpens.ι ≫ g) := by rw [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    exact (hL₁.trans hL₂).trans hR.symm
  exact hchart.of_iso (hB.flip.isoIsPullback _ _ hP) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (hB.flip.isoIsPullback_hom_snd _ _ hP).symm)
    ((Category.comp_id _).trans
      ((congrArg (· ≫ openPullbackProjHom g A) (hB.flip.isoIsPullback_hom_fst _ _ hP)).symm.trans
        (Category.assoc _ _ _)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

private lemma isGeneratedInDegreeOne_pullback_openImmersion (hA : A.obj.IsGeneratedInDegreeOne) :
    (((GradedQuasicoherentAlgebra.pullback g).obj A).obj).IsGeneratedInDegreeOne := by
  refine CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mpr fun V hV ↦ ?_
  let U : S.Opens := g ''ᵁ V
  have hU : IsAffineOpen U := (g.isAffineOpen_iff_of_isOpenImmersion).mpr hV
  exact adjoin_gradedSectionsGrading_zero_union_one_eq_top_pullback g A
    (g.preimage_image_eq V).symm.le hU hV
    (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hA U hU)

end OpenPullbackAux

private lemma isProjective_pullback_snd_projectiveBundleToBase_of_isOpenImmersion
    {S' S : Scheme.{u}} (g : S' ⟶ S) [IsOpenImmersion g]
    (E : QuasicoherentSheaf S) [E.obj.IsFiniteType] :
    IsProjective (pullback.snd (S.projectiveBundleToBase E) g) := by
  let A := (gradedSymmetricAlgebra S).obj E; let B := (GradedQuasicoherentAlgebra.pullback g).obj A
  let E' := (QuasicoherentSheaf.pullback g).obj E
  have hE' : E'.obj.IsFiniteType := by
    rw [QuasicoherentSheaf.pullback_obj_obj]; exact Scheme.Modules.isFiniteType_pullback g E.obj
  have hBgen := isGeneratedInDegreeOne_pullback_openImmersion g A
    (S.isGeneratedInDegreeOne_gradedSymmetricAlgebra E)
  let eDeg : GradedQuasicoherentAlgebra.degreeOne.obj B ≅ E' :=
    (GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).app A ≪≫
      (QuasicoherentSheaf.pullback g).mapIso ((gradedSymmetricAlgebraDegreeOneIso S).app E)
  let ιB : B.obj.relativeProj ⟶ S'.projectiveBundle E' :=
    CommMon.relativeProjMap (gradedSymmetricAlgebraLift (𝟙 _)).hom
      (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
        (grade_subset_range_gradedSymmetricAlgebraLift B U hU
          (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hBgen U hU))) ≫
      (Scheme.projectiveBundleCongr eDeg.symm).hom
  have hclosedB : IsClosedImmersion ιB := @IsClosedImmersion.comp _ _ _ _ _
    (isClosedImmersion_relativeProjMap_gradedSymmetricAlgebraLift B hBgen)
    (Scheme.isClosedImmersion_projectiveBundleCongr_hom _)
  have hιB : ιB ≫ S'.projectiveBundleToBase E' = B.obj.relativeProjToBase :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Scheme.projectiveBundleCongr_hom_toBase eDeg.symm)).trans
        (CommMon.relativeProjMap_relativeProjToBase _ _))
  have hpb : IsPullback (openPullbackProjHom g A) B.obj.relativeProjToBase
      (S.projectiveBundleToBase E) g := (isPullback_openPullbackProjHom g A).flip
  have hclosedIso : IsClosedImmersion hpb.isoPullback.inv := inferInstance
  exact ⟨⟨E', hE', hpb.isoPullback.inv ≫ ιB, @IsClosedImmersion.comp _ _ _ _ _ hclosedIso hclosedB,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hιB).trans hpb.isoPullback_inv_snd)⟩⟩

namespace IsProjective

/-- Projective morphisms pull back along open immersions (`pullback.snd`). -/
instance pullback_snd_of_isOpenImmersion {X S' S : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) [hf : IsProjective f] [IsOpenImmersion g] :
    IsProjective (pullback.snd f g) := by
  obtain ⟨E, hE, i, hi, rfl⟩ := hf.exists_isClosedImmersion
  let p := S.projectiveBundleToBase E
  have : IsClosedImmersion (pullbackMapFst i p g) :=
    MorphismProperty.of_isPullback (isPullback_pullbackMapFst i p g) hi
  have : IsProjective (pullback.snd p g) :=
    isProjective_pullback_snd_projectiveBundleToBase_of_isOpenImmersion g E
  exact pullbackMapFst_snd i p g ▸
    IsProjective.comp_closedImmersion (pullbackMapFst i p g) (pullback.snd p g)

/-- Projective morphisms pull back along open immersions (`pullback.fst`). -/
instance pullback_fst_of_isOpenImmersion {S' X S : Scheme.{u}}
    (g : S' ⟶ S) (f : X ⟶ S) [IsOpenImmersion g] [IsProjective f] :
    IsProjective (pullback.fst g f) :=
  pullbackSymmetry_hom_comp_snd g f ▸
    IsProjective.comp_closedImmersion (pullbackSymmetry g f).hom (pullback.snd f g)

end IsProjective

end OpenImmersionBaseChange

/-- `IsProjective` is invariant under isomorphisms in the arrow category of schemes. -/
instance respectsIso_isProjective : MorphismProperty.RespectsIso @IsProjective.{u} where
  precomp e _ f hf := IsProjective.comp_closedImmersion e f
  postcomp e _ f hf :=
    let hpb : IsPullback (𝟙 _) (f ≫ e) f (inv e) := IsPullback.of_horiz_isIso ⟨by simp⟩
    hpb.isoPullback_hom_snd ▸
      IsProjective.comp_closedImmersion hpb.isoPullback.hom (pullback.snd f (inv e))

/-- Projectivity is preserved under restriction over any open subscheme `U ⊆ S`. -/
instance isProjective_morphismRestrict {X S : Scheme.{u}} (f : X ⟶ S) [IsProjective f]
    (U : S.Opens) : IsProjective (f ∣_ U) :=
  (isPullback_morphismRestrict f U).flip.isoPullback_hom_snd ▸ IsProjective.comp_closedImmersion
    (isPullback_morphismRestrict f U).flip.isoPullback.hom (pullback.snd f U.ι)

/-- The identity morphism of any scheme `S` is projective (recovered via `Bl_⊤(S) ≅ S`). -/
instance isProjective_id (S : Scheme.{u}) : IsProjective (𝟙 S) :=
  IsIso.inv_hom_id (⊤ : S.IdealSheafData).blowupToBase ▸
    IsProjective.comp_closedImmersion (inv (⊤ : S.IdealSheafData).blowupToBase)
      (⊤ : S.IdealSheafData).blowupToBase

/-- Every isomorphism of schemes is projective. -/
theorem IsProjective.of_isIso {X S : Scheme.{u}} (f : X ⟶ S) [IsIso f] : IsProjective f :=
  Category.comp_id f ▸ IsProjective.comp_closedImmersion f (𝟙 S)

/-- Every closed immersion of schemes is projective. -/
instance isProjective_of_isClosedImmersion {Z S : Scheme.{u}} (f : Z ⟶ S) [IsClosedImmersion f] :
    IsProjective f :=
  Category.comp_id f ▸ IsProjective.comp_closedImmersion f (𝟙 S)

namespace IsQuasiProjective

/-- Quasi-projective morphisms pull back along open immersions (`pullback.snd`). -/
instance pullback_snd_of_isOpenImmersion {X S' S : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) [IsQuasiProjective f] [IsOpenImmersion g] :
    IsQuasiProjective (pullback.snd f g) := by
  obtain ⟨Y, j, p, hj, hqc, _, _, hp, rfl⟩ :=
    (isQuasiProjective_iff_exists_isOpenImmersion_isProjective f).mp ‹_›
  have hsq := isPullback_pullbackMapFst j p g
  have : IsOpenImmersion (pullbackMapFst j p g) := MorphismProperty.of_isPullback hsq hj
  have : QuasiCompact (pullbackMapFst j p g) := MorphismProperty.of_isPullback hsq hqc
  exact pullbackMapFst_snd j p g ▸
    IsQuasiProjective.of_isOpenImmersion_isProjective (pullbackMapFst j p g) (pullback.snd p g)

/-- Quasi-projective morphisms pull back along open immersions (`pullback.fst`). -/
instance pullback_fst_of_isOpenImmersion {S' X S : Scheme.{u}}
    (g : S' ⟶ S) (f : X ⟶ S) [IsOpenImmersion g] [IsQuasiProjective f] :
    IsQuasiProjective (pullback.fst g f) :=
  pullbackSymmetry_hom_comp_snd g f ▸
    IsQuasiProjective.comp_immersion (pullbackSymmetry g f).hom (pullback.snd f g)

end IsQuasiProjective

/-- `IsQuasiProjective` is invariant under isomorphisms in the arrow category of schemes. -/
instance respectsIso_isQuasiProjective : MorphismProperty.RespectsIso @IsQuasiProjective.{u} where
  precomp e _ f hf := IsQuasiProjective.comp_immersion e f
  postcomp e _ f hf :=
    let hpb : IsPullback (𝟙 _) (f ≫ e) f (inv e) := IsPullback.of_horiz_isIso ⟨by simp⟩
    hpb.isoPullback_hom_snd ▸
      IsQuasiProjective.comp_immersion hpb.isoPullback.hom (pullback.snd f (inv e))

/-- Quasi-projectivity is preserved under restriction over any open subscheme `U ⊆ S`. -/
instance isQuasiProjective_morphismRestrict {X S : Scheme.{u}} (f : X ⟶ S) [IsQuasiProjective f]
    (U : S.Opens) : IsQuasiProjective (f ∣_ U) :=
  (isPullback_morphismRestrict f U).flip.isoPullback_hom_snd ▸ IsQuasiProjective.comp_immersion
    (isPullback_morphismRestrict f U).flip.isoPullback.hom (pullback.snd f U.ι)

/-- The identity morphism of any scheme `S` is quasi-projective. -/
instance isQuasiProjective_id (S : Scheme.{u}) : IsQuasiProjective (𝟙 S) := inferInstance

/-- Every isomorphism of schemes is quasi-projective. -/
theorem IsQuasiProjective.of_isIso {X S : Scheme.{u}} (f : X ⟶ S) [IsIso f] : IsQuasiProjective f :=
  have := IsProjective.of_isIso f; inferInstance

/-- Every quasi-compact open immersion of schemes is quasi-projective. -/
instance isQuasiProjective_of_isOpenImmersion {U S : Scheme.{u}} (f : U ⟶ S)
    [IsOpenImmersion f] [QuasiCompact f] : IsQuasiProjective f :=
  Category.comp_id f ▸ IsQuasiProjective.of_isOpenImmersion_isProjective f (𝟙 S)

section AffineBaseChange

open scoped TensorProduct

/-- Projective morphisms over `Spec R` pull back along arbitrary ring homomorphisms `R → R'`. -/
theorem IsProjective.pullback_snd_spec_algebraMap {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [hf : IsProjective f] :
    IsProjective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) := by
  let g : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  obtain ⟨M, _, _, hMfin, i, hi, rfl⟩ := (isProjective_iff_exists_proj_symmetricAlgebra f).mp hf
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  let p := TauCeti.SymmetricAlgebra.projToSpec R M
  have : IsClosedImmersion (pullbackMapFst i p g) :=
    MorphismProperty.of_isPullback (isPullback_pullbackMapFst i p g) hi
  have hpb := Proj.isPullback_symmetricAlgebra_baseChange R R' M
  refine (isProjective_iff_exists_proj_symmetricAlgebra _).mpr
    ⟨R' ⊗[R] M, inferInstance, inferInstance, inferInstance,
      pullbackMapFst i p g ≫ hpb.isoPullback.inv, inferInstance, ?_⟩
  rw [Category.assoc, hpb.isoPullback_inv_snd, pullbackMapFst_snd]

/-- Quasi-projective morphisms over `Spec R` pull back along arbitrary ring homomorphisms
`R → R'`. -/
theorem IsQuasiProjective.pullback_snd_spec_algebraMap {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsQuasiProjective f] :
    IsQuasiProjective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) := by
  let g : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  obtain ⟨Y, j, p, hj, hqc, _, _, hp, rfl⟩ :=
    (isQuasiProjective_iff_exists_isOpenImmersion_isProjective f).mp ‹_›
  have hsq := isPullback_pullbackMapFst j p g
  have : IsOpenImmersion (pullbackMapFst j p g) := MorphismProperty.of_isPullback hsq hj
  have : QuasiCompact (pullbackMapFst j p g) := MorphismProperty.of_isPullback hsq hqc
  have : IsProjective (pullback.snd p g) := IsProjective.pullback_snd_spec_algebraMap p
  exact pullbackMapFst_snd j p g ▸
    IsQuasiProjective.of_isOpenImmersion_isProjective (pullbackMapFst j p g) (pullback.snd p g)

end AffineBaseChange

end Permanence

/-! ### Field witnesses -/

section FieldWitnesses

/-- Over any nontrivial commutative ring `R`, the projective line `ℙ¹_R` is a nontrivial scheme. -/
scoped instance nontrivial_projectiveLine (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial (TauCeti.AlgebraicGeometry.projectiveLine R) := by
  obtain ⟨x⟩ : Nonempty (Spec (.of R)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr ‹_›
  refine ⟨⟨TauCeti.AlgebraicGeometry.projectiveLine.infinitySection R x,
    TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι R 0
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) x), fun h ↦ ?_⟩⟩
  exact TauCeti.AlgebraicGeometry.projectiveLine.infinitySection_notMem_range_polynomialChartι R x
    (h.symm ▸ ⟨_, rfl⟩)

/-- Over any field `K`, the structure morphism `ℙ¹_K ⟶ Spec K` is projective. -/
scoped instance isProjective_projectiveLine_over (K : Type u) [Field K] :
    IsProjective (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) := inferInstance

/-- Over any field `K`, the projective line `ℙ¹_K ⟶ Spec K` is not an isomorphism. -/
theorem not_isIso_projectiveLine_over (K : Type u) [Field K] :
    ¬ IsIso (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) :=
  Scheme.Hom.not_isIso_projectiveLine_over K

/-- Over any field `K`, the affine line `Spec K[X]` is a nontrivial scheme. -/
scoped instance nontrivial_spec_polynomial_field (K : Type u) [Field K] :
    Nontrivial (Spec (.of (Polynomial K))) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal K; let m' : PrimeSpectrum K := ⟨m, hm.isPrime⟩
  let P₀ : Spec (.of (Polynomial K)) := PrimeSpectrum.comap (Polynomial.evalRingHom 0) m'
  let P₁ : Spec (.of (Polynomial K)) := PrimeSpectrum.comap (Polynomial.evalRingHom 1) m'
  refine ⟨⟨P₀, P₁, fun h ↦ hm.ne_top (Ideal.eq_top_of_isUnit_mem m ?_ isUnit_one)⟩⟩
  have hX : (Polynomial.X : Polynomial K) ∈ P₀.asIdeal := by
    change Polynomial.evalRingHom 0 Polynomial.X ∈ m; simp
  rw [h] at hX; simpa [P₁, PrimeSpectrum.comap_asIdeal] using hX

/-- Over any field `K`, the affine line `Spec K[X] ⟶ Spec K` is quasi-projective. -/
theorem isQuasiProjective_affineLine_to_spec (K : Type u) [Field K] :
    IsQuasiProjective (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) := by
  let C := (TauCeti.AlgebraicGeometry.projectiveLine.denseCompactification K).obj
  have : IsProjective C.p := by
    rw [TauCeti.AlgebraicGeometry.projectiveLine.denseCompactification_p]; infer_instance
  exact C.obj.ι_π ▸ IsQuasiProjective.of_isOpenImmersion_isProjective C.j C.p

/-- Over any field `K`, the affine line `Spec K[X] ⟶ Spec K` is not projective. -/
theorem not_isProjective_affineLine_to_spec (K : Type u) [Field K] :
    ¬ IsProjective (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) := fun h ↦ by
  let φ : CommRingCat.of K ⟶ CommRingCat.of (Polynomial K) :=
    CommRingCat.ofHom (algebraMap K (Polynomial K))
  have : IsProper (Spec.map φ) := isProper_of_isProjective (Spec.map φ)
  have : IsFinite (Spec.map φ) := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨‹_›, inferInstance⟩
  obtain ⟨p, hp, hpX⟩ := ((IsIntegralHom.SpecMap_iff (φ := φ)).mp inferInstance) Polynomial.X
  change Polynomial.eval₂ (algebraMap K (Polynomial K)) Polynomial.X p = 0 at hpX
  rw [← Polynomial.aeval_def, Polynomial.aeval_X_left_apply] at hpX
  exact hp.ne_zero hpX

end FieldWitnesses

end AlgebraicGeometry
