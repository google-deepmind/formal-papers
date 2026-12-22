module

public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NodeResolution

import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.StratifiedLefschetz
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Projectivity of Blowup Towers and Projective Cancellation

This module establishes unconditional (under standard Lean axioms) projectivity cancellation over
affine bases and
projectivity of blowups and iterated blowup towers.

## Main declarations

* `AlgebraicGeometry.IsProjective.pullback_snd_proj_mvPolynomial`: base change of standard
  projective `n`-space along any scheme morphism into `Spec R` is projective.
* `AlgebraicGeometry.IsProjective.of_comp_spec`: if `f : Y ⟶ X` is a `Spec R`-morphism with
  `Y ↘ Spec R` projective and `X ↘ Spec R` separated, then `f` is projective.
* `AlgebraicGeometry.IsProjective.comp_blowupToBase`,
  `AlgebraicGeometry.IsBlowupTower.isProjective_over`,
  `AlgebraicGeometry.IsBlowupTower.isProjective`: every blowup tower over a projective Noetherian
  `Spec R`-scheme is projective both over `Spec R` and over the target scheme.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace AlgebraicGeometry

section BlowupTowerProjectivity

private noncomputable abbrev freeQcoh (X : Scheme.{u}) (n : ℕ) : QuasicoherentSheaf X :=
  QuasicoherentSheaf.free X (ULift.{u} (Fin (n + 1)))

private noncomputable def freeQcohBasis (X : Scheme.{u}) (n : ℕ) (U : X.Opens) :
    Module.Basis (Fin (n + 1)) Γ(X, U)
      ((Scheme.Modules.sectionsFunctor U).obj (freeQcoh X n).obj) :=
  (TauCeti.SheafOfModules.freeBasis (R := X.sheaf) (ULift.{u} (Fin (n + 1))) (op U)).reindex
    Equiv.ulift

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def freeBundleChartEquiv (X : Scheme.{u}) (n : ℕ)
    (U : X.AffineZariskiSite) :
    MvPolynomial (Fin (n + 1)) Γ(X, U.toOpens) ≃ₐ[Γ(X, U.toOpens)]
      (⨁ m, Γ(((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj.X m, U.toOpens)) :=
  (SymmetricAlgebra.equivMvPolynomial (freeQcohBasis X n U.toOpens)).symm.trans
    (gradedSymmetricAlgebraSectionsEquiv (freeQcoh X n) U.property)

attribute [local instance] MvPolynomial.gradedAlgebra in
private noncomputable def freeBundleChartGradedHom {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) (n : ℕ) (U : X.AffineZariskiSite) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ
      ((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj.gradedSectionsGrading U.toOpens :=
  let rU := (g.appLE ⊤ U.toOpens le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  { toRingHom := (freeBundleChartEquiv X n U).toRingHom.comp (MvPolynomial.map rU)
    map_mem := fun {m} p hp ↦ by
      change gradedSymmetricAlgebraSectionsEquiv (freeQcoh X n) U.property
          ((SymmetricAlgebra.equivMvPolynomial (freeQcohBasis X n U.toOpens)).symm
            (MvPolynomial.map rU p)) ∈
        ((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj.gradedSectionsGrading U.toOpens m
      rw [gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff,
        ← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff _ _ (freeQcohBasis X n U.toOpens) m,
        AlgEquiv.apply_symm_apply]
      exact ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp).map rU }

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma freeBundleChartGradedHom_naturality {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) (n : ℕ) {V U : X.AffineZariskiSite} (i : V ⟶ U) :
    (((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj.restrictGradedSectionsGradedHom
        ((Scheme.AffineZariskiSite.toOpensFunctor X).map i)).comp
      (freeBundleChartGradedHom g n U) = freeBundleChartGradedHom g n V := by
  let j : V.toOpens ⟶ U.toOpens := (Scheme.AffineZariskiSite.toOpensFunctor X).map i
  let rU := (g.appLE ⊤ U.toOpens le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let rV := (g.appLE ⊤ V.toOpens le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  apply GradedRingHom.ext
  suffices hring :
      ((((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj.restrictGradedSectionsGradedHom j).comp
          (freeBundleChartGradedHom g n U)).toRingHom =
        (freeBundleChartGradedHom g n V).toRingHom from fun x ↦ congrArg (· x) hring
  apply MvPolynomial.ringHom_ext
  · intro r
    change ((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj.restrictGradedSectionsGradedHom j
      (freeBundleChartGradedHom g n U (MvPolynomial.C r)) =
      freeBundleChartGradedHom g n V (MvPolynomial.C r)
    rw [CommMon.restrictGradedSectionsGradedHom_apply]
    change ((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj.restrictGradedSections j
      (freeBundleChartEquiv X n U (MvPolynomial.map rU (MvPolynomial.C r))) =
      freeBundleChartEquiv X n V (MvPolynomial.map rV (MvPolynomial.C r))
    rw [MvPolynomial.map_C, MvPolynomial.map_C]
    have hC (W : X.AffineZariskiSite) (c : Γ(X, W.toOpens)) :
        freeBundleChartEquiv X n W (MvPolynomial.C c) = algebraMap Γ(X, W.toOpens) _ c :=
      (freeBundleChartEquiv X n W).commutes c
    rw [hC U, hC V, CommMon.restrictGradedSections_algebraMap]
    have hleU : U.toOpens ≤ g ⁻¹ᵁ ⊤ := le_top
    have hleV : V.toOpens ≤ g ⁻¹ᵁ ⊤ := le_top
    have hres : (Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ U.toOpens hleU ≫
        X.presheaf.map j.op = (Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ V.toOpens hleV := by
      rw [g.appLE_map]
    exact congrArg (algebraMap Γ(X, V.toOpens) _) (ConcreteCategory.congr_hom hres r)
  · intro k
    change ((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj.restrictGradedSectionsGradedHom j
      (freeBundleChartGradedHom g n U (MvPolynomial.X k)) =
      freeBundleChartGradedHom g n V (MvPolynomial.X k)
    rw [CommMon.restrictGradedSectionsGradedHom_apply]
    change ((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj.restrictGradedSections j
      (freeBundleChartEquiv X n U (MvPolynomial.map rU (MvPolynomial.X k))) =
      freeBundleChartEquiv X n V (MvPolynomial.map rV (MvPolynomial.X k))
    rw [MvPolynomial.map_X, MvPolynomial.map_X]
    have hX (W : X.AffineZariskiSite) :
        freeBundleChartEquiv X n W (MvPolynomial.X k) =
          gradedSymmetricAlgebraSectionsEquiv (freeQcoh X n) W.property
            (SymmetricAlgebra.ι Γ(X, W.toOpens) _ (freeQcohBasis X n W.toOpens k)) := by
      change gradedSymmetricAlgebraSectionsEquiv (freeQcoh X n) W.property
        ((SymmetricAlgebra.equivMvPolynomial (freeQcohBasis X n W.toOpens)).symm
          (MvPolynomial.X k)) = _
      congr 1
      apply (SymmetricAlgebra.equivMvPolynomial (freeQcohBasis X n W.toOpens)).injective
      rw [AlgEquiv.apply_symm_apply, SymmetricAlgebra.equivMvPolynomial_ι,
        Module.Basis.constr_basis]
    rw [hX U, hX V,
      gradedSymmetricAlgebraSectionsEquiv_restrict (freeQcoh X n) U.property V.property j]
    congr 1
    refine (SymmetricAlgebra.mapₛₗ_ι _ _).trans (congrArg (SymmetricAlgebra.ι Γ(X, V.toOpens) _) ?_)
    have hbasis (W : X.Opens) : freeQcohBasis X n W k =
        (SheafOfModules.freeSection (R := X.ringCatSheaf) (ULift.up k)).eval (op W) :=
      (Module.Basis.reindex_apply
          (TauCeti.SheafOfModules.freeBasis (R := X.sheaf) (ULift.{u} (Fin (n + 1))) (op W))
          Equiv.ulift k).trans
        (TauCeti.SheafOfModules.freeBasis_apply (R := X.sheaf)
          (ULift.{u} (Fin (n + 1))) (op W) (ULift.up k))
    change ((freeQcoh X n).obj.val.map j.op) (freeQcohBasis X n U.toOpens k) =
      freeQcohBasis X n V.toOpens k
    rw [hbasis U.toOpens, hbasis V.toOpens]
    exact (SheafOfModules.freeSection (R := X.ringCatSheaf) (ULift.up k)).property j.op

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma isBaseChange_freeBundleChartGradedHom {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) (n : ℕ) (U : X.AffineZariskiSite) :
    let A := ((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj
    let φ := freeBundleChartGradedHom g n U
    let rU := (g.appLE ⊤ U.toOpens le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
    HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U.toOpens) ≤
      HomogeneousIdeal.map φ
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) ∧
    ∀ hirr, IsPullback (Proj.map φ hirr) (Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens))
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
      (Spec.map (CommRingCat.ofHom rU)) := by
  intro A φ rU
  let _ : Algebra R Γ(X, U.toOpens) := rU.toAlgebra
  let _ : Algebra R (⨁ m, Γ(A.X m, U.toOpens)) :=
    ((algebraMap Γ(X, U.toOpens) _).comp rU).toAlgebra
  have : IsScalarTower R Γ(X, U.toOpens) (⨁ m, Γ(A.X m, U.toOpens)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f : MvPolynomial (Fin (n + 1)) R →ₐ[R] (⨁ m, Γ(A.X m, U.toOpens)) :=
    { toRingHom := φ.toRingHom
      commutes' := fun r ↦ by
        change freeBundleChartEquiv X n U (MvPolynomial.map rU (MvPolynomial.C r)) = _
        rw [MvPolynomial.map_C]
        exact (freeBundleChartEquiv X n U).commutes (rU r) }
  let e := (MvPolynomial.algebraTensorAlgEquiv R Γ(X, U.toOpens)).toLinearEquiv.trans
    (freeBundleChartEquiv X n U).toLinearEquiv
  have hbc : IsBaseChange Γ(X, U.toOpens) f.toLinearMap :=
    IsBaseChange.of_equiv e fun p ↦ by
      change freeBundleChartEquiv X n U
        (MvPolynomial.algebraTensorAlgEquiv R Γ(X, U.toOpens) (1 ⊗ₜ p)) = _
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]; rfl
  exact ⟨HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ φ _ hbc,
    fun hirr ↦ Proj.isPullback_map_of_isBaseChange _ φ _ hbc⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
private lemma isPullback_projectiveBundle_freeQcoh {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) (n : ℕ) :
    ∃ α : X.projectiveBundle (freeQcoh X n) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R),
      IsPullback (X.projectiveBundleToBase (freeQcoh X n)) α g
        (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) := by
  let A := ((gradedSymmetricAlgebra X).obj (freeQcoh X n)).obj
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
  have hirr (U : X.AffineZariskiSite) := (isBaseChange_freeBundleChartGradedHom g n U).1
  let α : X.projectiveBundle (freeQcoh X n) ⟶ P :=
    colimit.desc A.relativeProjGluingData.functor
      { pt := P
        ι :=
          { app := fun U ↦ Proj.map (freeBundleChartGradedHom g n U) (hirr U)
            naturality := fun {V U} i ↦ by
              dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
              refine Eq.trans ?_ (Category.comp_id _).symm
              rw [A.relativeProjGluingData_functor_map i]
              exact (Proj.map_comp _ _ _ _).symm.trans
                (Proj.map_congr (freeBundleChartGradedHom_naturality g n i) _ _) } }
  refine ⟨α, Scheme.isPullback_of_openCover (X.projectiveBundleToBase (freeQcoh X n)) α g
    (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (Scheme.AffineZariskiSite.directedCover X) fun U ↦ ?_⟩
  let rU := (g.appLE ⊤ U.toOpens le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  have hpbU := (isBaseChange_freeBundleChartGradedHom g n U).2 (hirr U)
  have hSpecU : Spec.map (CommRingCat.ofHom rU) = U.property.fromSpec ≫ g := by
    change Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appLE ⊤ U.toOpens le_top) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top _) U.property le_top
  have hcov := A.isPullback_relativeProjCover U
  have hfac : A.relativeProjCover.f U ≫ α = Proj.map (freeBundleChartGradedHom g n U) (hirr U) :=
    colimit.ι_desc _ U
  have hpbU' :
      IsPullback (Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens) ≫ U.property.isoSpec.inv)
      (A.relativeProjCover.f U ≫ α) (U.toOpens.ι ≫ g)
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :=
    hpbU.flip.of_iso (Iso.refl _) U.property.isoSpec.symm (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]; rfl)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; exact hfac.symm)
      (by rw [Iso.refl_hom, Category.comp_id, hSpecU, ← Category.assoc]; rfl) (by simp)
  exact hpbU'.of_iso hcov.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id]; exact hcov.flip.isoPullback_hom_snd.symm)
    (by
      simp only [Iso.refl_hom, Category.comp_id]
      exact (hcov.flip.isoPullback_hom_fst_assoc α).symm)
    (by simp) (by simp)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Base change of standard projective `n`-space `Proj R[T₀, …, Tₙ] ⟶ Spec R` along any scheme
morphism `g : X ⟶ Spec R` is projective over `X`. -/
theorem IsProjective.pullback_snd_proj_mvPolynomial {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) (n : ℕ) :
    IsProjective (pullback.snd
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) g) := by
  obtain ⟨α, hpb⟩ := isPullback_projectiveBundle_freeQcoh g n
  have hfin : (freeQcoh X n).obj.IsFiniteType :=
    inferInstanceAs
      (_root_.SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin (n + 1)))).IsFiniteType
  exact ⟨⟨freeQcoh X n, hfin, hpb.flip.isoPullback.inv, inferInstance,
    hpb.flip.isoPullback_inv_snd⟩⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Projective cancellation over `Spec R`**: if `f : Y ⟶ X` is a `Spec R`-morphism with
`Y ↘ Spec R` projective and `X ↘ Spec R` separated, then `f` is projective. -/
theorem IsProjective.of_comp_spec {R : Type u} [CommRing R] {Y X : Scheme.{u}}
    [Scheme.Over Y (Spec (.of R))] [Scheme.Over X (Spec (.of R))] (f : Y ⟶ X)
    [f.IsOver (Spec (.of R))] [IsProjective (Y ↘ Spec (.of R))] [IsSeparated (X ↘ Spec (.of R))] :
    IsProjective f := by
  obtain ⟨n, i, hi, hi_eq⟩ :=
    (isProjective_iff_exists_proj_mvPolynomial (Y ↘ Spec (.of R))).mp ‹_›
  let p := Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
  let g := X ↘ Spec (.of R)
  have hcomm : i ≫ p = f ≫ g := hi_eq.trans (comp_over f (Spec (.of R))).symm
  let γ : Y ⟶ pullback p g := pullback.lift i f hcomm
  have : IsSeparated (pullback.fst p g) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p g).flip inferInstance
  have : IsClosedImmersion (γ ≫ pullback.fst p g) := by rw [pullback.lift_fst]; exact hi
  have : IsClosedImmersion γ := IsClosedImmersion.of_comp γ (pullback.fst p g)
  have : IsProjective (pullback.snd p g) := IsProjective.pullback_snd_proj_mvPolynomial g n
  exact (pullback.lift_snd i f hcomm) ▸ IsProjective.comp_closedImmersion γ (pullback.snd p g)

private lemma exists_isAmple_of_isProjective_spec {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) [IsProjective p] : ∃ b : LineBundleClass X, b.IsAmple := by
  obtain ⟨M, _, _, hMfin, i, hi, rfl⟩ := (isProjective_iff_exists_proj_symmetricAlgebra p).mp ‹_›
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  let π : (Fin (n + 1) → R) →ₗ[R] M := g.comp (LinearMap.funLeft R R (Fin.castLE (Nat.le_succ n)))
  have hπ : Function.Surjective π := fun m ↦ by
    obtain ⟨v, rfl⟩ := hg m
    refine ⟨fun j ↦ if h : j.val < n then v ⟨j.val, h⟩ else 0, congrArg g (funext fun k ↦ ?_)⟩
    simp [k.isLt]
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
  let j : X ⟶ projectiveSpace R n :=
    i ≫ mProj ≫ (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).hom
  exact ⟨LineBundleClass.pullback j (LineBundleClass.mk (projectiveSpaceTwistingOne R n)),
    (isAmple_projectiveSpaceTwistingOne R n).pullback_of_isAffineHom j⟩

private lemma isProjective_comp_blowupToBase_aux {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) [IsProjective p] (I : X.IdealSheafData) :
    IsProjective (I.blowupToBase ≫ p) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsProjective I.blowupToBase := inferInstance
  obtain ⟨b, hb⟩ := exists_isAmple_of_isProjective_spec p
  obtain ⟨_, -, hamp⟩ := I.exists_forall_ge_blowup_twist_isAmple hb
  let _ : Scheme.Over I.blowup (Spec (.of R)) := ⟨I.blowupToBase ≫ p⟩
  have : IsProper (I.blowup ↘ Spec (.of R)) := by
    change IsProper (I.blowupToBase ≫ p); infer_instance
  exact (hamp le_rfl).isProjective_over (R := R)

/-- **Projectivity of a single blowup over a projective Noetherian base**: if `X ↘ Spec R` is
projective over a Noetherian ring `R` and `I` is any quasi-coherent ideal sheaf on `X`, then
`I.blowupToBase ≫ (X ↘ Spec R)` is projective. -/
theorem IsProjective.comp_blowupToBase {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [IsProjective (X ↘ Spec (.of R))]
    (I : X.IdealSheafData) : IsProjective (I.blowupToBase ≫ (X ↘ Spec (.of R))) :=
  isProjective_comp_blowupToBase_aux (X ↘ Spec (.of R)) I

private lemma isBlowupTower_isProjective_comp_spec {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {Y X : Scheme.{u}} {f : Y ⟶ X} (hf : IsBlowupTower n f)
    (p : X ⟶ Spec (.of R)) [IsProjective p] : IsProjective (f ≫ p) := by
  induction hf with
  | zero f => exact IsProjective.comp_closedImmersion f p
  | succ C g _ ih =>
    have : IsProjective (C.blowupToBase ≫ p) := isProjective_comp_blowupToBase_aux p C
    rw [Category.assoc]; exact ih (C.blowupToBase ≫ p)

/-- **Projectivity of blowup towers over `Spec R`**: if `f : Y ⟶ X` is an `n`-step blowup tower of
`Spec R`-schemes over a Noetherian ring `R` and `X ↘ Spec R` is projective, then `Y ↘ Spec R` is
projective. -/
theorem IsBlowupTower.isProjective_over {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {Y X : Scheme.{u}} [Scheme.Over Y (Spec (.of R))] [Scheme.Over X (Spec (.of R))]
    {f : Y ⟶ X} [f.IsOver (Spec (.of R))] (hf : IsBlowupTower n f)
    [IsProjective (X ↘ Spec (.of R))] : IsProjective (Y ↘ Spec (.of R)) := by
  rw [← comp_over f (Spec (.of R))]
  exact isBlowupTower_isProjective_comp_spec hf (X ↘ Spec (.of R))

/-- **Relative projectivity of blowup towers**: any `n`-step blowup tower `f : Y ⟶ X` whose target
`X` is projective over a Noetherian ring `R` is itself a projective morphism `IsProjective f`. -/
theorem IsBlowupTower.isProjective {R : Type u} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {Y X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    {f : Y ⟶ X} (hf : IsBlowupTower n f) [IsProjective (X ↘ Spec (.of R))] :
    IsProjective f := by
  let _ : Scheme.Over Y (Spec (.of R)) := ⟨f ≫ (X ↘ Spec (.of R))⟩
  have : f.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : IsProjective (Y ↘ Spec (.of R)) :=
    isBlowupTower_isProjective_comp_spec hf (X ↘ Spec (.of R))
  exact IsProjective.of_comp_spec (R := R) f

end BlowupTowerProjectivity

end AlgebraicGeometry
