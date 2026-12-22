module

public import PaperLib.RingTheory.DerivedMorita.KProjectiveDG

/-!
# Descent Utilities for `TauCeti.DGHomotopyCategory.lift`

This module provides descent utilities for functors lifted along `dgClosedToHomotopy R` to
`DGHomotopyCategory R C`: descending natural isomorphisms, proving natural transformation equality
on closed objects, and lifting `Additive`, `Linear R`, `CommShift ℤ`, and `Discrete J`-colimit
preservation.

## Main declarations

* `TauCeti.DGDerivedCompare.natIsoLift`, `TauCeti.DGDerivedCompare.natTrans_ext_dgClosed`
* `TauCeti.DGDerivedCompare.additiveLift`, `TauCeti.DGDerivedCompare.linearLift`
* `TauCeti.DGDerivedCompare.liftCommShiftIso`, `TauCeti.DGDerivedCompare.commShiftLift`
* `TauCeti.DGDerivedCompare.preservesColimitsOfShape_of_dgClosedCompIso`,
  `TauCeti.DGDerivedCompare.preservesColimitsOfShapeLift`

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.DGDerivedCompare

universe u

section LiftUtils

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R : Type u} [CommRing R] {C : Type*} [DGCategory R C]
  {E : Type*} [Category* E]

/-- Natural isomorphisms out of `DGHomotopyCategory R C` descend from `ForgetEnrichment`. -/
noncomputable def natIsoLift {G₁ G₂ : DGHomotopyCategory R C ⥤ E}
    (e : dgClosedToHomotopy R ⋙ G₁ ≅ dgClosedToHomotopy R ⋙ G₂) : G₁ ≅ G₂ :=
  (Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ E).obj (dgClosedToHomotopy R))).preimageIso e

@[simp]
theorem natIsoLift_hom_app {G₁ G₂ : DGHomotopyCategory R C ⥤ E}
    (e : dgClosedToHomotopy R ⋙ G₁ ≅ dgClosedToHomotopy R ⋙ G₂)
    (X : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C) :
    (natIsoLift e).hom.app ((dgClosedToHomotopy R).obj X) = e.hom.app X := by
  have h := (Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ E).obj (dgClosedToHomotopy R))).map_preimage e.hom
  exact congrArg (fun τ ↦ τ.app X) h

@[simp]
theorem natIsoLift_inv_app {G₁ G₂ : DGHomotopyCategory R C ⥤ E}
    (e : dgClosedToHomotopy R ⋙ G₁ ≅ dgClosedToHomotopy R ⋙ G₂)
    (X : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C) :
    (natIsoLift e).inv.app ((dgClosedToHomotopy R).obj X) = e.inv.app X := by
  have h := (Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ E).obj (dgClosedToHomotopy R))).map_preimage e.inv
  exact congrArg (fun τ ↦ τ.app X) h

/-- Two natural transformations out of `DGHomotopyCategory R C` agree if they agree after
precomposing with `dgClosedToHomotopy R`. -/
theorem natTrans_ext_dgClosed {G₁ G₂ : DGHomotopyCategory R C ⥤ E}
    {α β : G₁ ⟶ G₂}
    (h : ∀ X : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C,
      α.app ((dgClosedToHomotopy R).obj X) = β.app ((dgClosedToHomotopy R).obj X)) :
    α = β :=
  ((Functor.whiskeringLeft _ _ E).obj (dgClosedToHomotopy R)).map_injective
    (NatTrans.ext (funext h))

/-- An additive functor descending along `dgClosedToHomotopy R` is additive. -/
theorem additiveLift [Preadditive E]
    (F : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C ⥤ E) [F.Additive]
    (hF : ∀ ⦃X Y⦄ (f g : X ⟶ Y),
      (dgClosedToHomotopy R).map f = (dgClosedToHomotopy R).map g → F.map f = F.map g) :
    (DGHomotopyCategory.lift R F hF).Additive where
  map_add {X Y} φ ψ := by
    let X₀ : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C :=
      ForgetEnrichment.of _ (DGHomotopyCategory.underlying R X)
    let Y₀ : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C :=
      ForgetEnrichment.of _ (DGHomotopyCategory.underlying R Y)
    obtain ⟨f, hf⟩ := (dgClosedToHomotopy R).map_surjective (X := X₀) (Y := Y₀) φ
    obtain ⟨g, hg⟩ := (dgClosedToHomotopy R).map_surjective (X := X₀) (Y := Y₀) ψ
    have hfg : (dgClosedToHomotopy R).map (f + g) = φ + ψ := by
      rw [Functor.map_add, hf, hg]
    rw [← hfg, ← hf, ← hg]
    have h1 := DGHomotopyCategory.lift_map_dgClosedToHomotopy_map R F hF (f + g)
    have h2 := DGHomotopyCategory.lift_map_dgClosedToHomotopy_map R F hF f
    have h3 := DGHomotopyCategory.lift_map_dgClosedToHomotopy_map R F hF g
    rw [h1, h2, h3, F.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- An `R`-linear functor descending along `dgClosedToHomotopy R` is `R`-linear. -/
theorem linearLift [Preadditive E] [Linear R E]
    (F : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C ⥤ E) [F.Linear R]
    (hF : ∀ ⦃X Y⦄ (f g : X ⟶ Y),
      (dgClosedToHomotopy R).map f = (dgClosedToHomotopy R).map g → F.map f = F.map g) :
    (DGHomotopyCategory.lift R F hF).Linear R where
  map_smul {X Y} φ r := by
    let X₀ : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C :=
      ForgetEnrichment.of _ (DGHomotopyCategory.underlying R X)
    let Y₀ : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C :=
      ForgetEnrichment.of _ (DGHomotopyCategory.underlying R Y)
    obtain ⟨f, hf⟩ := (dgClosedToHomotopy R).map_surjective (X := X₀) (Y := Y₀) φ
    have hrf : (dgClosedToHomotopy R).map (r • f) = r • φ := by
      rw [Functor.map_smul, hf]
    rw [← hrf, ← hf]
    have h1 := DGHomotopyCategory.lift_map_dgClosedToHomotopy_map R F hF (r • f)
    have h2 := DGHomotopyCategory.lift_map_dgClosedToHomotopy_map R F hF f
    rw [h1, h2, F.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- Auxiliary shift commutation isomorphism for `DGHomotopyCategory.lift`. -/
noncomputable def liftCommShiftIso
    [HasShift (ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C) ℤ]
    [HasShift (DGHomotopyCategory R C) ℤ] [(dgClosedToHomotopy R (C := C)).CommShift ℤ]
    [HasShift E ℤ]
    (F : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C ⥤ E) [F.CommShift ℤ]
    (hF : ∀ ⦃X Y⦄ (f g : X ⟶ Y),
      (dgClosedToHomotopy R).map f = (dgClosedToHomotopy R).map g → F.map f = F.map g)
    (a : ℤ) :
    shiftFunctor (DGHomotopyCategory R C) a ⋙ DGHomotopyCategory.lift R F hF ≅
      DGHomotopyCategory.lift R F hF ⋙ shiftFunctor E a :=
  natIsoLift ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((dgClosedToHomotopy R).commShiftIso a).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R F hF) ≪≫
    F.commShiftIso a ≪≫
    Functor.isoWhiskerRight (DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R F hF).symm _ ≪≫
    Functor.associator _ _ _)

@[simp]
theorem liftCommShiftIso_hom_app
    [HasShift (ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C) ℤ]
    [HasShift (DGHomotopyCategory R C) ℤ] [(dgClosedToHomotopy R (C := C)).CommShift ℤ]
    [HasShift E ℤ]
    (F : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C ⥤ E) [F.CommShift ℤ]
    (hF : ∀ ⦃X Y⦄ (f g : X ⟶ Y),
      (dgClosedToHomotopy R).map f = (dgClosedToHomotopy R).map g → F.map f = F.map g)
    (a : ℤ) (X : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C) :
    (liftCommShiftIso F hF a).hom.app ((dgClosedToHomotopy R).obj X) =
      (DGHomotopyCategory.lift R F hF).map (((dgClosedToHomotopy R).commShiftIso a).inv.app X) ≫
        (DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R F hF).hom.app (X⟦a⟧) ≫
        (F.commShiftIso a).hom.app X ≫
        (shiftFunctor E a).map
          ((DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R F hF).inv.app X) := by
  simp [liftCommShiftIso]

private theorem commShiftIso_add_abstract
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [HasShift A ℤ] [HasShift B ℤ] [HasShift E ℤ]
    (Q : A ⥤ B) [Functor.CommShift Q ℤ] (L : B ⥤ E) (F : A ⥤ E) [Functor.CommShift F ℤ]
    (e : Q ⋙ L ≅ F)
    (iso : ∀ a : ℤ, shiftFunctor B a ⋙ L ≅ L ⋙ shiftFunctor E a)
    (hiso : ∀ (a : ℤ) (X : A),
      (iso a).hom.app (Q.obj X) =
        L.map ((Q.commShiftIso a).inv.app X) ≫ e.hom.app (X⟦a⟧) ≫
          (F.commShiftIso a).hom.app X ≫ (shiftFunctor E a).map (e.inv.app X))
    (a b : ℤ) (X : A) :
    (iso (a + b)).hom.app (Q.obj X) =
      (Functor.CommShift.isoAdd (iso a) (iso b)).hom.app (Q.obj X) := by
  have hnatAdd : L.map (Q.map ((shiftFunctorAdd A a b).inv.app X)) ≫ e.hom.app (X⟦a + b⟧) =
      e.hom.app ((X⟦a⟧)⟦b⟧) ≫ F.map ((shiftFunctorAdd A a b).inv.app X) :=
    e.hom.naturality ((shiftFunctorAdd A a b).inv.app X)
  have hnatShift : (shiftFunctorAdd E a b).inv.app (F.obj X) ≫
      (shiftFunctor E (a + b)).map (e.inv.app X) =
      (shiftFunctor E b).map ((shiftFunctor E a).map (e.inv.app X)) ≫
        (shiftFunctorAdd E a b).inv.app (L.obj (Q.obj X)) :=
    ((shiftFunctorAdd E a b).inv.naturality (e.inv.app X)).symm
  have hstep : (iso b).hom.app ((Q.obj X)⟦a⟧) ≫
      (shiftFunctor E b).map (L.map ((Q.commShiftIso a).inv.app X)) =
      L.map ((shiftFunctor B b).map ((Q.commShiftIso a).inv.app X)) ≫
        (iso b).hom.app (Q.obj (X⟦a⟧)) :=
    ((iso b).hom.naturality ((Q.commShiftIso a).inv.app X)).symm
  have hlhs : (iso (a + b)).hom.app (Q.obj X) =
      L.map ((shiftFunctorAdd B a b).hom.app (Q.obj X)) ≫
      L.map ((shiftFunctor B b).map ((Q.commShiftIso a).inv.app X)) ≫
      L.map ((Q.commShiftIso b).inv.app (X⟦a⟧)) ≫
      e.hom.app ((X⟦a⟧)⟦b⟧) ≫
      (F.commShiftIso b).hom.app (X⟦a⟧) ≫
      (shiftFunctor E b).map ((F.commShiftIso a).hom.app X) ≫
      (shiftFunctor E b).map ((shiftFunctor E a).map (e.inv.app X)) ≫
      (shiftFunctorAdd E a b).inv.app (L.obj (Q.obj X)) := by
    rw [hiso (a + b) X, Q.commShiftIso_add, F.commShiftIso_add,
      Functor.CommShift.isoAdd_inv_app, Functor.CommShift.isoAdd_hom_app,
      L.map_comp, L.map_comp, L.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (L.map (Q.map ((shiftFunctorAdd A a b).inv.app X))) (e.hom.app _),
      hnatAdd, Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id_app]
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp, hnatShift]
  have hrhs : (Functor.CommShift.isoAdd (iso a) (iso b)).hom.app (Q.obj X) =
      L.map ((shiftFunctorAdd B a b).hom.app (Q.obj X)) ≫
      L.map ((shiftFunctor B b).map ((Q.commShiftIso a).inv.app X)) ≫
      L.map ((Q.commShiftIso b).inv.app (X⟦a⟧)) ≫
      e.hom.app ((X⟦a⟧)⟦b⟧) ≫
      (F.commShiftIso b).hom.app (X⟦a⟧) ≫
      (shiftFunctor E b).map ((F.commShiftIso a).hom.app X) ≫
      (shiftFunctor E b).map ((shiftFunctor E a).map (e.inv.app X)) ≫
      (shiftFunctorAdd E a b).inv.app (L.obj (Q.obj X)) := by
    rw [Functor.CommShift.isoAdd_hom_app, hiso a X,
      (shiftFunctor E b).map_comp, (shiftFunctor E b).map_comp, (shiftFunctor E b).map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc ((iso b).hom.app _), hstep, Category.assoc, hiso b (X⟦a⟧)]
    simp only [Category.assoc]
    rw [← (shiftFunctor E b).map_comp_assoc, Iso.inv_hom_id_app]
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp]
  exact hlhs.trans hrhs.symm

/-- A shift-commuting functor descending along `dgClosedToHomotopy R` commutes with shifts. -/
@[instance_reducible]
noncomputable def commShiftLift
    [HasShift (ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C) ℤ]
    [HasShift (DGHomotopyCategory R C) ℤ] [(dgClosedToHomotopy R (C := C)).CommShift ℤ]
    [HasShift E ℤ]
    (F : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ) C ⥤ E) [F.CommShift ℤ]
    (hF : ∀ ⦃X Y⦄ (f g : X ⟶ Y),
      (dgClosedToHomotopy R).map f = (dgClosedToHomotopy R).map g → F.map f = F.map g) :
    (DGHomotopyCategory.lift R F hF).CommShift ℤ where
  commShiftIso := liftCommShiftIso F hF
  commShiftIso_zero := by
    ext1
    apply natTrans_ext_dgClosed
    intro X
    let e := DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R F hF
    let L := DGHomotopyCategory.lift R F hF
    let Q := dgClosedToHomotopy R (C := C)
    dsimp
    rw [liftCommShiftIso_hom_app, Q.commShiftIso_zero,
      Functor.CommShift.isoZero_hom_app, Functor.CommShift.isoZero_inv_app,
      Functor.map_comp, Category.assoc, F.commShiftIso_zero, Functor.CommShift.isoZero_hom_app]
    have hnat := e.hom.naturality ((shiftFunctorZero _ ℤ).inv.app X)
    dsimp only [Functor.comp_map] at hnat
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc (L.map (Q.map ((shiftFunctorZero _ ℤ).inv.app X))) (e.hom.app _),
      hnat, Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id_app, F.map_id, Category.id_comp,
      ← (shiftFunctorZero E ℤ).inv.naturality (e.inv.app X)]
    dsimp only [Functor.id_map, Functor.id_obj, Functor.comp_obj]
    rw [Iso.hom_inv_id_app_assoc]
  commShiftIso_add a b := by
    ext1
    apply natTrans_ext_dgClosed
    intro X
    exact commShiftIso_add_abstract (dgClosedToHomotopy R) (DGHomotopyCategory.lift R F hF) F
      (DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R F hF)
      (liftCommShiftIso F hF) (liftCommShiftIso_hom_app F hF) a b X

/-- If `dgClosedToHomotopy R ⋙ G ≅ F` and `F` preserves `Discrete J`-colimits (`J : Type u`),
then `G` preserves `Discrete J`-colimits. -/
theorem preservesColimitsOfShape_of_dgClosedCompIso
    {A : Type u} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} {w : A} {h : IsCurvedDGAlgebra 𝒜 d w}
    (G : DGHomotopyCategory R (CurvedDGRightModuleCat.{u, u, u} h) ⥤ E)
    (F : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ)
      (CurvedDGRightModuleCat.{u, u, u} h) ⥤ E)
    (e : dgClosedToHomotopy R ⋙ G ≅ F)
    (J : Type u) [PreservesColimitsOfShape (Discrete J) F] :
    PreservesColimitsOfShape (Discrete J) G where
  preservesColimit {K} := by
    let M : J → CurvedDGRightModuleCat.{u, u, u} h :=
      fun j ↦ DGHomotopyCategory.underlying R (K.obj ⟨j⟩)
    let eK : Discrete.functor (fun j ↦ DGHomotopyCategory.of R (M j)) ≅ K :=
      Discrete.natIso fun ⟨j⟩ ↦ eqToIso (DGHomotopyCategory.of_underlying R (K.obj ⟨j⟩))
    have hc : IsColimit (F.mapCocone (CurvedDGRightModuleCat.closedDirectSumCofan M)) :=
      isColimitOfPreserves F (CurvedDGRightModuleCat.closedDirectSumCofanIsColimit M)
    let α : Discrete.functor (fun j ↦ DGHomotopyCategory.of R (M j)) ⋙ G ≅
        Discrete.functor (fun j ↦ ForgetEnrichment.of _ (M j)) ⋙ F :=
      Discrete.natIso fun ⟨j⟩ ↦ e.app (ForgetEnrichment.of _ (M j))
    have hcPre : IsColimit ((Cocone.precompose α.hom).obj
        (F.mapCocone (CurvedDGRightModuleCat.closedDirectSumCofan M))) :=
      (IsColimit.precomposeHomEquiv α _).symm hc
    have hc' : IsColimit (G.mapCocone (CurvedDGRightModuleCat.homotopyDirectSumCofan M)) := by
      refine IsColimit.ofIsoColimit hcPre
        (Cocone.ext (e.symm.app (ForgetEnrichment.of _ (CurvedDGRightModuleCat.directSum M)))
          fun ⟨j⟩ ↦ ?_)
      have hnat := e.hom.naturality (CurvedDGRightModuleCat.closedDirectSumι M j)
      dsimp only [Functor.comp_map] at hnat
      change (e.hom.app _ ≫ F.map (CurvedDGRightModuleCat.closedDirectSumι M j)) ≫ e.inv.app _ =
        G.map ((dgClosedToHomotopy R).map (CurvedDGRightModuleCat.closedDirectSumι M j))
      rw [← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    have : PreservesColimit (Discrete.functor fun j ↦ DGHomotopyCategory.of R (M j)) G :=
      preservesColimit_of_preserves_colimit_cocone
        (CurvedDGRightModuleCat.homotopyDirectSumCofanIsColimit M) hc'
    exact preservesColimit_of_iso_diagram G eK

/-- If `F` out of the closed category of curved right modules preserves `Discrete J`-colimits
(`J : Type u`) and descends to the homotopy category, its descent preserves them. -/
theorem preservesColimitsOfShapeLift
    {A : Type u} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} {w : A} {h : IsCurvedDGAlgebra 𝒜 d w}
    (F : ForgetEnrichment (CochainComplex (ModuleCat.{u} R) ℤ)
      (CurvedDGRightModuleCat.{u, u, u} h) ⥤ E)
    (hF : ∀ ⦃X Y⦄ (f g : X ⟶ Y),
      (dgClosedToHomotopy R).map f = (dgClosedToHomotopy R).map g → F.map f = F.map g)
    (J : Type u) [PreservesColimitsOfShape (Discrete J) F] :
    PreservesColimitsOfShape (Discrete J) (DGHomotopyCategory.lift R F hF) :=
  preservesColimitsOfShape_of_dgClosedCompIso
    (DGHomotopyCategory.lift R F hF) F
    (DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R F hF) J

end LiftUtils

end TauCeti.DGDerivedCompare
